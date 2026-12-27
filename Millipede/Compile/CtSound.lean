module

public import Millipede.Compile.LabelCheck
public import Millipede.Compile.LabelSoundLock
public import Millipede.Compile.LabelSoundFn
public import Millipede.Core.Leakage

/-!
# Soundness of Core's constant-time check

`ctCheck_sound` proves that any Core function accepted by `LabelCheck.ctCheck` (together with
Core's type and borrow checks) produces identical constant-time leakage traces (`Fn.leak`) on any
two secret-equivalent inputs, modulo `declassify` and extern labels.

The proof first shows that `ctCheck` is strictly stronger than `LabelCheck.check`
(`ctCheck_implies_check`) and never allows an early exit under a secret program counter
(`ctCheck_exit_false`). This lets every expression reuse `LabelSound.lock` to maintain `Rel`
between the two runs' stores and worlds, while `Exp.leak_eq` proves by structural induction that
the leakage traces emitted by `Exp.leak` are identical.
-/

namespace Millipede.CtSound

open Millipede.Core
open Millipede.Core.Noninterference
open Millipede.Core.Leakage
open Millipede.LabelCheck
open Millipede.LabelSound
open Millipede.Borrow.NoAlias (bind_eq_ok refFree Visit visits visitArm visitIterate
  mapM_getElem? passArgs_getElem? callExtern_refFree)
open Millipede.TypeSound (Each PassedFits MeaningFits Typed)

/-! ## Constant-time function check and noninterference -/

/-- Check a function in constant-time mode at one instantiation `inst` of its label variables. -/
@[expose] public def ctFnAt (labels : Callee → Option FnLabels) (f : Fn) (own : FnLabels)
    (inst : Nat → Bool) : Result Unit := do
  let params := own.paramTreesList.map (·.at inst)
  let result := own.resTree.at inst
  if own.params.length != f.sig.params.length || own.paramTreesList.length != f.sig.params.length then
    refuse "the labels do not fit the parameters"
  else if own.finals != exclusiveLabels f.sig.params own.params ||
      own.finalTreesList != exclusiveLabels f.sig.params own.paramTreesList then
    refuse "the final values do not have their parameters' labels"
  else if !slicesFit own.slices f.sig.params then
    refuse "the labels do not say which parameters are slices"
  else
    let out ← ctCheck ⟨labels, result⟩ (LabelCheck.entryCells f.sig.params params) false f.body
    if !LabelTree.le out.tree result then
      refuse "a secret is returned as a public result"
    else
      .ok ()

/-- Check a function in constant-time mode at every instantiation of its label variables. -/
@[expose] public def ctFnOk (labels : Callee → Option FnLabels) (f : Fn) (own : FnLabels) :
    Result Unit := do
  if !own.closed then
    refuse "the labels name a label variable the function does not have"
  else
    (instantiations own.vars).forM fun inst => ctFnAt labels f own (fun v => inst.getD v false)

/-- Constant-time leakage noninterference for a function's meaning and leakage trace: two runs on
secret-equivalent arguments and worlds that both terminate emit identical leakage traces. This is
a `Prop`. -/
@[expose] public def CtNoninterferes (labels : Callee → Option FnLabels) (params : List Ty)
    (own : CallLabels) (meaning : Oracle → FnMeaning)
    (leak : Oracle → List Val → World → Option LeakTrace) (width : Width := .w64) : Prop :=
  ∀ (o₁ o₂ : Oracle) (args₁ args₂ : List Val) (w₁ w₂ : World) (r₁ r₂ : CallResult)
    (tr₁ tr₂ : LeakTrace),
    OraclesAgree labels o₁ o₂ →
      publicTrace labels w₁ = publicTrace labels w₂ →
      PublicAgree own.params args₁ args₂ →
      ShapeAgree own.slices args₁ args₂ →
      Each (PassedFits · · width) params args₁ →
      Each (PassedFits · · width) params args₂ →
      meaning o₁ args₁ w₁ = some r₁ →
      meaning o₂ args₂ w₂ = some r₂ →
      leak o₁ args₁ w₁ = some tr₁ →
      leak o₂ args₂ w₂ = some tr₂ →
      tr₁ = tr₂

/-- What the constant-time soundness theorem assumes of a function and its callees. This is
proof-only evidence. -/
public structure CtPremises (labels : Callee → Option FnLabels) (env : Oracle → Env)
    (fnLeak : Oracle → String → List Val → World → Option LeakTrace)
    (f : Fn) (own : FnLabels) : Prop where
  /-- the function passes Core's constant-time label check at `own` -/
  ctOk : ctFnOk labels f own = .ok ()
  /-- its types and signature pass the checks with 64-bit words -/
  checked : Check.fn .w64 (Lower.callSites f.body) f = .ok ()
  /-- its linearity and borrows pass the checks -/
  borrowed : Borrow.fn .w64 f = .ok ()
  /-- the environment keeps the world for pure callees and gives back values without references -/
  envOk : EnvLabelled labels env
  /-- each function it calls noninterferes for its labels at the call site's signature -/
  callees :
    ∀ sym sig,
      (sym, sig) ∈ Lower.callSites f.body →
        ∀ own',
          labels (.fn sym) = some own' →
            ∀ inst, Noninterferes labels sig.params (own'.at inst) (fun o => env o sym)
  /-- each function it calls emits identical leakage traces on secret-equivalent inputs -/
  calleesLeak :
    ∀ sym sig,
      (sym, sig) ∈ Lower.callSites f.body →
        ∀ own',
          labels (.fn sym) = some own' →
            ∀ inst,
              CtNoninterferes labels sig.params (own'.at inst)
                (fun o => env o sym) (fun o => fnLeak o sym)
  /-- each function it calls gives back what fits the call site's signature -/
  fits : ∀ sym sig, (sym, sig) ∈ Lower.callSites f.body → ∀ o, MeaningFits sig (env o sym)

/-! ## Relation between `ctCheck` and `check` -/

private theorem unbind_ok {α : Type} {r : Result α} {a : α} (h : unbind r = .ok a) : r = .ok a := by
  unfold unbind at h; split at h <;> simp_all [refuse]

private theorem bind_eq_ok' {α β : Type} {x : Result α} {f : α → Result β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b :=
  bind_eq_ok h

private theorem unbind_raise {α : Type} {r : Result α} {idx : Nat} {sel : List Nat}
    {need : LabelTree} (h : unbind r = .error (.raise idx sel need)) :
    r = .error (.raise (idx + 1) sel need) := by
  unfold unbind at h
  cases r with
  | ok _ => cases h
  | error e => cases e with | refuse _ => cases h | raise n s nd => cases n <;> simp_all [refuse]

private theorem bind_eq_raise {α β : Type} {x : Result α} {f : α → Result β} {idx : Nat}
    {sel : List Nat} {need : LabelTree}
    (h : (x >>= f) = .error (.raise idx sel need)) :
    x = .error (.raise idx sel need) ∨ ∃ a, x = .ok a ∧ f a = .error (.raise idx sel need) := by
  cases x with
  | error e => simp [bind, Except.bind] at h; cases h; exact .inl rfl
  | ok a => exact .inr ⟨a, rfl, h⟩

private abbrev CheckAgree {α : Type} (x y : Result α) : Prop :=
  (∀ a, x = .ok a → y = .ok a) ∧
    (∀ idx sel need, x = .error (.raise idx sel need) → y = .error (.raise idx sel need))

private theorem CheckAgree.refl {α : Type} (x : Result α) : CheckAgree x x :=
  ⟨fun _ h => h, fun _ _ _ h => h⟩

private theorem Result.agree_bind {α β : Type} {x y : Result α} {f g : α → Result β}
    (hxy : CheckAgree x y) (hfg : ∀ a, CheckAgree (f a) (g a)) :
    CheckAgree (x >>= f) (y >>= g) := by
  constructor
  · intro b hb
    obtain ⟨a, ha, hfa⟩ := bind_eq_ok' hb
    rw [hxy.1 a ha]; exact (hfg a).1 b hfa
  · intro idx sel need hi
    rcases bind_eq_raise hi with hx | ⟨a, ha, hfa⟩
    · rw [hxy.2 idx sel need hx]; rfl
    · rw [hxy.1 a ha]; exact (hfg a).2 idx sel need hfa

private theorem Result.agree_unbind {α : Type} {x y : Result α} (hxy : CheckAgree x y) :
    CheckAgree (unbind x) (unbind y) := by
  constructor
  · intro a ha; simp only [unbind, hxy.1 a (unbind_ok ha)]
  · intro idx sel need hi; simp only [unbind, hxy.2 (idx + 1) sel need (unbind_raise hi)]

private theorem retryBody_agree {f g : LabelTree → Result Out}
    (hfg : ∀ t, CheckAgree (f t) (g t)) :
    ∀ n t, CheckAgree (retryBody f n t) (retryBody g n t)
  | 0, t => Result.agree_unbind (hfg t)
  | n + 1, t => by
    constructor
    · intro o h; simp only [retryBody] at h ⊢
      cases hf : f t with
      | ok o' => rw [hf] at h; rw [(hfg t).1 o' hf]; exact h
      | error e =>
        cases e with
        | refuse _ => rw [hf] at h; cases h
        | raise idx sel need =>
          cases idx with
          | zero =>
            rw [hf] at h; rw [(hfg t).2 0 sel need hf]; simp only at h ⊢
            split at h
            · simp [refuse] at h
            · exact (retryBody_agree hfg n _).1 _ h
          | succ m => rw [hf] at h; simp only at h; cases h
    · intro idx sel need h; simp only [retryBody] at h ⊢
      cases hf : f t with
      | ok o => rw [hf] at h; simp [unbind] at h
      | error e =>
        cases e with
        | refuse _ => rw [hf] at h; simp only at h; cases h
        | raise ridx rsel rneed =>
          cases ridx with
          | zero =>
            rw [hf] at h; rw [(hfg t).2 0 rsel rneed hf]; simp only at h ⊢
            split at h
            · simp [refuse] at h
            · exact (retryBody_agree hfg n _).2 _ _ _ h
          | succ m =>
            rw [hf] at h; simp only at h; rw [(hfg t).2 (m + 1) rsel rneed hf]; exact h

private theorem atomLabel_ne_raise {cells : List Cell} {a : Atom} {idx : Nat} {sel : List Nat}
    {need : LabelTree} : atomLabel cells a ≠ .error (.raise idx sel need) := by
  cases a with
  | var i =>
    simp only [atomLabel]
    cases cells[i]? with
    | none => simp [refuse]
    | some c => cases hcr : c.ref <;> simp [hcr, refuse]
  | lit _ _ | unit => simp [atomLabel]

private theorem placeLabel_ne_raise {cells : List Cell} :
    ∀ {p : Place} {idx : Nat} {sel : List Nat} {need : LabelTree},
      placeLabel cells p ≠ .error (.raise idx sel need)
  | .var i, idx, sel, need => by
    simp only [placeLabel]
    cases cells[i]? with
    | none => simp [refuse]
    | some c => cases hcr : c.ref <;> simp [hcr, refuse]
  | .field b _, idx, sel, need => by
    simp only [placeLabel, bind, Except.bind]
    cases hb : placeLabel cells b with
    | error e => intro h; cases h; exact placeLabel_ne_raise (p := b) hb
    | ok _ => simp [pure, Except.pure]
  | .deref (.var i), idx, sel, need => by
    simp only [placeLabel, refLabel]
    cases cells[i]? with
    | none => simp [refuse, bind, Except.bind]
    | some c => cases hcr : c.ref <;> simp [hcr, refuse, bind, Except.bind, pure, Except.pure]
  | .deref (.field _ _), _, _, _ | .deref (.index _ _), _, _, _ |
    .deref (.deref _), _, _, _ => by simp [placeLabel, refuse]
  | .index b a, idx, sel, need => by
    simp only [placeLabel]
    cases ha : atomLabel cells a with
    | error e =>
      intro h; simp only [bind, Except.bind] at h; cases h
      exact atomLabel_ne_raise ha
    | ok li =>
      cases b with
      | var i =>
        simp only [bind, Except.bind]
        cases hc : cells[i]? with
        | none => simp [hc, viewLabel, refuse]
        | some c => cases hcl : c.label <;> simp [hc, hcl, viewLabel, refuse, pure, Except.pure]
      | field b k =>
        have ih := placeLabel_ne_raise (cells := cells) (p := .field b k) (idx := idx) (sel := sel) (need := need)
        simp only [bind, Except.bind]
        cases hb : placeLabel cells (.field b k) with
        | error e => intro h; cases h; exact ih hb
        | ok v => cases hvt : v.tree <;> simp [hvt, pure, Except.pure, refuse]
      | index b j =>
        have ih := placeLabel_ne_raise (cells := cells) (p := .index b j) (idx := idx) (sel := sel) (need := need)
        simp only [bind, Except.bind]
        cases hb : placeLabel cells (.index b j) with
        | error e => intro h; cases h; exact ih hb
        | ok v => cases hvt : v.tree <;> simp [hvt, pure, Except.pure, refuse]
      | deref b =>
        have ih := placeLabel_ne_raise (cells := cells) (p := .deref b) (idx := idx) (sel := sel) (need := need)
        simp only [bind, Except.bind]
        cases hb : placeLabel cells (.deref b) with
        | error e => intro h; cases h; exact ih hb
        | ok v => cases hvt : v.tree <;> simp [hvt, pure, Except.pure, refuse]

private theorem ctCheck_bin_agree (scope : Scope) (cells : List Cell) (pc : Bool) (op : BinOp)
    (ty : Scalar) (a b : Atom) :
    CheckAgree (ctCheck scope cells pc (.bin op ty a b)) (check scope cells pc (.bin op ty a b)) := by
  constructor
  · intro _ h
    simp only [ctCheck] at h
    obtain ⟨la, hla, h⟩ := bind_eq_ok' h; obtain ⟨lb, hlb, h⟩ := bind_eq_ok' h
    split at h <;> simp_all [check, refuse, bind, Except.bind]
  · intro _ _ _ h
    simp only [ctCheck] at h
    rcases bind_eq_raise h with ha | ⟨la, hla, h⟩
    · simp [check, ha, bind, Except.bind]
    · rcases bind_eq_raise h with hb | ⟨lb, hlb, h⟩
      · simp [check, hla, hb, bind, Except.bind]
      · split at h <;> simp_all [refuse, pure, Except.pure]

private theorem ctCheck_read_agree (scope : Scope) (cells : List Cell) (pc : Bool) (p : Place) :
    CheckAgree (ctCheck scope cells pc (.read p)) (check scope cells pc (.read p)) := by
  constructor
  · intro _ h
    simp only [ctCheck] at h; obtain ⟨l, hl, h⟩ := bind_eq_ok' h
    split at h
    · simp [refuse] at h
    · rename_i hidx
      have hidx' : l.index = false := by simp_all
      simpa [check, hl, hidx', LabelTree.raise_false, bind, Except.bind, pure, Except.pure] using h
  · intro _ _ _ h
    simp only [ctCheck] at h
    rcases bind_eq_raise h with hp | ⟨l, hl, h⟩
    · simp [check, hp, bind, Except.bind]
    · split at h <;> simp_all [refuse, pure, Except.pure]

private theorem ctCheck_len_agree (scope : Scope) (cells : List Cell) (pc : Bool) (p : Place) :
    CheckAgree (ctCheck scope cells pc (.len p)) (check scope cells pc (.len p)) := by
  constructor
  · intro _ h
    simp only [ctCheck] at h; obtain ⟨l, hl, h⟩ := bind_eq_ok' h
    split at h
    · simp [refuse] at h
    · obtain ⟨ll, hll, h⟩ := bind_eq_ok' h
      simpa [check, hll, bind, Except.bind] using h
  · intro _ _ _ h
    simp only [ctCheck] at h
    rcases bind_eq_raise h with hp | ⟨l, hl, h⟩
    · exact absurd hp placeLabel_ne_raise
    · split at h
      · simp [refuse] at h
      · rcases bind_eq_raise h with hll | ⟨ll, hll, h⟩
        · simp [check, hll, bind, Except.bind]
        · simp [pure, Except.pure] at h

private theorem ctCheck_letIn_ref_agree (x y : Result Out) (direct : Option (Nat × List Nat)) :
    CheckAgree x y →
    CheckAgree
      (match x, direct with
        | .error (.raise 0 innerSel need), some (idx, sel) => .error (.raise idx (sel ++ innerSel) need)
        | r, _ => unbind r)
      (match y, direct with
        | .error (.raise 0 innerSel need), some (idx, sel) => .error (.raise idx (sel ++ innerSel) need)
        | r, _ => unbind r) := by
  intro hxy
  cases direct with
  | none => simpa using Result.agree_unbind hxy
  | some p =>
    rcases p with ⟨idx, sel⟩
    constructor
    · intro out h
      cases hx : x with
      | ok o => rw [hx] at h; have hy := hxy.1 o hx; rw [hy]; exact h
      | error e =>
        cases e with
        | refuse _ => rw [hx] at h; cases h
        | raise n innerSel need =>
          cases n with
          | zero => rw [hx] at h; cases h
          | succ m => rw [hx] at h; simp [unbind] at h
    · intro ridx rsel rneed h
      cases hx : x with
      | ok _ => rw [hx] at h; cases h
      | error e =>
        cases e with
        | refuse _ => rw [hx] at h; cases h
        | raise n innerSel need =>
          cases n with
          | zero =>
            rw [hx] at h; cases h
            have hy := hxy.2 0 _ _ hx; rw [hy]; rfl
          | succ m =>
            rw [hx] at h; simp [unbind] at h; obtain ⟨rfl, rfl, rfl⟩ := h
            have hy := hxy.2 (m + 1) _ _ hx; rw [hy]; rfl

private theorem ctCheck_assign_agree (scope : Scope) (cells : List Cell) (pc : Bool)
    (p : Place) (rhs : Exp)
    (ihRhs : CheckAgree (ctCheck scope cells pc rhs) (check scope cells pc rhs)) :
    CheckAgree (ctCheck scope cells pc (.assign p rhs)) (check scope cells pc (.assign p rhs)) := by
  simp only [ctCheck, check]
  apply Result.agree_bind ihRhs
  intro r
  apply Result.agree_bind (CheckAgree.refl _)
  intro l
  constructor <;> intro _
  · intro h; split at h <;> try simp [refuse] at h
    rename_i hidx; have hidx' : l.index = false := by simp_all
    simpa [hidx', LabelTree.raise_false, refuse] using h
  · intro sel need h; split at h <;> try simp [refuse] at h
    rename_i hidx; have hidx' : l.index = false := by simp_all
    simpa [hidx', LabelTree.raise_false, refuse] using h

private theorem ctCheck_ite_agree (scope : Scope) (cells : List Cell) (pc : Bool)
    (c : Atom) (t e : Exp)
    (ihT : CheckAgree (ctCheck scope cells pc t) (check scope cells pc t))
    (ihE : CheckAgree (ctCheck scope cells pc e) (check scope cells pc e)) :
    CheckAgree (ctCheck scope cells pc (.ite c t e)) (check scope cells pc (.ite c t e)) := by
  simp only [ctCheck, check]
  apply Result.agree_bind (CheckAgree.refl _)
  intro lc
  constructor <;> intro _
  · intro h; split at h
    · simp [refuse] at h
    · rename_i hcf; have hlc' : lc.isSecret = false := by simp_all
      simp only [hlc', Bool.or_false, LabelTree.raise_false]
      exact (Result.agree_bind ihT fun _ => Result.agree_bind ihE fun _ => CheckAgree.refl _).1 _ h
  · intro sel need h; split at h
    · simp [refuse] at h
    · rename_i hcf; have hlc' : lc.isSecret = false := by simp_all
      simp only [hlc', Bool.or_false, LabelTree.raise_false]
      exact (Result.agree_bind ihT fun _ => Result.agree_bind ihE fun _ => CheckAgree.refl _).2 _ sel need h

private theorem ctCheck_matchEnum_agree (scope : Scope) (cells : List Cell) (pc : Bool)
    (p : Place) (arms : ExpList)
    (ihArms : CheckAgree (ctCheckArms scope (⟨.leaf pc, false⟩ :: cells) pc arms)
      (checkArms scope (⟨.leaf pc, false⟩ :: cells) pc arms)) :
    CheckAgree (ctCheck scope cells pc (.matchEnum p arms))
      (check scope cells pc (.matchEnum p arms)) := by
  simp only [ctCheck, check]
  apply Result.agree_bind (CheckAgree.refl _)
  intro l
  have ih := Result.agree_unbind ihArms
  constructor <;> intro _
  · intro h; split at h <;> try simp [refuse] at h
    rename_i hri
    have hl' : l.tree.isSecret = false ∧ l.index = false := by
      cases a : l.tree.isSecret <;> cases b : l.index <;> simp_all
    simp only [hl'.1, hl'.2, Bool.or_false]
    cases hu : unbind (ctCheckArms scope (⟨.leaf pc, false⟩ :: cells) pc arms) with
    | ok a =>
      rw [hu] at h; rw [ih.1 a hu]
      simp only [Functor.map, Except.map] at h ⊢
      cases h; cases pc <;> cases ht : a.tree <;> simp [ht, Out.at, Functor.map, Except.map, LabelTree.raise]
    | error e => cases e with | refuse _ => rw [hu] at h; cases h | raise _ _ _ => rw [hu] at h; cases h
  · intro sel need h; split at h <;> try simp [refuse] at h
    rename_i hri
    have hl' : l.tree.isSecret = false ∧ l.index = false := by
      cases a : l.tree.isSecret <;> cases b : l.index <;> simp_all
    simp only [hl'.1, hl'.2, Bool.or_false]
    cases hu : unbind (ctCheckArms scope (⟨.leaf pc, false⟩ :: cells) pc arms) with
    | ok a => rw [hu] at h; cases h
    | error e =>
      cases e with
      | refuse _ => rw [hu] at h; cases h
      | raise idx' s' nd' =>
        rw [hu] at h; rw [ih.2 idx' s' nd' hu]
        simpa [Functor.map, Except.map] using h

private theorem ctCheck_switch_agree (scope : Scope) (cells : List Cell) (pc : Bool)
    (a : Atom) (cases : List Nat) (arms : ExpList) (dflt : Exp)
    (ihArms : CheckAgree (ctCheckArms scope cells pc arms) (checkArms scope cells pc arms))
    (ihDflt : CheckAgree (ctCheck scope cells pc dflt) (check scope cells pc dflt)) :
    CheckAgree (ctCheck scope cells pc (.switch a cases arms dflt))
      (check scope cells pc (.switch a cases arms dflt)) := by
  simp only [ctCheck, check]
  apply Result.agree_bind (CheckAgree.refl _)
  intro la
  constructor <;> intro _
  · intro h; split at h
    · simp [refuse] at h
    · rename_i haf; have hla' : la.isSecret = false := by simp_all
      simp only [hla', Bool.or_false, LabelTree.raise_false]
      exact (Result.agree_bind ihArms fun _ => Result.agree_bind ihDflt fun _ => CheckAgree.refl _).1 _ h
  · intro sel need h; split at h
    · simp [refuse] at h
    · rename_i haf; have hla' : la.isSecret = false := by simp_all
      simp only [hla', Bool.or_false, LabelTree.raise_false]
      exact (Result.agree_bind ihArms fun _ => Result.agree_bind ihDflt fun _ => CheckAgree.refl _).2 _ sel need h

private theorem ctCheck_loop_agree (scope : Scope) (cells : List Cell) (pc : Bool)
    (ty : Scalar) (lo hi : Atom) (limit : Nat) (body : Exp)
    (ihBodyPc : CheckAgree (ctCheck scope (⟨.leaf pc, false⟩ :: cells) pc body)
      (check scope (⟨.leaf pc, false⟩ :: cells) pc body))
    (ihBodyTrue : CheckAgree (ctCheck scope (⟨.leaf true, false⟩ :: cells) true body)
      (check scope (⟨.leaf true, false⟩ :: cells) true body)) :
    CheckAgree (ctCheck scope cells pc (.loop ty lo hi limit body))
      (check scope cells pc (.loop ty lo hi limit body)) := by
  simp only [ctCheck, check]
  apply Result.agree_bind (CheckAgree.refl _)
  intro llo
  apply Result.agree_bind (CheckAgree.refl _)
  intro lhi
  constructor <;> intro _
  · intro h; split at h
    · simp [refuse] at h
    · rename_i hbounds
      have hll' : llo.isSecret = false ∧ lhi.isSecret = false := by
        cases a : llo.isSecret <;> cases b : lhi.isSecret <;> simp_all
      simp only [hll'.1, hll'.2, Bool.or_false]
      apply (Result.agree_bind (Result.agree_unbind ihBodyPc) ?_).1 _ h
      intro o
      split
      · exact Result.agree_bind (Result.agree_unbind ihBodyTrue) fun _ => CheckAgree.refl _
      · exact CheckAgree.refl _
  · intro sel need h; split at h
    · simp [refuse] at h
    · rename_i hbounds
      have hll' : llo.isSecret = false ∧ lhi.isSecret = false := by
        cases a : llo.isSecret <;> cases b : lhi.isSecret <;> simp_all
      simp only [hll'.1, hll'.2, Bool.or_false]
      apply (Result.agree_bind (Result.agree_unbind ihBodyPc) ?_).2 _ sel need h
      intro o
      split
      · exact Result.agree_bind (Result.agree_unbind ihBodyTrue) fun _ => CheckAgree.refl _
      · exact CheckAgree.refl _

mutual
private theorem ctCheck_ok_and_raise (scope : Scope) :
    ∀ (cells : List Cell) (pc : Bool) (e : Exp),
      CheckAgree (ctCheck scope cells pc e) (check scope cells pc e)
  | _, _, .atom _ | _, _, .checked .. | _, _, .un .. | _, _, .mk _ _ | _, _, .ctor _ _ _
  | _, _, .call .. | _, _, .brk | _, _, .cont | _, _, .ret _ => CheckAgree.refl _
  | cells, pc, .bin op ty a b => ctCheck_bin_agree scope cells pc op ty a b
  | cells, pc, .read p => ctCheck_read_agree scope cells pc p
  | _, _, .borrow .. | _, _, .borrow2 .. | _, _, .slice .. =>
    ⟨fun _ h => by simp [ctCheck, refuse] at h, fun _ _ _ h => by simp [ctCheck, refuse] at h⟩
  | cells, pc, .len p => ctCheck_len_agree scope cells pc p
  | cells, pc, .letIn ty bound body => by
    simp only [ctCheck, check]
    split
    · apply Result.agree_bind (CheckAgree.refl _)
      intro ⟨cell, direct⟩
      dsimp only
      exact ctCheck_letIn_ref_agree _ _ direct (ctCheck_ok_and_raise scope (cell :: cells) pc body)
    · apply Result.agree_bind (ctCheck_ok_and_raise scope cells pc bound)
      intro b
      exact Result.agree_bind
        (retryBody_agree
          (fun t => ctCheck_ok_and_raise scope (⟨t, false⟩ :: cells) (pc || b.exit) body)
          (tyLeafCount ty + 1) b.tree)
        (fun _ => CheckAgree.refl _)
  | cells, pc, .assign p rhs =>
    ctCheck_assign_agree scope cells pc p rhs (ctCheck_ok_and_raise scope cells pc rhs)
  | cells, pc, .seq first second => by
    simp only [ctCheck, check]
    apply Result.agree_bind (ctCheck_ok_and_raise scope cells pc first)
    intro a
    exact Result.agree_bind (ctCheck_ok_and_raise scope cells (pc || a.exit) second)
      fun _ => CheckAgree.refl _
  | cells, pc, .ite c t e =>
    ctCheck_ite_agree scope cells pc c t e
      (ctCheck_ok_and_raise scope cells pc t) (ctCheck_ok_and_raise scope cells pc e)
  | cells, pc, .matchEnum p arms =>
    ctCheck_matchEnum_agree scope cells pc p arms
      (ctCheckArms_ok_and_raise scope (⟨.leaf pc, false⟩ :: cells) pc arms)
  | cells, pc, .switch a _ arms dflt =>
    ctCheck_switch_agree scope cells pc a _ arms dflt
      (ctCheckArms_ok_and_raise scope cells pc arms) (ctCheck_ok_and_raise scope cells pc dflt)
  | cells, pc, .loop ty lo hi limit body =>
    ctCheck_loop_agree scope cells pc ty lo hi limit body
      (ctCheck_ok_and_raise scope (⟨.leaf pc, false⟩ :: cells) pc body)
      (ctCheck_ok_and_raise scope (⟨.leaf true, false⟩ :: cells) true body)

private theorem ctCheckArms_ok_and_raise (scope : Scope) :
    ∀ (cells : List Cell) (pc : Bool) (arms : ExpList),
      CheckAgree (ctCheckArms scope cells pc arms) (checkArms scope cells pc arms)
  | _, _, .nil => CheckAgree.refl _
  | cells, pc, .cons e es => by
    simp only [ctCheckArms, checkArms]
    apply Result.agree_bind (ctCheck_ok_and_raise scope cells pc e)
    intro _
    exact Result.agree_bind (ctCheckArms_ok_and_raise scope cells pc es)
      fun _ => CheckAgree.refl _
end

/-- Any term accepted by `ctCheck` is also accepted by `LabelCheck.check` with the same outcome. -/
public theorem ctCheck_implies_check (scope : Scope) (cells : List Cell) (pc : Bool) (e : Exp)
    (out : Out) (h : ctCheck scope cells pc e = .ok out) : check scope cells pc e = .ok out :=
  (ctCheck_ok_and_raise scope cells pc e).1 out h

private theorem retryBody_exit_false {f : LabelTree → Result Out}
    (hf : ∀ t o, f t = .ok o → o.exit = false) :
    ∀ n t o, retryBody f n t = .ok o → o.exit = false
  | 0, t, o, h => hf t o (unbind_ok h)
  | n + 1, t, o, h => by
    simp only [retryBody] at h
    cases hf' : f t with
    | ok o' => rw [hf'] at h; cases unbind_ok h; exact hf t o hf'
    | error e =>
      cases e with
      | refuse _ => rw [hf'] at h; cases h
      | raise idx sel need =>
        cases idx with
        | zero =>
          simp only [hf'] at h
          split at h
          · simp [refuse] at h
          · exact retryBody_exit_false hf n (t.raiseAt sel need) o h
        | succ m => simp only [hf'] at h; cases h

private theorem ctCheck_letIn_exit_false {scope : Scope} {cells : List Cell} {ty : Ty}
    {bound body : Exp} {out : Out}
    (hbound : ∀ o, ctCheck scope cells false bound = .ok o → o.exit = false)
    (hbody : ∀ c o, ctCheck scope (c :: cells) false body = .ok o → o.exit = false)
    (h : ctCheck scope cells false (.letIn ty bound body) = .ok out) : out.exit = false := by
  simp only [ctCheck] at h
  split at h
  · obtain ⟨⟨cell, _⟩, _, h⟩ := bind_eq_ok' h
    split at h
    · cases h
    · exact hbody cell out (unbind_ok h)
  · obtain ⟨b, hb, h⟩ := bind_eq_ok' h
    have hbe := hbound b hb
    simp only [hbe, Bool.false_or] at h
    obtain ⟨o, ho, h⟩ := bind_eq_ok' h
    have hoe := retryBody_exit_false (fun t o' => hbody ⟨t, false⟩ o') _ _ _ ho
    cases h; simp [hoe, Out.at]

private theorem ctCheck_assign_exit_false {scope : Scope} {cells : List Cell} {p : Place}
    {rhs : Exp} {out : Out}
    (hrhs : ∀ o, ctCheck scope cells false rhs = .ok o → o.exit = false)
    (h : ctCheck scope cells false (.assign p rhs) = .ok out) : out.exit = false := by
  simp only [ctCheck] at h
  obtain ⟨r, hr, h⟩ := bind_eq_ok' h
  obtain ⟨_, _, h⟩ := bind_eq_ok' h
  have hre := hrhs r hr
  split at h
  · simp [refuse] at h
  · split at h
    · split at h <;> cases h
    · simp_all [pure, Except.pure]; subst h; rfl

private theorem ctCheck_ite_exit_false {scope : Scope} {cells : List Cell} {c : Atom}
    {t e : Exp} {out : Out}
    (ht : ∀ o, ctCheck scope cells false t = .ok o → o.exit = false)
    (he : ∀ o, ctCheck scope cells false e = .ok o → o.exit = false)
    (h : ctCheck scope cells false (.ite c t e) = .ok out) : out.exit = false := by
  simp only [ctCheck] at h
  obtain ⟨_, _, h⟩ := bind_eq_ok' h
  split at h
  · simp [refuse] at h
  · obtain ⟨ot, hot, h⟩ := bind_eq_ok' h
    obtain ⟨oe, hoe, h⟩ := bind_eq_ok' h
    cases h; simp [ht ot hot, he oe hoe, Out.at]

private theorem ctCheck_switch_exit_false {scope : Scope} {cells : List Cell} {a : Atom}
    {cases_ : List Nat} {arms : ExpList} {dflt : Exp} {out : Out}
    (harms : ∀ o, ctCheckArms scope cells false arms = .ok o → o.exit = false)
    (hdflt : ∀ o, ctCheck scope cells false dflt = .ok o → o.exit = false)
    (h : ctCheck scope cells false (.switch a cases_ arms dflt) = .ok out) : out.exit = false := by
  simp only [ctCheck] at h
  obtain ⟨_, _, h⟩ := bind_eq_ok' h
  split at h
  · simp [refuse] at h
  · obtain ⟨oa, hoa, h⟩ := bind_eq_ok' h
    obtain ⟨od, hod, h⟩ := bind_eq_ok' h
    cases h; simp [harms oa hoa, hdflt od hod, Out.at]

mutual
/-- Under a public program counter (`pc = false`), `ctCheck` never allows an early exit
(`out.exit = false`). -/
public theorem ctCheck_exit_false (scope : Scope) :
    ∀ (cells : List Cell) (e : Exp) (out : Out),
      ctCheck scope cells false e = .ok out → out.exit = false
  | _, .atom _, _, h | _, .un _ _ _, _, h | _, .mk _ _, _, h
  | _, .ctor _ _ _, _, h | _, .call .., _, h | _, .brk, _, h | _, .cont, _, h => by
    simp only [ctCheck] at h; obtain ⟨_, _, h⟩ := bind_eq_ok' h; cases h; rfl
  | _, .bin _ _ _ _, _, h => by
    simp only [ctCheck] at h
    obtain ⟨_, _, h⟩ := bind_eq_ok' h; obtain ⟨_, _, h⟩ := bind_eq_ok' h
    split at h <;> simp_all [refuse, pure, Except.pure]; subst h; rfl
  | _, .checked _ _ _ _, _, h => by
    simp only [ctCheck] at h; obtain ⟨_, _, h⟩ := bind_eq_ok' h; obtain ⟨_, _, h⟩ := bind_eq_ok' h
    cases h; rfl
  | _, .read _, _, h | _, .ret _, _, h => by
    simp only [ctCheck] at h; obtain ⟨_, _, h⟩ := bind_eq_ok' h
    split at h <;> simp_all [refuse, pure, Except.pure]; subst h; rfl
  | _, .borrow .., _, h | _, .borrow2 .., _, h | _, .slice .., _, h => by
    simp [ctCheck, refuse] at h
  | _, .len _, _, h => by
    simp only [ctCheck] at h; obtain ⟨_, _, h⟩ := bind_eq_ok' h
    split at h
    · simp [refuse] at h
    · obtain ⟨_, _, h⟩ := bind_eq_ok' h; cases h; rfl
  | cells, .letIn _ bound body, out, h =>
    ctCheck_letIn_exit_false (ctCheck_exit_false scope cells bound)
      (fun c => ctCheck_exit_false scope (c :: cells) body) h
  | cells, .assign _ rhs, out, h =>
    ctCheck_assign_exit_false (ctCheck_exit_false scope cells rhs) h
  | cells, .seq first second, out, h => by
    simp only [ctCheck] at h
    obtain ⟨a, ha, h⟩ := bind_eq_ok' h
    have hae := ctCheck_exit_false scope cells first a ha
    simp only [hae, Bool.false_or] at h
    obtain ⟨b, hb, h⟩ := bind_eq_ok' h
    cases h; simp [ctCheck_exit_false scope cells second b hb, Out.at]
  | cells, .ite _ t e, out, h =>
    ctCheck_ite_exit_false (ctCheck_exit_false scope cells t) (ctCheck_exit_false scope cells e) h
  | cells, .matchEnum _ arms, out, h => by
    simp only [ctCheck] at h
    obtain ⟨_, _, h⟩ := bind_eq_ok' h
    split at h
    · simp [refuse] at h
    · obtain ⟨o, ho, h⟩ := bind_eq_ok' h
      have hoe := ctCheckArms_exit_false scope (⟨.leaf false, false⟩ :: cells) arms o (unbind_ok ho)
      cases h; simp [hoe, Out.at]
  | cells, .switch _ _ arms dflt, out, h =>
    ctCheck_switch_exit_false (ctCheckArms_exit_false scope cells arms)
      (ctCheck_exit_false scope cells dflt) h
  | cells, .loop _ _ _ _ body, out, h => by
    simp only [ctCheck] at h
    obtain ⟨_, _, h⟩ := bind_eq_ok' h; obtain ⟨_, _, h⟩ := bind_eq_ok' h
    split at h
    · simp [refuse] at h
    · obtain ⟨o, ho, h⟩ := bind_eq_ok' h
      have hoe := ctCheck_exit_false scope (⟨.leaf false, false⟩ :: cells) body o (unbind_ok ho)
      simp only [hoe, Bool.false_and, Bool.false_eq_true, ite_false] at h
      cases h; rfl

/-- Under a public program counter (`pc = false`), `ctCheckArms` never allows an early exit. -/
public theorem ctCheckArms_exit_false (scope : Scope) :
    ∀ (cells : List Cell) (arms : ExpList) (out : Out),
      ctCheckArms scope cells false arms = .ok out → out.exit = false
  | _, .nil, _, h => by cases h; rfl
  | cells, .cons e es, out, h => by
    simp only [ctCheckArms] at h
    obtain ⟨o, ho, h⟩ := bind_eq_ok' h
    obtain ⟨os, hos, h⟩ := bind_eq_ok' h
    cases h; simp [ctCheck_exit_false scope cells e o ho, ctCheckArms_exit_false scope cells es os hos]
end

/-! ## Places and `matchEnum` -/

/-- When `placeLabel` accepts a place `p` with `l.index = false`, every array or slice index
inside `p` is public, so `Place.leak` emits the same index trace in two related stores. -/
private theorem Place.leak_eq {labels : Callee → Option FnLabels} {cells : List Cell}
    {st₁ st₂ : State} {width : Width} (rel : Rel labels cells st₁ st₂) :
    ∀ (p : Place) (l : PlaceLabel),
      placeLabel cells p = .ok l → l.index = false → p.leak width st₁ = p.leak width st₂
  | .var idx, _, _, _ => by simp [Place.leak, rel.length]
  | .field base k, l, hl, hidx => by
    simp only [placeLabel] at hl
    obtain ⟨lb, hlb, hl⟩ := bind_eq_ok' hl
    simp only [pure, Except.pure, Except.ok.injEq] at hl
    subst hl
    exact Place.leak_eq rel base lb hlb hidx
  | .deref (.var idx), _, _, _ => by simp [Place.leak, rel.length]
  | .deref (.field _ _), _, hl, _ | .deref (.index _ _), _, hl, _ | .deref (.deref _), _, hl, _ => by
    simp [placeLabel, refuse] at hl
  | .index base a, l, hl, hidx => by
    simp only [placeLabel] at hl
    obtain ⟨li, hli, hl⟩ := bind_eq_ok' hl
    have base_eq : base.leak width st₁ = base.leak width st₂ ∧ li.isSecret = false := by
      cases base with
      | var idx =>
        simp only at hl
        cases hc : cells[idx]? with
        | none => simp [hc, viewLabel, refuse, bind, Except.bind] at hl
        | some c =>
          simp only [hc, viewLabel, bind, Except.bind] at hl
          cases hcl : c.label with
          | node _ _ => simp [hcl, refuse] at hl
          | leaf secret =>
            simp only [hcl, pure, Except.pure, Except.ok.injEq] at hl
            subst hl; exact ⟨by simp [Place.leak, rel.length], hidx⟩
      | field b k =>
        simp only at hl
        obtain ⟨view, hv, hl⟩ := bind_eq_ok' hl
        cases hvt : view.tree <;> rw [hvt] at hl
        · simp only [pure, Except.pure, Except.ok.injEq] at hl
          subst hl; simp only at hidx
          obtain ⟨hvi, hli'⟩ := Bool.or_eq_false_iff.mp hidx
          exact ⟨Place.leak_eq rel (.field b k) view hv hvi, hli'⟩
        · simp [refuse] at hl
      | index b j =>
        simp only at hl
        obtain ⟨view, hv, hl⟩ := bind_eq_ok' hl
        cases hvt : view.tree <;> rw [hvt] at hl
        · simp only [pure, Except.pure, Except.ok.injEq] at hl
          subst hl; simp only at hidx
          obtain ⟨hvi, hli'⟩ := Bool.or_eq_false_iff.mp hidx
          exact ⟨Place.leak_eq rel (.index b j) view hv hvi, hli'⟩
        · simp [refuse] at hl
      | deref b =>
        simp only at hl
        obtain ⟨view, hv, hl⟩ := bind_eq_ok' hl
        cases hvt : view.tree <;> rw [hvt] at hl
        · simp only [pure, Except.pure, Except.ok.injEq] at hl
          subst hl; simp only at hidx
          obtain ⟨hvi, hli'⟩ := Bool.or_eq_false_iff.mp hidx
          exact ⟨Place.leak_eq rel (.deref b) view hv hvi, hli'⟩
        · simp [refuse] at hl
    obtain ⟨ih, hlis⟩ := base_eq
    have ha := rel.atom_scalar (ty := .usize) (width := width) hli hlis
    simp only [Place.leak, ih, ha]
termination_by p => sizeOf p

private theorem place_eq_ct {labels : Callee → Option FnLabels} {cells : List Cell}
    {st₁ st₂ : State} {width : Width} (rel : Rel labels cells st₁ st₂) {p : Place} {l : PlaceLabel}
    (hl : placeLabel cells p = .ok l) (hroot : l.tree.isSecret = false) (hidx : l.index = false) :
    p.resolve width st₁ = p.resolve width st₂ ∧
      ∀ path, p.resolve width st₁ = some path → st₁.get path = st₂.get path :=
  ⟨rel.resolve_eq hl (LabelTree.not_allSecret_of_not_isSecret hroot) hidx,
    fun _ hp => rel.lies hl hroot hp⟩

/-! ## Calls -/

private theorem evalCall_some {ctx : Ctx} {callee : Callee} {sig : Sig} {args : List Atom}
    {st : State} {r : Outcome} (ev : (Exp.call callee sig args).eval ctx st = some r) :
    ∃ vals passed res st',
      args.mapM (Atom.eval ctx.width st.cells) = some vals ∧
        st.passArgs sig.params vals = some passed ∧
        ctx.call callee sig passed st.world = some res ∧
        st.writeBack sig.params vals res.finals = some st' ∧
        r = .value res.result { cells := st'.cells, world := res.world, steps := st.steps + 1 } := by
  dsimp only [Exp.eval] at ev
  split at ev <;> try cases ev
  split at ev <;> try cases ev
  split at ev <;> try cases ev
  obtain ⟨st', hw, rfl⟩ := Option.map_eq_some_iff.mp ev
  exact ⟨_, _, _, st', ‹_›, ‹_›, ‹_›, hw, rfl⟩

private theorem extern_world_eq {labels : Callee → Option FnLabels} {w₁ w₂ w₁' w₂' : World}
    {ev₁ ev₂ : Event} (hw : publicTrace labels w₁ = publicTrace labels w₂)
    (hw' : publicTrace labels w₁' = publicTrace labels w₂')
    (h₁ : w₁' = w₁ ++ [ev₁]) (h₂ : w₂' = w₂ ++ [ev₂]) :
    publicEvent labels ev₁ = publicEvent labels ev₂ := by
  rw [h₁, h₂] at hw'
  simp only [publicTrace, List.map_append, List.map_cons, List.map_nil] at hw hw'
  rw [hw] at hw'
  simpa using List.append_cancel_left hw'

private theorem callExtern_world_append {ctx : Ctx} {name : ExternName} {sig : Sig}
    {passed : List Val} {world : World} {res : CallResult}
    (h : ctx.callExtern name sig passed world = some res) :
    ∃ ev, res.world = world ++ [ev] := by
  cases name <;> simp only [Ctx.callExtern, Bool.true_or, Bool.false_or, ite_true] at h
  all_goals repeat' split at h
  all_goals first | (cases h; done) | (cases h; exact ⟨_, rfl⟩)

private theorem passArgs_at {st : State} :
    ∀ {tys : List Ty} {vals passed : List Val},
      st.passArgs tys vals = some passed →
        vals.length = tys.length ∧
          passed.length = tys.length ∧
          ∀ (i : Nat) (ty : Ty) (v : Val),
            tys[i]? = some ty → vals[i]? = some v → passed[i]? = st.passArg ty v
  | [], [], _, h => by simp [State.passArgs] at h; subst h; simp
  | _ :: _, _ :: _, _, h => by
    simp only [State.passArgs] at h; split at h <;> cases h
    rename_i _ _ hh hl; obtain ⟨l₁, l₂, rest⟩ := passArgs_at hl
    refine ⟨by simp [l₁], by simp [l₂], fun i t u ht hu => ?_⟩
    cases i with
    | zero => simp at ht hu; subst ht hu; simp [hh]
    | succ i => simpa using rest i t u (by simpa using ht) (by simpa using hu)
  | [], _ :: _, _, h | _ :: _, [], _, h => by simp [State.passArgs] at h

private theorem argLabels_length {cells : List Cell} :
    ∀ {tys : List Ty} {args : List Atom} {ls : List LabelTree},
      argLabels cells tys args = .ok ls → ls.length = tys.length
  | [], [], _, h => by simp only [argLabels] at h; cases h; rfl
  | _ :: _, _ :: _, _, h => by
    simp only [argLabels] at h; obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨_, hrest, h⟩ := bind_eq_ok h; cases h; simp [argLabels_length hrest]
  | [], _ :: _, _, h | _ :: _, [], _, h => by cases h

private theorem flowsAll_getElem :
    ∀ {ls ps : List LabelTree} {k : Nat} {p : LabelTree},
      flowsAll ls ps = true → ps[k]? = some p → ∃ l, ls[k]? = some l ∧ LabelTree.le l p = true
  | [], [], _, _, _, hp => by simp at hp
  | l :: _, p :: _, k, _, h, hp => by
    simp only [flowsAll, Bool.and_eq_true] at h
    cases k with
    | zero => simp at hp; subst hp; exact ⟨l, rfl, h.1⟩
    | succ _ => simpa using flowsAll_getElem h.2 (by simpa using hp)
  | [], _ :: _, _, _, h, _ | _ :: _, [], _, _, h, _ => by simp [flowsAll] at h

private theorem refBound_rel {labels : Callee → Option FnLabels} {cells : List Cell}
    {bound : Exp} {cell : Cell} {direct : Option (Nat × List Nat)} {st₁ st₂ : State}
    {v₁ v₂ : Val} {s₁ s₂ : State} {width : Width} {env₁ env₂ : Env} {o₁ o₂ : Oracle}
    (hl : refBound cells bound = some (.ok (cell, direct)))
    (rel : Rel labels cells st₁ st₂)
    (ev₁ : bound.eval ⟨width, env₁, o₁⟩ st₁.tick = some ⟨.normal v₁, s₁⟩)
    (ev₂ : bound.eval ⟨width, env₂, o₂⟩ st₂.tick = some ⟨.normal v₂, s₂⟩)
    (eq_view : cell.label.allSecret = false → v₁ = v₂) :
    Rel labels (cell :: cells) (s₁.push v₁) (s₂.push v₂) := by
  obtain ⟨w₁, hw₁, top₁⟩ := refBound_run hl rel.holds₁.tick ev₁
  obtain ⟨w₂, hw₂, top₂⟩ := refBound_run hl rel.holds₂.tick ev₂
  cases hw₁; cases hw₂
  have sliceLen : ∀ a₁ a₂ u₁ u₂ n₁ n₂,
      v₁ = .slice a₁ u₁ n₁ → v₂ = .slice a₂ u₂ n₂ → n₁ = n₂ := by
    intro a₁ a₂ u₁ u₂ n₁ n₂ hs₁ hs₂
    cases bound with
    | slice _ p lo hi =>
      simp only [refBound, Option.some.injEq] at hl
      obtain ⟨l, hl', h1⟩ := bind_eq_ok' hl
      obtain ⟨blo, hlo, h1⟩ := bind_eq_ok' h1
      obtain ⟨bhi, hhi, h1⟩ := bind_eq_ok' h1
      split at h1
      · simp [refuse] at h1
      · rename_i hb
        have hlo' : blo.isSecret = false := by
          cases hblo : blo.isSecret <;> cases hbhi : bhi.isSecret <;> simp_all
        have hhi' : bhi.isSecret = false := by
          cases hblo : blo.isSecret <;> cases hbhi : bhi.isSecret <;> simp_all
        have el := rel.tick.atom_scalar (ty := .usize) (width := width) hlo hlo'
        have eh := rel.tick.atom_scalar (ty := .usize) (width := width) hhi hhi'
        simp only [Exp.eval] at ev₁ ev₂
        rw [el, eh] at ev₁
        cases hlo_v : lo.evalScalar width st₂.tick.cells .usize with
        | none => simp [hlo_v] at ev₁
        | some lv =>
          cases hhi_v : hi.evalScalar width st₂.tick.cells .usize with
          | none => simp [hlo_v, hhi_v] at ev₁
          | some hv =>
            rw [hlo_v, hhi_v] at ev₁ ev₂
            repeat' split at ev₁ <;> try cases ev₁
            all_goals
              repeat' split at ev₂ <;> try cases ev₂
              all_goals (cases hs₁; cases hs₂; simp_all)
    | atom a =>
      cases a with
      | var idx =>
        simp only [refBound] at hl
        cases hc : cells[idx]? with
        | none => simp [hc] at hl
        | some c =>
          simp only [hc] at hl
          split at hl
          · cases hl
            simp only [Exp.eval, Atom.eval] at ev₁ ev₂
            cases hv₁ : st₁.tick.cells[idx]? <;> rw [hv₁] at ev₁ <;> try cases ev₁
            cases hv₂ : st₂.tick.cells[idx]? <;> rw [hv₂] at ev₂ <;> try cases ev₂
            subst hs₁ hs₂
            exact rel.tick.sliceLen idx a₁ a₂ u₁ u₂ n₁ n₂ hv₁ hv₂
          · cases hl
      | _ => simp [refBound] at hl
    | read p =>
      cases p with
      | var idx =>
        simp only [refBound] at hl
        cases hc : cells[idx]? with
        | none => simp [hc] at hl
        | some c =>
          simp only [hc] at hl
          split at hl
          · cases hl
            have hlt₁ : idx < st₁.cells.length := by
              rw [rel.holds₁.length]; exact (List.getElem?_eq_some_iff.mp hc).1
            have hlt₂ : idx < st₂.cells.length := rel.length ▸ hlt₁
            simp only [Exp.eval, Place.resolve, State.get, State.cellAt, State.tick, hlt₁, hlt₂,
              ite_true, Val.get,
              show st₁.cells.length - 1 - idx < st₁.cells.length by omega,
              show st₂.cells.length - 1 - idx < st₂.cells.length by omega,
              show st₁.cells.length - 1 - (st₁.cells.length - 1 - idx) = idx by omega,
              show st₂.cells.length - 1 - (st₂.cells.length - 1 - idx) = idx by omega] at ev₁ ev₂
            cases hv₁ : st₁.cells[idx]? with
            | none => simp [hv₁] at ev₁
            | some w₁' =>
              cases hv₂ : st₂.cells[idx]? with
              | none => simp [hv₂] at ev₂
              | some w₂' =>
                simp only [hv₁, Option.map_some, Outcome.value, Option.some.injEq,
                  Outcome.mk.injEq, Signal.normal.injEq] at ev₁
                simp only [hv₂, Option.map_some, Outcome.value, Option.some.injEq,
                  Outcome.mk.injEq, Signal.normal.injEq] at ev₂
                rw [ev₁.1, hs₁] at hv₁
                rw [ev₂.1, hs₂] at hv₂
                exact rel.sliceLen idx a₁ a₂ u₁ u₂ n₁ n₂ hv₁ hv₂
          · cases hl
      | _ => simp [refBound] at hl
    | borrow _ _ =>
      simp only [Exp.eval] at ev₁
      obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp ev₁
      cases h; cases hs₁
    | _ => simp [refBound] at hl
  exact rel.tick.tick.push top₁ top₂ (fun _ nas => eq_view nas)
    (fun _ => by
      cases h : cell.label.allSecret
      · rw [eq_view h]; exact ValAgree.refl _ _
      · exact ValAgree.of_allSecret h)
    sliceLen

/-- Evaluation of `bound` when `refBound` succeeds emits an empty leakage trace. -/
private theorem refBound_leak_nil {lctx : LeakCtx} {cells : List Cell} {bound : Exp}
    {cell : Cell} {direct : Option (Nat × List Nat)} {st : State} {tr : LeakTrace}
    (hl : refBound cells bound = some (.ok (cell, direct)))
    (lk : bound.leak lctx st = some tr) : tr = [] := by
  cases bound with
  | borrow _ p =>
    simp only [Exp.leak] at lk
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp lk; rfl
  | slice _ p lo hi =>
    simp only [Exp.leak] at lk
    repeat' split at lk <;> try cases lk <;> rfl
  | atom a =>
    cases a with
    | var idx =>
      simp only [Exp.leak] at lk
      obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp lk; rfl
    | _ => simp [refBound] at hl
  | read p =>
    cases p with
    | var idx =>
      simp only [Exp.leak, Place.leak] at lk
      split at lk <;> try cases lk
      rename_i heq1 heq2
      split at heq2 <;> cases heq2
      obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp lk; rfl
    | _ => simp [refBound] at hl
  | _ => simp [refBound] at hl

/-- Main inductive invariant for `Exp.leak_eq`: two runs of a `ctCheck`-accepted expression under
related stores and agreeing oracles emit identical leakage traces. -/
private abbrev LeakLock (scope : Scope) (env : Oracle → Env)
    (fnLeak : Oracle → String → List Val → World → Option LeakTrace)
    (o₁ o₂ : Oracle) (e : Exp) : Prop :=
  ∀ (cells : List Cell) (out : Out) (st₁ st₂ : State) (r₁ r₂ : Outcome) (tr₁ tr₂ : LeakTrace),
    ctCheck scope cells false e = .ok out →
      Rel scope.labels cells st₁ st₂ →
      (∀ x ∈ visits ⟨.w64, env o₁, o₁⟩ e st₁, Typed ⟨.w64, env o₁, o₁⟩ x) →
      (∀ x ∈ visits ⟨.w64, env o₂, o₂⟩ e st₂, Typed ⟨.w64, env o₂, o₂⟩ x) →
      (∀ sym sig, (sym, sig) ∈ Lower.callSites e →
        ∀ own inst, scope.labels (.fn sym) = some own →
          Noninterferes scope.labels sig.params (own.at inst) (fun o => env o sym)) →
      (∀ sym sig, (sym, sig) ∈ Lower.callSites e →
        ∀ own inst, scope.labels (.fn sym) = some own →
          CtNoninterferes scope.labels sig.params (own.at inst)
            (fun o => env o sym) (fun o => fnLeak o sym)) →
      e.eval ⟨.w64, env o₁, o₁⟩ st₁ = some r₁ →
      e.eval ⟨.w64, env o₂, o₂⟩ st₂ = some r₂ →
      e.leak ⟨⟨.w64, env o₁, o₁⟩, scope.labels, fnLeak o₁⟩ st₁ = some tr₁ →
      e.leak ⟨⟨.w64, env o₂, o₂⟩, scope.labels, fnLeak o₂⟩ st₂ = some tr₂ →
      tr₁ = tr₂

/-- Main inductive invariant for `ExpList.leakArm`: two runs of a `ctCheckArms`-accepted arm list
under related stores and agreeing oracles emit identical leakage traces. -/
private abbrev ArmsLeakLock (scope : Scope) (env : Oracle → Env)
    (fnLeak : Oracle → String → List Val → World → Option LeakTrace)
    (o₁ o₂ : Oracle) (arms : ExpList) : Prop :=
  ∀ (k : Nat) (cells : List Cell) (out : Out) (st₁ st₂ : State)
    (r₁ r₂ : Outcome) (tr₁ tr₂ : LeakTrace),
    ctCheckArms scope cells false arms = .ok out →
      Rel scope.labels cells st₁ st₂ →
      (∀ x ∈ visitArm ⟨.w64, env o₁, o₁⟩ arms k st₁, Typed ⟨.w64, env o₁, o₁⟩ x) →
      (∀ x ∈ visitArm ⟨.w64, env o₂, o₂⟩ arms k st₂, Typed ⟨.w64, env o₂, o₂⟩ x) →
      (∀ sym sig, (sym, sig) ∈ Lower.callSites.armSites arms →
        ∀ own inst, scope.labels (.fn sym) = some own →
          Noninterferes scope.labels sig.params (own.at inst) (fun o => env o sym)) →
      (∀ sym sig, (sym, sig) ∈ Lower.callSites.armSites arms →
        ∀ own inst, scope.labels (.fn sym) = some own →
          CtNoninterferes scope.labels sig.params (own.at inst)
            (fun o => env o sym) (fun o => fnLeak o sym)) →
      arms.evalArm ⟨.w64, env o₁, o₁⟩ k st₁ = some r₁ →
      arms.evalArm ⟨.w64, env o₂, o₂⟩ k st₂ = some r₂ →
      arms.leakArm ⟨⟨.w64, env o₁, o₁⟩, scope.labels, fnLeak o₁⟩ k st₁ = some tr₁ →
      arms.leakArm ⟨⟨.w64, env o₂, o₂⟩, scope.labels, fnLeak o₂⟩ k st₂ = some tr₂ →
      tr₁ = tr₂

private theorem visitIterate_tail_typed {ctx : Ctx} {ty : Scalar} {body : Exp}
    {count counter : Nat} {st : State} {sig : Signal} {st' : State}
    (hsig : (∃ v, sig = .normal v) ∨ sig = .cont)
    (hb : body.eval ctx (st.push (.scalar ty counter)) = some ⟨sig, st'⟩)
    (tv : ∀ x ∈ visitIterate
      (fun i s => visits ctx body (s.push (.scalar ty i)))
      (fun i s => (body.eval ctx (s.push (.scalar ty i))).map Outcome.pop)
      (count + 1) counter st, Typed ctx x) :
    ∀ x ∈ visitIterate
      (fun i s => visits ctx body (s.push (.scalar ty i)))
      (fun i s => (body.eval ctx (s.push (.scalar ty i))).map Outcome.pop)
      count (counter + 1) st'.pop, Typed ctx x := fun x hx => by
  apply tv x; dsimp only [visitIterate]; rw [hb]; simp only [Option.map_some, Outcome.pop]
  rcases hsig with ⟨_, rfl⟩ | rfl <;> exact List.mem_append_right _ hx

private theorem iterateLeak_eq {scope : Scope} {env : Oracle → Env}
    {fnLeak : Oracle → String → List Val → World → Option LeakTrace} {o₁ o₂ : Oracle}
    (envOk : EnvLabelled scope.labels env) (ext : ExternsNoninterfere .w64 scope.labels)
    (agree : OraclesAgree scope.labels o₁ o₂) {ty : Scalar} {body : Exp}
    (ihBody : LeakLock scope env fnLeak o₁ o₂ body) :
    ∀ (count counter : Nat) (cells : List Cell) (o : Out) (st₁ st₂ : State)
      (r₁ r₂ : Outcome) (tr₁ tr₂ : LeakTrace),
      ctCheck scope (⟨.leaf false, false⟩ :: cells) false body = .ok o →
      Rel scope.labels cells st₁ st₂ →
      (∀ x ∈ visitIterate
          (fun i s => visits ⟨.w64, env o₁, o₁⟩ body (s.push (.scalar ty i)))
          (fun i s => (body.eval ⟨.w64, env o₁, o₁⟩ (s.push (.scalar ty i))).map Outcome.pop)
          count counter st₁, Typed ⟨.w64, env o₁, o₁⟩ x) →
      (∀ x ∈ visitIterate
          (fun i s => visits ⟨.w64, env o₂, o₂⟩ body (s.push (.scalar ty i)))
          (fun i s => (body.eval ⟨.w64, env o₂, o₂⟩ (s.push (.scalar ty i))).map Outcome.pop)
          count counter st₂, Typed ⟨.w64, env o₂, o₂⟩ x) →
      (∀ sym sig, (sym, sig) ∈ Lower.callSites body →
        ∀ own inst, scope.labels (.fn sym) = some own →
          Noninterferes scope.labels sig.params (own.at inst) (fun o => env o sym)) →
      (∀ sym sig, (sym, sig) ∈ Lower.callSites body →
        ∀ own inst, scope.labels (.fn sym) = some own →
          CtNoninterferes scope.labels sig.params (own.at inst)
            (fun o => env o sym) (fun o => fnLeak o sym)) →
      Exp.iterate (fun i s => (body.eval ⟨.w64, env o₁, o₁⟩ (s.push (.scalar ty i))).map Outcome.pop)
        count counter st₁ = some r₁ →
      Exp.iterate (fun i s => (body.eval ⟨.w64, env o₂, o₂⟩ (s.push (.scalar ty i))).map Outcome.pop)
        count counter st₂ = some r₂ →
      Exp.iterateLeak
        (fun i s => (body.eval ⟨.w64, env o₁, o₁⟩ (s.push (.scalar ty i))).map Outcome.pop)
        (fun i s => body.leak ⟨⟨.w64, env o₁, o₁⟩, scope.labels, fnLeak o₁⟩ (s.push (.scalar ty i)))
        count counter st₁ = some tr₁ →
      Exp.iterateLeak
        (fun i s => (body.eval ⟨.w64, env o₂, o₂⟩ (s.push (.scalar ty i))).map Outcome.pop)
        (fun i s => body.leak ⟨⟨.w64, env o₂, o₂⟩, scope.labels, fnLeak o₂⟩ (s.push (.scalar ty i)))
        count counter st₂ = some tr₂ →
      tr₁ = tr₂
  | 0, _, _, _, _, _, _, _, tr₁, tr₂, _, _, _, _, _, _, _, _, lk₁, lk₂ => by
    simp only [Exp.iterateLeak, Option.some.injEq] at lk₁ lk₂; subst lk₁ lk₂; rfl
  | count + 1, counter, cells, o, st₁, st₂, r₁, r₂, tr₁, tr₂, hbody, rel, tv₁, tv₂, calls,
    callsLeak, ev₁, ev₂, lk₁, lk₂ => by
    simp only [Exp.iterate] at ev₁ ev₂
    simp only [Exp.iterateLeak] at lk₁ lk₂
    cases hb₁ : body.eval ⟨.w64, env o₁, o₁⟩ (st₁.push (.scalar ty counter)) with
    | none => simp [hb₁] at ev₁
    | some x₁ =>
      cases hb₂ : body.eval ⟨.w64, env o₂, o₂⟩ (st₂.push (.scalar ty counter)) with
      | none => simp [hb₂] at ev₂
      | some x₂ =>
        have relPush : Rel scope.labels (⟨.leaf false, false⟩ :: cells)
            (st₁.push (.scalar ty counter)) (st₂.push (.scalar ty counter)) :=
          rel.push_free rfl rfl (ValAgree.refl _ _)
        have tb₁ : ∀ x ∈ visits ⟨.w64, env o₁, o₁⟩ body (st₁.push (.scalar ty counter)),
            Typed ⟨.w64, env o₁, o₁⟩ x := fun x hx => by
          apply tv₁ x; dsimp only [visitIterate]; rw [hb₁]; exact List.mem_append_left _ hx
        have tb₂ : ∀ x ∈ visits ⟨.w64, env o₂, o₂⟩ body (st₂.push (.scalar ty counter)),
            Typed ⟨.w64, env o₂, o₂⟩ x := fun x hx => by
          apply tv₂ x; dsimp only [visitIterate]; rw [hb₂]; exact List.mem_append_left _ hx
        have hcheck := ctCheck_implies_check scope (⟨.leaf false, false⟩ :: cells) false body o hbody
        have hexit := ctCheck_exit_false scope (⟨.leaf false, false⟩ :: cells) body o hbody
        have lk := lock envOk ext agree hcheck relPush tb₁ tb₂ calls hb₁ hb₂
        have hag := lk.agree hexit
        have hrel' := lk.rel.pop
        cases hlk₁ : body.leak ⟨⟨.w64, env o₁, o₁⟩, scope.labels, fnLeak o₁⟩ (st₁.push (.scalar ty counter)) with
        | none => simp [hb₁, hlk₁] at lk₁
        | some l₁ =>
          cases hlk₂ : body.leak ⟨⟨.w64, env o₂, o₂⟩, scope.labels, fnLeak o₂⟩ (st₂.push (.scalar ty counter)) with
          | none => simp [hb₂, hlk₂] at lk₂
          | some l₂ =>
            have heq_head : l₁ = l₂ :=
              ihBody (⟨.leaf false, false⟩ :: cells) o _ _ x₁ x₂ l₁ l₂ hbody relPush tb₁ tb₂ calls
                callsLeak hb₁ hb₂ hlk₁ hlk₂
            subst heq_head
            simp only [hb₁, hb₂, hlk₁, hlk₂, Option.map_some] at ev₁ ev₂ lk₁ lk₂
            rcases x₁ with ⟨sig₁, x₁st⟩; rcases x₂ with ⟨sig₂, x₂st⟩
            cases sig₁ <;> cases sig₂ <;> simp only [Agree] at hag
            · -- normal, normal
              simp only [Outcome.pop] at ev₁ ev₂ lk₁ lk₂
              obtain ⟨rest₁, hrest₁, rfl⟩ := Option.map_eq_some_iff.mp lk₁
              obtain ⟨rest₂, hrest₂, rfl⟩ := Option.map_eq_some_iff.mp lk₂
              rw [iterateLeak_eq envOk ext agree ihBody count (counter + 1) cells o
                x₁st.pop x₂st.pop r₁ r₂ rest₁ rest₂ hbody hrel'
                (visitIterate_tail_typed (.inl ⟨_, rfl⟩) hb₁ tv₁) (visitIterate_tail_typed (.inl ⟨_, rfl⟩) hb₂ tv₂)
                calls callsLeak ev₁ ev₂ hrest₁ hrest₂]
            · -- brk, brk
              cases lk₁; cases lk₂; rfl
            · -- cont, cont
              simp only [Outcome.pop] at ev₁ ev₂ lk₁ lk₂
              obtain ⟨rest₁, hrest₁, rfl⟩ := Option.map_eq_some_iff.mp lk₁
              obtain ⟨rest₂, hrest₂, rfl⟩ := Option.map_eq_some_iff.mp lk₂
              rw [iterateLeak_eq envOk ext agree ihBody count (counter + 1) cells o
                x₁st.pop x₂st.pop r₁ r₂ rest₁ rest₂ hbody hrel'
                (visitIterate_tail_typed (.inr rfl) hb₁ tv₁) (visitIterate_tail_typed (.inr rfl) hb₂ tv₂)
                calls callsLeak ev₁ ev₂ hrest₁ hrest₂]
            · -- ret, ret
              cases lk₁; cases lk₂; rfl

private theorem const_exp_leak_nil {lctx : LeakCtx} {e : Exp} {st : State} {tr : LeakTrace}
    (he : (∃ a, e = .atom a) ∨ (∃ w op a b, e = .checked w op a b) ∨ (∃ op ty a, e = .un op ty a) ∨
      (∃ ty args, e = .mk ty args) ∨ (∃ ty tag a, e = .ctor ty tag a) ∨
      e = .brk ∨ e = .cont ∨ (∃ a, e = .ret a))
    (lk : e.leak lctx st = some tr) : tr = [] := by
  rcases he with ⟨_, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ |
    rfl | rfl | ⟨_, rfl⟩
  all_goals simp only [Exp.leak] at lk
  all_goals repeat' split at lk
  all_goals try cases lk
  all_goals try (obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp lk; rfl)
  all_goals rfl

private theorem const_leak_lock {scope : Scope} {env : Oracle → Env}
    {fnLeak : Oracle → String → List Val → World → Option LeakTrace}
    {o₁ o₂ : Oracle} {e : Exp}
    (hnil : ∀ lctx st tr, e.leak lctx st = some tr → tr = []) :
    LeakLock scope env fnLeak o₁ o₂ e :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ lk₁ lk₂ => by
    rw [hnil _ _ _ lk₁, hnil _ _ _ lk₂]

private theorem bin_leak_eq {scope : Scope} {env : Oracle → Env}
    {fnLeak : Oracle → String → List Val → World → Option LeakTrace}
    {o₁ o₂ : Oracle} (op : BinOp) (ty : Scalar) (lhs rhs : Atom) :
    LeakLock scope env fnLeak o₁ o₂ (.bin op ty lhs rhs) :=
  fun cells out st₁ st₂ _ _ tr₁ tr₂ h rel _ _ _ _ _ _ lk₁ lk₂ => by
    cases hvar : isVarLatencyOp op
    · have hne : op ≠ .div ∧ op ≠ .mod := by cases op <;> simp_all [isVarLatencyOp]
      simp only [Exp.leak] at lk₁ lk₂
      split at lk₁ <;> try cases lk₁
      split at lk₂ <;> try cases lk₂
      obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp lk₁
      obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp lk₂
      cases op <;> simp_all
    · obtain ⟨la, lb, hla, hlb, hla0, hlb0⟩ := ctCheck_bin_sound scope cells false op ty lhs rhs out h hvar
      have ha := rel.atom_scalar (ty := ty) (width := .w64) hla hla0
      have hb := rel.atom_scalar (ty := ty) (width := .w64) hlb hlb0
      simp only [Exp.leak] at lk₁ lk₂
      rw [ha, hb] at lk₁
      cases h1 : lhs.evalScalar .w64 st₂.cells ty <;> cases h2 : rhs.evalScalar .w64 st₂.cells ty <;>
        simp only [h1, h2] at lk₁ lk₂
      · cases lk₁
      · cases lk₁
      · cases lk₁
      · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp lk₁
        obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp lk₂
        rfl

private theorem read_leak_eq {scope : Scope} {env : Oracle → Env}
    {fnLeak : Oracle → String → List Val → World → Option LeakTrace}
    {o₁ o₂ : Oracle} (p : Place) :
    LeakLock scope env fnLeak o₁ o₂ (.read p) :=
  fun cells _ st₁ st₂ _ _ tr₁ tr₂ h rel _ _ _ _ _ _ lk₁ lk₂ => by
    simp only [ctCheck] at h
    obtain ⟨l, hl, h⟩ := bind_eq_ok' h
    split at h
    · simp [refuse] at h
    · rename_i hidx
      have hidx' : l.index = false := by simp_all
      have hpeq := Place.leak_eq (width := .w64) rel p l hl hidx'
      simp only [Exp.leak] at lk₁ lk₂
      rw [hpeq] at lk₁
      cases hp₁ : p.resolve .w64 st₁ <;> rw [hp₁] at lk₁
      · cases lk₁
      · cases hp₂ : p.resolve .w64 st₂ <;> rw [hp₂] at lk₂
        · cases lk₂
        · cases hpl : p.leak .w64 st₂ <;> rw [hpl] at lk₁ lk₂
          · cases lk₁
          · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp lk₁
            obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp lk₂
            rfl

private theorem len_leak_eq {scope : Scope} {env : Oracle → Env}
    {fnLeak : Oracle → String → List Val → World → Option LeakTrace}
    {o₁ o₂ : Oracle} (p : Place) :
    LeakLock scope env fnLeak o₁ o₂ (.len p) :=
  fun cells _ st₁ st₂ _ _ tr₁ tr₂ h rel _ _ _ _ _ _ lk₁ lk₂ => by
    simp only [ctCheck] at h
    obtain ⟨l, hl, h⟩ := bind_eq_ok' h
    split at h
    · simp [refuse] at h
    · rename_i hidx
      have hidx' : l.index = false := by simp_all
      have hpeq := Place.leak_eq (width := .w64) rel p l hl hidx'
      simp only [Exp.leak] at lk₁ lk₂
      rw [hpeq] at lk₁
      cases hp₁ : p.resolve .w64 st₁ <;> rw [hp₁] at lk₁
      · cases lk₁
      · cases hp₂ : p.resolve .w64 st₂ <;> rw [hp₂] at lk₂
        · cases lk₂
        · cases hpl : p.leak .w64 st₂ <;> rw [hpl] at lk₁ lk₂
          · cases lk₁
          · simp only at lk₁ lk₂
            split at lk₁ <;> cases lk₁
            all_goals (split at lk₂ <;> cases lk₂ <;> rfl)

private theorem call_leak_eq {scope : Scope} {env : Oracle → Env}
    {fnLeak : Oracle → String → List Val → World → Option LeakTrace} {o₁ o₂ : Oracle}
    (envOk : EnvLabelled scope.labels env) (ext : ExternsNoninterfere .w64 scope.labels)
    (agree : OraclesAgree scope.labels o₁ o₂) (callee : Callee) (sig : Sig) (args : List Atom) :
    LeakLock scope env fnLeak o₁ o₂ (.call callee sig args) :=
  fun cells out st₁ st₂ r₁ r₂ tr₁ tr₂ h rel typed₁ typed₂ calls callsLeak ev₁ ev₂ lk₁ lk₂ => by
    have hcheck := ctCheck_implies_check scope cells false (.call callee sig args) out h
    have t₁ := typed₁ ⟨.call callee sig args, st₁⟩ (.head _)
    have t₂ := typed₂ ⟨.call callee sig args, st₂⟩ (.head _)
    obtain ⟨vals₁, passed₁, res₁, s₁, hv₁, hp₁, hc₁, hw₁, rfl⟩ := evalCall_some ev₁
    obtain ⟨vals₂, passed₂, res₂, s₂, hv₂, hp₂, hc₂, hw₂, rfl⟩ := evalCall_some ev₂
    simp only [Exp.leak, hv₁, hv₂, hp₁, hp₂, hc₁, hc₂, hw₁, hw₂] at lk₁ lk₂
    cases callee with
    | fn sym =>
      simp only [ctCheck] at h
      obtain ⟨_, hcl, _⟩ := bind_eq_ok' h
      simp only [callLabel] at hcl
      cases hown : scope.labels (.fn sym) with
      | none => simp [hown, refuse] at hcl
      | some own =>
        simp only [hown] at hcl
        obtain ⟨ls, hls, hcl⟩ := bind_eq_ok' hcl
        split at hcl
        · simp [refuse] at hcl
        · split at hcl
          · simp [refuse] at hcl
          · rename_i hslices
            split at hcl
            · simp [refuse] at hcl
            · rename_i hflows
              have fit₁ := t₁.passed hv₁ hp₁
              have fit₂ := t₂.passed hv₂ hp₂
              obtain ⟨l₁, hl₁, rfl⟩ := Option.map_eq_some_iff.mp lk₁
              obtain ⟨l₂, hl₂, rfl⟩ := Option.map_eq_some_iff.mp lk₂
              have hct := callsLeak sym sig (.head _) own (instOf own.paramTreesList ls) hown
                o₁ o₂ passed₁ passed₂ st₁.world st₂.world res₁ res₂ l₁ l₂ agree rel.world
                (rel.passed_agree t₂ rfl hls (by simpa [FnLabels.at] using hflows) hv₁ hv₂ hp₁ hp₂)
                (ShapeAgree.congr (fun k => by simp only [FnLabels.at]; exact (slicesFit_iff (by simpa using hslices) k).symm)
                  (rel.passed_shape t₁ t₂ hls hv₁ hv₂ hp₁ hp₂))
                fit₁ fit₂ hc₁ hc₂ hl₁ hl₂
              rw [hct]
    | externC sym =>
      have lkk := lock envOk ext agree hcheck rel typed₁ typed₂ calls ev₁ ev₂
      obtain ⟨ev1, hev1⟩ := callExtern_world_append (by simpa [Ctx.call] using hc₁)
      obtain ⟨ev2, hev2⟩ := callExtern_world_append (by simpa [Ctx.call] using hc₂)
      have heq := extern_world_eq rel.world lkk.rel.world hev1 hev2
      simp only [hev1, hev2, List.reverse_append, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.cons_append, List.head?_cons, Option.some.injEq] at lk₁ lk₂
      subst lk₁ lk₂; rw [heq]
    | syscall n =>
      have lkk := lock envOk ext agree hcheck rel typed₁ typed₂ calls ev₁ ev₂
      obtain ⟨ev1, hev1⟩ := callExtern_world_append (by simpa [Ctx.call] using hc₁)
      obtain ⟨ev2, hev2⟩ := callExtern_world_append (by simpa [Ctx.call] using hc₂)
      have heq := extern_world_eq rel.world lkk.rel.world hev1 hev2
      simp only [hev1, hev2, List.reverse_append, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.cons_append, List.head?_cons, Option.some.injEq] at lk₁ lk₂
      subst lk₁ lk₂; rw [heq]

private theorem retryBody_ctCheck_mono {scope : Scope} {cells : List Cell} {body : Exp} :
    ∀ {n : Nat} {t : LabelTree} {o : Out},
      retryBody (fun t => ctCheck scope (⟨t, false⟩ :: cells) false body) n t = .ok o →
        ∃ t', (∀ v₁ v₂, Noninterference.ValAgree t v₁ v₂ → Noninterference.ValAgree t' v₁ v₂) ∧
          ctCheck scope (⟨t', false⟩ :: cells) false body = .ok o
  | 0, t, o, h => ⟨t, fun _ _ h => h, unbind_ok h⟩
  | n + 1, t, o, h => by
    simp only [retryBody] at h
    rcases hc : ctCheck scope (⟨t, false⟩ :: cells) false body with err | o' <;>
      simp only [hc] at h
    · cases err with
      | refuse _ => cases h
      | raise idx sel need =>
        cases idx with
        | zero =>
          simp only at h
          split at h
          · simp [refuse] at h
          · obtain ⟨t', mono, h'⟩ := retryBody_ctCheck_mono h
            exact ⟨t', fun v₁ v₂ hv =>
              mono v₁ v₂ (ValAgree.mono (LabelTree.le_raiseAt t sel need) hv), h'⟩
        | succ _ => cases h
    · cases unbind_ok h; exact ⟨t, fun _ _ h => h, hc⟩

private theorem letIn_ref_leak_eq {scope : Scope} {env : Oracle → Env}
    {fnLeak : Oracle → String → List Val → World → Option LeakTrace} {o₁ o₂ : Oracle}
    {ty : Ty} {bound body : Exp}
    (ihBody : LeakLock scope env fnLeak o₁ o₂ body)
    {cells : List Cell} {out : Out} {st₁ st₂ : State} {r₁ r₂ : Outcome} {tr₁ tr₂ : LeakTrace}
    {x₁ x₂ : Outcome} {lb₁ lb₂ : LeakTrace}
    {cell : Cell} {direct : Option (Nat × List Nat)}
    (hrb : refBound cells bound = some (.ok (cell, direct)))
    (hbody : (match ctCheck scope (cell :: cells) false body, direct with
      | .error (.raise 0 innerSel need), some (idx, sel) => Except.error (Fail.raise idx (sel ++ innerSel) need)
      | r, _ => unbind r) = .ok out)
    (rel : Rel scope.labels cells st₁ st₂)
    (typed₁ : ∀ x ∈ visits ⟨.w64, env o₁, o₁⟩ (.letIn ty bound body) st₁, Typed ⟨.w64, env o₁, o₁⟩ x)
    (typed₂ : ∀ x ∈ visits ⟨.w64, env o₂, o₂⟩ (.letIn ty bound body) st₂, Typed ⟨.w64, env o₂, o₂⟩ x)
    (calls : ∀ sym sig, (sym, sig) ∈ Lower.callSites (.letIn ty bound body) →
      ∀ own inst, scope.labels (.fn sym) = some own →
        Noninterferes scope.labels sig.params (own.at inst) (fun o => env o sym))
    (callsLeak : ∀ sym sig, (sym, sig) ∈ Lower.callSites (.letIn ty bound body) →
      ∀ own inst, scope.labels (.fn sym) = some own →
        CtNoninterferes scope.labels sig.params (own.at inst)
          (fun o => env o sym) (fun o => fnLeak o sym))
    (hb₁ : bound.eval ⟨.w64, env o₁, o₁⟩ st₁.tick = some x₁)
    (hb₂ : bound.eval ⟨.w64, env o₂, o₂⟩ st₂.tick = some x₂)
    (hlb₁ : bound.leak ⟨⟨.w64, env o₁, o₁⟩, scope.labels, fnLeak o₁⟩ st₁.tick = some lb₁)
    (hlb₂ : bound.leak ⟨⟨.w64, env o₂, o₂⟩, scope.labels, fnLeak o₂⟩ st₂.tick = some lb₂) :
    (match some x₁ with
      | some ⟨.normal v, st'⟩ => (body.eval ⟨.w64, env o₁, o₁⟩ (st'.push v)).map Outcome.pop
      | some ⟨sig, st'⟩ => some ⟨sig, st'⟩
      | none => none) = some r₁ →
    (match some x₂ with
      | some ⟨.normal v, st'⟩ => (body.eval ⟨.w64, env o₂, o₂⟩ (st'.push v)).map Outcome.pop
      | some ⟨sig, st'⟩ => some ⟨sig, st'⟩
      | none => none) = some r₂ →
    (match some x₁, some lb₁ with
      | some ⟨.normal v, st'⟩, some lb => (body.leak ⟨⟨.w64, env o₁, o₁⟩, scope.labels, fnLeak o₁⟩ (st'.push v)).map (lb ++ ·)
      | some _, some lb => some lb
      | _, _ => none) = some tr₁ →
    (match some x₂, some lb₂ with
      | some ⟨.normal v, st'⟩, some lb => (body.leak ⟨⟨.w64, env o₂, o₂⟩, scope.labels, fnLeak o₂⟩ (st'.push v)).map (lb ++ ·)
      | some _, some lb => some lb
      | _, _ => none) = some tr₂ →
    tr₁ = tr₂ := by
  intro ev₁ ev₂ lk₁ lk₂
  have hbody' : ctCheck scope (cell :: cells) false body = .ok out := by
    cases hc : ctCheck scope (cell :: cells) false body with
    | ok o => rw [hc] at hbody; cases direct <;> simpa [unbind] using hbody
    | error e =>
      cases e with
      | refuse _ => rw [hc] at hbody; cases direct <;> cases hbody
      | raise n _ _ => cases n <;> rw [hc] at hbody <;> cases direct <;> cases hbody
  have hlb1_nil := refBound_leak_nil hrb hlb₁
  have hlb2_nil := refBound_leak_nil hrb hlb₂
  subst hlb1_nil hlb2_nil
  obtain ⟨w₁, hw₁, _⟩ := refBound_run hrb rel.holds₁.tick hb₁
  obtain ⟨w₂, hw₂, _⟩ := refBound_run hrb rel.holds₂.tick hb₂
  have eq_view : cell.label.allSecret = false → w₁ = w₂ := fun pub => by
    have h' := rel.tick.refBound_eq_view (width := .w64) (o₁ := o₁) (o₂ := o₂)
      (e₁ := env o₁) (e₂ := env o₂) hrb pub
    rw [hb₁, hb₂, hw₁, hw₂] at h'; simpa [Outcome.value] using h'
  have relPush := refBound_rel hrb rel (hw₁ ▸ hb₁) (hw₂ ▸ hb₂) eq_view
  have tb₁ : ∀ x ∈ visits ⟨.w64, env o₁, o₁⟩ body (st₁.tick.tick.push w₁),
      Typed ⟨.w64, env o₁, o₁⟩ x := fun x hx => by
    apply typed₁ x; dsimp only [visits]; rw [hb₁, hw₁]; exact .tail _ (List.mem_append_right _ hx)
  have tb₂ : ∀ x ∈ visits ⟨.w64, env o₂, o₂⟩ body (st₂.tick.tick.push w₂),
      Typed ⟨.w64, env o₂, o₂⟩ x := fun x hx => by
    apply typed₂ x; dsimp only [visits]; rw [hb₂, hw₂]; exact .tail _ (List.mem_append_right _ hx)
  subst hw₁ hw₂
  obtain ⟨y₁, hy₁, rfl⟩ := Option.map_eq_some_iff.mp lk₁
  obtain ⟨y₂, hy₂, rfl⟩ := Option.map_eq_some_iff.mp lk₂
  obtain ⟨z₁, hz₁, rfl⟩ := Option.map_eq_some_iff.mp ev₁
  obtain ⟨z₂, hz₂, rfl⟩ := Option.map_eq_some_iff.mp ev₂
  simpa using ihBody (cell :: cells) out _ _ z₁ z₂ y₁ y₂ hbody'
    relPush tb₁ tb₂
    (fun sym sig m => calls sym sig (List.mem_append_right _ m))
    (fun sym sig m => callsLeak sym sig (List.mem_append_right _ m))
    hz₁ hz₂ hy₁ hy₂

private theorem letIn_leak_eq {scope : Scope} {env : Oracle → Env}
    {fnLeak : Oracle → String → List Val → World → Option LeakTrace} {o₁ o₂ : Oracle}
    (envOk : EnvLabelled scope.labels env) (ext : ExternsNoninterfere .w64 scope.labels)
    (agree : OraclesAgree scope.labels o₁ o₂) {ty : Ty} {bound body : Exp}
    (ihBound : LeakLock scope env fnLeak o₁ o₂ bound)
    (ihBody : LeakLock scope env fnLeak o₁ o₂ body) :
    LeakLock scope env fnLeak o₁ o₂ (.letIn ty bound body) :=
  fun cells out st₁ st₂ r₁ r₂ tr₁ tr₂ h rel typed₁ typed₂ calls callsLeak ev₁ ev₂ lk₁ lk₂ => by
    simp only [Exp.eval] at ev₁ ev₂
    simp only [Exp.leak] at lk₁ lk₂
    cases hb₁ : bound.eval ⟨.w64, env o₁, o₁⟩ st₁.tick with
    | none => simp [hb₁] at ev₁
    | some x₁ =>
      cases hb₂ : bound.eval ⟨.w64, env o₂, o₂⟩ st₂.tick with
      | none => simp [hb₂] at ev₂
      | some x₂ =>
        cases hlb₁ : bound.leak ⟨⟨.w64, env o₁, o₁⟩, scope.labels, fnLeak o₁⟩ st₁.tick with
        | none => simp [hb₁, hlb₁] at lk₁
        | some lb₁ =>
          cases hlb₂ : bound.leak ⟨⟨.w64, env o₂, o₂⟩, scope.labels, fnLeak o₂⟩ st₂.tick with
          | none => simp [hb₂, hlb₂] at lk₂
          | some lb₂ =>
            simp only [hb₁, hb₂, hlb₁, hlb₂] at ev₁ ev₂ lk₁ lk₂
            simp only [ctCheck] at h
            split at h
            · obtain ⟨⟨cell, direct⟩, hlab, hbody⟩ := bind_eq_ok' h
              rename_i hrb
              exact letIn_ref_leak_eq ihBody (by rw [hrb, hlab]) hbody rel typed₁ typed₂
                calls callsLeak hb₁ hb₂ hlb₁ hlb₂ ev₁ ev₂ lk₁ lk₂
            · obtain ⟨b, hb, hbody⟩ := bind_eq_ok' h
              have hbe := ctCheck_exit_false scope cells bound b hb
              simp only [hbe, Bool.false_or] at hbody
              have hlb_eq : lb₁ = lb₂ :=
                ihBound cells b st₁.tick st₂.tick x₁ x₂ lb₁ lb₂ hb rel.tick
                  (fun x hx => typed₁ x (.tail _ (List.mem_append_left _ hx)))
                  (fun x hx => typed₂ x (.tail _ (List.mem_append_left _ hx)))
                  (fun sym sig m => calls sym sig (List.mem_append_left _ m))
                  (fun sym sig m => callsLeak sym sig (List.mem_append_left _ m))
                  hb₁ hb₂ hlb₁ hlb₂
              subst hlb_eq
              have hbc := ctCheck_implies_check scope cells false bound b hb
              have lk := lock envOk ext agree hbc rel.tick
                (fun x hx => typed₁ x (.tail _ (List.mem_append_left _ hx)))
                (fun x hx => typed₂ x (.tail _ (List.mem_append_left _ hx)))
                (fun sym sig m => calls sym sig (List.mem_append_left _ m))
                hb₁ hb₂
              have hag := lk.agree hbe
              rcases x₁ with ⟨sig₁, x₁st⟩; rcases x₂ with ⟨sig₂, x₂st⟩
              cases sig₁ <;> cases sig₂ <;> simp only [Agree] at hag
              · obtain ⟨y₁, hy₁, rfl⟩ := Option.map_eq_some_iff.mp lk₁
                obtain ⟨y₂, hy₂, rfl⟩ := Option.map_eq_some_iff.mp lk₂
                obtain ⟨z₁, hz₁, rfl⟩ := Option.map_eq_some_iff.mp ev₁
                obtain ⟨z₂, hz₂, rfl⟩ := Option.map_eq_some_iff.mp ev₂
                have free₁ := (run envOk hbc rel.holds₁.tick hb₁).free
                have free₂ := (run envOk hbc rel.holds₂.tick hb₂).free
                simp only [Signal.free] at free₁ free₂
                obtain ⟨o, ho, _⟩ := bind_eq_ok' hbody
                obtain ⟨t', mono, ho⟩ := retryBody_ctCheck_mono ho
                have relPush : Rel scope.labels (⟨t', false⟩ :: cells)
                    (x₁st.push _) (x₂st.push _) :=
                  lk.rel.push ⟨fun _ => free₁, nofun⟩ ⟨fun _ => free₂, nofun⟩
                    (fun h => by cases h)
                    (fun _ => mono _ _ hag)
                    (fun _ _ _ _ _ _ h1 _ => by subst h1; simp [refFree, Borrow.NoAlias.pointsBelow] at free₁)
                have tb₁ : ∀ x ∈ visits ⟨.w64, env o₁, o₁⟩ body (x₁st.push _),
                    Typed ⟨.w64, env o₁, o₁⟩ x := fun x hx => by
                  apply typed₁ x; dsimp only [visits]; rw [hb₁]
                  exact .tail _ (List.mem_append_right _ hx)
                have tb₂ : ∀ x ∈ visits ⟨.w64, env o₂, o₂⟩ body (x₂st.push _),
                    Typed ⟨.w64, env o₂, o₂⟩ x := fun x hx => by
                  apply typed₂ x; dsimp only [visits]; rw [hb₂]
                  exact .tail _ (List.mem_append_right _ hx)
                rw [ihBody (⟨t', false⟩ :: cells) o _ _ z₁ z₂ y₁ y₂
                  ho relPush tb₁ tb₂
                  (fun sym sig m => calls sym sig (List.mem_append_right _ m))
                  (fun sym sig m => callsLeak sym sig (List.mem_append_right _ m))
                  hz₁ hz₂ hy₁ hy₂]
              · cases lk₁; cases lk₂; rfl
              · cases lk₁; cases lk₂; rfl
              · cases lk₁; cases lk₂; rfl

private theorem assign_leak_eq {scope : Scope} {env : Oracle → Env}
    {fnLeak : Oracle → String → List Val → World → Option LeakTrace} {o₁ o₂ : Oracle}
    (envOk : EnvLabelled scope.labels env) (ext : ExternsNoninterfere .w64 scope.labels)
    (agree : OraclesAgree scope.labels o₁ o₂) {p : Place} {rhs : Exp}
    (ihRhs : LeakLock scope env fnLeak o₁ o₂ rhs) :
    LeakLock scope env fnLeak o₁ o₂ (.assign p rhs) :=
  fun cells _ st₁ st₂ _ _ tr₁ tr₂ h rel typed₁ typed₂ calls callsLeak ev₁ ev₂ lk₁ lk₂ => by
    simp only [ctCheck] at h
    obtain ⟨r, hr, h⟩ := bind_eq_ok' h
    obtain ⟨l, hl, h⟩ := bind_eq_ok' h
    split at h
    · simp [refuse] at h
    · rename_i hidx
      have hidx' : l.index = false := by simp_all
      simp only [Exp.eval] at ev₁ ev₂
      simp only [Exp.leak] at lk₁ lk₂
      cases hr₁ : rhs.eval ⟨.w64, env o₁, o₁⟩ st₁.tick with
      | none => simp [hr₁] at ev₁
      | some x₁ =>
        cases hr₂ : rhs.eval ⟨.w64, env o₂, o₂⟩ st₂.tick with
        | none => simp [hr₂] at ev₂
        | some x₂ =>
          cases hlr₁ : rhs.leak ⟨⟨.w64, env o₁, o₁⟩, scope.labels, fnLeak o₁⟩ st₁.tick with
          | none => simp [hr₁, hlr₁] at lk₁
          | some lr₁ =>
            cases hlr₂ : rhs.leak ⟨⟨.w64, env o₂, o₂⟩, scope.labels, fnLeak o₂⟩ st₂.tick with
            | none => simp [hr₂, hlr₂] at lk₂
            | some lr₂ =>
              have hlr_eq := ihRhs cells r st₁.tick st₂.tick x₁ x₂ lr₁ lr₂
                hr rel.tick
                (fun x hx => typed₁ x (.tail _ hx))
                (fun x hx => typed₂ x (.tail _ hx))
                calls callsLeak hr₁ hr₂ hlr₁ hlr₂
              subst hlr_eq
              have hrc := ctCheck_implies_check scope cells false rhs r hr
              have hre := ctCheck_exit_false scope cells rhs r hr
              have lk := lock envOk ext agree hrc rel.tick
                (fun x hx => typed₁ x (.tail _ hx))
                (fun x hx => typed₂ x (.tail _ hx))
                calls hr₁ hr₂
              have hag := lk.agree hre
              simp only [hr₁, hr₂, hlr₁, hlr₂] at ev₁ ev₂ lk₁ lk₂
              rcases x₁ with ⟨sig₁, x₁st⟩; rcases x₂ with ⟨sig₂, x₂st⟩
              cases sig₁ <;> cases sig₂ <;> simp only [Agree] at hag
              · have hpeq := Place.leak_eq (width := .w64) lk.rel p l hl hidx'
                simp only at lk₁ lk₂
                rw [hpeq] at lk₁
                cases hp₁ : p.resolve .w64 x₁st <;> rw [hp₁] at lk₁
                · cases lk₁
                · cases hp₂ : p.resolve .w64 x₂st <;> rw [hp₂] at lk₂
                  · cases lk₂
                  · cases hpl : p.leak .w64 x₂st <;> rw [hpl] at lk₁ lk₂
                    · cases lk₁
                    · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp lk₁
                      obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp lk₂
                      rfl
              · cases lk₁; cases lk₂; rfl
              · cases lk₁; cases lk₂; rfl
              · cases lk₁; cases lk₂; rfl

private theorem seq_leak_eq {scope : Scope} {env : Oracle → Env}
    {fnLeak : Oracle → String → List Val → World → Option LeakTrace} {o₁ o₂ : Oracle}
    (envOk : EnvLabelled scope.labels env) (ext : ExternsNoninterfere .w64 scope.labels)
    (agree : OraclesAgree scope.labels o₁ o₂) {first second : Exp}
    (ihFirst : LeakLock scope env fnLeak o₁ o₂ first)
    (ihSecond : LeakLock scope env fnLeak o₁ o₂ second) :
    LeakLock scope env fnLeak o₁ o₂ (.seq first second) :=
  fun cells _ st₁ st₂ r₁ r₂ tr₁ tr₂ h rel typed₁ typed₂ calls callsLeak ev₁ ev₂ lk₁ lk₂ => by
    simp only [ctCheck] at h
    obtain ⟨a, ha, h⟩ := bind_eq_ok' h
    have hae := ctCheck_exit_false scope cells first a ha
    simp only [hae, Bool.false_or] at h
    obtain ⟨b, hb, h⟩ := bind_eq_ok' h
    simp only [Exp.eval] at ev₁ ev₂
    simp only [Exp.leak] at lk₁ lk₂
    cases hf₁ : first.eval ⟨.w64, env o₁, o₁⟩ st₁.tick with
    | none => simp [hf₁] at ev₁
    | some x₁ =>
      cases hf₂ : first.eval ⟨.w64, env o₂, o₂⟩ st₂.tick with
      | none => simp [hf₂] at ev₂
      | some x₂ =>
        cases hlf₁ : first.leak ⟨⟨.w64, env o₁, o₁⟩, scope.labels, fnLeak o₁⟩ st₁.tick with
        | none => simp [hf₁, hlf₁] at lk₁
        | some lf₁ =>
          cases hlf₂ : first.leak ⟨⟨.w64, env o₂, o₂⟩, scope.labels, fnLeak o₂⟩ st₂.tick with
          | none => simp [hf₂, hlf₂] at lk₂
          | some lf₂ =>
            have hlf_eq := ihFirst cells a st₁.tick st₂.tick x₁ x₂ lf₁ lf₂
              ha rel.tick
              (fun x hx => typed₁ x (.tail _ (List.mem_append_left _ hx)))
              (fun x hx => typed₂ x (.tail _ (List.mem_append_left _ hx)))
              (fun sym sig m => calls sym sig (List.mem_append_left _ m))
              (fun sym sig m => callsLeak sym sig (List.mem_append_left _ m))
              hf₁ hf₂ hlf₁ hlf₂
            subst hlf_eq
            have hac := ctCheck_implies_check scope cells false first a ha
            have lk := lock envOk ext agree hac rel.tick
              (fun x hx => typed₁ x (.tail _ (List.mem_append_left _ hx)))
              (fun x hx => typed₂ x (.tail _ (List.mem_append_left _ hx)))
              (fun sym sig m => calls sym sig (List.mem_append_left _ m))
              hf₁ hf₂
            have hag := lk.agree hae
            simp only [hf₁, hf₂, hlf₁, hlf₂] at ev₁ ev₂ lk₁ lk₂
            rcases x₁ with ⟨sig₁, x₁st⟩; rcases x₂ with ⟨sig₂, x₂st⟩
            cases sig₁ <;> cases sig₂ <;> simp only [Agree] at hag
            · obtain ⟨ls₁, hls₁, rfl⟩ := Option.map_eq_some_iff.mp lk₁
              obtain ⟨ls₂, hls₂, rfl⟩ := Option.map_eq_some_iff.mp lk₂
              have ts₁ : ∀ x ∈ visits ⟨.w64, env o₁, o₁⟩ second x₁st,
                  Typed ⟨.w64, env o₁, o₁⟩ x := fun x hx => by
                apply typed₁ x; dsimp only [visits]; rw [hf₁]; exact .tail _ (List.mem_append_right _ hx)
              have ts₂ : ∀ x ∈ visits ⟨.w64, env o₂, o₂⟩ second x₂st,
                  Typed ⟨.w64, env o₂, o₂⟩ x := fun x hx => by
                apply typed₂ x; dsimp only [visits]; rw [hf₂]; exact .tail _ (List.mem_append_right _ hx)
              rw [ihSecond cells b x₁st x₂st r₁ r₂ ls₁ ls₂
                hb lk.rel ts₁ ts₂
                (fun sym sig m => calls sym sig (List.mem_append_right _ m))
                (fun sym sig m => callsLeak sym sig (List.mem_append_right _ m))
                ev₁ ev₂ hls₁ hls₂]
            · cases lk₁; cases lk₂; rfl
            · cases lk₁; cases lk₂; rfl
            · cases lk₁; cases lk₂; rfl

private theorem ite_leak_eq {scope : Scope} {env : Oracle → Env}
    {fnLeak : Oracle → String → List Val → World → Option LeakTrace} {o₁ o₂ : Oracle}
    {c : Atom} {t e : Exp}
    (ihT : LeakLock scope env fnLeak o₁ o₂ t) (ihE : LeakLock scope env fnLeak o₁ o₂ e) :
    LeakLock scope env fnLeak o₁ o₂ (.ite c t e) :=
  fun cells _ st₁ st₂ r₁ r₂ tr₁ tr₂ h rel typed₁ typed₂ calls callsLeak ev₁ ev₂ lk₁ lk₂ => by
    simp only [ctCheck] at h
    obtain ⟨lc, hlc, h⟩ := bind_eq_ok' h
    split at h
    · simp [refuse] at h
    · rename_i hcf
      have hlc' : lc.isSecret = false := by simp_all
      obtain ⟨ot, hot, h⟩ := bind_eq_ok' h
      obtain ⟨oe, hoe, _⟩ := bind_eq_ok' h
      have hc_eq := rel.atom_scalar (ty := .bool) (width := .w64) hlc hlc'
      simp only [Exp.eval] at ev₁ ev₂
      simp only [Exp.leak] at lk₁ lk₂
      rw [hc_eq] at ev₁ lk₁
      cases hc : c.evalScalar .w64 st₂.cells .bool with
      | none => simp [hc] at ev₁
      | some v =>
        rw [hc] at ev₁ ev₂ lk₁ lk₂
        cases v with
        | zero =>
          obtain ⟨le₁, hle₁, rfl⟩ := Option.map_eq_some_iff.mp lk₁
          obtain ⟨le₂, hle₂, rfl⟩ := Option.map_eq_some_iff.mp lk₂
          have te₁ : ∀ x ∈ visits ⟨.w64, env o₁, o₁⟩ e st₁.tick, Typed ⟨.w64, env o₁, o₁⟩ x :=
            fun x hx => by
              apply typed₁ x; dsimp only [visits]; rw [hc_eq, hc]; exact .tail _ hx
          have te₂ : ∀ x ∈ visits ⟨.w64, env o₂, o₂⟩ e st₂.tick, Typed ⟨.w64, env o₂, o₂⟩ x :=
            fun x hx => by
              apply typed₂ x; dsimp only [visits]; rw [hc]; exact .tail _ hx
          rw [ihE cells oe st₁.tick st₂.tick r₁ r₂ le₁ le₂
            hoe rel.tick te₁ te₂
            (fun sym sig m => calls sym sig (List.mem_append_right _ m))
            (fun sym sig m => callsLeak sym sig (List.mem_append_right _ m))
            ev₁ ev₂ hle₁ hle₂]
        | succ v' =>
          cases v' with
          | zero =>
            obtain ⟨lt₁, hlt₁, rfl⟩ := Option.map_eq_some_iff.mp lk₁
            obtain ⟨lt₂, hlt₂, rfl⟩ := Option.map_eq_some_iff.mp lk₂
            have tt₁ : ∀ x ∈ visits ⟨.w64, env o₁, o₁⟩ t st₁.tick, Typed ⟨.w64, env o₁, o₁⟩ x :=
              fun x hx => by
                apply typed₁ x; dsimp only [visits]; rw [hc_eq, hc]; exact .tail _ hx
            have tt₂ : ∀ x ∈ visits ⟨.w64, env o₂, o₂⟩ t st₂.tick, Typed ⟨.w64, env o₂, o₂⟩ x :=
              fun x hx => by
                apply typed₂ x; dsimp only [visits]; rw [hc]; exact .tail _ hx
            rw [ihT cells ot st₁.tick st₂.tick r₁ r₂ lt₁ lt₂
              hot rel.tick tt₁ tt₂
              (fun sym sig m => calls sym sig (List.mem_append_left _ m))
              (fun sym sig m => callsLeak sym sig (List.mem_append_left _ m))
              ev₁ ev₂ hlt₁ hlt₂]
          | succ _ => simp at ev₁

private theorem matchEnum_leak_eq {scope : Scope} {env : Oracle → Env}
    {fnLeak : Oracle → String → List Val → World → Option LeakTrace} {o₁ o₂ : Oracle}
    {p : Place} {arms : ExpList}
    (ihArms : ArmsLeakLock scope env fnLeak o₁ o₂ arms) :
    LeakLock scope env fnLeak o₁ o₂ (.matchEnum p arms) :=
  fun cells _ st₁ st₂ r₁ r₂ tr₁ tr₂ h rel typed₁ typed₂ calls callsLeak ev₁ ev₂ lk₁ lk₂ => by
    simp only [ctCheck] at h
    obtain ⟨l, hl, h⟩ := bind_eq_ok' h
    split at h
    · simp [refuse] at h
    · rename_i hri
      have hl' : l.tree.isSecret = false ∧ l.index = false := by
        cases a : l.tree.isSecret <;> cases b : l.index <;> simp_all
      obtain ⟨o, ho, _⟩ := bind_eq_ok' h
      have ho' := unbind_ok ho
      have hpeq := Place.leak_eq (width := .w64) rel p l hl hl'.2
      obtain ⟨hres, hget⟩ := place_eq_ct (width := .w64) rel hl hl'.1 hl'.2
      simp only [Exp.eval] at ev₁ ev₂
      simp only [Exp.leak] at lk₁ lk₂
      cases hp₁ : p.resolve .w64 st₁ with
      | none => simp [hp₁] at ev₁
      | some path =>
        have hp₂ : p.resolve .w64 st₂ = some path := by rw [← hres, hp₁]
        have hg := hget path hp₁
        rw [hp₁] at ev₁ lk₁
        rw [hp₂] at ev₂ lk₂
        cases hlp₂ : p.leak .w64 st₂ with
        | none => rw [hlp₂] at lk₂; simp at lk₂
        | some lp₂ =>
          rw [hpeq] at lk₁
          rw [hlp₂] at lk₁ lk₂
          dsimp only at ev₁ ev₂ lk₁ lk₂
          rw [hg] at ev₁ lk₁
          cases hval : st₂.get path with
          | none => simp [hval] at ev₁
          | some v =>
            rw [hval] at ev₁ ev₂ lk₁ lk₂
            cases v with
            | enum tag payload =>
              obtain ⟨la₁, hla₁, rfl⟩ := Option.map_eq_some_iff.mp lk₁
              obtain ⟨la₂, hla₂, rfl⟩ := Option.map_eq_some_iff.mp lk₂
              obtain ⟨y₁, hy₁, rfl⟩ := Option.map_eq_some_iff.mp ev₁
              obtain ⟨y₂, hy₂, rfl⟩ := Option.map_eq_some_iff.mp ev₂
              have free : refFree payload = true := by
                simpa [Borrow.NoAlias.pointsBelow] using rel.holds₂.get_free (rel.holds₂.resolve hl hp₂) hval
              have relPush := rel.tick.push_free (tree := .leaf false) free free (ValAgree.refl _ _)
              have ta₁ : ∀ x ∈ visitArm ⟨.w64, env o₁, o₁⟩ arms tag (st₁.tick.push payload),
                  Typed ⟨.w64, env o₁, o₁⟩ x := fun x hx => by
                apply typed₁ x; dsimp only [visits]; simp only [hp₁, hg, hval]; exact .tail _ hx
              have ta₂ : ∀ x ∈ visitArm ⟨.w64, env o₂, o₂⟩ arms tag (st₂.tick.push payload),
                  Typed ⟨.w64, env o₂, o₂⟩ x := fun x hx => by
                apply typed₂ x; dsimp only [visits]; simp only [hp₂, hval]; exact .tail _ hx
              rw [ihArms tag (⟨.leaf false, false⟩ :: cells) o _ _ y₁ y₂ la₁ la₂
                ho' relPush ta₁ ta₂ calls callsLeak hy₁ hy₂ hla₁ hla₂]
            | _ => simp at ev₁

private theorem switch_leak_eq {scope : Scope} {env : Oracle → Env}
    {fnLeak : Oracle → String → List Val → World → Option LeakTrace} {o₁ o₂ : Oracle}
    {a : Atom} {cases_ : List Nat} {arms : ExpList} {dflt : Exp}
    (ihArms : ArmsLeakLock scope env fnLeak o₁ o₂ arms)
    (ihDflt : LeakLock scope env fnLeak o₁ o₂ dflt) :
    LeakLock scope env fnLeak o₁ o₂ (.switch a cases_ arms dflt) :=
  fun cells _ st₁ st₂ r₁ r₂ tr₁ tr₂ h rel typed₁ typed₂ calls callsLeak ev₁ ev₂ lk₁ lk₂ => by
    simp only [ctCheck] at h
    obtain ⟨la, hla, h⟩ := bind_eq_ok' h
    split at h
    · simp [refuse] at h
    · rename_i haf
      have hla' : la.isSecret = false := by simp_all
      obtain ⟨oa, hoa, h⟩ := bind_eq_ok' h
      obtain ⟨od, hod, _⟩ := bind_eq_ok' h
      have ha_eq := rel.atom_nat (width := .w64) hla hla'
      simp only [Exp.eval] at ev₁ ev₂
      simp only [Exp.leak] at lk₁ lk₂
      rw [ha_eq] at ev₁ lk₁
      cases hn : a.evalNat .w64 st₂.cells with
      | none => simp [hn] at ev₁
      | some n =>
        rw [hn] at ev₁ ev₂ lk₁ lk₂
        cases hfc : firstCase cases_ n with
        | none =>
          simp only [hfc] at ev₁ ev₂ lk₁ lk₂
          obtain ⟨ld₁, hld₁, rfl⟩ := Option.map_eq_some_iff.mp lk₁
          obtain ⟨ld₂, hld₂, rfl⟩ := Option.map_eq_some_iff.mp lk₂
          have td₁ : ∀ x ∈ visits ⟨.w64, env o₁, o₁⟩ dflt st₁.tick, Typed ⟨.w64, env o₁, o₁⟩ x :=
            fun x hx => by
              apply typed₁ x; dsimp only [visits]; simp only [ha_eq, hn, hfc]; exact .tail _ hx
          have td₂ : ∀ x ∈ visits ⟨.w64, env o₂, o₂⟩ dflt st₂.tick, Typed ⟨.w64, env o₂, o₂⟩ x :=
            fun x hx => by
              apply typed₂ x; dsimp only [visits]; simp only [hn, hfc]; exact .tail _ hx
          rw [ihDflt cells od st₁.tick st₂.tick r₁ r₂ ld₁ ld₂
            hod rel.tick td₁ td₂
            (fun sym sig m => calls sym sig (List.mem_append_right _ m))
            (fun sym sig m => callsLeak sym sig (List.mem_append_right _ m))
            ev₁ ev₂ hld₁ hld₂]
        | some k =>
          simp only [hfc] at ev₁ ev₂ lk₁ lk₂
          obtain ⟨la₁, hla₁, rfl⟩ := Option.map_eq_some_iff.mp lk₁
          obtain ⟨la₂, hla₂, rfl⟩ := Option.map_eq_some_iff.mp lk₂
          have ta₁ : ∀ x ∈ visitArm ⟨.w64, env o₁, o₁⟩ arms k st₁.tick, Typed ⟨.w64, env o₁, o₁⟩ x :=
            fun x hx => by
              apply typed₁ x; dsimp only [visits]; simp only [ha_eq, hn, hfc]; exact .tail _ hx
          have ta₂ : ∀ x ∈ visitArm ⟨.w64, env o₂, o₂⟩ arms k st₂.tick, Typed ⟨.w64, env o₂, o₂⟩ x :=
            fun x hx => by
              apply typed₂ x; dsimp only [visits]; simp only [hn, hfc]; exact .tail _ hx
          rw [ihArms k cells oa st₁.tick st₂.tick r₁ r₂ la₁ la₂ hoa rel.tick ta₁ ta₂
            (fun sym sig m => calls sym sig (List.mem_append_left _ m))
            (fun sym sig m => callsLeak sym sig (List.mem_append_left _ m))
            ev₁ ev₂ hla₁ hla₂]

private theorem loop_leak_eq {scope : Scope} {env : Oracle → Env}
    {fnLeak : Oracle → String → List Val → World → Option LeakTrace} {o₁ o₂ : Oracle}
    (envOk : EnvLabelled scope.labels env) (ext : ExternsNoninterfere .w64 scope.labels)
    (agree : OraclesAgree scope.labels o₁ o₂)
    {ty : Scalar} {lo hi : Atom} {limit : Nat} {body : Exp}
    (ihBody : LeakLock scope env fnLeak o₁ o₂ body) :
    LeakLock scope env fnLeak o₁ o₂ (.loop ty lo hi limit body) :=
  fun cells _ st₁ st₂ r₁ r₂ tr₁ tr₂ h rel typed₁ typed₂ calls callsLeak ev₁ ev₂ lk₁ lk₂ => by
    simp only [ctCheck] at h
    obtain ⟨llo, hllo, h1⟩ := bind_eq_ok' h
    obtain ⟨lhi, hlhi, h2⟩ := bind_eq_ok' h1
    split at h2
    · simp [refuse] at h2
    · rename_i hbounds
      have hll' : llo.isSecret = false ∧ lhi.isSecret = false := by
        cases a : llo.isSecret <;> cases b : lhi.isSecret <;> simp_all
      rcases hll' with ⟨hllo0, hlhi0⟩
      cases hbody : ctCheck scope (⟨.leaf false, false⟩ :: cells) false body with
      | error e =>
        cases e with
        | refuse _ => simp [hbody, unbind, bind, Except.bind] at h2
        | raise n s nd =>
          cases n <;> simp [hbody, unbind, bind, Except.bind] at h2
          try (simp only [refuse] at h2; cases h2)
      | ok o =>
        have hlo_eq := rel.atom_scalar (ty := ty) (width := .w64) hllo hllo0
        have hhi_eq := rel.atom_scalar (ty := ty) (width := .w64) hlhi hlhi0
        simp only [Exp.eval] at ev₁ ev₂
        simp only [Exp.leak] at lk₁ lk₂
        rw [hlo_eq, hhi_eq] at ev₁ lk₁
        cases hl : lo.evalScalar .w64 st₂.cells ty with
        | none => simp [hl] at ev₁
        | some l =>
          cases hh : hi.evalScalar .w64 st₂.cells ty with
          | none => simp [hl, hh] at ev₁
          | some hi_v =>
            rw [hl, hh] at ev₁ ev₂ lk₁ lk₂
            by_cases hlim : hi_v - l ≤ limit <;> simp only [hlim, ite_true, ite_false] at ev₁ ev₂ lk₁ lk₂
            · obtain ⟨lb₁, hlb₁, rfl⟩ := Option.map_eq_some_iff.mp lk₁
              obtain ⟨lb₂, hlb₂, rfl⟩ := Option.map_eq_some_iff.mp lk₂
              have tv₁ : ∀ x ∈ visitIterate
                  (fun i s => visits ⟨.w64, env o₁, o₁⟩ body (s.push (.scalar ty i)))
                  (fun i s => (body.eval ⟨.w64, env o₁, o₁⟩ (s.push (.scalar ty i))).map Outcome.pop)
                  (hi_v - l) l st₁.tick,
                  Typed ⟨.w64, env o₁, o₁⟩ x := fun x hx => by
                apply typed₁ x; dsimp only [visits]; simp only [hlo_eq, hhi_eq, hl, hh, hlim, ite_true]
                exact .tail _ hx
              have tv₂ : ∀ x ∈ visitIterate
                  (fun i s => visits ⟨.w64, env o₂, o₂⟩ body (s.push (.scalar ty i)))
                  (fun i s => (body.eval ⟨.w64, env o₂, o₂⟩ (s.push (.scalar ty i))).map Outcome.pop)
                  (hi_v - l) l st₂.tick,
                  Typed ⟨.w64, env o₂, o₂⟩ x := fun x hx => by
                apply typed₂ x; dsimp only [visits]; simp only [hl, hh, hlim, ite_true]
                exact .tail _ hx
              rw [iterateLeak_eq envOk ext agree ihBody
                (hi_v - l) l cells o st₁.tick st₂.tick r₁ r₂ lb₁ lb₂ hbody rel.tick tv₁ tv₂
                calls callsLeak ev₁ ev₂ hlb₁ hlb₂]
            · cases ev₁

mutual
/-- Every two runs of a `ctCheck`-accepted term under related stores and agreeing oracles emit
identical leakage traces. -/
private theorem exp_leak_eq {scope : Scope} {env : Oracle → Env}
    {fnLeak : Oracle → String → List Val → World → Option LeakTrace} {o₁ o₂ : Oracle}
    (envOk : EnvLabelled scope.labels env) (ext : ExternsNoninterfere .w64 scope.labels)
    (agree : OraclesAgree scope.labels o₁ o₂) :
    (e : Exp) → LeakLock scope env fnLeak o₁ o₂ e
  | .atom _ => const_leak_lock (fun _ _ _ => const_exp_leak_nil (.inl ⟨_, rfl⟩))
  | .checked .. => const_leak_lock (fun _ _ _ => const_exp_leak_nil (.inr (.inl ⟨_, _, _, _, rfl⟩)))
  | .un .. => const_leak_lock (fun _ _ _ => const_exp_leak_nil (.inr (.inr (.inl ⟨_, _, _, rfl⟩))))
  | .mk .. => const_leak_lock (fun _ _ _ => const_exp_leak_nil (.inr (.inr (.inr (.inl ⟨_, _, rfl⟩)))))
  | .ctor .. => const_leak_lock (fun _ _ _ => const_exp_leak_nil (.inr (.inr (.inr (.inr (.inl ⟨_, _, _, rfl⟩))))))
  | .brk => const_leak_lock (fun _ _ _ => const_exp_leak_nil (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))
  | .cont => const_leak_lock (fun _ _ _ => const_exp_leak_nil (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))
  | .ret _ => const_leak_lock (fun _ _ _ => const_exp_leak_nil (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨_, rfl⟩))))))))
  | .bin op ty lhs rhs => bin_leak_eq op ty lhs rhs
  | .read p => read_leak_eq p
  | .borrow .. | .borrow2 .. | .slice .. => fun _ _ _ _ _ _ _ _ h => by simp [ctCheck, refuse] at h
  | .len p => len_leak_eq p
  | .call callee sig args => call_leak_eq envOk ext agree callee sig args
  | .letIn _ bound body =>
    letIn_leak_eq envOk ext agree (exp_leak_eq envOk ext agree bound) (exp_leak_eq envOk ext agree body)
  | .assign _ rhs => assign_leak_eq envOk ext agree (exp_leak_eq envOk ext agree rhs)
  | .seq first second =>
    seq_leak_eq envOk ext agree (exp_leak_eq envOk ext agree first) (exp_leak_eq envOk ext agree second)
  | .ite _ t e => ite_leak_eq (exp_leak_eq envOk ext agree t) (exp_leak_eq envOk ext agree e)
  | .matchEnum _ arms => matchEnum_leak_eq (expList_leakArm_eq envOk ext agree arms)
  | .switch _ _ arms dflt =>
    switch_leak_eq (expList_leakArm_eq envOk ext agree arms) (exp_leak_eq envOk ext agree dflt)
  | .loop _ _ _ _ body => loop_leak_eq envOk ext agree (exp_leak_eq envOk ext agree body)

/-- Every two runs of an arm list accepted by `ctCheckArms` emit identical leakage traces. -/
private theorem expList_leakArm_eq {scope : Scope} {env : Oracle → Env}
    {fnLeak : Oracle → String → List Val → World → Option LeakTrace} {o₁ o₂ : Oracle}
    (envOk : EnvLabelled scope.labels env) (ext : ExternsNoninterfere .w64 scope.labels)
    (agree : OraclesAgree scope.labels o₁ o₂) :
    (arms : ExpList) → ArmsLeakLock scope env fnLeak o₁ o₂ arms
  | .nil, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ev₁, _, _, _ => by
    simp [ExpList.evalArm] at ev₁
  | .cons e es, 0, cells, _, st₁, st₂, r₁, r₂, tr₁, tr₂, h, rel, tv₁, tv₂, calls, callsLeak,
    ev₁, ev₂, lk₁, lk₂ => by
    simp only [ctCheckArms] at h
    obtain ⟨o, ho, _⟩ := bind_eq_ok' h
    exact exp_leak_eq envOk ext agree e cells o st₁ st₂ r₁ r₂ tr₁ tr₂ ho rel tv₁ tv₂
      (fun sym sig m => calls sym sig (List.mem_append_left _ m))
      (fun sym sig m => callsLeak sym sig (List.mem_append_left _ m))
      ev₁ ev₂ lk₁ lk₂
  | .cons _ es, k + 1, cells, _, st₁, st₂, r₁, r₂, tr₁, tr₂, h, rel, tv₁, tv₂, calls, callsLeak,
    ev₁, ev₂, lk₁, lk₂ => by
    simp only [ctCheckArms] at h
    obtain ⟨_, _, h⟩ := bind_eq_ok' h
    obtain ⟨os, hos, _⟩ := bind_eq_ok' h
    exact expList_leakArm_eq envOk ext agree es k cells os st₁ st₂ r₁ r₂ tr₁ tr₂ hos rel tv₁ tv₂
      (fun sym sig m => calls sym sig (List.mem_append_right _ m))
      (fun sym sig m => callsLeak sym sig (List.mem_append_right _ m))
      ev₁ ev₂ lk₁ lk₂
end

/-! ## Function-level constant-time soundness -/

private theorem forM_ok {α ε : Type} {f : α → Except ε Unit} :
    ∀ {xs : List α}, xs.forM f = .ok () → ∀ x ∈ xs, f x = .ok ()
  | [], _, _, hx => by simp at hx
  | _ :: _, h, x, hx => by
    obtain ⟨_, hu, h⟩ := bind_eq_ok h
    exact (List.mem_cons.mp hx).elim (· ▸ hu) (forM_ok h x)

private theorem mem_instantiations : ∀ (l : List Bool), l ∈ instantiations l.length
  | [] => by simp [instantiations]
  | b :: l => by
    simp only [instantiations, List.length_cons, List.mem_flatMap]
    exact ⟨l, mem_instantiations l, by cases b <;> simp⟩

private theorem ctFnAt_ok {labels : Callee → Option FnLabels} {f : Fn} {own : FnLabels}
    {inst : Nat → Bool} (h : ctFnAt labels f own inst = .ok ()) :
    own.paramTreesList.length = f.sig.params.length ∧
      slicesFit own.slices f.sig.params = true ∧
      ∃ out,
        ctCheck ⟨labels, own.resTree.at inst⟩
          (LabelCheck.entryCells f.sig.params (own.paramTreesList.map (·.at inst))) false f.body = .ok out := by
  dsimp only [ctFnAt] at h; repeat' split at h <;> try (cases h; done)
  obtain ⟨out, ho, h⟩ := bind_eq_ok h
  split at h <;> first | (cases h; done) | exact ⟨by simp_all, by simp_all, out, ho⟩

/-- **Core's constant-time check is sound**: any function accepted by `ctFnOk` (together with
Core's type and borrow checks) emits identical leakage traces (`Fn.leak`) on any two
secret-equivalent inputs, at every instantiation of its label variables. -/
public theorem ctCheck_sound (labels : Callee → Option FnLabels) (env : Oracle → Env)
    (fnLeak : Oracle → String → List Val → World → Option LeakTrace)
    (f : Fn) (own : FnLabels) (prem : CtPremises labels env fnLeak f own)
    (inst : Nat → Bool) :
    CtNoninterferes labels f.sig.params (own.at inst)
      (fun o => f.meaning ⟨.w64, env o, o⟩)
      (fun o => f.leak ⟨⟨.w64, env o, o⟩, labels, fnLeak o⟩) := by
  have ok := prem.ctOk; dsimp only [ctFnOk] at ok
  split at ok
  · cases ok
  rename_i closed
  have hat :=
    forM_ok ok ((List.range own.vars).map inst)
      (by simpa using mem_instantiations ((List.range own.vars).map inst))
  rw [FnLabels.at_congr (j := fun v => ((List.range own.vars).map inst).getD v false)
      (by simpa using closed) (fun v hv => by simp [hv])]
  obtain ⟨plen, hslices, out, hbody⟩ := ctFnAt_ok hat
  generalize (fun v => ((List.range own.vars).map inst).getD v false) = inst' at hbody ⊢
  intro o₁ o₂ args₁ args₂ w₁ w₂ r₁ r₂ tr₁ tr₂ agree trace pub shape fit₁ fit₂ m₁ m₂ lk₁ lk₂
  have free₁ : ∀ v ∈ args₁, refFree v = true := fit₁.mem fun _ _ fits => fits.refFree
  have free₂ : ∀ v ∈ args₂, refFree v = true := fit₂.mem fun _ _ fits => fits.refFree
  simp only [Fn.meaning] at m₁ m₂
  simp only [Fn.leak] at lk₁ lk₂
  cases he₁ : Core.entryCells f.sig.params args₁ 0 with
  | none => simp [he₁] at lk₁
  | some e₁ =>
    cases he₂ : Core.entryCells f.sig.params args₂ 0 with
    | none => simp [he₂] at lk₂
    | some e₂ =>
      simp only [he₁] at m₁ lk₁
      simp only [he₂] at m₂ lk₂
      cases hx₁ : f.body.eval ⟨.w64, env o₁, o₁⟩ ⟨e₁.params.reverse ++ e₁.targets.reverse, w₁, 0⟩ with
      | none => simp [hx₁] at lk₁
      | some x₁ =>
        cases hx₂ : f.body.eval ⟨.w64, env o₂, o₂⟩ ⟨e₂.params.reverse ++ e₂.targets.reverse, w₂, 0⟩ with
        | none => simp [hx₂] at lk₂
        | some x₂ =>
          simp only [hx₁] at lk₁
          simp only [hx₂] at lk₂
          cases htr₁ : f.body.leak ⟨⟨.w64, env o₁, o₁⟩, labels, fnLeak o₁⟩
              ⟨e₁.params.reverse ++ e₁.targets.reverse, w₁, 0⟩ with
          | none => simp [htr₁] at lk₁
          | some tr₁' =>
            cases htr₂ : f.body.leak ⟨⟨.w64, env o₂, o₂⟩, labels, fnLeak o₂⟩
                ⟨e₂.params.reverse ++ e₂.targets.reverse, w₂, 0⟩ with
            | none => simp [htr₂] at lk₂
            | some tr₂' =>
              simp only [htr₁] at lk₁
              simp only [htr₂] at lk₂
              have htr₁_eq : tr₁ = tr₁' := by split at lk₁ <;> cases lk₁; rfl
              have htr₂_eq : tr₂ = tr₂' := by split at lk₂ <;> cases lk₂; rfl
              subst htr₁_eq htr₂_eq
              have fnTyped (o : Oracle) {args w e} (fit : Each PassedFits f.sig.params args)
                (he : Core.entryCells f.sig.params args 0 = some e) :
                ∀ x ∈ Borrow.NoAlias.visits ⟨.w64, env o, o⟩ f.body
                    ⟨e.params.reverse ++ e.targets.reverse, w, 0⟩,
                  TypeSound.Typed ⟨.w64, env o, o⟩ x := by
                simpa only [Borrow.NoAlias.fnVisits, he] using
                  TypeSound.fn_typed (ctx := ⟨.w64, env o, o⟩)
                    ⟨prem.checked, prem.borrowed, fun sym sig m => prem.fits sym sig m o,
                      fun sym _ => prem.envOk.refFree sym o⟩
                    (world := w) fit
              have len : (own.paramTreesList.map (·.at inst')).length = f.sig.params.length := by
                simpa using plen
              have srel := start_rel len pub (ShapeAgree.congr (slicesFit_iff hslices) shape)
                free₁ free₂ he₁ he₂ trace
              exact exp_leak_eq prem.envOk (externs_noninterfere .w64 labels) agree f.body
                (LabelCheck.entryCells f.sig.params (own.paramTreesList.map (·.at inst'))) out _ _ x₁ x₂
                tr₁ tr₂ hbody srel (fnTyped o₁ fit₁ he₁) (fnTyped o₂ fit₂ he₂)
                (fun sym sig member own' inst'' hown => prem.callees sym sig member own' hown inst'')
                (fun sym sig member own' inst'' hown => prem.calleesLeak sym sig member own' hown inst'')
                hx₁ hx₂ htr₁ htr₂

end Millipede.CtSound

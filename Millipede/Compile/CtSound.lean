module

public import Millipede.Compile.LabelCheck
public import Millipede.Compile.LabelSoundLock
public import Millipede.Compile.LabelSoundFn
public import Millipede.Core.Leakage

/-!
# Soundness of Core's constant-time check

`ctCheck_sound` proves that any Core function accepted by `LabelCheck.ctCheck` together with
Core's type and borrow checks produces identical constant-time leakage traces (`Fn.leak`) on any
two secret-equivalent inputs, modulo `declassify` and extern labels.

The proof first shows that `ctCheck` is strictly stronger than `LabelCheck.check`
(`ctCheck_implies_check`) and never allows an early exit under a public program counter
(`ctCheck_exit_false`). This lets every expression reuse `LabelSound.lock` to maintain `Rel`
between the two runs' stores and worlds, while `exp_leak_eq` proves by structural induction that
the leakage traces emitted by `Exp.leak` are identical.
-/

namespace Millipede.CtSound

open Millipede.Core
open Millipede.Core.Noninterference
open Millipede.Core.Leakage
open Millipede.LabelCheck
open Millipede.LabelSound
open Millipede.Borrow.NoAlias (bind_eq_ok refFree Visit visits visitArm visitIterate mapM_getElem?
  passArgs_getElem? callExtern_refFree)
open Millipede.TypeSound (Each PassedFits MeaningFits Typed)

/-! ## Constant-time function check and noninterference -/

/-- Constant-time function check at one instantiation `inst` of its label variables. -/
@[expose]
public def ctFnAt (labels : Callee → Option FnLabels) (f : Fn) (own : FnLabels)
    (inst : Nat → Bool) : Result Unit := do
  let params := own.paramTreesList.map (·.at inst)
  let result := own.resTree.at inst
  if
      own.params.length != f.sig.params.length ||
        own.paramTreesList.length != f.sig.params.length then
    refuse "the labels do not fit the parameters"
  else if
    own.finals != exclusiveLabels f.sig.params own.params ||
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

/-- Constant-time function check across every instantiation of its label variables. -/
@[expose]
public def ctFnOk (labels : Callee → Option FnLabels) (f : Fn) (own : FnLabels) : Result Unit := do
  if !own.closed then
    refuse "the labels name a label variable the function does not have"
  else
    (instantiations own.vars).forM fun inst => ctFnAt labels f own (fun v => inst.getD v false)

/-- Constant-time leakage noninterference ensuring two terminating runs on secret-equivalent
arguments and worlds emit identical leakage traces. This is a `Prop`. -/
@[expose]
public def CtNoninterferes (labels : Callee → Option FnLabels) (params : List Ty) (own : CallLabels)
    (meaning : Oracle → FnMeaning) (leak : Oracle → List Val → World → Option LeakTrace)
    (width : Width := .w64) : Prop :=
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
      leak o₁ args₁ w₁ = some tr₁ → leak o₂ args₂ w₂ = some tr₂ → tr₁ = tr₂

/-- What the constant-time soundness theorem assumes of a function and its callees. This is
proof-only evidence. -/
public structure CtPremises (labels : Callee → Option FnLabels) (env : Oracle → Env)
    (fnLeak : Oracle → String → List Val → World → Option LeakTrace) (f : Fn) (own : FnLabels) :
    Prop where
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
              CtNoninterferes labels sig.params (own'.at inst) (fun o => env o sym)
                (fun o => fnLeak o sym)
  /-- each function it calls gives back what fits the call site's signature -/
  fits : ∀ sym sig, (sym, sig) ∈ Lower.callSites f.body → ∀ o, MeaningFits sig (env o sym)

/-! ## Relation between `ctCheck` and `check` -/

/-- A successful `unbind` comes from a successful inner result. -/
private theorem unbind_ok {α : Type} {r : Result α} {a : α} (h : unbind r = .ok a) : r = .ok a := by
  unfold unbind at h
  split at h <;> simp_all [refuse]

/-- Monadic `Result` bind unpacks `.ok` into an intermediate value. -/
private theorem bind_eq_ok' {α β : Type} {x : Result α} {f : α → Result β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b :=
  bind_eq_ok h

/-- A `raise` error after `unbind` comes from a shifted `raise` error before `unbind`. -/
private theorem unbind_raise {α : Type} {r : Result α} {idx : Nat} {sel : List Nat}
    {need : LabelTree} (h : unbind r = .error (.raise idx sel need)) :
    r = .error (.raise (idx + 1) sel need) := by
  unfold unbind at h
  cases r with
  | ok _ => cases h
  | error e =>
    cases e with
    | refuse _ => cases h
    | raise n s nd => cases n <;> simp_all [refuse]

/-- An error from monadic `Result` bind originates in either the left or the right computation. -/
private theorem bind_eq_error {α β : Type} {x : Result α} {f : α → Result β} {err : Fail}
    (h : (x >>= f) = .error err) : x = .error err ∨ ∃ a, x = .ok a ∧ f a = .error err := by
  cases x with
  | error e =>
    simp [bind, Except.bind] at h
    cases h
    exact .inl rfl
  | ok a => exact .inr ⟨a, rfl, h⟩

/-- Agreement between `ctCheck` and `check` ensuring every `.ok` or `.raise` produced by `x` is
also produced by `y`. This is a `Prop`. -/
private abbrev CheckAgree {α : Type} (x y : Result α) : Prop :=
  (∀ a, x = .ok a → y = .ok a) ∧
    (∀ idx sel need, x = .error (.raise idx sel need) → y = .error (.raise idx sel need))

/-- `CheckAgree` is reflexive. -/
private theorem CheckAgree.refl {α : Type} (x : Result α) : CheckAgree x x :=
  ⟨fun _ h => h, fun _ _ _ h => h⟩

/-- `CheckAgree` is preserved by monadic bind. -/
private theorem Result.agree_bind {α β : Type} {x y : Result α} {f g : α → Result β}
    (hxy : CheckAgree x y) (hfg : ∀ a, CheckAgree (f a) (g a)) :
    CheckAgree (x >>= f) (y >>= g) := by
  constructor
  · intro b hb
    obtain ⟨a, ha, hfa⟩ := bind_eq_ok' hb
    rw [hxy.1 a ha]
    exact (hfg a).1 b hfa
  · intro idx sel need hi
    rcases bind_eq_error hi with hx | ⟨a, ha, hfa⟩
    · rw [hxy.2 idx sel need hx]
      rfl
    · rw [hxy.1 a ha]
      exact (hfg a).2 idx sel need hfa

/-- `CheckAgree` is preserved by `unbind`. -/
private theorem Result.agree_unbind {α : Type} {x y : Result α} (hxy : CheckAgree x y) :
    CheckAgree (unbind x) (unbind y) := by
  constructor
  · intro a ha
    simp only [unbind, hxy.1 a (unbind_ok ha)]
  · intro idx sel need hi
    simp only [unbind, hxy.2 (idx + 1) sel need (unbind_raise hi)]

/-- `CheckAgree` is preserved by `retryBody`. -/
private theorem retryBody_agree {f g : LabelTree → Result Out} (hfg : ∀ t, CheckAgree (f t) (g t)) :
    ∀ n t, CheckAgree (retryBody f n t) (retryBody g n t)
  | 0, t => Result.agree_unbind (hfg t)
  | n + 1, t => by
    constructor
    · intro o h
      simp only [retryBody] at h ⊢
      cases hf : f t with
      | ok o' =>
        rw [hf] at h
        rw [(hfg t).1 o' hf]
        exact h
      | error e =>
        cases e with
        | refuse _ =>
          rw [hf] at h
          cases h
        | raise idx sel need =>
          cases idx with
          | zero =>
            rw [hf] at h
            rw [(hfg t).2 0 sel need hf]
            simp only at h ⊢
            split at h
            · simp [refuse] at h
            · exact (retryBody_agree hfg n _).1 _ h
          | succ m =>
            rw [hf] at h
            simp only at h
            cases h
    · intro idx sel need h
      simp only [retryBody] at h ⊢
      cases hf : f t with
      | ok o =>
        rw [hf] at h
        simp [unbind] at h
      | error e =>
        cases e with
        | refuse _ =>
          rw [hf] at h
          simp only at h
          cases h
        | raise ridx rsel rneed =>
          cases ridx with
          | zero =>
            rw [hf] at h
            rw [(hfg t).2 0 rsel rneed hf]
            simp only at h ⊢
            split at h
            · simp [refuse] at h
            · exact (retryBody_agree hfg n _).2 _ _ _ h
          | succ m =>
            rw [hf] at h
            simp only at h
            rw [(hfg t).2 (m + 1) rsel rneed hf]
            exact h

/-- `atomLabel` never emits a `raise` error. -/
private theorem atomLabel_ne_raise {cells : List Cell} {a : Atom} {idx : Nat} {sel : List Nat}
    {need : LabelTree} : atomLabel cells a ≠ .error (.raise idx sel need) := by
  cases a with
  | var i =>
    simp only [atomLabel]
    cases cells[i]? with
    | none => simp [refuse]
    | some c => cases hcr : c.ref <;> simp [hcr, refuse]
  | lit _ _
  | unit => simp [atomLabel]

/-- Monadic `Result` bind avoids `.error err` when neither the left nor right computation can
produce it. -/
private theorem bind_ne_error {α β : Type} {x : Result α} {f : α → Result β} {err : Fail}
    (hx : x ≠ .error err) (hf : ∀ a, f a ≠ .error err) : (x >>= f) ≠ .error err := by
  intro h
  rcases bind_eq_error h with hx' | ⟨a, _, hf'⟩
  · exact hx hx'
  · exact hf a hf'

/-- `placeLabel` never emits a `raise` error. -/
private theorem placeLabel_ne_raise {cells : List Cell} :
    ∀ {p : Place} {idx : Nat} {sel : List Nat} {need : LabelTree},
      placeLabel cells p ≠ .error (.raise idx sel need)
  | .var i, _, _, _ => by
    simp only [placeLabel]
    cases cells[i]? with
    | none => simp [refuse]
    | some c => cases hcr : c.ref <;> simp [hcr, refuse]
  | .field b _, _, _, _ =>
    bind_ne_error (placeLabel_ne_raise (cells := cells) (p := b)) fun _ => by
      simp [pure, Except.pure]
  | .deref (.var i), _, _, _ => by
    simp only [placeLabel, refLabel]
    cases cells[i]? with
    | none => simp [refuse, bind, Except.bind]
    | some c => cases hcr : c.ref <;> simp [hcr, refuse, bind, Except.bind, pure, Except.pure]
  | .deref (.field _ _), _, _, _ | .deref (.index _ _), _, _, _ | .deref (.deref _), _, _, _ => by
    simp [placeLabel, refuse]
  | .index b a, idx, sel, need => by
    simp only [placeLabel]
    refine bind_ne_error atomLabel_ne_raise fun li => ?_
    cases b with
    | var i =>
      simp only [bind, Except.bind]
      cases hc : cells[i]? with
      | none => simp [hc, viewLabel, refuse]
      | some c => cases hcl : c.label <;> simp [hc, hcl, viewLabel, refuse, pure, Except.pure]
    | field b k =>
      exact
        bind_ne_error (placeLabel_ne_raise (cells := cells) (p := .field b k)) fun v => by
          cases v.tree <;> simp [pure, Except.pure, refuse]
    | index b j =>
      exact
        bind_ne_error (placeLabel_ne_raise (cells := cells) (p := .index b j)) fun v => by
          cases v.tree <;> simp [pure, Except.pure, refuse]
    | deref b =>
      exact
        bind_ne_error (placeLabel_ne_raise (cells := cells) (p := .deref b)) fun v => by
          cases v.tree <;> simp [pure, Except.pure, refuse]

/-- Shared checking environment for `ctCheck` vs `check` agreement lemmas. This is data. -/
private structure CheckSite where
  /-- the function label scope -/
  scope : Scope
  /-- the active cell labels, innermost first -/
  cells : List Cell
  /-- the current program counter secrecy flag -/
  pc : Bool

/-- Components of a `Core.Exp.loop` expression. This is data. -/
private structure LoopParts where
  /-- the loop index scalar type -/
  ty : Scalar
  /-- the inclusive lower bound atom -/
  lo : Atom
  /-- the exclusive upper bound atom -/
  hi : Atom
  /-- the static iteration cap -/
  limit : Nat
  /-- the loop body -/
  body : Exp

/-- `ctCheck` agrees with `check` on binary expressions. -/
private theorem ctCheck_bin_agree (s : CheckSite) (op : BinOp) (ty : Scalar) (a b : Atom) :
    CheckAgree (ctCheck s.scope s.cells s.pc (.bin op ty a b))
      (check s.scope s.cells s.pc (.bin op ty a b)) := by
  constructor
  · intro _ h
    simp only [ctCheck] at h
    obtain ⟨la, hla, h⟩ := bind_eq_ok' h
    obtain ⟨lb, hlb, h⟩ := bind_eq_ok' h
    split at h <;> simp_all [check, refuse, bind, Except.bind]
  · intro _ _ _ h
    simp only [ctCheck] at h
    rcases bind_eq_error h with ha | ⟨la, hla, h⟩
    · simp [check, ha, bind, Except.bind]
    · rcases bind_eq_error h with hb | ⟨lb, hlb, h⟩
      · simp [check, hla, hb, bind, Except.bind]
      · split at h <;> simp_all [refuse, pure, Except.pure]

/-- `ctCheck` agrees with `check` on place reads. -/
private theorem ctCheck_read_agree (s : CheckSite) (p : Place) :
    CheckAgree (ctCheck s.scope s.cells s.pc (.read p)) (check s.scope s.cells s.pc (.read p)) := by
  constructor
  · intro _ h
    simp only [ctCheck] at h
    obtain ⟨l, hl, h⟩ := bind_eq_ok' h
    split at h
    · simp [refuse] at h
    · rename_i hidx
      have hidx' : l.index = false := by simp_all
      simpa [check, hl, hidx', LabelTree.raise_false, bind, Except.bind, pure, Except.pure] using h
  · intro _ _ _ h
    simp only [ctCheck] at h
    rcases bind_eq_error h with hp | ⟨l, hl, h⟩
    · simp [check, hp, bind, Except.bind]
    · split at h <;> simp_all [refuse, pure, Except.pure]

/-- `ctCheck` agrees with `check` on length queries. -/
private theorem ctCheck_len_agree (s : CheckSite) (p : Place) :
    CheckAgree (ctCheck s.scope s.cells s.pc (.len p)) (check s.scope s.cells s.pc (.len p)) := by
  constructor
  · intro _ h
    simp only [ctCheck] at h
    obtain ⟨l, hl, h⟩ := bind_eq_ok' h
    split at h
    · simp [refuse] at h
    · obtain ⟨ll, hll, h⟩ := bind_eq_ok' h
      simpa [check, hll, bind, Except.bind] using h
  · intro _ _ _ h
    simp only [ctCheck] at h
    rcases bind_eq_error h with hp | ⟨l, hl, h⟩
    · exact absurd hp placeLabel_ne_raise
    · split at h
      · simp [refuse] at h
      · rcases bind_eq_error h with hll | ⟨ll, hll, h⟩
        · simp [check, hll, bind, Except.bind]
        · simp [pure, Except.pure] at h

/-- `CheckAgree` is preserved by the reference-binding raise remapping in `letIn`. -/
private theorem ctCheck_letIn_ref_agree (x y : Result Out) (direct : Option (Nat × List Nat)) :
    CheckAgree x y →
      CheckAgree
        (match x, direct with
        | .error (.raise 0 innerSel need), some (idx, sel) =>
          .error (.raise idx (sel ++ innerSel) need)
        | r, _ => unbind r)
        (match y, direct with
        | .error (.raise 0 innerSel need), some (idx, sel) =>
          .error (.raise idx (sel ++ innerSel) need)
        | r, _ => unbind r) := by
  intro hxy
  cases direct with
  | none => simpa using Result.agree_unbind hxy
  | some p =>
    rcases p with ⟨idx, sel⟩
    constructor
    · intro out h
      cases hx : x with
      | ok o =>
        rw [hx] at h
        have hy := hxy.1 o hx
        rw [hy]
        exact h
      | error e =>
        cases e with
        | refuse _ =>
          rw [hx] at h
          cases h
        | raise n innerSel need =>
          cases n with
          | zero =>
            rw [hx] at h
            cases h
          | succ m =>
            rw [hx] at h
            simp [unbind] at h
    · intro ridx rsel rneed h
      cases hx : x with
      | ok _ =>
        rw [hx] at h
        cases h
      | error e =>
        cases e with
        | refuse _ =>
          rw [hx] at h
          cases h
        | raise n innerSel need =>
          cases n with
          | zero =>
            rw [hx] at h
            cases h
            have hy := hxy.2 0 _ _ hx
            rw [hy]
            rfl
          | succ m =>
            rw [hx] at h
            simp [unbind] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            have hy := hxy.2 (m + 1) _ _ hx
            rw [hy]
            rfl

/-- `ctCheck` agrees with `check` on place assignments. -/
private theorem ctCheck_assign_agree (s : CheckSite) {p : Place} {rhs : Exp}
    (ihRhs : CheckAgree (ctCheck s.scope s.cells s.pc rhs) (check s.scope s.cells s.pc rhs)) :
    CheckAgree (ctCheck s.scope s.cells s.pc (.assign p rhs))
      (check s.scope s.cells s.pc (.assign p rhs)) := by
  simp only [ctCheck, check]
  apply Result.agree_bind ihRhs
  intro r
  apply Result.agree_bind (CheckAgree.refl _)
  intro l
  constructor <;> intro _
  · intro h
    split at h <;> try simp [refuse] at h
    rename_i hidx
    have hidx' : l.index = false := by simp_all
    simpa [hidx', LabelTree.raise_false, refuse] using h
  · intro sel need h
    split at h <;> try simp [refuse] at h
    rename_i hidx
    have hidx' : l.index = false := by simp_all
    simpa [hidx', LabelTree.raise_false, refuse] using h

/-- `ctCheck` agrees with `check` on conditionals. -/
private theorem ctCheck_ite_agree (s : CheckSite) {c : Atom} {t e : Exp}
    (ihT : CheckAgree (ctCheck s.scope s.cells s.pc t) (check s.scope s.cells s.pc t))
    (ihE : CheckAgree (ctCheck s.scope s.cells s.pc e) (check s.scope s.cells s.pc e)) :
    CheckAgree (ctCheck s.scope s.cells s.pc (.ite c t e))
      (check s.scope s.cells s.pc (.ite c t e)) := by
  simp only [ctCheck, check]
  apply Result.agree_bind (CheckAgree.refl _)
  intro lc
  constructor <;> intro _
  · intro h
    split at h
    · simp [refuse] at h
    · rename_i hcf
      have hlc' : lc.isSecret = false := by simp_all
      simp only [hlc', Bool.or_false, LabelTree.raise_false]
      exact (Result.agree_bind ihT fun _ => Result.agree_bind ihE fun _ => CheckAgree.refl _).1 _ h
  · intro sel need h
    split at h
    · simp [refuse] at h
    · rename_i hcf
      have hlc' : lc.isSecret = false := by simp_all
      simp only [hlc', Bool.or_false, LabelTree.raise_false]
      exact
        (Result.agree_bind ihT fun _ => Result.agree_bind ihE fun _ => CheckAgree.refl _).2 _ sel
          need h

/-- `ctCheck` agrees with `check` on enum matches. -/
private theorem ctCheck_matchEnum_agree (s : CheckSite) {p : Place} {arms : ExpList}
    (ihArms :
      CheckAgree (ctCheckArms s.scope (⟨.leaf s.pc, false⟩ :: s.cells) s.pc arms)
        (checkArms s.scope (⟨.leaf s.pc, false⟩ :: s.cells) s.pc arms)) :
    CheckAgree (ctCheck s.scope s.cells s.pc (.matchEnum p arms))
      (check s.scope s.cells s.pc (.matchEnum p arms)) := by
  simp only [ctCheck, check]
  apply Result.agree_bind (CheckAgree.refl _)
  intro l
  have ih := Result.agree_unbind ihArms
  constructor <;> intro _
  · intro h
    split at h <;> try simp [refuse] at h
    rename_i hri
    have hl' : l.tree.isSecret = false ∧ l.index = false := by
      cases a : l.tree.isSecret <;> cases b : l.index <;> simp_all
    simp only [hl'.1, hl'.2, Bool.or_false]
    cases hu : unbind (ctCheckArms s.scope (⟨.leaf s.pc, false⟩ :: s.cells) s.pc arms) with
    | ok a =>
      rw [hu] at h
      rw [ih.1 a hu]
      simp only [Functor.map, Except.map] at h ⊢
      cases h
      cases s.pc <;> cases ht : a.tree <;>
        simp [ht, Out.at, Functor.map, Except.map, LabelTree.raise]
    | error e =>
      cases e with
      | refuse _ =>
        rw [hu] at h
        cases h
      | raise _ _ _ =>
        rw [hu] at h
        cases h
  · intro sel need h
    split at h <;> try simp [refuse] at h
    rename_i hri
    have hl' : l.tree.isSecret = false ∧ l.index = false := by
      cases a : l.tree.isSecret <;> cases b : l.index <;> simp_all
    simp only [hl'.1, hl'.2, Bool.or_false]
    cases hu : unbind (ctCheckArms s.scope (⟨.leaf s.pc, false⟩ :: s.cells) s.pc arms) with
    | ok a =>
      rw [hu] at h
      cases h
    | error e =>
      cases e with
      | refuse _ =>
        rw [hu] at h
        cases h
      | raise idx' s' nd' =>
        rw [hu] at h
        rw [ih.2 idx' s' nd' hu]
        simpa [Functor.map, Except.map] using h

/-- `ctCheck` agrees with `check` on switches. -/
private theorem ctCheck_switch_agree (s : CheckSite) (sw : TypeSound.SwitchExpr)
    (ihArms :
      CheckAgree (ctCheckArms s.scope s.cells s.pc sw.arms)
        (checkArms s.scope s.cells s.pc sw.arms))
    (ihDflt :
      CheckAgree (ctCheck s.scope s.cells s.pc sw.dflt) (check s.scope s.cells s.pc sw.dflt)) :
    CheckAgree (ctCheck s.scope s.cells s.pc (.switch sw.head.scrut sw.head.cases sw.arms sw.dflt))
      (check s.scope s.cells s.pc (.switch sw.head.scrut sw.head.cases sw.arms sw.dflt)) := by
  simp only [ctCheck, check]
  apply Result.agree_bind (CheckAgree.refl _)
  intro la
  constructor <;> intro _
  · intro h
    split at h
    · simp [refuse] at h
    · rename_i haf
      have hla' : la.isSecret = false := by simp_all
      simp only [hla', Bool.or_false, LabelTree.raise_false]
      exact
        (Result.agree_bind ihArms fun _ => Result.agree_bind ihDflt fun _ => CheckAgree.refl _).1 _
          h
  · intro sel need h
    split at h
    · simp [refuse] at h
    · rename_i haf
      have hla' : la.isSecret = false := by simp_all
      simp only [hla', Bool.or_false, LabelTree.raise_false]
      exact
        (Result.agree_bind ihArms fun _ => Result.agree_bind ihDflt fun _ => CheckAgree.refl _).2 _
          sel need h

/-- `ctCheck` agrees with `check` on loops. -/
private theorem ctCheck_loop_agree (s : CheckSite) (lp : LoopParts)
    (ihBodyPc :
      CheckAgree (ctCheck s.scope (⟨.leaf s.pc, false⟩ :: s.cells) s.pc lp.body)
        (check s.scope (⟨.leaf s.pc, false⟩ :: s.cells) s.pc lp.body))
    (ihBodyTrue :
      CheckAgree (ctCheck s.scope (⟨.leaf true, false⟩ :: s.cells) true lp.body)
        (check s.scope (⟨.leaf true, false⟩ :: s.cells) true lp.body)) :
    CheckAgree (ctCheck s.scope s.cells s.pc (.loop lp.ty lp.lo lp.hi lp.limit lp.body))
      (check s.scope s.cells s.pc (.loop lp.ty lp.lo lp.hi lp.limit lp.body)) := by
  simp only [ctCheck, check]
  apply Result.agree_bind (CheckAgree.refl _)
  intro llo
  apply Result.agree_bind (CheckAgree.refl _)
  intro lhi
  constructor <;> intro _
  · intro h
    split at h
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
  · intro sel need h
    split at h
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
/-- `ctCheck` agrees with `check` on every expression. -/
private theorem ctCheck_ok_and_raise (scope : Scope) :
    ∀ (cells : List Cell) (pc : Bool) (e : Exp),
      CheckAgree (ctCheck scope cells pc e) (check scope cells pc e)
  | _, _, .atom _ | _, _, .checked .. | _, _, .un .. | _, _, .mk _ _ | _, _, .ctor _ _ _ | _, _,
    .call .. | _, _, .brk | _, _, .cont | _, _, .ret _ => CheckAgree.refl _
  | cells, pc, .bin op ty a b => ctCheck_bin_agree ⟨scope, cells, pc⟩ op ty a b
  | cells, pc, .read p => ctCheck_read_agree ⟨scope, cells, pc⟩ p
  | _, _, .borrow .. | _, _, .borrow2 .. | _, _, .slice .. =>
    ⟨fun _ h => by simp [ctCheck, refuse] at h, fun _ _ _ h => by simp [ctCheck, refuse] at h⟩
  | cells, pc, .len p => ctCheck_len_agree ⟨scope, cells, pc⟩ p
  | cells, pc, .letIn ty bound body => by
    simp only [ctCheck, check]
    split
    · apply Result.agree_bind (CheckAgree.refl _)
      intro ⟨cell, direct⟩
      dsimp only
      exact ctCheck_letIn_ref_agree _ _ direct (ctCheck_ok_and_raise scope (cell :: cells) pc body)
    · apply Result.agree_bind (ctCheck_ok_and_raise scope cells pc bound)
      intro b
      exact
        Result.agree_bind
          (retryBody_agree
            (fun t => ctCheck_ok_and_raise scope (⟨t, false⟩ :: cells) (pc || b.exit) body)
            (tyLeafCount ty + 1) b.tree)
          (fun _ => CheckAgree.refl _)
  | cells, pc, .assign p rhs =>
    ctCheck_assign_agree ⟨scope, cells, pc⟩ (ctCheck_ok_and_raise scope cells pc rhs)
  | cells, pc, .seq first second => by
    simp only [ctCheck, check]
    apply Result.agree_bind (ctCheck_ok_and_raise scope cells pc first)
    intro a
    exact
      Result.agree_bind (ctCheck_ok_and_raise scope cells (pc || a.exit) second) fun _ =>
        CheckAgree.refl _
  | cells, pc, .ite c t e =>
    ctCheck_ite_agree ⟨scope, cells, pc⟩ (ctCheck_ok_and_raise scope cells pc t)
      (ctCheck_ok_and_raise scope cells pc e)
  | cells, pc, .matchEnum p arms =>
    ctCheck_matchEnum_agree ⟨scope, cells, pc⟩
      (ctCheckArms_ok_and_raise scope (⟨.leaf pc, false⟩ :: cells) pc arms)
  | cells, pc, .switch a cs arms dflt =>
    ctCheck_switch_agree ⟨scope, cells, pc⟩ ⟨⟨a, cs⟩, arms, dflt⟩
      (ctCheckArms_ok_and_raise scope cells pc arms) (ctCheck_ok_and_raise scope cells pc dflt)
  | cells, pc, .loop ty lo hi limit body =>
    ctCheck_loop_agree ⟨scope, cells, pc⟩ ⟨ty, lo, hi, limit, body⟩
      (ctCheck_ok_and_raise scope (⟨.leaf pc, false⟩ :: cells) pc body)
      (ctCheck_ok_and_raise scope (⟨.leaf true, false⟩ :: cells) true body)
/-- `ctCheckArms` agrees with `checkArms` on every arm list. -/
private theorem ctCheckArms_ok_and_raise (scope : Scope) :
    ∀ (cells : List Cell) (pc : Bool) (arms : ExpList),
      CheckAgree (ctCheckArms scope cells pc arms) (checkArms scope cells pc arms)
  | _, _, .nil => CheckAgree.refl _
  | cells, pc, .cons e es => by
    simp only [ctCheckArms, checkArms]
    apply Result.agree_bind (ctCheck_ok_and_raise scope cells pc e)
    intro _
    exact Result.agree_bind (ctCheckArms_ok_and_raise scope cells pc es) fun _ => CheckAgree.refl _
end

/-- Any term accepted by `ctCheck` is also accepted by `LabelCheck.check` with the same outcome. -/
public theorem ctCheck_implies_check {scope : Scope} {cells : List Cell} {pc : Bool} {e : Exp}
    {out : Out} (h : ctCheck scope cells pc e = .ok out) : check scope cells pc e = .ok out :=
  (ctCheck_ok_and_raise scope cells pc e).1 out h

/-- `retryBody` preserves `out.exit = false` when its body function does. -/
private theorem retryBody_exit_false {f : LabelTree → Result Out}
    (hf : ∀ t o, f t = .ok o → o.exit = false) : ∀ n t o, retryBody f n t = .ok o → o.exit = false
  | 0, t, o, h => hf t o (unbind_ok h)
  | n + 1, t, o, h => by
    simp only [retryBody] at h
    cases hf' : f t with
    | ok o' =>
      rw [hf'] at h
      cases unbind_ok h
      exact hf t o hf'
    | error e =>
      cases e with
      | refuse _ =>
        rw [hf'] at h
        cases h
      | raise idx sel need =>
        cases idx with
        | zero =>
          simp only [hf'] at h
          split at h
          · simp [refuse] at h
          · exact retryBody_exit_false hf n (t.raiseAt sel need) o h
        | succ m =>
          simp only [hf'] at h
          cases h

/-- Checking context for `ctCheck_*_exit_false` helpers. This is data. -/
private structure ExitSite where
  /-- the function label scope -/
  scope : Scope
  /-- the active cell labels, innermost first -/
  cells : List Cell
  /-- the checked expression outcome -/
  out : Out

/-- `ctCheck` under `pc = false` leaves `out.exit = false` for `letIn`. -/
private theorem ctCheck_letIn_exit_false {s : ExitSite} {ty : Ty} {bound body : Exp}
    (hbound : ∀ o, ctCheck s.scope s.cells false bound = .ok o → o.exit = false)
    (hbody : ∀ c o, ctCheck s.scope (c :: s.cells) false body = .ok o → o.exit = false)
    (h : ctCheck s.scope s.cells false (.letIn ty bound body) = .ok s.out) :
    s.out.exit = false := by
  rcases s with ⟨scope, cells, out⟩
  simp only [ctCheck] at h
  split at h
  · obtain ⟨cd, _, h⟩ := bind_eq_ok' h
    split at h
    · cases h
    · exact hbody cd.1 out (unbind_ok h)
  · obtain ⟨b, hb, h⟩ := bind_eq_ok' h
    have hbe := hbound b hb
    simp only [hbe, Bool.false_or] at h
    obtain ⟨o, ho, h⟩ := bind_eq_ok' h
    have hoe := retryBody_exit_false (fun t o' => hbody ⟨t, false⟩ o') _ _ _ ho
    cases h
    simp [hoe, Out.at]

/-- `ctCheck` under `pc = false` leaves `out.exit = false` for `assign`. -/
private theorem ctCheck_assign_exit_false {s : ExitSite} {p : Place} {rhs : Exp}
    (hrhs : ∀ o, ctCheck s.scope s.cells false rhs = .ok o → o.exit = false)
    (h : ctCheck s.scope s.cells false (.assign p rhs) = .ok s.out) : s.out.exit = false := by
  rcases s with ⟨scope, cells, out⟩
  simp only [ctCheck] at h
  obtain ⟨r, hr, h⟩ := bind_eq_ok' h
  obtain ⟨_, _, h⟩ := bind_eq_ok' h
  have hre := hrhs r hr
  split at h
  · simp [refuse] at h
  · split at h
    · split at h <;> cases h
    · simp_all [pure, Except.pure]
      subst h
      rfl

/-- `ctCheck` under `pc = false` leaves `out.exit = false` for `ite`. -/
private theorem ctCheck_ite_exit_false {s : ExitSite} {c : Atom} {t e : Exp}
    (ht : ∀ o, ctCheck s.scope s.cells false t = .ok o → o.exit = false)
    (he : ∀ o, ctCheck s.scope s.cells false e = .ok o → o.exit = false)
    (h : ctCheck s.scope s.cells false (.ite c t e) = .ok s.out) : s.out.exit = false := by
  rcases s with ⟨scope, cells, out⟩
  simp only [ctCheck] at h
  obtain ⟨_, _, h⟩ := bind_eq_ok' h
  split at h
  · simp [refuse] at h
  · obtain ⟨ot, hot, h⟩ := bind_eq_ok' h
    obtain ⟨oe, hoe, h⟩ := bind_eq_ok' h
    cases h
    simp [ht ot hot, he oe hoe, Out.at]

/-- `ctCheck` under `pc = false` leaves `out.exit = false` for `switch`. -/
private theorem ctCheck_switch_exit_false {s : ExitSite} {sw : TypeSound.SwitchExpr}
    (harms : ∀ o, ctCheckArms s.scope s.cells false sw.arms = .ok o → o.exit = false)
    (hdflt : ∀ o, ctCheck s.scope s.cells false sw.dflt = .ok o → o.exit = false)
    (h :
      ctCheck s.scope s.cells false (.switch sw.head.scrut sw.head.cases sw.arms sw.dflt) =
        .ok s.out) :
    s.out.exit = false := by
  rcases s with ⟨scope, cells, out⟩
  simp only [ctCheck] at h
  obtain ⟨_, _, h⟩ := bind_eq_ok' h
  split at h
  · simp [refuse] at h
  · obtain ⟨oa, hoa, h⟩ := bind_eq_ok' h
    obtain ⟨od, hod, h⟩ := bind_eq_ok' h
    cases h
    simp [harms oa hoa, hdflt od hod, Out.at]

/-- `ctCheck` under `pc = false` leaves `out.exit = false` for `matchEnum`. -/
private theorem ctCheck_matchEnum_exit_false {s : ExitSite} {p : Place} {arms : ExpList}
    (harms :
      ∀ o,
        ctCheckArms s.scope (⟨.leaf false, false⟩ :: s.cells) false arms = .ok o → o.exit = false)
    (h : ctCheck s.scope s.cells false (.matchEnum p arms) = .ok s.out) : s.out.exit = false := by
  rcases s with ⟨scope, cells, out⟩
  simp only [ctCheck] at h
  obtain ⟨_, _, h⟩ := bind_eq_ok' h
  split at h
  · simp [refuse] at h
  · obtain ⟨o, ho, h⟩ := bind_eq_ok' h
    have hoe := harms o (unbind_ok ho)
    cases h
    simp [hoe, Out.at]

/-- `ctCheck` under `pc = false` leaves `out.exit = false` for `loop`. -/
private theorem ctCheck_loop_exit_false {s : ExitSite} {lp : LoopParts}
    (hbody :
      ∀ o, ctCheck s.scope (⟨.leaf false, false⟩ :: s.cells) false lp.body = .ok o → o.exit = false)
    (h : ctCheck s.scope s.cells false (.loop lp.ty lp.lo lp.hi lp.limit lp.body) = .ok s.out) :
    s.out.exit = false := by
  rcases s with ⟨scope, cells, out⟩
  simp only [ctCheck] at h
  obtain ⟨_, _, h⟩ := bind_eq_ok' h
  obtain ⟨_, _, h⟩ := bind_eq_ok' h
  split at h
  · simp [refuse] at h
  · obtain ⟨o, ho, h⟩ := bind_eq_ok' h
    have hoe := hbody o (unbind_ok ho)
    simp only [hoe, Bool.false_and, Bool.false_eq_true, ite_false] at h
    cases h
    rfl

mutual
/-- Under a public program counter, `ctCheck` never allows an early exit. -/
public theorem ctCheck_exit_false (scope : Scope) :
    ∀ (cells : List Cell) (e : Exp) (out : Out),
      ctCheck scope cells false e = .ok out → out.exit = false
  | _, .atom _, _, h | _, .un _ _ _, _, h | _, .mk _ _, _, h | _, .ctor _ _ _, _, h | _, .call ..,
    _, h | _, .brk, _, h | _, .cont, _, h => by
    simp only [ctCheck] at h
    obtain ⟨_, _, h⟩ := bind_eq_ok' h
    cases h
    rfl
  | _, .bin .., _, h => by
    simp only [ctCheck] at h
    obtain ⟨_, _, h⟩ := bind_eq_ok' h
    obtain ⟨_, _, h⟩ := bind_eq_ok' h
    split at h <;> simp_all [refuse, pure, Except.pure]
    subst h
    rfl
  | _, .checked .., _, h => by
    simp only [ctCheck] at h
    obtain ⟨_, _, h⟩ := bind_eq_ok' h
    obtain ⟨_, _, h⟩ := bind_eq_ok' h
    cases h
    rfl
  | _, .read _, _, h | _, .ret _, _, h => by
    simp only [ctCheck] at h
    obtain ⟨_, _, h⟩ := bind_eq_ok' h
    split at h <;> simp_all [refuse, pure, Except.pure]
    subst h
    rfl
  | _, .borrow .., _, h | _, .borrow2 .., _, h | _, .slice .., _, h => by
    simp [ctCheck, refuse] at h
  | _, .len _, _, h => by
    simp only [ctCheck] at h
    obtain ⟨_, _, h⟩ := bind_eq_ok' h
    split at h
    · simp [refuse] at h
    · obtain ⟨_, _, h⟩ := bind_eq_ok' h
      cases h
      rfl
  | cells, .letIn _ bound body, out, h =>
    ctCheck_letIn_exit_false (s := ⟨scope, cells, out⟩) (ctCheck_exit_false scope cells bound)
      (fun c => ctCheck_exit_false scope (c :: cells) body) h
  | cells, .assign _ rhs, out, h =>
    ctCheck_assign_exit_false (s := ⟨scope, cells, out⟩) (ctCheck_exit_false scope cells rhs) h
  | cells, .seq first second, out, h => by
    simp only [ctCheck] at h
    obtain ⟨a, ha, h⟩ := bind_eq_ok' h
    have hae := ctCheck_exit_false scope cells first a ha
    simp only [hae, Bool.false_or] at h
    obtain ⟨b, hb, h⟩ := bind_eq_ok' h
    cases h
    simp [ctCheck_exit_false scope cells second b hb, Out.at]
  | cells, .ite _ t e, out, h =>
    ctCheck_ite_exit_false (s := ⟨scope, cells, out⟩) (ctCheck_exit_false scope cells t)
      (ctCheck_exit_false scope cells e) h
  | cells, .matchEnum _ arms, out, h =>
    ctCheck_matchEnum_exit_false (s := ⟨scope, cells, out⟩)
      (ctCheckArms_exit_false scope (⟨.leaf false, false⟩ :: cells) arms) h
  | cells, .switch a cs arms dflt, out, h =>
    ctCheck_switch_exit_false (s := ⟨scope, cells, out⟩) (sw := ⟨⟨a, cs⟩, arms, dflt⟩)
      (ctCheckArms_exit_false scope cells arms) (ctCheck_exit_false scope cells dflt) h
  | cells, .loop ty lo hi limit body, out, h =>
    ctCheck_loop_exit_false (s := ⟨scope, cells, out⟩) (lp := ⟨ty, lo, hi, limit, body⟩)
      (ctCheck_exit_false scope (⟨.leaf false, false⟩ :: cells) body) h
/-- Under a public program counter, `ctCheckArms` never allows an early exit. -/
public theorem ctCheckArms_exit_false (scope : Scope) :
    ∀ (cells : List Cell) (arms : ExpList) (out : Out),
      ctCheckArms scope cells false arms = .ok out → out.exit = false
  | _, .nil, _, h => by
    cases h
    rfl
  | cells, .cons e es, out, h => by
    simp only [ctCheckArms] at h
    obtain ⟨o, ho, h⟩ := bind_eq_ok' h
    obtain ⟨os, hos, h⟩ := bind_eq_ok' h
    cases h
    simp [ctCheck_exit_false scope cells e o ho, ctCheckArms_exit_false scope cells es os hos]
end

/-! ## Places, extern events, and reference bindings -/

/-- Evidence extracted from a public indexed non-variable base place. This is proof-only
evidence. -/
private structure IndexBaseView (cells : List Cell) (base : Place) (li : LabelTree)
    (view : PlaceLabel) : Prop where
  /-- the base place checks to `view` -/
  checked : placeLabel cells base = .ok view
  /-- the base place has public index secrecy -/
  baseIdx : view.index = false
  /-- the indexing atom has public label -/
  idxPub : li.isSecret = false

/-- Non-variable indexed base helper for `Place.leak_eq`. -/
private theorem Place.leak_index_nonvar_eq {cells : List Cell} {base : Place} {li : LabelTree}
    {l : PlaceLabel} (hidx : l.index = false)
    (hl :
      (do
          let view ← placeLabel cells base
          match view.tree with
          | .leaf _ =>
            pure { view with index := view.index || li.isSecret }
          | .node _ _ =>
            refuse "an array or slice cannot have a per-field struct label") =
        .ok l) :
    ∃ view, IndexBaseView cells base li view := by
  obtain ⟨view, hv, hl⟩ := bind_eq_ok' hl
  cases hvt : view.tree <;> rw [hvt] at hl
  · simp only [pure, Except.pure, Except.ok.injEq] at hl
    subst hl
    obtain ⟨hvi, hli'⟩ := Bool.or_eq_false_iff.mp hidx
    exact ⟨view, ⟨hv, hvi, hli'⟩⟩
  · simp [refuse] at hl

/-- When `placeLabel` accepts a place `p` with `l.index = false`, every array or slice index
inside `p` is public, so `Place.leak` emits the same index trace in two related stores. -/
private theorem Place.leak_eq {env : RelEnv} {st₁ st₂ : State} {width : Width}
    (rel : Rel env st₁ st₂) :
    ∀ (p : Place) (l : PlaceLabel),
      placeLabel env.cells p = .ok l → l.index = false → p.leak width st₁ = p.leak width st₂
  | .var _, _, _, _ => by simp [Place.leak, rel.length]
  | .field base _, l, hl, hidx => by
    simp only [placeLabel] at hl
    obtain ⟨lb, hlb, hl⟩ := bind_eq_ok' hl
    simp only [pure, Except.pure, Except.ok.injEq] at hl
    subst hl
    exact Place.leak_eq rel base lb hlb hidx
  | .deref (.var _), _, _, _ => by simp [Place.leak, rel.length]
  | .deref (.field _ _), _, hl, _ | .deref (.index _ _), _, hl, _ | .deref (.deref _), _, hl, _ =>
    by simp [placeLabel, refuse] at hl
  | .index base a, l, hl, hidx => by
    simp only [placeLabel] at hl
    obtain ⟨li, hli, hl⟩ := bind_eq_ok' hl
    have base_eq : base.leak width st₁ = base.leak width st₂ ∧ li.isSecret = false := by
      cases base with
      | var idx =>
        simp only at hl
        cases hc : env.cells[idx]? with
        | none => simp [hc, viewLabel, refuse, bind, Except.bind] at hl
        | some c =>
          simp only [hc, viewLabel, bind, Except.bind] at hl
          cases hcl : c.label with
          | node _ _ => simp [hcl, refuse] at hl
          | leaf secret =>
            simp only [hcl, pure, Except.pure, Except.ok.injEq] at hl
            subst hl
            exact ⟨by simp [Place.leak, rel.length], hidx⟩
      | field b k =>
        obtain ⟨view, bv⟩ := Place.leak_index_nonvar_eq hidx hl
        exact ⟨Place.leak_eq rel (.field b k) view bv.checked bv.baseIdx, bv.idxPub⟩
      | index b j =>
        obtain ⟨view, bv⟩ := Place.leak_index_nonvar_eq hidx hl
        exact ⟨Place.leak_eq rel (.index b j) view bv.checked bv.baseIdx, bv.idxPub⟩
      | deref b =>
        obtain ⟨view, bv⟩ := Place.leak_index_nonvar_eq hidx hl
        exact ⟨Place.leak_eq rel (.deref b) view bv.checked bv.baseIdx, bv.idxPub⟩
    obtain ⟨ih, hlis⟩ := base_eq
    have ha := rel.atom_scalar (q := ⟨width, a, li⟩) (ty := .usize) ⟨hli, hlis⟩
    simp only [Place.leak, ih, ha]
termination_by p => sizeOf p

/-- A public place with public indices resolves identically and reads equal values in two related
stores. -/
private theorem place_eq_ct {env : RelEnv} {st₁ st₂ : State} {pc : PlaceCheck}
    (rel : Rel env st₁ st₂) (ok : PublicPlaceOk env.cells pc)
    (hroot : pc.label.tree.isSecret = false) :
    pc.place.resolve pc.width st₁ = pc.place.resolve pc.width st₂ ∧
      ∀ path, pc.place.resolve pc.width st₁ = some path → st₁.get path = st₂.get path :=
  ⟨rel.resolve_eq ok, fun path hp =>
    rel.lies (q := ⟨pc.width, pc.place, pc.label, path⟩) ⟨ok.checked, hp⟩ hroot⟩

/-- One single-event transition of a world trace. This is data. -/
private structure WorldStep where
  /-- the world before the event -/
  before : World
  /-- the world after the event -/
  after : World
  /-- the appended event -/
  event : Event

/-- If two worlds agree on their public trace before and after each appends one event, the
appended events have equal public projections. -/
private theorem extern_world_eq {labels : Callee → Option FnLabels} {s₁ s₂ : WorldStep}
    (hw : publicTrace labels s₁.before = publicTrace labels s₂.before)
    (hw' : publicTrace labels s₁.after = publicTrace labels s₂.after)
    (h₁ : s₁.after = s₁.before ++ [s₁.event]) (h₂ : s₂.after = s₂.before ++ [s₂.event]) :
    publicEvent labels s₁.event = publicEvent labels s₂.event := by
  rw [h₁, h₂] at hw'
  simp only [publicTrace, List.map_append, List.map_cons, List.map_nil] at hw hw'
  rw [hw] at hw'
  simpa using List.append_cancel_left hw'

/-- Every succeeding `Ctx.callExtern` appends one event to the world. -/
private theorem callExtern_world_append {s : TypeSound.ExternCallSite}
    (h : s.ctx.callExtern s.name s.sig s.passed s.world = some s.res) :
    ∃ ev, s.res.world = s.world ++ [ev] := by
  cases hn : s.name <;> rw [hn] at h <;>
    simp only [Ctx.callExtern, Bool.true_or, Bool.false_or, ite_true] at h
  all_goals repeat' split at h
  all_goals simp only [reduceCtorEq, Option.some.injEq] at h
  all_goals rw [← h]
  all_goals exact ⟨_, rfl⟩

/-- Two-run evaluation data for `refBound_rel`. This is data. -/
private structure RefBoundRelSite where
  /-- the two-run context -/
  lc : LockCtx
  /-- the active cell labels, innermost first -/
  cells : List Cell
  /-- the reference-producing bound expression -/
  bound : Exp
  /-- the resulting cell label -/
  cell : Cell
  /-- the optional direct target for raise remapping -/
  direct : Option (Nat × List Nat)
  /-- the first run's starting store -/
  st₁ : State
  /-- the second run's starting store -/
  st₂ : State
  /-- the first run's bound value -/
  val₁ : Val
  /-- the second run's bound value -/
  val₂ : Val
  /-- the first run's post-bound store -/
  out₁ : State
  /-- the second run's post-bound store -/
  out₂ : State

/-- Premises for `refBound_rel`. This is proof-only evidence. -/
private structure RefBoundRelOk (s : RefBoundRelSite) : Prop where
  /-- `refBound` accepts `s.bound` with `(s.cell, s.direct)` -/
  checked : refBound s.cells s.bound = some (.ok (s.cell, s.direct))
  /-- the starting stores are related under `Rel` -/
  rel : Rel ⟨s.lc.scope.labels, s.cells⟩ s.st₁ s.st₂
  /-- `s.bound` evaluates to `(s.val₁, s.out₁)` in the first run -/
  ev₁ : s.bound.eval s.lc.ctx₁ s.st₁.tick = some ⟨.normal s.val₁, s.out₁⟩
  /-- `s.bound` evaluates to `(s.val₂, s.out₂)` in the second run -/
  ev₂ : s.bound.eval s.lc.ctx₂ s.st₂.tick = some ⟨.normal s.val₂, s.out₂⟩

/-- Components of two slice values compared for length equality. This is data. -/
private structure SlicePair where
  /-- the first slice's backing array path -/
  array₁ : Path
  /-- the second slice's backing array path -/
  array₂ : Path
  /-- the first slice's start offset -/
  start₁ : Nat
  /-- the second slice's start offset -/
  start₂ : Nat
  /-- the first slice's length -/
  len₁ : Nat
  /-- the second slice's length -/
  len₂ : Nat

/-- Evidence that `v₁` and `v₂` equal the two slices in `sp`. This is proof-only evidence. -/
private structure SlicePairOk (v₁ v₂ : Val) (sp : SlicePair) : Prop where
  /-- `v₁` equals the first slice -/
  val₁Eq : v₁ = .slice sp.array₁ sp.start₁ sp.len₁
  /-- `v₂` equals the second slice -/
  val₂Eq : v₂ = .slice sp.array₂ sp.start₂ sp.len₂

/-- Two evaluations of a `.slice` expression accepted by `refBound` produce equal slice
lengths. -/
private theorem refBound_sliceLen_slice {s : RefBoundRelSite} {sb : SliceBound} {sp : SlicePair}
    (hb : s.bound = .slice sb.isMut sb.place sb.lo sb.hi) (ok : RefBoundRelOk s)
    (hsp : SlicePairOk s.val₁ s.val₂ sp) : sp.len₁ = sp.len₂ := by
  have hl := ok.checked
  have ev₁ := ok.ev₁
  have ev₂ := ok.ev₂
  rw [hb] at hl ev₁ ev₂
  rw [hsp.val₁Eq] at ev₁
  rw [hsp.val₂Eq] at ev₂
  simp only [refBound, Option.some.injEq] at hl
  obtain ⟨_, _, h1⟩ := bind_eq_ok' hl
  obtain ⟨blo, hlo, h1⟩ := bind_eq_ok' h1
  obtain ⟨bhi, hhi, h1⟩ := bind_eq_ok' h1
  split at h1
  · simp [refuse] at h1
  · rename_i hsec
    have hlo' : blo.isSecret = false := by
      cases hblo : blo.isSecret <;> cases hbhi : bhi.isSecret <;> simp_all
    have hhi' : bhi.isSecret = false := by
      cases hblo : blo.isSecret <;> cases hbhi : bhi.isSecret <;> simp_all
    have el := ok.rel.tick.atom_scalar (q := ⟨s.lc.width, sb.lo, blo⟩) (ty := .usize) ⟨hlo, hlo'⟩
    have eh := ok.rel.tick.atom_scalar (q := ⟨s.lc.width, sb.hi, bhi⟩) (ty := .usize) ⟨hhi, hhi'⟩
    simp only [Exp.eval] at ev₁ ev₂
    rw [el, eh] at ev₁
    cases hlo_v : sb.lo.evalScalar s.lc.width s.st₂.tick.cells .usize with
    | none => simp [hlo_v] at ev₁
    | some lv =>
      cases hhi_v : sb.hi.evalScalar s.lc.width s.st₂.tick.cells .usize with
      | none => simp [hlo_v, hhi_v] at ev₁
      | some hv =>
        rw [hlo_v, hhi_v] at ev₁ ev₂
        repeat' split at ev₁
        all_goals try simp only [reduceCtorEq] at ev₁
        all_goals repeat' split at ev₂
        all_goals try simp only [reduceCtorEq] at ev₂
        all_goals
          simp only [Outcome.value, Option.some.injEq, Outcome.mk.injEq, Signal.normal.injEq,
            Val.slice.injEq] at ev₁ ev₂
          simp_all
          try omega

/-- Reading a slice variable cell in two related stores produces equal slice lengths. -/
private theorem refBound_sliceLen_readVar {s : RefBoundRelSite} {idx : Nat} {sp : SlicePair}
    (hb : s.bound = .read (.var idx)) (ok : RefBoundRelOk s) (hsp : SlicePairOk s.val₁ s.val₂ sp) :
    sp.len₁ = sp.len₂ := by
  have hl := ok.checked
  have ev₁ := ok.ev₁
  have ev₂ := ok.ev₂
  rw [hb] at hl ev₁ ev₂
  simp only [refBound] at hl
  cases hc : s.cells[idx]? with
  | none => simp [hc] at hl
  | some c =>
    simp only [hc] at hl
    split at hl
    · have hlt₁ : idx < s.st₁.cells.length := by
        rw [ok.rel.holds₁.length]
        exact (List.getElem?_eq_some_iff.mp hc).1
      have hlt₂ : idx < s.st₂.cells.length := by
        rw [← ok.rel.length]
        exact hlt₁
      simp only [Exp.eval, Place.resolve, State.get, State.cellAt, State.tick, hlt₁, hlt₂, ite_true,
        Val.get, show s.st₁.cells.length - 1 - idx < s.st₁.cells.length by omega,
        show s.st₂.cells.length - 1 - idx < s.st₂.cells.length by omega,
        show s.st₁.cells.length - 1 - (s.st₁.cells.length - 1 - idx) = idx by omega,
        show s.st₂.cells.length - 1 - (s.st₂.cells.length - 1 - idx) = idx by omega] at ev₁ ev₂
      cases hv₁ : s.st₁.cells[idx]? with
      | none => simp [hv₁] at ev₁
      | some w₁' =>
        cases hv₂ : s.st₂.cells[idx]? with
        | none => simp [hv₂] at ev₂
        | some
          w₂' =>
          simp only [hv₁, Option.map_some, Outcome.value, Option.some.injEq, Outcome.mk.injEq,
            Signal.normal.injEq] at ev₁
          simp only [hv₂, Option.map_some, Outcome.value, Option.some.injEq, Outcome.mk.injEq,
            Signal.normal.injEq] at ev₂
          rw [ev₁.1, hsp.val₁Eq] at hv₁
          rw [ev₂.1, hsp.val₂Eq] at hv₂
          exact ok.rel.sliceLen idx sp.array₁ sp.array₂ sp.start₁ sp.start₂ sp.len₁ sp.len₂ hv₁ hv₂
    · cases hl

/-- Two evaluations of a `refBound`-accepted expression produce equal lengths whenever both
yield slices. -/
private theorem refBound_sliceLen {s : RefBoundRelSite} {sp : SlicePair} (ok : RefBoundRelOk s)
    (hsp : SlicePairOk s.val₁ s.val₂ sp) : sp.len₁ = sp.len₂ := by
  have hl := ok.checked
  have ev₁ := ok.ev₁
  have ev₂ := ok.ev₂
  cases hb : s.bound with
  | slice isMut p lo hi => exact refBound_sliceLen_slice (sb := ⟨isMut, p, lo, hi⟩) hb ok hsp
  | atom a =>
    cases a with
    | var idx =>
      rw [hb] at hl ev₁ ev₂
      simp only [refBound] at hl
      cases hc : s.cells[idx]? with
      | none => simp [hc] at hl
      | some c =>
        simp only [hc] at hl
        split at hl
        · simp only [Exp.eval, Atom.eval] at ev₁ ev₂
          cases hv₁ : s.st₁.tick.cells[idx]? <;> rw [hv₁] at ev₁ <;> try cases ev₁
          cases hv₂ : s.st₂.tick.cells[idx]? <;> rw [hv₂] at ev₂ <;> try cases ev₂
          simp only [Option.map_some, Outcome.value, Option.some.injEq, Outcome.mk.injEq,
            Signal.normal.injEq] at ev₁ ev₂
          rw [ev₁.1, hsp.val₁Eq] at hv₁
          rw [ev₂.1, hsp.val₂Eq] at hv₂
          exact
            ok.rel.tick.sliceLen idx sp.array₁ sp.array₂ sp.start₁ sp.start₂ sp.len₁ sp.len₂ hv₁ hv₂
        · cases hl
    | _ => simp [hb, refBound] at hl
  | read p =>
    cases p with
    | var idx => exact refBound_sliceLen_readVar (by rw [hb]) ok hsp
    | _ => simp [hb, refBound] at hl
  | borrow _ _ =>
    rw [hb] at ev₁
    simp only [Exp.eval] at ev₁
    obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp ev₁
    simp only [Outcome.value, Outcome.mk.injEq, Signal.normal.injEq] at h
    have hs₁ := hsp.val₁Eq
    rw [← h.1] at hs₁
    cases hs₁
  | _ => simp [hb, refBound] at hl

/-- Pushing the results of two evaluations of a `refBound`-accepted expression preserves `Rel`. -/
private theorem refBound_rel {s : RefBoundRelSite} (ok : RefBoundRelOk s)
    (eq_view : s.cell.label.allSecret = false → s.val₁ = s.val₂) :
    Rel ⟨s.lc.scope.labels, s.cell :: s.cells⟩ (s.out₁.push s.val₁) (s.out₂.push s.val₂) := by
  obtain ⟨w₁, hw₁, top₁⟩ :=
    refBound_run (s :=
      ⟨s.cells, s.bound, s.cell, s.direct, s.lc.ctx₁, s.st₁.tick, ⟨.normal s.val₁, s.out₁⟩⟩)
      ok.checked ok.rel.holds₁.tick ok.ev₁
  obtain ⟨w₂, hw₂, top₂⟩ :=
    refBound_run (s :=
      ⟨s.cells, s.bound, s.cell, s.direct, s.lc.ctx₂, s.st₂.tick, ⟨.normal s.val₂, s.out₂⟩⟩)
      ok.checked ok.rel.holds₂.tick ok.ev₂
  dsimp only at top₁ top₂ hw₁ hw₂
  simp only [Outcome.value, Outcome.mk.injEq, Signal.normal.injEq] at hw₁ hw₂
  obtain ⟨hval₁, hout₁⟩ := hw₁
  obtain ⟨hval₂, hout₂⟩ := hw₂
  rw [← hval₁] at top₁
  rw [← hval₂] at top₂
  rw [hout₁, hout₂]
  exact
    ok.rel.tick.tick.push (p := ⟨s.cell, s.val₁, s.val₂⟩)
      ⟨top₁, top₂, fun _ nas => eq_view nas, fun _ => by
        cases h : s.cell.label.allSecret
        · rw [eq_view h]
          exact ValAgree.refl _ _
        · exact ValAgree.of_allSecret h, fun a₁ a₂ u₁ u₂ n₁ n₂ h₁ h₂ =>
        refBound_sliceLen (sp := ⟨a₁, a₂, u₁, u₂, n₁, n₂⟩) ok ⟨h₁, h₂⟩⟩

/-- Parameters of `refBound_leak_nil`. This is data. -/
private structure RefBoundLeakSite where
  /-- the leakage context -/
  lctx : LeakCtx
  /-- the active cell labels, innermost first -/
  cells : List Cell
  /-- the reference-producing bound expression -/
  bound : Exp
  /-- the starting store -/
  st : State
  /-- the emitted leakage trace -/
  tr : LeakTrace

/-- Evaluation of `bound` when `refBound` succeeds emits an empty leakage trace. -/
private theorem refBound_leak_nil {s : RefBoundLeakSite}
    (hl : (refBound s.cells s.bound).isSome = true) (lk : s.bound.leak s.lctx s.st = some s.tr) :
    s.tr = [] := by
  cases hb : s.bound with
  | borrow _ p =>
    rw [hb] at lk
    simp only [Exp.leak] at lk
    obtain ⟨_, _, htr⟩ := Option.map_eq_some_iff.mp lk
    exact htr.symm
  | slice _ p lo hi =>
    rw [hb] at lk
    simp only [Exp.leak] at lk
    repeat' split at lk
    all_goals try simp only [reduceCtorEq] at lk
    all_goals exact (Option.some.inj lk).symm
  | atom a =>
    rw [hb] at hl lk
    cases a with
    | var idx =>
      simp only [Exp.leak] at lk
      obtain ⟨_, _, htr⟩ := Option.map_eq_some_iff.mp lk
      exact htr.symm
    | _ => simp [refBound] at hl
  | read p =>
    rw [hb] at hl lk
    cases p with
    | var idx =>
      simp only [Exp.leak, Place.leak] at lk
      split at lk <;> try simp only [reduceCtorEq] at lk
      rename_i heq1 heq2
      split at heq2 <;> try simp only [reduceCtorEq] at heq2
      obtain ⟨_, _, htr⟩ := Option.map_eq_some_iff.mp lk
      have hpl := Option.some.inj heq2
      rw [← hpl] at htr
      exact htr.symm
    | _ => simp [refBound] at hl
  | _ =>
    rw [hb] at hl
    simp [refBound] at hl

/-! ## Leakage noninterference for expressions -/

/-- Shared two-run constant-time context for `exp_leak_eq`. This is data. -/
private structure CtCtx where
  /-- the function label scope -/
  scope : Scope
  /-- the oracle-indexed function environment -/
  env : Oracle → Env
  /-- the oracle-indexed callee leakage map -/
  fnLeak : Oracle → String → List Val → World → Option LeakTrace
  /-- the first run's oracle -/
  oracle₁ : Oracle
  /-- the second run's oracle -/
  oracle₂ : Oracle

/-- The 64-bit `LockCtx` derived from `CtCtx` for invoking `LabelSound.lock`. -/
private abbrev CtCtx.toLockCtx (c : CtCtx) : LockCtx :=
  ⟨c.scope, c.env, .w64, c.oracle₁, c.oracle₂⟩

/-- First run's Core evaluation context. -/
private abbrev CtCtx.ctx₁ (c : CtCtx) : Ctx :=
  ⟨.w64, c.env c.oracle₁, c.oracle₁⟩

/-- Second run's Core evaluation context. -/
private abbrev CtCtx.ctx₂ (c : CtCtx) : Ctx :=
  ⟨.w64, c.env c.oracle₂, c.oracle₂⟩

/-- First run's leakage evaluation context. -/
private abbrev CtCtx.lctx₁ (c : CtCtx) : LeakCtx :=
  ⟨c.ctx₁, c.scope.labels, c.fnLeak c.oracle₁⟩

/-- Second run's leakage evaluation context. -/
private abbrev CtCtx.lctx₂ (c : CtCtx) : LeakCtx :=
  ⟨c.ctx₂, c.scope.labels, c.fnLeak c.oracle₂⟩

/-- Per-expression two-run evaluation and leakage data for `LeakLock`. This is data. -/
private structure LeakRun where
  /-- the active cell labels, innermost first -/
  cells : List Cell
  /-- the `ctCheck` outcome -/
  out : Out
  /-- the first run's starting store -/
  st₁ : State
  /-- the second run's starting store -/
  st₂ : State
  /-- the first run's evaluation outcome -/
  res₁ : Outcome
  /-- the second run's evaluation outcome -/
  res₂ : Outcome
  /-- the first run's leakage trace -/
  tr₁ : LeakTrace
  /-- the second run's leakage trace -/
  tr₂ : LeakTrace

/-- Specification of one expression, arm-list, or loop-iteration leakage target. This is a mix of
data and proof-only check obligations. -/
private structure LeakTarget where
  /-- the check obligation for this target -/
  checked : Prop
  /-- the call sites reachable from this target -/
  callSites : List (String × Sig)
  /-- the visits of the first run -/
  visits₁ : List Visit
  /-- the visits of the second run -/
  visits₂ : List Visit
  /-- the evaluation of the first run -/
  eval₁ : Option Outcome
  /-- the evaluation of the second run -/
  eval₂ : Option Outcome
  /-- the leakage computation of the first run -/
  leak₁ : Option LeakTrace
  /-- the leakage computation of the second run -/
  leak₂ : Option LeakTrace

/-- Shared hypotheses for proving leakage equality across expressions, arm lists, and loop
iterations. This is proof-only evidence. -/
private structure LeakPremises (c : CtCtx) (t : LeakTarget) (r : LeakRun) : Prop where
  /-- the target passes `ctCheck` or `ctCheckArms` -/
  checked : t.checked
  /-- the two starting stores are related under `Rel` -/
  rel : Rel ⟨c.scope.labels, r.cells⟩ r.st₁ r.st₂
  /-- every visit of the first run is well-typed -/
  typed₁ : ∀ x ∈ t.visits₁, Typed c.ctx₁ x
  /-- every visit of the second run is well-typed -/
  typed₂ : ∀ x ∈ t.visits₂, Typed c.ctx₂ x
  /-- every callee reached in `t.callSites` satisfies functional noninterference -/
  calls :
    ∀ sym sig,
      (sym, sig) ∈ t.callSites →
        ∀ own inst,
          c.scope.labels (.fn sym) = some own →
            Noninterferes c.scope.labels sig.params (own.at inst) (fun o => c.env o sym)
  /-- every callee reached in `t.callSites` satisfies leakage noninterference -/
  callsLeak :
    ∀ sym sig,
      (sym, sig) ∈ t.callSites →
        ∀ own inst,
          c.scope.labels (.fn sym) = some own →
            CtNoninterferes c.scope.labels sig.params (own.at inst) (fun o => c.env o sym)
              (fun o => c.fnLeak o sym)
  /-- the first run evaluates to `r.res₁` -/
  ev₁ : t.eval₁ = some r.res₁
  /-- the second run evaluates to `r.res₂` -/
  ev₂ : t.eval₂ = some r.res₂
  /-- the first run emits `r.tr₁` -/
  lk₁ : t.leak₁ = some r.tr₁
  /-- the second run emits `r.tr₂` -/
  lk₂ : t.leak₂ = some r.tr₂

/-- Leakage target for a single Core expression. -/
private abbrev expTarget (c : CtCtx) (e : Exp) (r : LeakRun) : LeakTarget :=
  ⟨ctCheck c.scope r.cells false e = .ok r.out, Lower.callSites e, visits c.ctx₁ e r.st₁,
    visits c.ctx₂ e r.st₂, e.eval c.ctx₁ r.st₁, e.eval c.ctx₂ r.st₂, e.leak c.lctx₁ r.st₁,
    e.leak c.lctx₂ r.st₂⟩

/-- Leakage target for evaluating arm `k` of an arm list. -/
private abbrev armTarget (c : CtCtx) (arms : ExpList) (k : Nat) (r : LeakRun) : LeakTarget :=
  ⟨ctCheckArms c.scope r.cells false arms = .ok r.out, Lower.callSites.armSites arms,
    visitArm c.ctx₁ arms k r.st₁, visitArm c.ctx₂ arms k r.st₂, arms.evalArm c.ctx₁ k r.st₁,
    arms.evalArm c.ctx₂ k r.st₂, arms.leakArm c.lctx₁ k r.st₁, arms.leakArm c.lctx₂ k r.st₂⟩

/-- Leakage target for `count` loop iterations starting at `counter`. -/
private abbrev iterTarget (c : CtCtx) (ty : Scalar) (body : Exp) (count counter : Nat)
    (r : LeakRun) : LeakTarget :=
  ⟨ctCheck c.scope (⟨.leaf false, false⟩ :: r.cells) false body = .ok r.out, Lower.callSites body,
    visitIterate (fun i s => visits c.ctx₁ body (s.push (.scalar ty i)))
      (fun i s => (body.eval c.ctx₁ (s.push (.scalar ty i))).map Outcome.pop) count counter r.st₁,
    visitIterate (fun i s => visits c.ctx₂ body (s.push (.scalar ty i)))
      (fun i s => (body.eval c.ctx₂ (s.push (.scalar ty i))).map Outcome.pop) count counter r.st₂,
    Exp.iterate (fun i s => (body.eval c.ctx₁ (s.push (.scalar ty i))).map Outcome.pop) count
      counter r.st₁,
    Exp.iterate (fun i s => (body.eval c.ctx₂ (s.push (.scalar ty i))).map Outcome.pop) count
      counter r.st₂,
    Exp.iterateLeak (fun i s => (body.eval c.ctx₁ (s.push (.scalar ty i))).map Outcome.pop)
      (fun i s => body.leak c.lctx₁ (s.push (.scalar ty i))) count counter r.st₁,
    Exp.iterateLeak (fun i s => (body.eval c.ctx₂ (s.push (.scalar ty i))).map Outcome.pop)
      (fun i s => body.leak c.lctx₂ (s.push (.scalar ty i))) count counter r.st₂⟩

/-- Inductive leakage noninterference invariant ensuring two runs of a `ctCheck`-accepted
expression under related stores and agreeing oracles emit identical leakage traces. This is a
`Prop`. -/
private abbrev LeakLock (c : CtCtx) (e : Exp) : Prop :=
  ∀ r : LeakRun, LeakPremises c (expTarget c e r) r → r.tr₁ = r.tr₂

/-- Inductive leakage noninterference invariant ensuring two runs of a `ctCheckArms`-accepted arm
list under related stores and agreeing oracles emit identical leakage traces. This is a `Prop`. -/
private abbrev ArmsLeakLock (c : CtCtx) (arms : ExpList) : Prop :=
  ∀ (k : Nat) (r : LeakRun), LeakPremises c (armTarget c arms k r) r → r.tr₁ = r.tr₂

/-- Loop iteration parameters for `visitIterate_tail_typed`. This is data. -/
private structure IterStep where
  /-- the evaluation context -/
  ctx : Ctx
  /-- the loop index scalar type -/
  ty : Scalar
  /-- the loop body -/
  body : Exp
  /-- remaining iterations after this step -/
  count : Nat
  /-- current loop counter value -/
  counter : Nat
  /-- store before this iteration -/
  st : State
  /-- body outcome signal -/
  sig : Signal
  /-- store after the body before popping the counter -/
  st' : State

/-- Typing of all visits of `visitIterate` is preserved after one normal or `cont` iteration. -/
private theorem visitIterate_tail_typed {s : IterStep}
    (hsig : (∃ v, s.sig = .normal v) ∨ s.sig = .cont)
    (hb : s.body.eval s.ctx (s.st.push (.scalar s.ty s.counter)) = some ⟨s.sig, s.st'⟩)
    (tv :
      ∀
        x ∈
          visitIterate (fun i st => visits s.ctx s.body (st.push (.scalar s.ty i)))
            (fun i st => (s.body.eval s.ctx (st.push (.scalar s.ty i))).map Outcome.pop)
            (s.count + 1) s.counter s.st,
        Typed s.ctx x) :
    ∀
      x ∈
        visitIterate (fun i st => visits s.ctx s.body (st.push (.scalar s.ty i)))
          (fun i st => (s.body.eval s.ctx (st.push (.scalar s.ty i))).map Outcome.pop) s.count
          (s.counter + 1) s.st'.pop,
      Typed s.ctx x := by
  intro x hx
  apply tv x
  dsimp only [visitIterate]
  rw [hb]
  simp only [Option.map_some, Outcome.pop]
  rcases hsig with ⟨v, hv⟩ | hcont
  · rw [hv]
    exact List.mem_append_right _ hx
  · rw [hcont]
    exact List.mem_append_right _ hx

/-- Evaluated body outcomes and shared head trace for `iterateLeak_continue`. This is data. -/
private structure IterContinueStep where
  /-- the loop index scalar type -/
  ty : Scalar
  /-- the loop body -/
  body : Exp
  /-- the remaining iteration count after the current step -/
  count : Nat
  /-- the current loop counter value -/
  counter : Nat
  /-- the first body outcome signal -/
  sig₁ : Signal
  /-- the second body outcome signal -/
  sig₂ : Signal
  /-- the first post-body store before popping the counter -/
  st₁ : State
  /-- the second post-body store before popping the counter -/
  st₂ : State
  /-- the shared head iteration leakage trace -/
  headTrace : LeakTrace

/-- Premises linking `IterContinueStep` to the current iteration of `iterateLeak_continue`. This
is proof-only evidence. -/
private structure IterContinueOk (c : CtCtx) (r : LeakRun) (stp : IterContinueStep) : Prop where
  /-- the first body evaluation produces `(stp.sig₁, stp.st₁)` -/
  eval₁ : stp.body.eval c.ctx₁ (r.st₁.push (.scalar stp.ty stp.counter)) = some ⟨stp.sig₁, stp.st₁⟩
  /-- the second body evaluation produces `(stp.sig₂, stp.st₂)` -/
  eval₂ : stp.body.eval c.ctx₂ (r.st₂.push (.scalar stp.ty stp.counter)) = some ⟨stp.sig₂, stp.st₂⟩
  /-- the first body emits `stp.headTrace` -/
  leak₁ : stp.body.leak c.lctx₁ (r.st₁.push (.scalar stp.ty stp.counter)) = some stp.headTrace
  /-- the second body emits `stp.headTrace` -/
  leak₂ : stp.body.leak c.lctx₂ (r.st₂.push (.scalar stp.ty stp.counter)) = some stp.headTrace
  /-- the two body signals agree -/
  agree : Agree c.scope r.out.tree stp.sig₁ stp.sig₂
  /-- the popped post-body stores remain related -/
  relPop : Rel ⟨c.scope.labels, r.cells⟩ stp.st₁.pop stp.st₂.pop

/-- One non-zero step of `iterateLeak_eq` after evaluating the body and agreeing on its head
trace. -/
private theorem iterateLeak_continue {c : CtCtx} {r : LeakRun} {stp : IterContinueStep}
    (ih :
      ∀ r',
        LeakPremises c (iterTarget c stp.ty stp.body stp.count (stp.counter + 1) r') r' →
          r'.tr₁ = r'.tr₂)
    (p : LeakPremises c (iterTarget c stp.ty stp.body (stp.count + 1) stp.counter r) r)
    (ok : IterContinueOk c r stp) : r.tr₁ = r.tr₂ := by
  have ev₁ := p.ev₁
  have ev₂ := p.ev₂
  have lk₁ := p.lk₁
  have lk₂ := p.lk₂
  have hag := ok.agree
  have hb₁ := ok.eval₁
  have hb₂ := ok.eval₂
  have hlk₁ := ok.leak₁
  have hlk₂ := ok.leak₂
  simp only [Exp.iterate, hb₁, hb₂, Option.map_some] at ev₁ ev₂
  simp only [Exp.iterateLeak, hb₁, hb₂, hlk₁, hlk₂, Option.map_some] at lk₁ lk₂
  cases hs₁ : stp.sig₁ <;> cases hs₂ : stp.sig₂
  all_goals rw [hs₁] at hag ev₁ lk₁
  all_goals rw [hs₂] at hag ev₂ lk₂
  all_goals simp only [Agree] at hag
  · simp only [Outcome.pop] at ev₁ ev₂ lk₁ lk₂
    obtain ⟨rest₁, hrest₁, htr₁⟩ := Option.map_eq_some_iff.mp lk₁
    obtain ⟨rest₂, hrest₂, htr₂⟩ := Option.map_eq_some_iff.mp lk₂
    have htail : rest₁ = rest₂ :=
      ih ⟨r.cells, r.out, stp.st₁.pop, stp.st₂.pop, r.res₁, r.res₂, rest₁, rest₂⟩
        ⟨p.checked, ok.relPop,
          visitIterate_tail_typed (s :=
            ⟨c.ctx₁, stp.ty, stp.body, stp.count, stp.counter, r.st₁, _, stp.st₁⟩) (.inl ⟨_, hs₁⟩)
            hb₁ p.typed₁,
          visitIterate_tail_typed (s :=
            ⟨c.ctx₂, stp.ty, stp.body, stp.count, stp.counter, r.st₂, _, stp.st₂⟩) (.inl ⟨_, hs₂⟩)
            hb₂ p.typed₂,
          p.calls, p.callsLeak, ev₁, ev₂, hrest₁, hrest₂⟩
    rw [← htr₁, ← htr₂, htail]
  · simp only [Outcome.pop, Option.some.injEq] at lk₁ lk₂
    rw [← lk₁, ← lk₂]
  · simp only [Outcome.pop] at ev₁ ev₂ lk₁ lk₂
    obtain ⟨rest₁, hrest₁, htr₁⟩ := Option.map_eq_some_iff.mp lk₁
    obtain ⟨rest₂, hrest₂, htr₂⟩ := Option.map_eq_some_iff.mp lk₂
    have htail : rest₁ = rest₂ :=
      ih ⟨r.cells, r.out, stp.st₁.pop, stp.st₂.pop, r.res₁, r.res₂, rest₁, rest₂⟩
        ⟨p.checked, ok.relPop,
          visitIterate_tail_typed (s :=
            ⟨c.ctx₁, stp.ty, stp.body, stp.count, stp.counter, r.st₁, _, stp.st₁⟩) (.inr hs₁) hb₁
            p.typed₁,
          visitIterate_tail_typed (s :=
            ⟨c.ctx₂, stp.ty, stp.body, stp.count, stp.counter, r.st₂, _, stp.st₂⟩) (.inr hs₂) hb₂
            p.typed₂,
          p.calls, p.callsLeak, ev₁, ev₂, hrest₁, hrest₂⟩
    rw [← htr₁, ← htr₂, htail]
  · simp only [Outcome.pop, Option.some.injEq] at lk₁ lk₂
    rw [← lk₁, ← lk₂]

/-- Visits of the head body step of `visitIterate` are typed whenever the whole iteration is
typed. -/
private theorem visitIterate_head_typed {s : IterStep}
    (hb : s.body.eval s.ctx (s.st.push (.scalar s.ty s.counter)) = some ⟨s.sig, s.st'⟩)
    (ht :
      ∀
        x ∈
          visitIterate (fun i s' => visits s.ctx s.body (s'.push (.scalar s.ty i)))
            (fun i s' => (s.body.eval s.ctx (s'.push (.scalar s.ty i))).map Outcome.pop)
            (s.count + 1) s.counter s.st,
        Typed s.ctx x) :
    ∀ x ∈ visits s.ctx s.body (s.st.push (.scalar s.ty s.counter)), Typed s.ctx x := fun x hx => by
  apply ht x
  dsimp only [visitIterate]
  rw [hb]
  exact List.mem_append_left _ hx

/-- Two runs of `Exp.iterateLeak` over a `ctCheck`-accepted loop body emit identical leakage
traces. -/
private theorem iterateLeak_eq {c : CtCtx} (ok : LockEnvAssumptions c.toLockCtx) {ty : Scalar}
    {body : Exp} (ihBody : LeakLock c body) :
    ∀ (count counter : Nat) (r : LeakRun),
      LeakPremises c (iterTarget c ty body count counter r) r → r.tr₁ = r.tr₂
  | 0, _, r, p => by
    have lk₁ := p.lk₁
    have lk₂ := p.lk₂
    simp only [Exp.iterateLeak, Option.some.injEq] at lk₁ lk₂
    rw [← lk₁, ← lk₂]
  | count + 1, counter, r, p => by
    have ev₁ := p.ev₁
    have ev₂ := p.ev₂
    have lk₁ := p.lk₁
    have lk₂ := p.lk₂
    simp only [Exp.iterate] at ev₁ ev₂
    simp only [Exp.iterateLeak] at lk₁ lk₂
    cases hb₁ : body.eval c.ctx₁ (r.st₁.push (.scalar ty counter)) with
    | none => simp [hb₁] at ev₁
    | some x₁ =>
      cases hb₂ : body.eval c.ctx₂ (r.st₂.push (.scalar ty counter)) with
      | none => simp [hb₂] at ev₂
      | some
        x₂ =>
        have relPush :
          Rel ⟨c.scope.labels, ⟨.leaf false, false⟩ :: r.cells⟩ (r.st₁.push (.scalar ty counter))
            (r.st₂.push (.scalar ty counter)) :=
          p.rel.push_free (p := ⟨.leaf false, .scalar ty counter, .scalar ty counter⟩)
            ⟨rfl, rfl, ValAgree.refl _ _⟩
        have tb₁ :=
          visitIterate_head_typed (s :=
            ⟨c.ctx₁, ty, body, count, counter, r.st₁, x₁.signal, x₁.state⟩) hb₁ p.typed₁
        have tb₂ :=
          visitIterate_head_typed (s :=
            ⟨c.ctx₂, ty, body, count, counter, r.st₂, x₂.signal, x₂.state⟩) hb₂ p.typed₂
        have hexit :=
          ctCheck_exit_false c.scope (⟨.leaf false, false⟩ :: r.cells) body r.out p.checked
        have lk :=
          lock (s :=
            ⟨c.toLockCtx, body, ⟨.leaf false, false⟩ :: r.cells, r.out,
              r.st₁.push (.scalar ty counter), r.st₂.push (.scalar ty counter), x₁, x₂⟩)
            (ctCheck_implies_check p.checked) relPush
            ⟨ok.envOk, ok.ext, ok.agree, tb₁, tb₂, p.calls, hb₁, hb₂⟩
        have hrel' : Rel ⟨c.scope.labels, r.cells⟩ x₁.state.pop x₂.state.pop :=
          Rel.pop (env := ⟨c.scope.labels, r.cells⟩) (c := ⟨.leaf false, false⟩) lk.rel
        cases hlk₁ : body.leak c.lctx₁ (r.st₁.push (.scalar ty counter)) with
        | none => simp [hb₁, hlk₁] at lk₁
        | some l₁ =>
          cases hlk₂ : body.leak c.lctx₂ (r.st₂.push (.scalar ty counter)) with
          | none => simp [hb₂, hlk₂] at lk₂
          | some
            l₂ =>
            have heq_head : l₁ = l₂ :=
              ihBody ⟨⟨.leaf false, false⟩ :: r.cells, r.out, _, _, x₁, x₂, l₁, l₂⟩
                ⟨p.checked, relPush, tb₁, tb₂, p.calls, p.callsLeak, hb₁, hb₂, hlk₁, hlk₂⟩
            subst heq_head
            exact
              iterateLeak_continue (stp :=
                ⟨ty, body, count, counter, x₁.signal, x₂.signal, x₁.state, x₂.state, l₁⟩)
                (iterateLeak_eq ok ihBody count (counter + 1)) p
                ⟨hb₁, hb₂, hlk₁, hlk₂, lk.agree hexit, hrel'⟩

/-- Whether an expression always emits an empty leakage trace when it succeeds. -/
private def isConstLeak : Exp → Bool
  | .atom _ | .checked .. | .un .. | .mk .. | .ctor .. | .brk | .cont | .ret _ => true
  | _ => false

/-- Expressions with `isConstLeak e = true` always emit the empty leakage trace. -/
private theorem const_exp_leak_nil {lctx : LeakCtx} {e : Exp} {st : State} {tr : LeakTrace}
    (he : isConstLeak e = true) (lk : e.leak lctx st = some tr) : tr = [] := by
  cases e <;> simp only [isConstLeak, Bool.false_eq_true] at he
  all_goals simp only [Exp.leak] at lk
  all_goals repeat' split at lk
  all_goals try cases lk
  all_goals
    try
      obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp lk
      rfl
  all_goals rfl

/-- Any expression with `isConstLeak e = true` trivially satisfies `LeakLock`. -/
private theorem const_leak_lock {c : CtCtx} {e : Exp} (he : isConstLeak e = true) :
    LeakLock c e := by
  intro _ p
  rw [const_exp_leak_nil he p.lk₁, const_exp_leak_nil he p.lk₂]

/-- Binary expressions accepted by `ctCheck` satisfy `LeakLock`. -/
private theorem bin_leak_eq {c : CtCtx} (op : BinOp) (ty : Scalar) (lhs rhs : Atom) :
    LeakLock c (.bin op ty lhs rhs) := by
  intro r p
  have lk₁ := p.lk₁
  have lk₂ := p.lk₂
  cases hvar : isVarLatencyOp op
  · simp only [Exp.leak] at lk₁ lk₂
    split at lk₁ <;> try cases lk₁
    split at lk₂ <;> try cases lk₂
    obtain ⟨_, _, htr₁⟩ := Option.map_eq_some_iff.mp lk₁
    obtain ⟨_, _, htr₂⟩ := Option.map_eq_some_iff.mp lk₂
    rw [← htr₁, ← htr₂]
    cases op <;> simp_all [isVarLatencyOp]
  · obtain ⟨la, lb, opPub⟩ :=
      ctCheck_bin_sound ⟨c.scope, r.cells, false, op, ty, lhs, rhs⟩ p.checked hvar
    have ha := p.rel.atom_scalar (q := ⟨.w64, lhs, la⟩) (ty := ty) ⟨opPub.lhsOk, opPub.lhsPublic⟩
    have hb := p.rel.atom_scalar (q := ⟨.w64, rhs, lb⟩) (ty := ty) ⟨opPub.rhsOk, opPub.rhsPublic⟩
    simp only [Exp.leak] at lk₁ lk₂
    rw [ha, hb] at lk₁
    cases h1 : lhs.evalScalar .w64 r.st₂.cells ty <;>
      cases h2 : rhs.evalScalar .w64 r.st₂.cells ty <;>
      simp only [h1, h2] at lk₁ lk₂
    · cases lk₁
    · cases lk₁
    · cases lk₁
    · obtain ⟨_, _, htr₁⟩ := Option.map_eq_some_iff.mp lk₁
      obtain ⟨_, _, htr₂⟩ := Option.map_eq_some_iff.mp lk₂
      rw [← htr₁, ← htr₂]

/-- Place reads accepted by `ctCheck` satisfy `LeakLock`. -/
private theorem read_leak_eq {c : CtCtx} (p : Place) : LeakLock c (.read p) := by
  intro r prem
  have h := prem.checked
  have lk₁ := prem.lk₁
  have lk₂ := prem.lk₂
  simp only [ctCheck] at h
  obtain ⟨l, hl, h⟩ := bind_eq_ok' h
  split at h
  · simp [refuse] at h
  · rename_i hidx
    have hidx' : l.index = false := by simp_all
    have hpeq := Place.leak_eq (width := .w64) prem.rel p l hl hidx'
    simp only [Exp.leak] at lk₁ lk₂
    rw [hpeq] at lk₁
    cases hp₁ : p.resolve .w64 r.st₁ <;> rw [hp₁] at lk₁
    · cases lk₁
    · cases hp₂ : p.resolve .w64 r.st₂ <;> rw [hp₂] at lk₂
      · cases lk₂
      · cases hpl : p.leak .w64 r.st₂ <;> rw [hpl] at lk₁ lk₂
        · cases lk₁
        · obtain ⟨_, _, htr₁⟩ := Option.map_eq_some_iff.mp lk₁
          obtain ⟨_, _, htr₂⟩ := Option.map_eq_some_iff.mp lk₂
          rw [← htr₁, ← htr₂]

/-- Length queries accepted by `ctCheck` satisfy `LeakLock`. -/
private theorem len_leak_eq {c : CtCtx} (p : Place) : LeakLock c (.len p) := by
  intro r prem
  have h := prem.checked
  have lk₁ := prem.lk₁
  have lk₂ := prem.lk₂
  simp only [ctCheck] at h
  obtain ⟨l, hl, h⟩ := bind_eq_ok' h
  split at h
  · simp [refuse] at h
  · rename_i hidx
    have hidx' : l.index = false := by simp_all
    have hpeq := Place.leak_eq (width := .w64) prem.rel p l hl hidx'
    simp only [Exp.leak] at lk₁ lk₂
    rw [hpeq] at lk₁
    cases hp₁ : p.resolve .w64 r.st₁ <;> rw [hp₁] at lk₁
    · cases lk₁
    · cases hp₂ : p.resolve .w64 r.st₂ <;> rw [hp₂] at lk₂
      · cases lk₂
      · cases hpl : p.leak .w64 r.st₂ <;> rw [hpl] at lk₁ lk₂
        · cases lk₁
        · simp only at lk₁ lk₂
          split at lk₁ <;> simp only [reduceCtorEq, Option.some.injEq] at lk₁
          all_goals split at lk₂ <;> simp only [reduceCtorEq, Option.some.injEq] at lk₂
          all_goals rw [← lk₁, ← lk₂]

/-- Head of a direct Core function call for `call_fn_leak_eq`. This is data. -/
private structure FnCallHead where
  /-- the called Core function name -/
  sym : String
  /-- the call signature -/
  sig : Sig
  /-- the argument atoms -/
  args : List Atom

/-- Direct Core function calls emit equal leakage traces in two related runs. -/
private theorem call_fn_leak_eq {c : CtCtx} (ok : LockEnvAssumptions c.toLockCtx) {hd : FnCallHead}
    {r : LeakRun} (prem : LeakPremises c (expTarget c (.call (.fn hd.sym) hd.sig hd.args) r) r) :
    r.tr₁ = r.tr₂ := by
  have t₁ := prem.typed₁ ⟨.call (.fn hd.sym) hd.sig hd.args, r.st₁⟩ (.head _)
  have t₂ := prem.typed₂ ⟨.call (.fn hd.sym) hd.sig hd.args, r.st₂⟩ (.head _)
  obtain ⟨d₁, ok₁⟩ := evalCall_some (hd := ⟨.fn hd.sym, hd.sig, hd.args⟩) prem.ev₁
  obtain ⟨d₂, ok₂⟩ := evalCall_some (hd := ⟨.fn hd.sym, hd.sig, hd.args⟩) prem.ev₂
  have hv₁ : hd.args.mapM (Atom.eval .w64 r.st₁.cells) = some d₁.vals := ok₁.valsEq
  have hv₂ : hd.args.mapM (Atom.eval .w64 r.st₂.cells) = some d₂.vals := ok₂.valsEq
  have hp₁ : r.st₁.passArgs hd.sig.params d₁.vals = some d₁.passed := ok₁.passedEq
  have hp₂ : r.st₂.passArgs hd.sig.params d₂.vals = some d₂.passed := ok₂.passedEq
  have hc₁ : c.ctx₁.call (.fn hd.sym) hd.sig d₁.passed r.st₁.world = some d₁.res := ok₁.callEq
  have hc₂ : c.ctx₂.call (.fn hd.sym) hd.sig d₂.passed r.st₂.world = some d₂.res := ok₂.callEq
  have hw₁ : r.st₁.writeBack hd.sig.params d₁.vals d₁.res.finals = some d₁.stAfter := ok₁.writeEq
  have hw₂ : r.st₂.writeBack hd.sig.params d₂.vals d₂.res.finals = some d₂.stAfter := ok₂.writeEq
  have lk₁ := prem.lk₁
  have lk₂ := prem.lk₂
  simp only [Exp.leak, hv₁, hv₂, hp₁, hp₂, hc₁, hc₂, hw₁, hw₂] at lk₁ lk₂
  have h := prem.checked
  simp only [ctCheck] at h
  obtain ⟨_, hcl, _⟩ := bind_eq_ok' h
  simp only [callLabel] at hcl
  cases hown : c.scope.labels (.fn hd.sym) with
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
          have fit₁ := t₁.passed (call := ⟨.fn hd.sym, hd.sig, hd.args, r.st₁⟩) hv₁ hp₁
          have fit₂ := t₂.passed (call := ⟨.fn hd.sym, hd.sig, hd.args, r.st₂⟩) hv₂ hp₂
          obtain ⟨l₁, hl₁, htr₁⟩ := Option.map_eq_some_iff.mp lk₁
          obtain ⟨l₂, hl₂, htr₂⟩ := Option.map_eq_some_iff.mp lk₂
          have hpa :=
            prem.rel.passed_agree (ctx₂ := c.ctx₂) (s :=
              ⟨.w64, .fn hd.sym, hd.sig, hd.args, d₁.vals, d₂.vals, d₁.passed, d₂.passed, ls,
                (own.at (instOf own.paramTreesList ls)).params⟩)
              ⟨t₂, rfl, hls, by simpa [FnLabels.at] using hflows, hv₁, hv₂, hp₁, hp₂⟩
          have hps :=
            prem.rel.passed_shape (ctx₁ := c.ctx₁) (ctx₂ := c.ctx₂) (s :=
              ⟨.w64, .fn hd.sym, hd.sig, hd.args, d₁.vals, d₂.vals, d₁.passed, d₂.passed, ls⟩)
              ⟨t₁, t₂, hls, hv₁, hv₂, hp₁, hp₂⟩
          have hct :=
            prem.callsLeak hd.sym hd.sig (.head _) own (instOf own.paramTreesList ls) hown c.oracle₁
              c.oracle₂ d₁.passed d₂.passed r.st₁.world r.st₂.world d₁.res d₂.res l₁ l₂ ok.agree
              prem.rel.world hpa
              (ShapeAgree.congr
                (fun k => by
                  simp only [FnLabels.at]
                  exact (slicesFit_iff (by simpa using hslices) k).symm)
                hps)
              fit₁ fit₂ hc₁ hc₂ hl₁ hl₂
          rw [← htr₁, ← htr₂, hct]

/-- Extern `externC` and `syscall` calls emit equal leakage traces in two related runs. -/
private theorem call_extern_leak_eq {c : CtCtx} (ok : LockEnvAssumptions c.toLockCtx)
    {hd : CallHead} {r : LeakRun}
    (hExt : (∃ sym, hd.callee = .externC sym) ∨ (∃ n, hd.callee = .syscall n))
    (prem : LeakPremises c (expTarget c (.call hd.callee hd.sig hd.args) r) r) : r.tr₁ = r.tr₂ := by
  have hcheck := ctCheck_implies_check prem.checked
  have lkk :=
    lock (s :=
      ⟨c.toLockCtx, .call hd.callee hd.sig hd.args, r.cells, r.out, r.st₁, r.st₂, r.res₁, r.res₂⟩)
      hcheck prem.rel
      ⟨ok.envOk, ok.ext, ok.agree, prem.typed₁, prem.typed₂, prem.calls, prem.ev₁, prem.ev₂⟩
  obtain ⟨d₁, ok₁⟩ := evalCall_some (hd := hd) prem.ev₁
  obtain ⟨d₂, ok₂⟩ := evalCall_some (hd := hd) prem.ev₂
  have hv₁ : hd.args.mapM (Atom.eval .w64 r.st₁.cells) = some d₁.vals := ok₁.valsEq
  have hv₂ : hd.args.mapM (Atom.eval .w64 r.st₂.cells) = some d₂.vals := ok₂.valsEq
  have hp₁ : r.st₁.passArgs hd.sig.params d₁.vals = some d₁.passed := ok₁.passedEq
  have hp₂ : r.st₂.passArgs hd.sig.params d₂.vals = some d₂.passed := ok₂.passedEq
  have hc₁ : c.ctx₁.call hd.callee hd.sig d₁.passed r.st₁.world = some d₁.res := ok₁.callEq
  have hc₂ : c.ctx₂.call hd.callee hd.sig d₂.passed r.st₂.world = some d₂.res := ok₂.callEq
  have hwr₁ : r.st₁.writeBack hd.sig.params d₁.vals d₁.res.finals = some d₁.stAfter := ok₁.writeEq
  have hwr₂ : r.st₂.writeBack hd.sig.params d₂.vals d₂.res.finals = some d₂.stAfter := ok₂.writeEq
  have lk₁ := prem.lk₁
  have lk₂ := prem.lk₂
  have hw₁ : r.res₁.state.world = d₁.res.world := by simp [ok₁.outEq, Outcome.value]
  have hw₂ : r.res₂.state.world = d₂.res.world := by simp [ok₂.outEq, Outcome.value]
  have hworld' :
    publicTrace c.scope.labels d₁.res.world = publicTrace c.scope.labels d₂.res.world := by
    rw [← hw₁, ← hw₂]
    exact lkk.rel.world
  rcases hExt with ⟨sym, hcal⟩ | ⟨n, hcal⟩
  · rw [hcal] at hc₁ hc₂ lk₁ lk₂
    simp only [Exp.leak, hv₁, hp₁, hc₁, hwr₁] at lk₁
    simp only [Exp.leak, hv₂, hp₂, hc₂, hwr₂] at lk₂
    obtain ⟨ev1, hev1⟩ :=
      callExtern_world_append (s := ⟨c.ctx₁, .cfn sym, hd.sig, d₁.passed, r.st₁.world, d₁.res⟩)
        (by simpa [Ctx.call] using hc₁)
    obtain ⟨ev2, hev2⟩ :=
      callExtern_world_append (s := ⟨c.ctx₂, .cfn sym, hd.sig, d₂.passed, r.st₂.world, d₂.res⟩)
        (by simpa [Ctx.call] using hc₂)
    have heq :=
      extern_world_eq (s₁ := ⟨r.st₁.world, d₁.res.world, ev1⟩) (s₂ :=
        ⟨r.st₂.world, d₂.res.world, ev2⟩) prem.rel.world hworld' hev1 hev2
    dsimp only at hev1 hev2
    simp only [hev1, hev2, List.reverse_append, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append, List.head?_cons, Option.some.injEq] at lk₁ lk₂
    rw [← lk₁, ← lk₂, heq]
  · rw [hcal] at hc₁ hc₂ lk₁ lk₂
    simp only [Exp.leak, hv₁, hp₁, hc₁, hwr₁] at lk₁
    simp only [Exp.leak, hv₂, hp₂, hc₂, hwr₂] at lk₂
    obtain ⟨ev1, hev1⟩ :=
      callExtern_world_append (s := ⟨c.ctx₁, .syscall n, hd.sig, d₁.passed, r.st₁.world, d₁.res⟩)
        (by simpa [Ctx.call] using hc₁)
    obtain ⟨ev2, hev2⟩ :=
      callExtern_world_append (s := ⟨c.ctx₂, .syscall n, hd.sig, d₂.passed, r.st₂.world, d₂.res⟩)
        (by simpa [Ctx.call] using hc₂)
    have heq :=
      extern_world_eq (s₁ := ⟨r.st₁.world, d₁.res.world, ev1⟩) (s₂ :=
        ⟨r.st₂.world, d₂.res.world, ev2⟩) prem.rel.world hworld' hev1 hev2
    dsimp only at hev1 hev2
    simp only [hev1, hev2, List.reverse_append, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append, List.head?_cons, Option.some.injEq] at lk₁ lk₂
    rw [← lk₁, ← lk₂, heq]

/-- Calls accepted by `ctCheck` satisfy `LeakLock`. -/
private theorem call_leak_eq {c : CtCtx} (ok : LockEnvAssumptions c.toLockCtx) (hd : CallHead) :
    LeakLock c (.call hd.callee hd.sig hd.args) := by
  intro r prem
  cases hcal : hd.callee with
  | fn sym =>
    rw [hcal] at prem
    exact call_fn_leak_eq ok (hd := ⟨sym, hd.sig, hd.args⟩) prem
  | externC sym => exact call_extern_leak_eq ok (.inl ⟨sym, hcal⟩) prem
  | syscall n => exact call_extern_leak_eq ok (.inr ⟨n, hcal⟩) prem

/-- If `retryBody` succeeds on `ctCheck`, there exists a monotone label tree `t'` at which the
body checks directly. -/
private theorem retryBody_ctCheck_mono {scope : Scope} {cells : List Cell} {body : Exp} :
    ∀ {n : Nat} {t : LabelTree} {o : Out},
      retryBody (fun t => ctCheck scope (⟨t, false⟩ :: cells) false body) n t = .ok o →
        ∃ t',
          (∀ v₁ v₂, Noninterference.ValAgree t v₁ v₂ → Noninterference.ValAgree t' v₁ v₂) ∧
            ctCheck scope (⟨t', false⟩ :: cells) false body = .ok o
  | 0, t, o, h => ⟨t, fun _ _ h => h, unbind_ok h⟩
  | n + 1, t, o, h => by
    simp only [retryBody] at h
    rcases hc : ctCheck scope (⟨t, false⟩ :: cells) false body with err | o' <;> simp only [hc] at h
    · cases err with
      | refuse _ => cases h
      | raise idx sel need =>
        cases idx with
        | zero =>
          simp only at h
          split at h
          · simp [refuse] at h
          · obtain ⟨t', mono, h'⟩ := retryBody_ctCheck_mono h
            exact
              ⟨t', fun v₁ v₂ hv => mono v₁ v₂ (ValAgree.mono (LabelTree.le_raiseAt t sel need) hv),
                h'⟩
        | succ _ => cases h
    · cases unbind_ok h
      exact ⟨t, fun _ _ h => h, hc⟩

/-- Unpacked bound outcomes for `letIn_ref_leak_eq`. This is data. -/
private structure CtLetRefStep where
  /-- the bound expression -/
  bound : Exp
  /-- the body expression -/
  body : Exp
  /-- the let-binding type -/
  ty : Ty
  /-- the cell produced by `refBound` -/
  cell : Cell
  /-- the optional raise-remapping target -/
  direct : Option (Nat × List Nat)
  /-- the first run's bound outcome -/
  x₁ : Outcome
  /-- the second run's bound outcome -/
  x₂ : Outcome
  /-- the first run's bound leakage trace -/
  lb₁ : LeakTrace
  /-- the second run's bound leakage trace -/
  lb₂ : LeakTrace

/-- Premises for the reference-binding branch of `letIn_leak_eq`. This is proof-only evidence. -/
private structure CtLetRefOk (c : CtCtx) (r : LeakRun) (s : CtLetRefStep) : Prop where
  /-- `refBound` succeeds with `(s.cell, s.direct)` -/
  hrb : refBound r.cells s.bound = some (.ok (s.cell, s.direct))
  /-- the remapped body check succeeds with `r.out` -/
  hbody :
    (match ctCheck c.scope (s.cell :: r.cells) false s.body, s.direct with
      | .error (.raise 0 innerSel need), some (idx, sel) =>
        Except.error (Fail.raise idx (sel ++ innerSel) need)
      | res, _ => unbind res) =
      .ok r.out
  /-- `s.bound` evaluates to `s.x₁` in the first run -/
  hb₁ : s.bound.eval c.ctx₁ r.st₁.tick = some s.x₁
  /-- `s.bound` evaluates to `s.x₂` in the second run -/
  hb₂ : s.bound.eval c.ctx₂ r.st₂.tick = some s.x₂
  /-- `s.bound` emits `s.lb₁` in the first run -/
  hlb₁ : s.bound.leak c.lctx₁ r.st₁.tick = some s.lb₁
  /-- `s.bound` emits `s.lb₂` in the second run -/
  hlb₂ : s.bound.leak c.lctx₂ r.st₂.tick = some s.lb₂

/-- A succeeding remapped reference-binding `letIn` body check implies the inner check succeeds. -/
private theorem letIn_ref_body_ok {r : Result Out} {direct : Option (Nat × List Nat)} {out : Out}
    (h :
      (match r, direct with
        | .error (.raise 0 innerSel need), some (idx, sel) =>
          Except.error (Fail.raise idx (sel ++ innerSel) need)
        | res, _ => unbind res) =
        .ok out) :
    r = .ok out := by
  cases r with
  | ok o => cases direct <;> simpa [unbind] using h
  | error e =>
    cases e with
    | refuse _ => cases direct <;> cases h
    | raise n _ _ => cases n <;> cases direct <;> cases h

/-- Reference-binding case of `letIn_leak_eq`. -/
private theorem letIn_ref_leak_eq {c : CtCtx} {r : LeakRun} {s : CtLetRefStep}
    (ihBody : LeakLock c s.body)
    (prem : LeakPremises c (expTarget c (.letIn s.ty s.bound s.body) r) r)
    (refOk : CtLetRefOk c r s) : r.tr₁ = r.tr₂ := by
  have hbody' := letIn_ref_body_ok refOk.hbody
  have hlb1_nil :=
    refBound_leak_nil (s := ⟨c.lctx₁, r.cells, s.bound, r.st₁.tick, s.lb₁⟩) (by simp [refOk.hrb])
      refOk.hlb₁
  have hlb2_nil :=
    refBound_leak_nil (s := ⟨c.lctx₂, r.cells, s.bound, r.st₂.tick, s.lb₂⟩) (by simp [refOk.hrb])
      refOk.hlb₂
  obtain ⟨w₁, hw₁, _⟩ :=
    refBound_run (s := ⟨r.cells, s.bound, s.cell, s.direct, c.ctx₁, r.st₁.tick, s.x₁⟩) refOk.hrb
      prem.rel.holds₁.tick refOk.hb₁
  obtain ⟨w₂, hw₂, _⟩ :=
    refBound_run (s := ⟨r.cells, s.bound, s.cell, s.direct, c.ctx₂, r.st₂.tick, s.x₂⟩) refOk.hrb
      prem.rel.holds₂.tick refOk.hb₂
  dsimp only at hw₁ hw₂ hlb1_nil hlb2_nil
  have hb₁' : s.bound.eval c.ctx₁ r.st₁.tick = some ⟨.normal w₁, r.st₁.tick.tick⟩ :=
    refOk.hb₁.trans (congrArg some hw₁)
  have hb₂' : s.bound.eval c.ctx₂ r.st₂.tick = some ⟨.normal w₂, r.st₂.tick.tick⟩ :=
    refOk.hb₂.trans (congrArg some hw₂)
  have eq_view : s.cell.label.allSecret = false → w₁ = w₂ := fun pub => by
    have h' :=
      prem.rel.tick.refBound_eq_view (s :=
        ⟨.w64, c.env c.oracle₁, c.env c.oracle₂, c.oracle₁, c.oracle₂, s.bound, s.cell, s.direct⟩)
        refOk.hrb pub
    rw [hb₁', hb₂'] at h'
    simpa using h'
  have relPush :=
    refBound_rel (s :=
      ⟨c.toLockCtx, r.cells, s.bound, s.cell, s.direct, r.st₁, r.st₂, w₁, w₂, r.st₁.tick.tick,
        r.st₂.tick.tick⟩)
      ⟨refOk.hrb, prem.rel, hb₁', hb₂'⟩ eq_view
  have tb₁ : ∀ x ∈ visits c.ctx₁ s.body (r.st₁.tick.tick.push w₁), Typed c.ctx₁ x := fun x hx => by
    apply prem.typed₁ x
    dsimp only [visits]
    rw [hb₁']
    exact .tail _ (List.mem_append_right _ hx)
  have tb₂ : ∀ x ∈ visits c.ctx₂ s.body (r.st₂.tick.tick.push w₂), Typed c.ctx₂ x := fun x hx => by
    apply prem.typed₂ x
    dsimp only [visits]
    rw [hb₂']
    exact .tail _ (List.mem_append_right _ hx)
  have ev₁ := prem.ev₁
  have ev₂ := prem.ev₂
  have lk₁ := prem.lk₁
  have lk₂ := prem.lk₂
  simp only [Exp.eval, hb₁', hb₂'] at ev₁ ev₂
  have hlb₁' : s.bound.leak c.lctx₁ r.st₁.tick = some [] :=
    refOk.hlb₁.trans (congrArg some hlb1_nil)
  have hlb₂' : s.bound.leak c.lctx₂ r.st₂.tick = some [] :=
    refOk.hlb₂.trans (congrArg some hlb2_nil)
  simp only [Exp.leak, hb₁', hb₂', hlb₁', hlb₂', List.nil_append] at lk₁ lk₂
  obtain ⟨y₁, hy₁, htr₁⟩ := Option.map_eq_some_iff.mp lk₁
  obtain ⟨y₂, hy₂, htr₂⟩ := Option.map_eq_some_iff.mp lk₂
  obtain ⟨z₁, hz₁, _⟩ := Option.map_eq_some_iff.mp ev₁
  obtain ⟨z₂, hz₂, _⟩ := Option.map_eq_some_iff.mp ev₂
  have hbodyEq : y₁ = y₂ :=
    ihBody ⟨s.cell :: r.cells, r.out, _, _, z₁, z₂, y₁, y₂⟩
      ⟨hbody', relPush, tb₁, tb₂, fun sym sig m => prem.calls sym sig (List.mem_append_right _ m),
        fun sym sig m => prem.callsLeak sym sig (List.mem_append_right _ m), hz₁, hz₂, hy₁, hy₂⟩
  rw [← htr₁, ← htr₂, hbodyEq]

/-- Unpacked bound data for the value-binding normal branch of `letIn_leak_eq`. This is data. -/
private structure CtLetValStep where
  /-- the surrounding let-binding run -/
  run : LeakRun
  /-- the let-binding type -/
  ty : Ty
  /-- the bound expression -/
  bound : Exp
  /-- the body expression -/
  body : Exp
  /-- the bound check outcome -/
  bOut : Out
  /-- the body retry check outcome -/
  bodyOut : Out
  /-- the first run's bound value -/
  val₁ : Val
  /-- the second run's bound value -/
  val₂ : Val
  /-- the first run's post-bound store -/
  st₁ : State
  /-- the second run's post-bound store -/
  st₂ : State
  /-- the shared bound leakage trace -/
  lb : LeakTrace

/-- Premises for `letIn_val_normal_leak_eq`. This is proof-only evidence. -/
private structure CtLetValOk (c : CtCtx) (s : CtLetValStep) : Prop where
  /-- `ctCheck` accepts `s.bound` with `s.bOut` -/
  hb : ctCheck c.scope s.run.cells false s.bound = .ok s.bOut
  /-- `retryBody` accepts `s.body` with `s.bodyOut` -/
  ho :
    retryBody (fun t => ctCheck c.scope (⟨t, false⟩ :: s.run.cells) false s.body)
        (tyLeafCount s.ty + 1) s.bOut.tree =
      .ok s.bodyOut
  /-- `s.bound` evaluates normally to `(s.val₁, s.st₁)` in the first run -/
  hb₁ : s.bound.eval c.ctx₁ s.run.st₁.tick = some ⟨.normal s.val₁, s.st₁⟩
  /-- `s.bound` evaluates normally to `(s.val₂, s.st₂)` in the second run -/
  hb₂ : s.bound.eval c.ctx₂ s.run.st₂.tick = some ⟨.normal s.val₂, s.st₂⟩
  /-- `s.bound` emits `s.lb` in the first run -/
  hlb₁ : s.bound.leak c.lctx₁ s.run.st₁.tick = some s.lb
  /-- `s.bound` emits `s.lb` in the second run -/
  hlb₂ : s.bound.leak c.lctx₂ s.run.st₂.tick = some s.lb
  /-- the post-bound stores are related under `Rel` -/
  rel : Rel ⟨c.scope.labels, s.run.cells⟩ s.st₁ s.st₂
  /-- the bound values agree at `s.bOut.tree` -/
  agree : ValAgree s.bOut.tree s.val₁ s.val₂

/-- Value-binding branch of `letIn_leak_eq` after the bound expression finishes normally. -/
private theorem letIn_val_normal_leak_eq {c : CtCtx} (ok : LockEnvAssumptions c.toLockCtx)
    {s : CtLetValStep} (ihBody : LeakLock c s.body)
    (prem : LeakPremises c (expTarget c (.letIn s.ty s.bound s.body) s.run) s.run)
    (valOk : CtLetValOk c s) : s.run.tr₁ = s.run.tr₂ := by
  have hbc := ctCheck_implies_check valOk.hb
  have free₁ :=
    (runMode (s :=
        ⟨.w64, c.oracle₁, ⟨c.scope, s.run.cells, none, false⟩, s.bound, s.bOut, s.run.st₁.tick,
          ⟨.normal s.val₁, s.st₁⟩⟩)
        ok.envOk hbc prem.rel.holds₁.tick valOk.hb₁).free
  have free₂ :=
    (runMode (s :=
        ⟨.w64, c.oracle₂, ⟨c.scope, s.run.cells, none, false⟩, s.bound, s.bOut, s.run.st₂.tick,
          ⟨.normal s.val₂, s.st₂⟩⟩)
        ok.envOk hbc prem.rel.holds₂.tick valOk.hb₂).free
  simp only [Signal.free] at free₁ free₂
  obtain ⟨t', mono, ho'⟩ := retryBody_ctCheck_mono valOk.ho
  have relPush :
    Rel ⟨c.scope.labels, ⟨t', false⟩ :: s.run.cells⟩ (s.st₁.push s.val₁) (s.st₂.push s.val₂) :=
    valOk.rel.push_free (p := ⟨t', s.val₁, s.val₂⟩) ⟨free₁, free₂, mono s.val₁ s.val₂ valOk.agree⟩
  have tb₁ : ∀ x ∈ visits c.ctx₁ s.body (s.st₁.push s.val₁), Typed c.ctx₁ x := fun x hx => by
    apply prem.typed₁ x
    dsimp only [visits]
    rw [valOk.hb₁]
    exact .tail _ (List.mem_append_right _ hx)
  have tb₂ : ∀ x ∈ visits c.ctx₂ s.body (s.st₂.push s.val₂), Typed c.ctx₂ x := fun x hx => by
    apply prem.typed₂ x
    dsimp only [visits]
    rw [valOk.hb₂]
    exact .tail _ (List.mem_append_right _ hx)
  have ev₁ := prem.ev₁
  have ev₂ := prem.ev₂
  have lk₁ := prem.lk₁
  have lk₂ := prem.lk₂
  simp only [Exp.eval, valOk.hb₁, valOk.hb₂] at ev₁ ev₂
  simp only [Exp.leak, valOk.hb₁, valOk.hb₂, valOk.hlb₁, valOk.hlb₂] at lk₁ lk₂
  obtain ⟨y₁, hy₁, htr₁⟩ := Option.map_eq_some_iff.mp lk₁
  obtain ⟨y₂, hy₂, htr₂⟩ := Option.map_eq_some_iff.mp lk₂
  obtain ⟨z₁, hz₁, _⟩ := Option.map_eq_some_iff.mp ev₁
  obtain ⟨z₂, hz₂, _⟩ := Option.map_eq_some_iff.mp ev₂
  have hbodyEq : y₁ = y₂ :=
    ihBody ⟨⟨t', false⟩ :: s.run.cells, s.bodyOut, _, _, z₁, z₂, y₁, y₂⟩
      ⟨ho', relPush, tb₁, tb₂, fun sym sig m => prem.calls sym sig (List.mem_append_right _ m),
        fun sym sig m => prem.callsLeak sym sig (List.mem_append_right _ m), hz₁, hz₂, hy₁, hy₂⟩
  rw [← htr₁, ← htr₂, hbodyEq]

/-- Evaluation and trace data for a checked value-binding initializer in `letIn_val_leak_eq`. This
is data. -/
private structure CtLetBoundRun where
  /-- the let-binding type -/
  ty : Ty
  /-- the initializer expression -/
  bound : Exp
  /-- the body expression -/
  body : Exp
  /-- the initializer check outcome -/
  bOut : Out
  /-- the first run's initializer outcome -/
  x₁ : Outcome
  /-- the second run's initializer outcome -/
  x₂ : Outcome
  /-- the first run's initializer leakage trace -/
  lb₁ : LeakTrace
  /-- the second run's initializer leakage trace -/
  lb₂ : LeakTrace

/-- Premises for the value-binding branch of `letIn_leak_eq`. This is proof-only evidence. -/
private structure CtLetBoundOk (c : CtCtx) (r : LeakRun) (s : CtLetBoundRun) : Prop where
  /-- `ctCheck` accepts `s.bound` with `s.bOut` -/
  hb : ctCheck c.scope r.cells false s.bound = .ok s.bOut
  /-- the body retry step succeeds -/
  hbody :
    (retryBody (fun t => ctCheck c.scope (⟨t, false⟩ :: r.cells) (false || s.bOut.exit) s.body)
          (tyLeafCount s.ty + 1) s.bOut.tree >>=
        fun o => pure (.at false o.tree (s.bOut.exit || o.exit))) =
      .ok r.out
  /-- `s.bound` evaluates to `s.x₁` in the first run -/
  hb₁ : s.bound.eval c.ctx₁ r.st₁.tick = some s.x₁
  /-- `s.bound` evaluates to `s.x₂` in the second run -/
  hb₂ : s.bound.eval c.ctx₂ r.st₂.tick = some s.x₂
  /-- `s.bound` emits `s.lb₁` in the first run -/
  hlb₁ : s.bound.leak c.lctx₁ r.st₁.tick = some s.lb₁
  /-- `s.bound` emits `s.lb₂` in the second run -/
  hlb₂ : s.bound.leak c.lctx₂ r.st₂.tick = some s.lb₂
  /-- the initializer satisfies `LeakLock` -/
  ihBound : LeakLock c s.bound
  /-- the body satisfies `LeakLock` -/
  ihBody : LeakLock c s.body

/-- Value-binding branch of `letIn_leak_eq`. -/
private theorem letIn_val_leak_eq {c : CtCtx} (ok : LockEnvAssumptions c.toLockCtx) {r : LeakRun}
    {s : CtLetBoundRun} (prem : LeakPremises c (expTarget c (.letIn s.ty s.bound s.body) r) r)
    (valOk : CtLetBoundOk c r s) : r.tr₁ = r.tr₂ := by
  have hbe := ctCheck_exit_false c.scope r.cells s.bound s.bOut valOk.hb
  have hbody := valOk.hbody
  simp only [hbe, Bool.false_or] at hbody
  have hlb_eq : s.lb₁ = s.lb₂ :=
    valOk.ihBound ⟨r.cells, s.bOut, r.st₁.tick, r.st₂.tick, s.x₁, s.x₂, s.lb₁, s.lb₂⟩
      ⟨valOk.hb, prem.rel.tick, fun x hx => prem.typed₁ x (.tail _ (List.mem_append_left _ hx)),
        fun x hx => prem.typed₂ x (.tail _ (List.mem_append_left _ hx)), fun sym sig m =>
        prem.calls sym sig (List.mem_append_left _ m), fun sym sig m =>
        prem.callsLeak sym sig (List.mem_append_left _ m), valOk.hb₁, valOk.hb₂, valOk.hlb₁,
        valOk.hlb₂⟩
  have lk :=
    lock (s := ⟨c.toLockCtx, s.bound, r.cells, s.bOut, r.st₁.tick, r.st₂.tick, s.x₁, s.x₂⟩)
      (ctCheck_implies_check valOk.hb) prem.rel.tick
      ⟨ok.envOk, ok.ext, ok.agree, fun x hx => prem.typed₁ x (.tail _ (List.mem_append_left _ hx)),
        fun x hx => prem.typed₂ x (.tail _ (List.mem_append_left _ hx)), fun sym sig m =>
        prem.calls sym sig (List.mem_append_left _ m), valOk.hb₁, valOk.hb₂⟩
  have hag := lk.agree hbe
  have lk₁ := prem.lk₁
  have lk₂ := prem.lk₂
  have hlb₂' : s.bound.leak c.lctx₂ r.st₂.tick = some s.lb₁ := by rw [valOk.hlb₂, hlb_eq]
  simp only [Exp.leak, valOk.hb₁, valOk.hb₂, valOk.hlb₁, hlb₂'] at lk₁ lk₂
  cases hx₁ : s.x₁ with
  | mk sig₁ x₁st =>
    cases hx₂ : s.x₂ with
    | mk sig₂ x₂st =>
      rw [hx₁] at hag lk₁
      rw [hx₂] at hag lk₂
      cases sig₁ <;> cases sig₂ <;> simp only [Agree] at hag
      · obtain ⟨o, ho, _⟩ := bind_eq_ok' hbody
        exact
          letIn_val_normal_leak_eq ok (s :=
            ⟨r, s.ty, s.bound, s.body, s.bOut, o, _, _, x₁st, x₂st, s.lb₁⟩) valOk.ihBody prem
            ⟨valOk.hb, ho, by
              rw [← hx₁]
              exact valOk.hb₁, by
              rw [← hx₂]
              exact valOk.hb₂, valOk.hlb₁, hlb₂', by simpa [hx₁, hx₂] using lk.rel, hag⟩
      · simp only [Option.some.injEq] at lk₁ lk₂
        rw [← lk₁, ← lk₂]
      · simp only [Option.some.injEq] at lk₁ lk₂
        rw [← lk₁, ← lk₂]
      · simp only [Option.some.injEq] at lk₁ lk₂
        rw [← lk₁, ← lk₂]

/-- Let bindings accepted by `ctCheck` satisfy `LeakLock`. -/
private theorem letIn_leak_eq {c : CtCtx} (ok : LockEnvAssumptions c.toLockCtx) {ty : Ty}
    {bound body : Exp} (ihBound : LeakLock c bound) (ihBody : LeakLock c body) :
    LeakLock c (.letIn ty bound body) := by
  intro r prem
  have ev₁ := prem.ev₁
  have ev₂ := prem.ev₂
  have lk₁ := prem.lk₁
  have lk₂ := prem.lk₂
  simp only [Exp.eval] at ev₁ ev₂
  simp only [Exp.leak] at lk₁ lk₂
  cases hb₁ : bound.eval c.ctx₁ r.st₁.tick with
  | none => simp [hb₁] at ev₁
  | some x₁ =>
    cases hb₂ : bound.eval c.ctx₂ r.st₂.tick with
    | none => simp [hb₂] at ev₂
    | some x₂ =>
      cases hlb₁ : bound.leak c.lctx₁ r.st₁.tick with
      | none => simp [hb₁, hlb₁] at lk₁
      | some lb₁ =>
        cases hlb₂ : bound.leak c.lctx₂ r.st₂.tick with
        | none => simp [hb₂, hlb₂] at lk₂
        | some lb₂ =>
          have h := prem.checked
          simp only [ctCheck] at h
          split at h
          · obtain ⟨cd, hlab, hbody⟩ := bind_eq_ok' h
            rename_i hrb
            exact
              letIn_ref_leak_eq (s := ⟨bound, body, ty, cd.1, cd.2, x₁, x₂, lb₁, lb₂⟩) ihBody prem
                ⟨by rw [hrb, hlab], hbody, hb₁, hb₂, hlb₁, hlb₂⟩
          · obtain ⟨b, hb, hbody⟩ := bind_eq_ok' h
            exact
              letIn_val_leak_eq ok (s := ⟨ty, bound, body, b, x₁, x₂, lb₁, lb₂⟩) prem
                ⟨hb, hbody, hb₁, hb₂, hlb₁, hlb₂, ihBound, ihBody⟩

/-- Unpacked `ctCheck` facts for an assignment expression. This is proof-only evidence. -/
private structure CtAssignOk (scope : Scope) (cells : List Cell) (p : Place) (rhs : Exp)
    (rOut : Out) (l : PlaceLabel) : Prop where
  /-- `ctCheck` accepts `rhs` with `rOut` -/
  rhsOk : ctCheck scope cells false rhs = .ok rOut
  /-- `placeLabel` accepts `p` with `l` -/
  placeOk : placeLabel cells p = .ok l
  /-- `p` has public index secrecy -/
  indexPub : l.index = false

/-- A succeeding `ctCheck` on `.assign p rhs` yields `CtAssignOk`. -/
private theorem ctCheck_assign_ok {scope : Scope} {cells : List Cell} {p : Place} {rhs : Exp}
    {out : Out} (h : ctCheck scope cells false (.assign p rhs) = .ok out) :
    ∃ rOut l, CtAssignOk scope cells p rhs rOut l := by
  simp only [ctCheck] at h
  obtain ⟨rOut, hr, h⟩ := bind_eq_ok' h
  obtain ⟨l, hl, h⟩ := bind_eq_ok' h
  split at h
  · simp [refuse] at h
  · exact ⟨rOut, l, ⟨hr, hl, by simp_all⟩⟩

/-- Two-run write step data for `assign_write_leak_eq`. This is data. -/
private structure AssignWriteLeakSite where
  /-- the target place being assigned -/
  place : Place
  /-- the checked place label -/
  label : PlaceLabel
  /-- the first value written -/
  val₁ : Val
  /-- the second value written -/
  val₂ : Val
  /-- the first post-RHS store -/
  st₁ : State
  /-- the second post-RHS store -/
  st₂ : State
  /-- the shared RHS leakage trace -/
  rhsTrace : LeakTrace
  /-- the first full assignment leakage trace -/
  tr₁ : LeakTrace
  /-- the second full assignment leakage trace -/
  tr₂ : LeakTrace

/-- Premises for `assign_write_leak_eq`. This is proof-only evidence. -/
private structure AssignWriteLeakOk (env : RelEnv) (s : AssignWriteLeakSite) : Prop where
  /-- `placeLabel` accepts `s.place` with `s.label` -/
  placeOk : placeLabel env.cells s.place = .ok s.label
  /-- `s.label.index` is public -/
  indexPub : s.label.index = false
  /-- the post-RHS stores are related -/
  rel : Rel env s.st₁ s.st₂
  /-- the first write step emits `s.tr₁` -/
  lk₁ :
    (match s.place.resolve .w64 s.st₁, s.place.leak .w64 s.st₁ with
      | some path, some pl => Option.map (fun _ => s.rhsTrace ++ pl) (s.st₁.set path s.val₁)
      | _, _ => none) =
      some s.tr₁
  /-- the second write step emits `s.tr₂` -/
  lk₂ :
    (match s.place.resolve .w64 s.st₂, s.place.leak .w64 s.st₂ with
      | some path, some pl => Option.map (fun _ => s.rhsTrace ++ pl) (s.st₂.set path s.val₂)
      | _, _ => none) =
      some s.tr₂

/-- Normal-RHS write step of `assign_leak_eq` emits identical place-index traces. -/
private theorem assign_write_leak_eq {env : RelEnv} {s : AssignWriteLeakSite}
    (ok : AssignWriteLeakOk env s) : s.tr₁ = s.tr₂ := by
  have hpeq : s.place.leak .w64 s.st₁ = s.place.leak .w64 s.st₂ :=
    Place.leak_eq (width := .w64) ok.rel s.place s.label ok.placeOk ok.indexPub
  have lk₁ := ok.lk₁
  have lk₂ := ok.lk₂
  rw [hpeq] at lk₁
  cases hp₁ : s.place.resolve .w64 s.st₁ <;> rw [hp₁] at lk₁
  · cases lk₁
  · cases hp₂ : s.place.resolve .w64 s.st₂ <;> rw [hp₂] at lk₂
    · cases lk₂
    · cases hpl : s.place.leak .w64 s.st₂ <;> rw [hpl] at lk₁ lk₂
      · cases lk₁
      · obtain ⟨_, _, htr₁⟩ := Option.map_eq_some_iff.mp lk₁
        obtain ⟨_, _, htr₂⟩ := Option.map_eq_some_iff.mp lk₂
        rw [← htr₁, ← htr₂]

/-- Place assignments accepted by `ctCheck` satisfy `LeakLock`. -/
private theorem assign_leak_eq {c : CtCtx} (ok : LockEnvAssumptions c.toLockCtx) {p : Place}
    {rhs : Exp} (ihRhs : LeakLock c rhs) : LeakLock c (.assign p rhs) := by
  intro r prem
  obtain ⟨rOut, l, asg⟩ := ctCheck_assign_ok prem.checked
  have ev₁ := prem.ev₁
  have ev₂ := prem.ev₂
  have lk₁ := prem.lk₁
  have lk₂ := prem.lk₂
  simp only [Exp.eval] at ev₁ ev₂
  simp only [Exp.leak] at lk₁ lk₂
  cases hr₁ : rhs.eval c.ctx₁ r.st₁.tick with
  | none => simp [hr₁] at ev₁
  | some x₁ =>
    cases hr₂ : rhs.eval c.ctx₂ r.st₂.tick with
    | none => simp [hr₂] at ev₂
    | some x₂ =>
      cases hlr₁ : rhs.leak c.lctx₁ r.st₁.tick with
      | none => simp [hr₁, hlr₁] at lk₁
      | some lr₁ =>
        cases hlr₂ : rhs.leak c.lctx₂ r.st₂.tick with
        | none => simp [hr₂, hlr₂] at lk₂
        | some
          lr₂ =>
          have hlr_eq : lr₁ = lr₂ :=
            ihRhs ⟨r.cells, rOut, r.st₁.tick, r.st₂.tick, x₁, x₂, lr₁, lr₂⟩
              ⟨asg.rhsOk, prem.rel.tick, fun x hx => prem.typed₁ x (.tail _ hx), fun x hx =>
                prem.typed₂ x (.tail _ hx), prem.calls, prem.callsLeak, hr₁, hr₂, hlr₁, hlr₂⟩
          subst hlr_eq
          have hre := ctCheck_exit_false c.scope r.cells rhs rOut asg.rhsOk
          have lk :=
            lock (s := ⟨c.toLockCtx, rhs, r.cells, rOut, r.st₁.tick, r.st₂.tick, x₁, x₂⟩)
              (ctCheck_implies_check asg.rhsOk) prem.rel.tick
              ⟨ok.envOk, ok.ext, ok.agree, fun x hx => prem.typed₁ x (.tail _ hx), fun x hx =>
                prem.typed₂ x (.tail _ hx), prem.calls, hr₁, hr₂⟩
          have hag := lk.agree hre
          simp only [hr₁, hr₂, hlr₁, hlr₂] at lk₁ lk₂
          rcases x₁ with ⟨sig₁, x₁st⟩
          rcases x₂ with ⟨sig₂, x₂st⟩
          cases sig₁ <;> cases sig₂ <;> simp only [Agree] at hag
          · dsimp only at lk₁ lk₂
            exact
              assign_write_leak_eq (s := ⟨p, l, _, _, x₁st, x₂st, lr₁, r.tr₁, r.tr₂⟩)
                ⟨asg.placeOk, asg.indexPub, lk.rel, lk₁, lk₂⟩
          · simp only [Option.some.injEq] at lk₁ lk₂
            rw [← lk₁, ← lk₂]
          · simp only [Option.some.injEq] at lk₁ lk₂
            rw [← lk₁, ← lk₂]
          · simp only [Option.some.injEq] at lk₁ lk₂
            rw [← lk₁, ← lk₂]

/-- Unpacked `ctCheck` facts for a sequential composition. This is proof-only evidence. -/
private structure CtSeqOk (scope : Scope) (cells : List Cell) (first second : Exp) (a b : Out) :
    Prop where
  /-- `ctCheck` accepts `first` with `a` -/
  firstOk : ctCheck scope cells false first = .ok a
  /-- `a.exit` is false -/
  firstNoExit : a.exit = false
  /-- `ctCheck` accepts `second` with `b` -/
  secondOk : ctCheck scope cells false second = .ok b

/-- A succeeding `ctCheck` on `.seq first second` yields `CtSeqOk`. -/
private theorem ctCheck_seq_ok {scope : Scope} {cells : List Cell} {first second : Exp} {out : Out}
    (h : ctCheck scope cells false (.seq first second) = .ok out) :
    ∃ a b, CtSeqOk scope cells first second a b := by
  simp only [ctCheck] at h
  obtain ⟨a, ha, h⟩ := bind_eq_ok' h
  have hae := ctCheck_exit_false scope cells first a ha
  simp only [hae, Bool.false_or] at h
  obtain ⟨b, hb, _⟩ := bind_eq_ok' h
  exact ⟨a, b, ⟨ha, hae, hb⟩⟩

/-- Normal-first continuation data for `seq_normal_leak_eq`. This is data. -/
private structure SeqContStep where
  /-- the first expression -/
  first : Exp
  /-- the second expression -/
  second : Exp
  /-- the second expression's check outcome -/
  secondOut : Out
  /-- the first run's normal value -/
  v₁ : Val
  /-- the second run's normal value -/
  v₂ : Val
  /-- the first run's store after `first` -/
  st₁ : State
  /-- the second run's store after `first` -/
  st₂ : State
  /-- the shared leakage trace of `first` -/
  lf : LeakTrace

/-- Premises for `seq_normal_leak_eq`. This is proof-only evidence. -/
private structure SeqContOk (c : CtCtx) (r : LeakRun) (s : SeqContStep) : Prop where
  /-- `ctCheck` accepts `s.second` with `s.secondOut` -/
  secondOk : ctCheck c.scope r.cells false s.second = .ok s.secondOut
  /-- the post-`first` stores are related -/
  rel : Rel ⟨c.scope.labels, r.cells⟩ s.st₁ s.st₂
  /-- `s.first` evaluated normally to `(s.v₁, s.st₁)` in the first run -/
  hf₁ : s.first.eval c.ctx₁ r.st₁.tick = some ⟨.normal s.v₁, s.st₁⟩
  /-- `s.first` evaluated normally to `(s.v₂, s.st₂)` in the second run -/
  hf₂ : s.first.eval c.ctx₂ r.st₂.tick = some ⟨.normal s.v₂, s.st₂⟩
  /-- `s.first` emitted `s.lf` in the first run -/
  hlf₁ : s.first.leak c.lctx₁ r.st₁.tick = some s.lf
  /-- `s.first` emitted `s.lf` in the second run -/
  hlf₂ : s.first.leak c.lctx₂ r.st₂.tick = some s.lf

/-- Normal continuation step of `seq_leak_eq` emits identical traces. -/
private theorem seq_normal_leak_eq {c : CtCtx} {r : LeakRun} {s : SeqContStep}
    (ihSecond : LeakLock c s.second)
    (prem : LeakPremises c (expTarget c (.seq s.first s.second) r) r) (ok : SeqContOk c r s) :
    r.tr₁ = r.tr₂ := by
  have ev₁ := prem.ev₁
  have ev₂ := prem.ev₂
  have lk₁ := prem.lk₁
  have lk₂ := prem.lk₂
  simp only [Exp.eval, ok.hf₁, ok.hf₂] at ev₁ ev₂
  simp only [Exp.leak, ok.hf₁, ok.hf₂, ok.hlf₁, ok.hlf₂] at lk₁ lk₂
  obtain ⟨ls₁, hls₁, htr₁⟩ := Option.map_eq_some_iff.mp lk₁
  obtain ⟨ls₂, hls₂, htr₂⟩ := Option.map_eq_some_iff.mp lk₂
  have ts₁ : ∀ x ∈ visits c.ctx₁ s.second s.st₁, Typed c.ctx₁ x := fun x hx => by
    apply prem.typed₁ x
    dsimp only [visits]
    rw [ok.hf₁]
    exact .tail _ (List.mem_append_right _ hx)
  have ts₂ : ∀ x ∈ visits c.ctx₂ s.second s.st₂, Typed c.ctx₂ x := fun x hx => by
    apply prem.typed₂ x
    dsimp only [visits]
    rw [ok.hf₂]
    exact .tail _ (List.mem_append_right _ hx)
  have hsecEq : ls₁ = ls₂ :=
    ihSecond ⟨r.cells, s.secondOut, s.st₁, s.st₂, r.res₁, r.res₂, ls₁, ls₂⟩
      ⟨ok.secondOk, ok.rel, ts₁, ts₂, fun sym sig m =>
        prem.calls sym sig (List.mem_append_right _ m), fun sym sig m =>
        prem.callsLeak sym sig (List.mem_append_right _ m), ev₁, ev₂, hls₁, hls₂⟩
  rw [← htr₁, ← htr₂, hsecEq]

/-- Sequential compositions accepted by `ctCheck` satisfy `LeakLock`. -/
private theorem seq_leak_eq {c : CtCtx} (ok : LockEnvAssumptions c.toLockCtx) {first second : Exp}
    (ihFirst : LeakLock c first) (ihSecond : LeakLock c second) :
    LeakLock c (.seq first second) := by
  intro r prem
  obtain ⟨a, b, sq⟩ := ctCheck_seq_ok prem.checked
  have ev₁ := prem.ev₁
  have ev₂ := prem.ev₂
  have lk₁ := prem.lk₁
  have lk₂ := prem.lk₂
  simp only [Exp.eval] at ev₁ ev₂
  simp only [Exp.leak] at lk₁ lk₂
  cases hf₁ : first.eval c.ctx₁ r.st₁.tick with
  | none => simp [hf₁] at ev₁
  | some x₁ =>
    cases hf₂ : first.eval c.ctx₂ r.st₂.tick with
    | none => simp [hf₂] at ev₂
    | some x₂ =>
      cases hlf₁ : first.leak c.lctx₁ r.st₁.tick with
      | none => simp [hf₁, hlf₁] at lk₁
      | some lf₁ =>
        cases hlf₂ : first.leak c.lctx₂ r.st₂.tick with
        | none => simp [hf₂, hlf₂] at lk₂
        | some
          lf₂ =>
          have hlf_eq : lf₁ = lf₂ :=
            ihFirst ⟨r.cells, a, r.st₁.tick, r.st₂.tick, x₁, x₂, lf₁, lf₂⟩
              ⟨sq.firstOk, prem.rel.tick, fun x hx =>
                prem.typed₁ x (.tail _ (List.mem_append_left _ hx)), fun x hx =>
                prem.typed₂ x (.tail _ (List.mem_append_left _ hx)), fun sym sig m =>
                prem.calls sym sig (List.mem_append_left _ m), fun sym sig m =>
                prem.callsLeak sym sig (List.mem_append_left _ m), hf₁, hf₂, hlf₁, hlf₂⟩
          subst hlf_eq
          have lk :=
            lock (s := ⟨c.toLockCtx, first, r.cells, a, r.st₁.tick, r.st₂.tick, x₁, x₂⟩)
              (ctCheck_implies_check sq.firstOk) prem.rel.tick
              ⟨ok.envOk, ok.ext, ok.agree, fun x hx =>
                prem.typed₁ x (.tail _ (List.mem_append_left _ hx)), fun x hx =>
                prem.typed₂ x (.tail _ (List.mem_append_left _ hx)), fun sym sig m =>
                prem.calls sym sig (List.mem_append_left _ m), hf₁, hf₂⟩
          have hag := lk.agree sq.firstNoExit
          simp only [hf₁, hf₂, hlf₁, hlf₂] at lk₁ lk₂
          rcases x₁ with ⟨sig₁, x₁st⟩
          rcases x₂ with ⟨sig₂, x₂st⟩
          cases sig₁ <;> cases sig₂ <;> simp only [Agree] at hag
          · exact
              seq_normal_leak_eq (s := ⟨first, second, b, _, _, x₁st, x₂st, lf₁⟩) ihSecond prem
                ⟨sq.secondOk, lk.rel, hf₁, hf₂, hlf₁, hlf₂⟩
          · simp only [Option.some.injEq] at lk₁ lk₂
            rw [← lk₁, ← lk₂]
          · simp only [Option.some.injEq] at lk₁ lk₂
            rw [← lk₁, ← lk₂]
          · simp only [Option.some.injEq] at lk₁ lk₂
            rw [← lk₁, ← lk₂]

/-- Unpacked `ctCheck` outputs for a conditional expression. This is data. -/
private structure CtIteData where
  /-- the checked condition label tree -/
  condTree : LabelTree
  /-- the checked `then`-branch outcome -/
  thenOut : Out
  /-- the checked `else`-branch outcome -/
  elseOut : Out

/-- Unpacked `ctCheck` facts for a conditional expression. This is proof-only evidence. -/
private structure CtIteOk (scope : Scope) (cells : List Cell) (cond : Atom) (t e : Exp)
    (d : CtIteData) : Prop where
  /-- `atomLabel` accepts `cond` with `d.condTree` -/
  condOk : atomLabel cells cond = .ok d.condTree
  /-- `cond` is public -/
  condPub : d.condTree.isSecret = false
  /-- `ctCheck` accepts `t` with `d.thenOut` -/
  thenOk : ctCheck scope cells false t = .ok d.thenOut
  /-- `ctCheck` accepts `e` with `d.elseOut` -/
  elseOk : ctCheck scope cells false e = .ok d.elseOut

/-- A succeeding `ctCheck` on `.ite cond t e` yields `CtIteData` and `CtIteOk`. -/
private theorem ctCheck_ite_ok {scope : Scope} {cells : List Cell} {cond : Atom} {t e : Exp}
    {out : Out} (h : ctCheck scope cells false (.ite cond t e) = .ok out) :
    ∃ d : CtIteData, CtIteOk scope cells cond t e d := by
  simp only [ctCheck] at h
  obtain ⟨lc, hlc, h⟩ := bind_eq_ok' h
  split at h
  · simp [refuse] at h
  · obtain ⟨ot, hot, h⟩ := bind_eq_ok' h
    obtain ⟨oe, hoe, _⟩ := bind_eq_ok' h
    exact ⟨⟨lc, ot, oe⟩, ⟨hlc, by simp_all, hot, hoe⟩⟩

/-- Visits of the `else` branch are typed when the conditional visit list is typed. -/
private theorem visits_ite_else {ctx : Ctx} {cond : Atom} {t e : Exp} {st : State}
    (hc : cond.evalScalar ctx.width st.cells .bool = some 0)
    (ht : ∀ x ∈ visits ctx (.ite cond t e) st, Typed ctx x) :
    ∀ x ∈ visits ctx e st.tick, Typed ctx x := fun x hx =>
  ht x
    (by
      dsimp only [visits]
      rw [hc]
      exact .tail _ hx)

/-- Visits of the `then` branch are typed when the conditional visit list is typed. -/
private theorem visits_ite_then {ctx : Ctx} {cond : Atom} {t e : Exp} {st : State}
    (hc : cond.evalScalar ctx.width st.cells .bool = some 1)
    (ht : ∀ x ∈ visits ctx (.ite cond t e) st, Typed ctx x) :
    ∀ x ∈ visits ctx t st.tick, Typed ctx x := fun x hx =>
  ht x
    (by
      dsimp only [visits]
      rw [hc]
      exact .tail _ hx)

/-- Conditionals accepted by `ctCheck` satisfy `LeakLock`. -/
private theorem ite_leak_eq {c : CtCtx} {cond : Atom} {t e : Exp} (ihT : LeakLock c t)
    (ihE : LeakLock c e) : LeakLock c (.ite cond t e) := by
  intro r prem
  obtain ⟨d, iteOk⟩ := ctCheck_ite_ok prem.checked
  have hc_eq :=
    prem.rel.atom_scalar (q := ⟨.w64, cond, d.condTree⟩) (ty := .bool) ⟨iteOk.condOk, iteOk.condPub⟩
  have ev₁ := prem.ev₁
  have ev₂ := prem.ev₂
  have lk₁ := prem.lk₁
  have lk₂ := prem.lk₂
  simp only [Exp.eval] at ev₁ ev₂
  simp only [Exp.leak] at lk₁ lk₂
  rw [hc_eq] at ev₁ lk₁
  cases hc : cond.evalScalar .w64 r.st₂.cells .bool with
  | none => simp [hc] at ev₁
  | some v =>
    rw [hc] at ev₁ ev₂ lk₁ lk₂
    have hc₁ : cond.evalScalar .w64 r.st₁.cells .bool = some v := by rw [hc_eq, hc]
    cases v with
    | zero =>
      obtain ⟨le₁, hle₁, htr₁⟩ := Option.map_eq_some_iff.mp lk₁
      obtain ⟨le₂, hle₂, htr₂⟩ := Option.map_eq_some_iff.mp lk₂
      have hbr : le₁ = le₂ :=
        ihE ⟨r.cells, d.elseOut, r.st₁.tick, r.st₂.tick, r.res₁, r.res₂, le₁, le₂⟩
          ⟨iteOk.elseOk, prem.rel.tick, visits_ite_else hc₁ prem.typed₁,
            visits_ite_else hc prem.typed₂, fun sym sig m =>
            prem.calls sym sig (List.mem_append_right _ m), fun sym sig m =>
            prem.callsLeak sym sig (List.mem_append_right _ m), ev₁, ev₂, hle₁, hle₂⟩
      rw [← htr₁, ← htr₂, hbr]
    | succ v' =>
      cases v' with
      | zero =>
        obtain ⟨lt₁, hlt₁, htr₁⟩ := Option.map_eq_some_iff.mp lk₁
        obtain ⟨lt₂, hlt₂, htr₂⟩ := Option.map_eq_some_iff.mp lk₂
        have hbr : lt₁ = lt₂ :=
          ihT ⟨r.cells, d.thenOut, r.st₁.tick, r.st₂.tick, r.res₁, r.res₂, lt₁, lt₂⟩
            ⟨iteOk.thenOk, prem.rel.tick, visits_ite_then hc₁ prem.typed₁,
              visits_ite_then hc prem.typed₂, fun sym sig m =>
              prem.calls sym sig (List.mem_append_left _ m), fun sym sig m =>
              prem.callsLeak sym sig (List.mem_append_left _ m), ev₁, ev₂, hlt₁, hlt₂⟩
        rw [← htr₁, ← htr₂, hbr]
      | succ _ => simp at ev₁

/-- Unpacked `ctCheck` facts for an enum match. This is proof-only evidence. -/
private structure CtMatchEnumOk (scope : Scope) (cells : List Cell) (p : Place) (arms : ExpList)
    (l : PlaceLabel) (o : Out) : Prop where
  /-- `placeLabel` accepts `p` with `l` -/
  placeOk : placeLabel cells p = .ok l
  /-- `l.tree` is public -/
  treePub : l.tree.isSecret = false
  /-- `l.index` is public -/
  indexPub : l.index = false
  /-- `ctCheckArms` accepts `arms` with `o` -/
  armsOk : ctCheckArms scope (⟨.leaf false, false⟩ :: cells) false arms = .ok o

/-- A succeeding `ctCheck` on `.matchEnum p arms` yields `CtMatchEnumOk`. -/
private theorem ctCheck_matchEnum_ok {scope : Scope} {cells : List Cell} {p : Place}
    {arms : ExpList} {out : Out} (h : ctCheck scope cells false (.matchEnum p arms) = .ok out) :
    ∃ l o, CtMatchEnumOk scope cells p arms l o := by
  simp only [ctCheck] at h
  obtain ⟨l, hl, h⟩ := bind_eq_ok' h
  split at h
  · simp [refuse] at h
  · have hl' : l.tree.isSecret = false ∧ l.index = false := by
      cases a : l.tree.isSecret <;> cases b : l.index <;> simp_all
    obtain ⟨o, ho, _⟩ := bind_eq_ok' h
    exact ⟨l, o, ⟨hl, hl'.1, hl'.2, unbind_ok ho⟩⟩

/-- Resolved enum scrutinee data for `matchEnum_arm_leak_eq`. This is data. -/
private structure CtMatchArmStep where
  /-- the scrutinee place -/
  place : Place
  /-- the checked scrutinee label -/
  label : PlaceLabel
  /-- the match arms -/
  arms : ExpList
  /-- the checked arms outcome -/
  armsOut : Out
  /-- the resolved scrutinee path -/
  path : Path
  /-- the enum tag -/
  tag : Nat
  /-- the enum payload -/
  payload : Val
  /-- the shared place-index leakage trace -/
  placeLeak : LeakTrace

/-- Premises linking `CtMatchArmStep` to the two runs of `.matchEnum`. This is proof-only
evidence. -/
private structure CtMatchArmOk (c : CtCtx) (r : LeakRun) (s : CtMatchArmStep) : Prop where
  /-- `placeLabel` accepts `s.place` with `s.label` -/
  placeOk : placeLabel r.cells s.place = .ok s.label
  /-- `ctCheckArms` accepts `s.arms` with `s.armsOut` -/
  armsOk : ctCheckArms c.scope (⟨.leaf false, false⟩ :: r.cells) false s.arms = .ok s.armsOut
  /-- `s.place` resolves to `s.path` in the first store -/
  res₁ : s.place.resolve .w64 r.st₁ = some s.path
  /-- `s.place` resolves to `s.path` in the second store -/
  res₂ : s.place.resolve .w64 r.st₂ = some s.path
  /-- both stores read equal values at `s.path` -/
  getEq : r.st₁.get s.path = r.st₂.get s.path
  /-- the second store reads `.enum s.tag s.payload` at `s.path` -/
  valEq : r.st₂.get s.path = some (.enum s.tag s.payload)
  /-- `s.place` emits `s.placeLeak` in the first store -/
  plk₁ : s.place.leak .w64 r.st₁ = some s.placeLeak
  /-- `s.place` emits `s.placeLeak` in the second store -/
  plk₂ : s.place.leak .w64 r.st₂ = some s.placeLeak

/-- Arm evaluation step of `matchEnum_leak_eq` emits identical traces. -/
private theorem matchEnum_arm_leak_eq {c : CtCtx} {r : LeakRun} {s : CtMatchArmStep}
    (ihArms : ArmsLeakLock c s.arms)
    (prem : LeakPremises c (expTarget c (.matchEnum s.place s.arms) r) r)
    (ok : CtMatchArmOk c r s) : r.tr₁ = r.tr₂ := by
  have ev₁ := prem.ev₁
  have ev₂ := prem.ev₂
  have lk₁ := prem.lk₁
  have lk₂ := prem.lk₂
  simp only [Exp.eval, ok.res₁, ok.res₂, ok.getEq, ok.valEq] at ev₁ ev₂
  simp only [Exp.leak, ok.res₁, ok.res₂, ok.plk₁, ok.plk₂, ok.getEq, ok.valEq] at lk₁ lk₂
  obtain ⟨la₁, hla₁, htr₁⟩ := Option.map_eq_some_iff.mp lk₁
  obtain ⟨la₂, hla₂, htr₂⟩ := Option.map_eq_some_iff.mp lk₂
  obtain ⟨y₁, hy₁, _⟩ := Option.map_eq_some_iff.mp ev₁
  obtain ⟨y₂, hy₂, _⟩ := Option.map_eq_some_iff.mp ev₂
  have free : refFree s.payload = true := by
    have hres₂ :=
      prem.rel.holds₂.resolve (q := ⟨.w64, s.place, s.label, s.path⟩) ⟨ok.placeOk, ok.res₂⟩
    simpa [Borrow.NoAlias.pointsBelow] using
      prem.rel.holds₂.get_free (pr := ⟨s.path, s.label.tree, .enum s.tag s.payload⟩) hres₂ ok.valEq
  have relPush :=
    prem.rel.tick.push_free (p := ⟨.leaf false, s.payload, s.payload⟩)
      ⟨free, free, ValAgree.refl _ _⟩
  have ta₁ : ∀ x ∈ visitArm c.ctx₁ s.arms s.tag (r.st₁.tick.push s.payload), Typed c.ctx₁ x :=
    fun x hx =>
    prem.typed₁ x
      (by
        dsimp only [visits]
        simp only [ok.res₁, ok.getEq, ok.valEq]
        exact .tail _ hx)
  have ta₂ : ∀ x ∈ visitArm c.ctx₂ s.arms s.tag (r.st₂.tick.push s.payload), Typed c.ctx₂ x :=
    fun x hx =>
    prem.typed₂ x
      (by
        dsimp only [visits]
        simp only [ok.res₂, ok.valEq]
        exact .tail _ hx)
  have harm : la₁ = la₂ :=
    ihArms s.tag ⟨⟨.leaf false, false⟩ :: r.cells, s.armsOut, _, _, y₁, y₂, la₁, la₂⟩
      ⟨ok.armsOk, relPush, ta₁, ta₂, prem.calls, prem.callsLeak, hy₁, hy₂, hla₁, hla₂⟩
  rw [← htr₁, ← htr₂, harm]

/-- Enum matches accepted by `ctCheck` satisfy `LeakLock`. -/
private theorem matchEnum_leak_eq {c : CtCtx} {p : Place} {arms : ExpList}
    (ihArms : ArmsLeakLock c arms) : LeakLock c (.matchEnum p arms) := by
  intro r prem
  obtain ⟨l, o, mc⟩ := ctCheck_matchEnum_ok prem.checked
  have hpeq := Place.leak_eq (width := .w64) prem.rel p l mc.placeOk mc.indexPub
  obtain ⟨hres, hget⟩ :=
    place_eq_ct (pc := ⟨.w64, p, l⟩) prem.rel
      ⟨mc.placeOk, LabelTree.not_allSecret_of_not_isSecret mc.treePub, mc.indexPub⟩ mc.treePub
  have ev₁ := prem.ev₁
  have lk₂ := prem.lk₂
  simp only [Exp.eval] at ev₁
  simp only [Exp.leak] at lk₂
  cases hp₁ : p.resolve .w64 r.st₁ with
  | none => simp [hp₁] at ev₁
  | some path =>
    have hp₂ : p.resolve .w64 r.st₂ = some path := by rw [← hres, hp₁]
    have hg := hget path hp₁
    rw [hp₁] at ev₁
    dsimp only at ev₁
    rw [hg] at ev₁
    rw [hp₂] at lk₂
    cases hlp₂ : p.leak .w64 r.st₂ with
    | none => simp [hlp₂] at lk₂
    | some lp₂ =>
      cases hval : r.st₂.get path with
      | none => simp [hval] at ev₁
      | some v =>
        rw [hval] at ev₁
        cases v with
        | enum tag payload =>
          exact
            matchEnum_arm_leak_eq (s := ⟨p, l, arms, o, path, tag, payload, lp₂⟩) ihArms prem
              ⟨mc.placeOk, mc.armsOk, hp₁, hp₂, hg, hval, by rw [hpeq, hlp₂], hlp₂⟩
        | _ => simp at ev₁

/-- Unpacked `ctCheck` outputs for a switch expression. This is data. -/
private structure CtSwitchData where
  /-- the checked scrutinee label tree -/
  scrutTree : LabelTree
  /-- the checked case-arms outcome -/
  armsOut : Out
  /-- the checked default-arm outcome -/
  dfltOut : Out

/-- Unpacked `ctCheck` facts for a switch expression. This is proof-only evidence. -/
private structure CtSwitchOk (scope : Scope) (cells : List Cell) (sw : TypeSound.SwitchExpr)
    (d : CtSwitchData) : Prop where
  /-- `atomLabel` accepts `sw.head.scrut` with `d.scrutTree` -/
  scrutOk : atomLabel cells sw.head.scrut = .ok d.scrutTree
  /-- the scrutinee is public -/
  scrutPub : d.scrutTree.isSecret = false
  /-- `ctCheckArms` accepts `sw.arms` with `d.armsOut` -/
  armsOk : ctCheckArms scope cells false sw.arms = .ok d.armsOut
  /-- `ctCheck` accepts `sw.dflt` with `d.dfltOut` -/
  dfltOk : ctCheck scope cells false sw.dflt = .ok d.dfltOut

/-- A succeeding `ctCheck` on a `.switch` expression yields `CtSwitchData` and `CtSwitchOk`. -/
private theorem ctCheck_switch_ok {scope : Scope} {cells : List Cell} {sw : TypeSound.SwitchExpr}
    {out : Out}
    (h :
      ctCheck scope cells false (.switch sw.head.scrut sw.head.cases sw.arms sw.dflt) = .ok out) :
    ∃ d : CtSwitchData, CtSwitchOk scope cells sw d := by
  simp only [ctCheck] at h
  obtain ⟨la, hla, h⟩ := bind_eq_ok' h
  split at h
  · simp [refuse] at h
  · obtain ⟨oa, hoa, h⟩ := bind_eq_ok' h
    obtain ⟨od, hod, _⟩ := bind_eq_ok' h
    exact ⟨⟨la, oa, od⟩, ⟨hla, by simp_all, hoa, hod⟩⟩

/-- Visits of the selected switch branch are typed when the whole `.switch` visit list is
typed. -/
private theorem switch_branch_typed {ctx : Ctx} {sw : TypeSound.SwitchExpr} {st : State} {n : Nat}
    (hn : sw.head.scrut.evalNat ctx.width st.cells = some n)
    (ht : ∀ x ∈ visits ctx (.switch sw.head.scrut sw.head.cases sw.arms sw.dflt) st, Typed ctx x) :
    (firstCase sw.head.cases n = none → ∀ x ∈ visits ctx sw.dflt st.tick, Typed ctx x) ∧
      (∀ k,
        firstCase sw.head.cases n = some k →
          ∀ x ∈ visitArm ctx sw.arms k st.tick, Typed ctx x) := by
  refine ⟨fun hfc x hx => ht x ?_, fun k hfc x hx => ht x ?_⟩
  · dsimp only [visits]
    simp only [hn, hfc]
    exact .tail _ hx
  · dsimp only [visits]
    simp only [hn, hfc]
    exact .tail _ hx

/-- Switches accepted by `ctCheck` satisfy `LeakLock`. -/
private theorem switch_leak_eq {c : CtCtx} {sw : TypeSound.SwitchExpr}
    (ihArms : ArmsLeakLock c sw.arms) (ihDflt : LeakLock c sw.dflt) :
    LeakLock c (.switch sw.head.scrut sw.head.cases sw.arms sw.dflt) := by
  intro r prem
  obtain ⟨d, swOk⟩ := ctCheck_switch_ok (sw := sw) prem.checked
  have ha_eq :=
    prem.rel.atom_nat (q := ⟨.w64, sw.head.scrut, d.scrutTree⟩) ⟨swOk.scrutOk, swOk.scrutPub⟩
  have ev₁ := prem.ev₁
  have ev₂ := prem.ev₂
  have lk₁ := prem.lk₁
  have lk₂ := prem.lk₂
  simp only [Exp.eval] at ev₁ ev₂
  simp only [Exp.leak] at lk₁ lk₂
  rw [ha_eq] at ev₁ lk₁
  cases hn : sw.head.scrut.evalNat .w64 r.st₂.cells with
  | none => simp [hn] at ev₁
  | some n =>
    rw [hn] at ev₁ ev₂ lk₁ lk₂
    have hn₁ : sw.head.scrut.evalNat .w64 r.st₁.cells = some n := by rw [ha_eq, hn]
    have tb₁ := switch_branch_typed hn₁ prem.typed₁
    have tb₂ := switch_branch_typed hn prem.typed₂
    cases hfc : firstCase sw.head.cases n with
    | none =>
      simp only [hfc] at ev₁ ev₂ lk₁ lk₂
      obtain ⟨ld₁, hld₁, htr₁⟩ := Option.map_eq_some_iff.mp lk₁
      obtain ⟨ld₂, hld₂, htr₂⟩ := Option.map_eq_some_iff.mp lk₂
      have hdflt : ld₁ = ld₂ :=
        ihDflt ⟨r.cells, d.dfltOut, r.st₁.tick, r.st₂.tick, r.res₁, r.res₂, ld₁, ld₂⟩
          ⟨swOk.dfltOk, prem.rel.tick, tb₁.1 hfc, tb₂.1 hfc, fun sym sig m =>
            prem.calls sym sig (List.mem_append_right _ m), fun sym sig m =>
            prem.callsLeak sym sig (List.mem_append_right _ m), ev₁, ev₂, hld₁, hld₂⟩
      rw [← htr₁, ← htr₂, hdflt]
    | some k =>
      simp only [hfc] at ev₁ ev₂ lk₁ lk₂
      obtain ⟨la₁, hla₁, htr₁⟩ := Option.map_eq_some_iff.mp lk₁
      obtain ⟨la₂, hla₂, htr₂⟩ := Option.map_eq_some_iff.mp lk₂
      have harm : la₁ = la₂ :=
        ihArms k ⟨r.cells, d.armsOut, r.st₁.tick, r.st₂.tick, r.res₁, r.res₂, la₁, la₂⟩
          ⟨swOk.armsOk, prem.rel.tick, tb₁.2 k hfc, tb₂.2 k hfc, fun sym sig m =>
            prem.calls sym sig (List.mem_append_left _ m), fun sym sig m =>
            prem.callsLeak sym sig (List.mem_append_left _ m), ev₁, ev₂, hla₁, hla₂⟩
      rw [← htr₁, ← htr₂, harm]

/-- Unpacked `ctCheck` outputs for a loop expression. This is data. -/
private structure CtLoopData where
  /-- the checked lower-bound label tree -/
  loTree : LabelTree
  /-- the checked upper-bound label tree -/
  hiTree : LabelTree
  /-- the checked loop-body outcome -/
  bodyOut : Out

/-- Unpacked `ctCheck` facts for a loop expression. This is proof-only evidence. -/
private structure CtLoopOk (scope : Scope) (cells : List Cell) (lp : LoopParts) (d : CtLoopData) :
    Prop where
  /-- `atomLabel` accepts `lp.lo` with `d.loTree` -/
  loOk : atomLabel cells lp.lo = .ok d.loTree
  /-- `atomLabel` accepts `lp.hi` with `d.hiTree` -/
  hiOk : atomLabel cells lp.hi = .ok d.hiTree
  /-- the lower bound is public -/
  loPub : d.loTree.isSecret = false
  /-- the upper bound is public -/
  hiPub : d.hiTree.isSecret = false
  /-- `ctCheck` accepts `lp.body` with a public counter cell -/
  bodyOk : ctCheck scope (⟨.leaf false, false⟩ :: cells) false lp.body = .ok d.bodyOut

/-- A succeeding `ctCheck` on a `.loop` expression yields `CtLoopData` and `CtLoopOk`. -/
private theorem ctCheck_loop_ok {scope : Scope} {cells : List Cell} {lp : LoopParts} {out : Out}
    (h : ctCheck scope cells false (.loop lp.ty lp.lo lp.hi lp.limit lp.body) = .ok out) :
    ∃ d : CtLoopData, CtLoopOk scope cells lp d := by
  simp only [ctCheck] at h
  obtain ⟨llo, hllo, h1⟩ := bind_eq_ok' h
  obtain ⟨lhi, hlhi, h2⟩ := bind_eq_ok' h1
  split at h2
  · simp [refuse] at h2
  · have hll' : llo.isSecret = false ∧ lhi.isSecret = false := by
      cases a : llo.isSecret <;> cases b : lhi.isSecret <;> simp_all
    obtain ⟨o, ho, _⟩ := bind_eq_ok' h2
    exact ⟨⟨llo, lhi, o⟩, ⟨hllo, hlhi, hll'.1, hll'.2, unbind_ok ho⟩⟩

/-- Loops accepted by `ctCheck` satisfy `LeakLock`. -/
private theorem loop_leak_eq {c : CtCtx} (ok : LockEnvAssumptions c.toLockCtx) {lp : LoopParts}
    (ihBody : LeakLock c lp.body) : LeakLock c (.loop lp.ty lp.lo lp.hi lp.limit lp.body) := by
  intro r prem
  obtain ⟨d, lpOk⟩ := ctCheck_loop_ok (lp := lp) prem.checked
  have hlo_eq :=
    prem.rel.atom_scalar (q := ⟨.w64, lp.lo, d.loTree⟩) (ty := lp.ty) ⟨lpOk.loOk, lpOk.loPub⟩
  have hhi_eq :=
    prem.rel.atom_scalar (q := ⟨.w64, lp.hi, d.hiTree⟩) (ty := lp.ty) ⟨lpOk.hiOk, lpOk.hiPub⟩
  have ev₁ := prem.ev₁
  have ev₂ := prem.ev₂
  have lk₁ := prem.lk₁
  have lk₂ := prem.lk₂
  simp only [Exp.eval] at ev₁ ev₂
  simp only [Exp.leak] at lk₁ lk₂
  rw [hlo_eq, hhi_eq] at ev₁ lk₁
  cases hl : lp.lo.evalScalar .w64 r.st₂.cells lp.ty with
  | none => simp [hl] at ev₁
  | some l =>
    cases hh : lp.hi.evalScalar .w64 r.st₂.cells lp.ty with
    | none => simp [hl, hh] at ev₁
    | some hi_v =>
      rw [hl, hh] at ev₁ ev₂ lk₁ lk₂
      by_cases hlim : hi_v - l ≤ lp.limit <;>
        simp only [hlim, ite_true, ite_false] at ev₁ ev₂ lk₁ lk₂
      · obtain ⟨lb₁, hlb₁, htr₁⟩ := Option.map_eq_some_iff.mp lk₁
        obtain ⟨lb₂, hlb₂, htr₂⟩ := Option.map_eq_some_iff.mp lk₂
        have hiter : lb₁ = lb₂ :=
          iterateLeak_eq ok ihBody (hi_v - l) l
            ⟨r.cells, d.bodyOut, r.st₁.tick, r.st₂.tick, r.res₁, r.res₂, lb₁, lb₂⟩
            ⟨lpOk.bodyOk, prem.rel.tick, fun x hx =>
              prem.typed₁ x
                (by
                  dsimp only [visits]
                  simp only [hlo_eq, hhi_eq, hl, hh, hlim, ite_true]
                  exact .tail _ hx),
              fun x hx =>
              prem.typed₂ x
                (by
                  dsimp only [visits]
                  simp only [hl, hh, hlim, ite_true]
                  exact .tail _ hx),
              prem.calls, prem.callsLeak, ev₁, ev₂, hlb₁, hlb₂⟩
        rw [← htr₁, ← htr₂, hiter]
      · cases ev₁

mutual
/-- Every two runs of a `ctCheck`-accepted term under related stores and agreeing oracles emit
identical leakage traces. -/
private theorem exp_leak_eq {c : CtCtx} (ok : LockEnvAssumptions c.toLockCtx) :
    (e : Exp) → LeakLock c e
  | .atom _ | .checked .. | .un .. | .mk .. | .ctor .. | .brk | .cont | .ret _ =>
    const_leak_lock rfl
  | .bin op ty lhs rhs => bin_leak_eq op ty lhs rhs
  | .read p => read_leak_eq p
  | .borrow .. | .borrow2 .. | .slice .. => fun _ p => by
    have h := p.checked
    simp [ctCheck, refuse] at h
  | .len p => len_leak_eq p
  | .call callee sig args => call_leak_eq ok ⟨callee, sig, args⟩
  | .letIn _ bound body => letIn_leak_eq ok (exp_leak_eq ok bound) (exp_leak_eq ok body)
  | .assign _ rhs => assign_leak_eq ok (exp_leak_eq ok rhs)
  | .seq first second => seq_leak_eq ok (exp_leak_eq ok first) (exp_leak_eq ok second)
  | .ite _ t e => ite_leak_eq (exp_leak_eq ok t) (exp_leak_eq ok e)
  | .matchEnum _ arms => matchEnum_leak_eq (expList_leakArm_eq ok arms)
  | .switch a cs arms dflt =>
    switch_leak_eq (sw := ⟨⟨a, cs⟩, arms, dflt⟩) (expList_leakArm_eq ok arms) (exp_leak_eq ok dflt)
  | .loop ty lo hi limit body =>
    loop_leak_eq ok (lp := ⟨ty, lo, hi, limit, body⟩) (exp_leak_eq ok body)
/-- Every two runs of an arm list accepted by `ctCheckArms` emit identical leakage traces. -/
private theorem expList_leakArm_eq {c : CtCtx} (ok : LockEnvAssumptions c.toLockCtx) :
    (arms : ExpList) → ArmsLeakLock c arms
  | .nil, _, _, p => by
    have ev₁ := p.ev₁
    simp [ExpList.evalArm] at ev₁
  | .cons e _, 0, r, p => by
    have h := p.checked
    simp only [ctCheckArms] at h
    obtain ⟨o, ho, _⟩ := bind_eq_ok' h
    exact
      exp_leak_eq ok e ⟨r.cells, o, r.st₁, r.st₂, r.res₁, r.res₂, r.tr₁, r.tr₂⟩
        ⟨ho, p.rel, p.typed₁, p.typed₂, fun sym sig m => p.calls sym sig (List.mem_append_left _ m),
          fun sym sig m => p.callsLeak sym sig (List.mem_append_left _ m), p.ev₁, p.ev₂, p.lk₁,
          p.lk₂⟩
  | .cons _ es, k + 1, r, p => by
    have h := p.checked
    simp only [ctCheckArms] at h
    obtain ⟨_, _, h⟩ := bind_eq_ok' h
    obtain ⟨os, hos, _⟩ := bind_eq_ok' h
    exact
      expList_leakArm_eq ok es k ⟨r.cells, os, r.st₁, r.st₂, r.res₁, r.res₂, r.tr₁, r.tr₂⟩
        ⟨hos, p.rel, p.typed₁, p.typed₂, fun sym sig m =>
          p.calls sym sig (List.mem_append_right _ m), fun sym sig m =>
          p.callsLeak sym sig (List.mem_append_right _ m), p.ev₁, p.ev₂, p.lk₁, p.lk₂⟩
end

/-! ## Function-level constant-time soundness -/

/-- Outcome of `ctFnAt` accepting a function at one instantiation. This is proof-only evidence. -/
private structure CtFnAtOk (labels : Callee → Option FnLabels) (f : Fn) (own : FnLabels)
    (inst : Nat → Bool) (out : Out) : Prop where
  /-- parameter tree count matches `f.sig.params.length` -/
  paramLen : own.paramTreesList.length = f.sig.params.length
  /-- slice flags match `f.sig.params` -/
  slicesOk : slicesFit own.slices f.sig.params = true
  /-- `ctCheck` accepts `f.body` with `out` -/
  bodyOk :
    ctCheck ⟨labels, own.resTree.at inst⟩
        (LabelCheck.entryCells f.sig.params (own.paramTreesList.map (·.at inst))) false f.body =
      .ok out

/-- A succeeding `ctFnAt` check yields an `Out` satisfying `CtFnAtOk`. -/
private theorem ctFnAt_ok {labels : Callee → Option FnLabels} {f : Fn} {own : FnLabels}
    {inst : Nat → Bool} (h : ctFnAt labels f own inst = .ok ()) :
    ∃ out, CtFnAtOk labels f own inst out := by
  dsimp only [ctFnAt] at h
  repeat' split at h
  all_goals try cases h
  obtain ⟨out, ho, h⟩ := bind_eq_ok h
  split at h
  · cases h
  · exact ⟨out, ⟨by simp_all, by simp_all, ho⟩⟩

/-- Unpacked intermediate data of a succeeding `Fn.leak`. This is data. -/
private structure FnLeakData where
  /-- the initial entry cells -/
  entry : EntryCells
  /-- the body evaluation outcome -/
  out : Outcome

/-- Evidence linking `FnLeakData` to `f.leak lctx args w = some tr`. This is proof-only evidence. -/
private structure FnLeakOk (lctx : LeakCtx) (f : Fn) (args : List Val) (w : World) (tr : LeakTrace)
    (d : FnLeakData) : Prop where
  /-- `Core.entryCells` produces `d.entry` -/
  entryEq : Core.entryCells f.sig.params args 0 = some d.entry
  /-- `f.body` evaluates to `d.out` -/
  bodyEq :
    f.body.eval lctx.ctx ⟨d.entry.params.reverse ++ d.entry.targets.reverse, w, 0⟩ = some d.out
  /-- `f.body` emits leakage trace `tr` -/
  leakEq : f.body.leak lctx ⟨d.entry.params.reverse ++ d.entry.targets.reverse, w, 0⟩ = some tr

/-- A succeeding `Fn.leak` decomposes into `FnLeakData` and `FnLeakOk`. -/
private theorem fn_leak_some {lctx : LeakCtx} {f : Fn} {args : List Val} {w : World}
    {tr : LeakTrace} (h : f.leak lctx args w = some tr) :
    ∃ d : FnLeakData, FnLeakOk lctx f args w tr d := by
  simp only [Fn.leak] at h
  cases he : Core.entryCells f.sig.params args 0 with
  | none => simp [he] at h
  | some e =>
    simp only [he] at h
    cases hx : f.body.eval lctx.ctx ⟨e.params.reverse ++ e.targets.reverse, w, 0⟩ with
    | none => simp [hx] at h
    | some x =>
      simp only [hx] at h
      cases htr : f.body.leak lctx ⟨e.params.reverse ++ e.targets.reverse, w, 0⟩ with
      | none => simp [htr] at h
      | some tr' =>
        simp only [htr] at h
        split at h
        · cases h
          exact ⟨⟨e, x⟩, ⟨he, hx, htr⟩⟩
        · cases h

/-- Target function and label environment for `ctCheck_sound`. This is data. -/
public structure CtTarget where
  /-- the function-label map -/
  labels : Callee → Option FnLabels
  /-- the oracle-indexed function environment -/
  env : Oracle → Env
  /-- the oracle-indexed callee leakage map -/
  fnLeak : Oracle → String → List Val → World → Option LeakTrace
  /-- the Core function under verification -/
  fn : Fn
  /-- the function's declared label summary -/
  own : FnLabels

/-- Core's constant-time check is sound because any function accepted by `ctFnOk` together with
Core's type and borrow checks emits identical leakage traces on any two secret-equivalent inputs
at every instantiation of its label variables. -/
public theorem ctCheck_sound (t : CtTarget) (prem : CtPremises t.labels t.env t.fnLeak t.fn t.own)
    (inst : Nat → Bool) :
    CtNoninterferes t.labels t.fn.sig.params (t.own.at inst)
      (fun o => t.fn.meaning ⟨.w64, t.env o, o⟩)
      (fun o => t.fn.leak ⟨⟨.w64, t.env o, o⟩, t.labels, t.fnLeak o⟩) := by
  have ok := prem.ctOk
  dsimp only [ctFnOk] at ok
  split at ok
  · cases ok
  rename_i closed
  have hat :=
    forM_ok ok ((List.range t.own.vars).map inst)
      (by simpa using mem_instantiations ((List.range t.own.vars).map inst))
  rw [FnLabels.at_congr (j := fun v => ((List.range t.own.vars).map inst).getD v false)
      (by simpa using closed) (fun v hv => by simp [hv])]
  obtain ⟨out, atOk⟩ := ctFnAt_ok hat
  generalize (fun v => ((List.range t.own.vars).map inst).getD v false) = inst' at atOk ⊢
  intro o₁ o₂ args₁ args₂ w₁ w₂ _ _ tr₁ tr₂ agree trace pub shape fit₁ fit₂ _ _ lk₁ lk₂
  have free₁ : ∀ v ∈ args₁, refFree v = true := fit₁.mem fun _ _ fits => fits.refFree
  have free₂ : ∀ v ∈ args₂, refFree v = true := fit₂.mem fun _ _ fits => fits.refFree
  obtain ⟨d₁, ok₁⟩ := fn_leak_some lk₁
  obtain ⟨d₂, ok₂⟩ := fn_leak_some lk₂
  have fnTyped (o : Oracle) {args w e} (fit : Each PassedFits t.fn.sig.params args)
    (he : Core.entryCells t.fn.sig.params args 0 = some e) :
    ∀
      x ∈
        Borrow.NoAlias.visits ⟨.w64, t.env o, o⟩ t.fn.body
          ⟨e.params.reverse ++ e.targets.reverse, w, 0⟩,
      TypeSound.Typed ⟨.w64, t.env o, o⟩ x := by
    simpa only [Borrow.NoAlias.fnVisits, he] using
      TypeSound.fn_typed (ctx := ⟨.w64, t.env o, o⟩)
        ⟨prem.checked, prem.borrowed, fun sym sig m => prem.fits sym sig m o, fun sym _ =>
          prem.envOk.refFree sym o⟩
        (world := w) fit
  let paramTrees := t.own.paramTreesList.map (·.at inst')
  have len : paramTrees.length = t.fn.sig.params.length := by simpa [paramTrees] using atOk.paramLen
  have srel :=
    start_rel (s :=
      ⟨t.labels, t.fn.sig.params, paramTrees, args₁, args₂, d₁.entry, d₂.entry, w₁, w₂⟩)
      ⟨len, by simpa [FnLabels.at, paramTrees] using pub,
        ShapeAgree.congr (slicesFit_iff atOk.slicesOk) shape, free₁, free₂, ok₁.entryEq,
        ok₂.entryEq, trace⟩
  exact
    exp_leak_eq (c := ⟨⟨t.labels, t.own.resTree.at inst'⟩, t.env, t.fnLeak, o₁, o₂⟩)
      ⟨prem.envOk, externs_noninterfere .w64 t.labels, agree⟩ t.fn.body
      ⟨LabelCheck.entryCells t.fn.sig.params paramTrees, out, _, _, d₁.out, d₂.out, tr₁, tr₂⟩
      ⟨atOk.bodyOk, srel, fnTyped o₁ fit₁ ok₁.entryEq, fnTyped o₂ fit₂ ok₂.entryEq,
        fun sym sig member own' inst'' hown => prem.callees sym sig member own' hown inst'',
        fun sym sig member own' inst'' hown => prem.calleesLeak sym sig member own' hown inst'',
        ok₁.bodyEq, ok₂.bodyEq, ok₁.leakEq, ok₂.leakEq⟩

end Millipede.CtSound

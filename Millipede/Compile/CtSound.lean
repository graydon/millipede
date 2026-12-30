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

/-- Guarding a result with a refusal preserves `CheckAgree` whenever the unguarded branches agree
when the guard is false. -/
private theorem CheckAgree.of_guard {α : Type} {cond : Bool} {msg : String} {x y : Result α}
    (h : cond = false → CheckAgree x y) : CheckAgree (if cond then refuse msg else x) y := by
  cases hc : cond with
  | true => exact ⟨fun _ h' => by simp [refuse] at h', fun _ _ _ h' => by simp [refuse] at h'⟩
  | false => simpa using h hc

/-- Raising a tree by `pc` inside `Out.at pc` is idempotent. -/
private theorem Out.at_raise_self (pc : Bool) (t : LabelTree) (ex : Bool) :
    Out.at pc (t.raise pc) ex = Out.at pc t ex := by
  cases pc <;> cases t <;> simp [Out.at, LabelTree.raise]

/-- `ctCheck` agrees with `check` on binary expressions. -/
private theorem ctCheck_bin_agree (s : CheckSite) (op : BinOp) (ty : Scalar) (a b : Atom) :
    CheckAgree (ctCheck s.scope s.cells s.pc (.bin op ty a b))
      (check s.scope s.cells s.pc (.bin op ty a b)) := by
  simp only [ctCheck, check, checkMode, checkBinOp]
  exact
    Result.agree_bind (CheckAgree.refl _) fun _ =>
      Result.agree_bind (CheckAgree.refl _) fun _ => CheckAgree.of_guard fun _ => CheckAgree.refl _

/-- `ctCheck` agrees with `check` on place reads. -/
private theorem ctCheck_read_agree (s : CheckSite) (p : Place) :
    CheckAgree (ctCheck s.scope s.cells s.pc (.read p)) (check s.scope s.cells s.pc (.read p)) := by
  simp only [ctCheck, check, checkMode]
  refine Result.agree_bind (CheckAgree.refl _) fun l => CheckAgree.of_guard fun hidx => ?_
  simpa [hidx, LabelTree.raise_false] using CheckAgree.refl _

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
      simpa [check, checkMode, lenLabelMode, hll, bind, Except.bind] using h
  · intro _ _ _ h
    simp only [ctCheck] at h
    rcases bind_eq_error h with hp | ⟨l, hl, h⟩
    · exact absurd hp placeLabel_ne_raise
    · split at h
      · simp [refuse] at h
      · rcases bind_eq_error h with hll | ⟨ll, hll, h⟩
        · simp [check, checkMode, lenLabelMode, hll, bind, Except.bind]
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
  simp only [ctCheck, check, checkMode, checkAssignWith]
  refine
    Result.agree_bind ihRhs fun _ =>
      Result.agree_bind (CheckAgree.refl _) fun l => CheckAgree.of_guard fun hidx => ?_
  simpa [hidx, LabelTree.raise_false] using CheckAgree.refl _

/-- `ctCheck` agrees with `check` on conditionals. -/
private theorem ctCheck_ite_agree (s : CheckSite) {c : Atom} {t e : Exp}
    (ihT : CheckAgree (ctCheck s.scope s.cells s.pc t) (check s.scope s.cells s.pc t))
    (ihE : CheckAgree (ctCheck s.scope s.cells s.pc e) (check s.scope s.cells s.pc e)) :
    CheckAgree (ctCheck s.scope s.cells s.pc (.ite c t e))
      (check s.scope s.cells s.pc (.ite c t e)) := by
  simp only [ctCheck, check, checkMode, checkIteWith]
  refine Result.agree_bind (CheckAgree.refl _) fun lc => CheckAgree.of_guard fun hlc => ?_
  simp only [hlc, Bool.or_false, LabelTree.raise_false]
  exact Result.agree_bind ihT fun _ => Result.agree_bind ihE fun _ => CheckAgree.refl _

/-- `ctCheck` agrees with `check` on enum matches. -/
private theorem ctCheck_matchEnum_agree (s : CheckSite) {p : Place} {arms : ExpList}
    (ihArms :
      CheckAgree (ctCheckArms s.scope (⟨.leaf s.pc, false⟩ :: s.cells) s.pc arms)
        (checkArms s.scope (⟨.leaf s.pc, false⟩ :: s.cells) s.pc arms)) :
    CheckAgree (ctCheck s.scope s.cells s.pc (.matchEnum p arms))
      (check s.scope s.cells s.pc (.matchEnum p arms)) := by
  simp only [ctCheck, check, checkMode, checkMatchEnumWith]
  refine Result.agree_bind (CheckAgree.refl _) fun l => CheckAgree.of_guard fun hl => ?_
  obtain ⟨h1, h2⟩ := Bool.or_eq_false_iff.mp hl
  simp only [h1, h2, Bool.or_false, pushMode]
  refine Result.agree_bind (Result.agree_unbind ihArms) fun o => ?_
  rw [Out.at_raise_self]
  exact CheckAgree.refl _

/-- `ctCheck` agrees with `check` on switches. -/
private theorem ctCheck_switch_agree (s : CheckSite) (sw : TypeSound.SwitchExpr)
    (ihArms :
      CheckAgree (ctCheckArms s.scope s.cells s.pc sw.arms)
        (checkArms s.scope s.cells s.pc sw.arms))
    (ihDflt :
      CheckAgree (ctCheck s.scope s.cells s.pc sw.dflt) (check s.scope s.cells s.pc sw.dflt)) :
    CheckAgree (ctCheck s.scope s.cells s.pc (.switch sw.head.scrut sw.head.cases sw.arms sw.dflt))
      (check s.scope s.cells s.pc (.switch sw.head.scrut sw.head.cases sw.arms sw.dflt)) := by
  simp only [ctCheck, check, checkMode, checkSwitchWith]
  refine Result.agree_bind (CheckAgree.refl _) fun la => CheckAgree.of_guard fun hla => ?_
  simp only [hla, Bool.or_false, LabelTree.raise_false]
  exact Result.agree_bind ihArms fun _ => Result.agree_bind ihDflt fun _ => CheckAgree.refl _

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
  simp only [ctCheck, check, checkMode, checkLoopWith]
  refine
    Result.agree_bind (CheckAgree.refl _) fun llo =>
      Result.agree_bind (CheckAgree.refl _) fun lhi => CheckAgree.of_guard fun hb => ?_
  obtain ⟨h1, h2⟩ := Bool.or_eq_false_iff.mp hb
  simp only [h1, h2, Bool.or_false, pushMode]
  refine Result.agree_bind (Result.agree_unbind ihBodyPc) fun o => ?_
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
    simp only [ctCheck, check, checkMode, pushMode]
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
    simp only [ctCheck, check, checkMode]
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
    simp only [ctCheckArms, checkArms, checkArmsMode]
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

/-- A guarded refusal succeeds only when the guard is false and the inner result succeeds. -/
private theorem guard_ok {α : Type} {cond : Bool} {msg : String} {x : Result α} {a : α}
    (h : (if cond then refuse msg else x) = .ok a) : cond = false ∧ x = .ok a := by
  cases hc : cond <;> simp [hc, refuse] at h
  exact ⟨rfl, h⟩

/-- `ctCheck` under `pc = false` leaves `out.exit = false` for `.letIn`. -/
private theorem ctCheck_letIn_exit_false {s : CheckSite} {ty : Ty} {bound body : Exp}
    (hbound : ∀ o, ctCheck s.scope s.cells false bound = .ok o → o.exit = false)
    (hbody : ∀ c o, ctCheck s.scope (c :: s.cells) false body = .ok o → o.exit = false) :
    ∀ out, ctCheck s.scope s.cells false (.letIn ty bound body) = .ok out → out.exit = false := by
  intro out h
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

/-- `ctCheck` under `pc = false` leaves `out.exit = false` for `.assign`. -/
private theorem ctCheck_assign_exit_false {s : CheckSite} {p : Place} {rhs : Exp}
    (hrhs : ∀ o, ctCheck s.scope s.cells false rhs = .ok o → o.exit = false) :
    ∀ out, ctCheck s.scope s.cells false (.assign p rhs) = .ok out → out.exit = false := by
  intro out h
  simp only [ctCheck] at h
  obtain ⟨r, hr, h⟩ := bind_eq_ok' h
  obtain ⟨_, _, h⟩ := bind_eq_ok' h
  obtain ⟨-, h⟩ := guard_ok h
  split at h
  · split at h <;> cases h
  · cases h
    exact hrhs r hr

/-- `ctCheck` under `pc = false` leaves `out.exit = false` for `.ite`. -/
private theorem ctCheck_ite_exit_false {s : CheckSite} {c : Atom} {t e : Exp}
    (ht : ∀ o, ctCheck s.scope s.cells false t = .ok o → o.exit = false)
    (he : ∀ o, ctCheck s.scope s.cells false e = .ok o → o.exit = false) :
    ∀ out, ctCheck s.scope s.cells false (.ite c t e) = .ok out → out.exit = false := by
  intro out h
  simp only [ctCheck] at h
  obtain ⟨_, _, h⟩ := bind_eq_ok' h
  obtain ⟨-, h⟩ := guard_ok h
  obtain ⟨ot, hot, h⟩ := bind_eq_ok' h
  obtain ⟨oe, hoe, h⟩ := bind_eq_ok' h
  cases h
  simp [ht ot hot, he oe hoe, Out.at]

/-- `ctCheck` under `pc = false` leaves `out.exit = false` for `.switch`. -/
private theorem ctCheck_switch_exit_false {s : CheckSite} {sw : TypeSound.SwitchExpr}
    (harms : ∀ o, ctCheckArms s.scope s.cells false sw.arms = .ok o → o.exit = false)
    (hdflt : ∀ o, ctCheck s.scope s.cells false sw.dflt = .ok o → o.exit = false) :
    ∀ out,
      ctCheck s.scope s.cells false (.switch sw.head.scrut sw.head.cases sw.arms sw.dflt) =
          .ok out →
        out.exit = false := by
  intro out h
  simp only [ctCheck] at h
  obtain ⟨_, _, h⟩ := bind_eq_ok' h
  obtain ⟨-, h⟩ := guard_ok h
  obtain ⟨oa, hoa, h⟩ := bind_eq_ok' h
  obtain ⟨od, hod, h⟩ := bind_eq_ok' h
  cases h
  simp [harms oa hoa, hdflt od hod, Out.at]

/-- `ctCheck` under `pc = false` leaves `out.exit = false` for `.loop`. -/
private theorem ctCheck_loop_exit_false {s : CheckSite} {lp : LoopParts}
    (hbody :
      ∀ o,
        ctCheck s.scope (⟨.leaf false, false⟩ :: s.cells) false lp.body = .ok o → o.exit = false) :
    ∀ out,
      ctCheck s.scope s.cells false (.loop lp.ty lp.lo lp.hi lp.limit lp.body) = .ok out →
        out.exit = false := by
  intro out h
  simp only [ctCheck] at h
  obtain ⟨_, _, h⟩ := bind_eq_ok' h
  obtain ⟨_, _, h⟩ := bind_eq_ok' h
  obtain ⟨-, h⟩ := guard_ok h
  obtain ⟨o, ho, h⟩ := bind_eq_ok' h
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
    _, h | _, .brk, _, h | _, .cont, _, h | _, .checked .., _, h => by
    simp only [ctCheck] at h
    repeat obtain ⟨_, _, h⟩ := bind_eq_ok' h
    cases h
    rfl
  | _, .bin .., _, h | _, .read _, _, h | _, .ret _, _, h | _, .len _, _, h => by
    simp only [ctCheck] at h
    repeat obtain ⟨_, _, h⟩ := bind_eq_ok' h
    obtain ⟨-, h⟩ := guard_ok h
    repeat obtain ⟨_, _, h⟩ := bind_eq_ok' h
    cases h
    rfl
  | _, .borrow .., _, h | _, .borrow2 .., _, h | _, .slice .., _, h => by
    simp [ctCheck, refuse] at h
  | cells, .letIn _ bound body, out, h =>
    ctCheck_letIn_exit_false (s := ⟨scope, cells, false⟩) (ctCheck_exit_false scope cells bound)
      (fun c => ctCheck_exit_false scope (c :: cells) body) out h
  | cells, .assign _ rhs, out, h =>
    ctCheck_assign_exit_false (s := ⟨scope, cells, false⟩) (ctCheck_exit_false scope cells rhs) out
      h
  | cells, .seq first second, _, h => by
    simp only [ctCheck] at h
    obtain ⟨a, ha, h⟩ := bind_eq_ok' h
    simp only [ctCheck_exit_false scope cells first a ha, Bool.false_or] at h
    obtain ⟨b, hb, h⟩ := bind_eq_ok' h
    cases h
    simp [ctCheck_exit_false scope cells second b hb, Out.at]
  | cells, .ite _ t e, out, h =>
    ctCheck_ite_exit_false (s := ⟨scope, cells, false⟩) (ctCheck_exit_false scope cells t)
      (ctCheck_exit_false scope cells e) out h
  | cells, .matchEnum _ arms, _, h => by
    simp only [ctCheck] at h
    obtain ⟨_, _, h⟩ := bind_eq_ok' h
    obtain ⟨-, h⟩ := guard_ok h
    obtain ⟨o, ho, h⟩ := bind_eq_ok' h
    cases h
    simp [ctCheckArms_exit_false scope (⟨.leaf false, false⟩ :: cells) arms o (unbind_ok ho),
      Out.at]
  | cells, .switch a cs arms dflt, out, h =>
    ctCheck_switch_exit_false (s := ⟨scope, cells, false⟩) (sw := ⟨⟨a, cs⟩, arms, dflt⟩)
      (ctCheckArms_exit_false scope cells arms) (ctCheck_exit_false scope cells dflt) out h
  | cells, .loop ty lo hi limit body, out, h =>
    ctCheck_loop_exit_false (s := ⟨scope, cells, false⟩) (lp := ⟨ty, lo, hi, limit, body⟩)
      (ctCheck_exit_false scope (⟨.leaf false, false⟩ :: cells) body) out h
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
        · exact ValAgree.of_allSecret h,
        ok.rel.tick.refBound_sliceLen (s :=
          ⟨s.lc.width, s.lc.env s.lc.oracle₁, s.lc.env s.lc.oracle₂, s.lc.oracle₁, s.lc.oracle₂,
            s.bound, s.cell, s.direct⟩)
          ⟨ok.checked, ok.ev₁, ok.ev₂⟩⟩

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

/-- Step and leakage functions for `iterateLeak_succ`. This is data. -/
private structure IterLeakFns where
  /-- the evaluation step function for each iteration -/
  step : Nat → State → Option Outcome
  /-- the leakage function for each iteration -/
  leak : Nat → State → Option LeakTrace

/-- Outcome of unpacking one non-zero step of `Exp.iterateLeak`. This is proof-only evidence. -/
private structure IterLeakSuccOk (fns : IterLeakFns) (pt : IterPoint) (tr hd : LeakTrace) :
    Prop where
  /-- the current iteration emits `hd` -/
  headEq : fns.leak pt.counter pt.st = some hd
  /-- when the step continues, the remaining trace appends to `hd` -/
  onGo :
    pt.stepOut.signal.goesOn = true →
      ∃ rest,
        Exp.iterateLeak fns.step fns.leak pt.count (pt.counter + 1) pt.stepOut.state = some rest ∧
          tr = hd ++ rest
  /-- when the step stops, the whole trace equals `hd` -/
  onStop : pt.stepOut.signal.goesOn = false → tr = hd

/-- One non-zero step of `Exp.iterateLeak` splits according to `pt.stepOut.signal.goesOn`. -/
private theorem iterateLeak_succ {fns : IterLeakFns} {pt : IterPoint} {tr : LeakTrace}
    (hs : fns.step pt.counter pt.st = some pt.stepOut)
    (hl : Exp.iterateLeak fns.step fns.leak (pt.count + 1) pt.counter pt.st = some tr) :
    ∃ hd, IterLeakSuccOk fns pt tr hd := by
  rcases pt with ⟨count, counter, st, ⟨sig, st'⟩⟩
  simp only [Exp.iterateLeak, hs] at hl
  cases hlk : fns.leak counter st with
  | none => simp [hlk] at hl
  | some hd =>
    simp only [hlk] at hl
    cases sig <;> simp only [Option.map_eq_some_iff, Option.some.injEq] at hl
    · obtain ⟨rest, hrest, rfl⟩ := hl
      exact ⟨hd, ⟨hlk, fun _ => ⟨rest, hrest, rfl⟩, nofun⟩⟩
    · exact ⟨hd, ⟨hlk, nofun, fun _ => hl.symm⟩⟩
    · obtain ⟨rest, hrest, rfl⟩ := hl
      exact ⟨hd, ⟨hlk, fun _ => ⟨rest, hrest, rfl⟩, nofun⟩⟩
    · exact ⟨hd, ⟨hlk, nofun, fun _ => hl.symm⟩⟩

/-- Remaining iteration count and starting counter for `iterateLeak_eq`. This is data. -/
private structure IterRange where
  /-- the loop index scalar type -/
  ty : Scalar
  /-- the loop body expression -/
  body : Exp
  /-- the number of iterations -/
  count : Nat
  /-- the starting counter value -/
  counter : Nat

/-- One paired loop-body evaluation keeps stores related, agrees on signals, and emits equal
body leakage traces. -/
private theorem iterateLeak_oneStep {c : CtCtx} (ok : LockEnvAssumptions c.toLockCtx)
    {rng : IterRange} (ihBody : LeakLock c rng.body) {r : LeakRun}
    (p : LeakPremises c (iterTarget c rng.ty rng.body rng.count rng.counter r) r) :
    ∀ pr : IterStepPair,
      (Rel ⟨c.scope.labels, r.cells⟩ pr.st₁ pr.st₂ ∧
          (∀
            x ∈
              visitIterate (fun i s => visits c.ctx₁ rng.body (s.push (.scalar rng.ty i)))
                (fun i s => (rng.body.eval c.ctx₁ (s.push (.scalar rng.ty i))).map Outcome.pop)
                (pr.count + 1) pr.counter pr.st₁,
            Typed c.ctx₁ x) ∧
          (∀
            x ∈
              visitIterate (fun i s => visits c.ctx₂ rng.body (s.push (.scalar rng.ty i)))
                (fun i s => (rng.body.eval c.ctx₂ (s.push (.scalar rng.ty i))).map Outcome.pop)
                (pr.count + 1) pr.counter pr.st₂,
            Typed c.ctx₂ x)) →
        (rng.body.eval c.ctx₁ (pr.st₁.push (.scalar rng.ty pr.counter))).map Outcome.pop =
          some pr.out₁ →
        (rng.body.eval c.ctx₂ (pr.st₂.push (.scalar rng.ty pr.counter))).map Outcome.pop =
          some pr.out₂ →
        Rel ⟨c.scope.labels, r.cells⟩ pr.out₁.state pr.out₂.state ∧
          Agree c.scope r.out.tree pr.out₁.signal pr.out₂.signal ∧
          ∀ l₁ l₂,
            rng.body.leak c.lctx₁ (pr.st₁.push (.scalar rng.ty pr.counter)) = some l₁ →
              rng.body.leak c.lctx₂ (pr.st₂.push (.scalar rng.ty pr.counter)) = some l₂ →
              l₁ = l₂ := by
  intro pr inv hy₁ hy₂
  obtain ⟨x₁, hb₁, hx₁⟩ := Option.map_eq_some_iff.mp hy₁
  obtain ⟨x₂, hb₂, hx₂⟩ := Option.map_eq_some_iff.mp hy₂
  have hexit :=
    ctCheck_exit_false c.scope (⟨.leaf false, false⟩ :: r.cells) rng.body r.out p.checked
  have relPush :=
    inv.1.push_free (p := ⟨.leaf false, .scalar rng.ty pr.counter, .scalar rng.ty pr.counter⟩)
      ⟨rfl, rfl, ValAgree.refl _ _⟩
  have tb₁ :
    ∀ x ∈ visits c.ctx₁ rng.body (pr.st₁.push (.scalar rng.ty pr.counter)), Typed c.ctx₁ x :=
    fun x hx => inv.2.1 x (by simp [visitIterate, hx])
  have tb₂ :
    ∀ x ∈ visits c.ctx₂ rng.body (pr.st₂.push (.scalar rng.ty pr.counter)), Typed c.ctx₂ x :=
    fun x hx => inv.2.2 x (by simp [visitIterate, hx])
  have lk :=
    lock (s :=
      ⟨c.toLockCtx, rng.body, ⟨.leaf false, false⟩ :: r.cells, r.out,
        pr.st₁.push (.scalar rng.ty pr.counter), pr.st₂.push (.scalar rng.ty pr.counter), x₁, x₂⟩)
      (ctCheck_implies_check p.checked) relPush
      ⟨ok.envOk, ok.ext, ok.agree, tb₁, tb₂, p.calls, hb₁, hb₂⟩
  rw [← hx₁, ← hx₂]
  exact
    ⟨Rel.pop (env := ⟨c.scope.labels, r.cells⟩) (c := ⟨.leaf false, false⟩) lk.rel, lk.agree hexit,
      fun l₁ l₂ hlk₁ hlk₂ =>
      ihBody ⟨⟨.leaf false, false⟩ :: r.cells, r.out, _, _, x₁, x₂, l₁, l₂⟩
        ⟨p.checked, relPush, tb₁, tb₂, p.calls, p.callsLeak, hb₁, hb₂, hlk₁, hlk₂⟩⟩

/-- Two runs of `Exp.iterateLeak` over a `ctCheck`-accepted loop body emit identical leakage
traces. -/
private theorem iterateLeak_eq {c : CtCtx} (ok : LockEnvAssumptions c.toLockCtx) {rng : IterRange}
    (ihBody : LeakLock c rng.body) {r : LeakRun}
    (p : LeakPremises c (iterTarget c rng.ty rng.body rng.count rng.counter r) r) :
    r.tr₁ = r.tr₂ := by
  let vis₁ := fun i (s : State) => visits c.ctx₁ rng.body (s.push (.scalar rng.ty i))
  let vis₂ := fun i (s : State) => visits c.ctx₂ rng.body (s.push (.scalar rng.ty i))
  let step₁ := fun i (s : State) =>
    (rng.body.eval c.ctx₁ (s.push (.scalar rng.ty i))).map Outcome.pop
  let step₂ := fun i (s : State) =>
    (rng.body.eval c.ctx₂ (s.push (.scalar rng.ty i))).map Outcome.pop
  let leak₁ := fun i (s : State) => rng.body.leak c.lctx₁ (s.push (.scalar rng.ty i))
  let leak₂ := fun i (s : State) => rng.body.leak c.lctx₂ (s.push (.scalar rng.ty i))
  let spec : IterateRelSpec :=
    { step₁ := step₁
      step₂ := step₂
      inv := fun rp =>
        Rel ⟨c.scope.labels, r.cells⟩ rp.st₁ rp.st₂ ∧
          (∀ x ∈ visitIterate vis₁ step₁ rp.count rp.counter rp.st₁, Typed c.ctx₁ x) ∧
          (∀ x ∈ visitIterate vis₂ step₂ rp.count rp.counter rp.st₂, Typed c.ctx₂ x)
      mid := fun pr =>
        Rel ⟨c.scope.labels, r.cells⟩ pr.out₁.state pr.out₂.state ∧
          Agree c.scope r.out.tree pr.out₁.signal pr.out₂.signal ∧
          ∀ l₁ l₂, leak₁ pr.counter pr.st₁ = some l₁ → leak₂ pr.counter pr.st₂ = some l₂ → l₁ = l₂
      post := fun rp _ _ =>
        ∀ tr₁ tr₂,
          Exp.iterateLeak step₁ leak₁ rp.count rp.counter rp.st₁ = some tr₁ →
            Exp.iterateLeak step₂ leak₂ rp.count rp.counter rp.st₂ = some tr₂ → tr₁ = tr₂ }
  refine
    lock_iterate_rel (s := spec)
      ⟨fun k _ _ _ tr₁ tr₂ hl₁ hl₂ => by
        simp only [Exp.iterateLeak, Option.some.injEq] at hl₁ hl₂
        rw [← hl₁, ← hl₂], iterateLeak_oneStep ok ihBody p,
        fun pr _ _ inv hmid hy₁ hy₂ g₁ g₂ _ _ ih tr₁ tr₂ hl₁ hl₂ => by
        obtain ⟨hd₁, s₁⟩ :=
          iterateLeak_succ (fns := ⟨step₁, leak₁⟩) (pt := ⟨pr.count, pr.counter, pr.st₁, pr.out₁⟩)
            hy₁ hl₁
        obtain ⟨hd₂, s₂⟩ :=
          iterateLeak_succ (fns := ⟨step₂, leak₂⟩) (pt := ⟨pr.count, pr.counter, pr.st₂, pr.out₂⟩)
            hy₂ hl₂
        obtain ⟨rest₁, hrest₁, rfl⟩ := s₁.onGo g₁
        obtain ⟨rest₂, hrest₂, rfl⟩ := s₂.onGo g₂
        have hhd := hmid.2.2 hd₁ hd₂ s₁.headEq s₂.headEq
        have htail :=
          ih
            ⟨hmid.1,
              visitIterate_tail (fns := ⟨vis₁, step₁⟩) (pt :=
                ⟨pr.count, pr.counter, pr.st₁, pr.out₁⟩) inv.2.1 ⟨hy₁, g₁⟩,
              visitIterate_tail (fns := ⟨vis₂, step₂⟩) (pt :=
                ⟨pr.count, pr.counter, pr.st₂, pr.out₂⟩) inv.2.2 ⟨hy₂, g₂⟩⟩
            rest₁ rest₂ hrest₁ hrest₂
        rw [hhd, htail], fun pr _ _ hmid _ _ g₁ g₂ it₁ tr₁ _ _ _ =>
        absurd hmid.2.1.goesOn (by simp [g₁, g₂]), fun pr _ _ hmid _ _ g₁ g₂ it₂ tr₁ _ _ _ =>
        absurd hmid.2.1.goesOn (by simp [g₁, g₂]), fun pr _ hmid hy₁ hy₂ g₁ g₂ tr₁ tr₂ hl₁ hl₂ => by
        obtain ⟨hd₁, s₁⟩ :=
          iterateLeak_succ (fns := ⟨step₁, leak₁⟩) (pt := ⟨pr.count, pr.counter, pr.st₁, pr.out₁⟩)
            hy₁ hl₁
        obtain ⟨hd₂, s₂⟩ :=
          iterateLeak_succ (fns := ⟨step₂, leak₂⟩) (pt := ⟨pr.count, pr.counter, pr.st₂, pr.out₂⟩)
            hy₂ hl₂
        rw [s₁.onStop g₁, s₂.onStop g₂, hmid.2.2 hd₁ hd₂ s₁.headEq s₂.headEq]⟩
      rng.count rng.counter r.st₁ r.st₂ r.res₁ r.res₂ ⟨p.rel, p.typed₁, p.typed₂⟩ p.ev₁ p.ev₂ r.tr₁
      r.tr₂ p.lk₁ p.lk₂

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
    {hd : CallHead} {r : LeakRun} (isExt : ∃ name, hd.callee = calleeOf name)
    (prem : LeakPremises c (expTarget c (.call hd.callee hd.sig hd.args) r) r) : r.tr₁ = r.tr₂ := by
  obtain ⟨name, hExt⟩ := isExt
  have hcheck := ctCheck_implies_check prem.checked
  have lkk :=
    lock (s :=
      ⟨c.toLockCtx, .call hd.callee hd.sig hd.args, r.cells, r.out, r.st₁, r.st₂, r.res₁, r.res₂⟩)
      hcheck prem.rel
      ⟨ok.envOk, ok.ext, ok.agree, prem.typed₁, prem.typed₂, prem.calls, prem.ev₁, prem.ev₂⟩
  obtain ⟨d₁, ok₁⟩ := evalCall_some (hd := hd) prem.ev₁
  obtain ⟨d₂, ok₂⟩ := evalCall_some (hd := hd) prem.ev₂
  have hworld' :
    publicTrace c.scope.labels d₁.res.world = publicTrace c.scope.labels d₂.res.world := by
    have hw₁ : r.res₁.state.world = d₁.res.world := by simp [ok₁.outEq, Outcome.value]
    have hw₂ : r.res₂.state.world = d₂.res.world := by simp [ok₂.outEq, Outcome.value]
    rw [← hw₁, ← hw₂]
    exact lkk.rel.world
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
  rw [hExt] at hc₁ hc₂ lk₁ lk₂
  obtain ⟨ev1, hev1⟩ :=
    callExtern_world_append (s := ⟨c.ctx₁, name, hd.sig, d₁.passed, r.st₁.world, d₁.res⟩)
      (by cases name <;> simpa [calleeOf, Ctx.call] using hc₁)
  obtain ⟨ev2, hev2⟩ :=
    callExtern_world_append (s := ⟨c.ctx₂, name, hd.sig, d₂.passed, r.st₂.world, d₂.res⟩)
      (by cases name <;> simpa [calleeOf, Ctx.call] using hc₂)
  have heq :=
    extern_world_eq (s₁ := ⟨r.st₁.world, d₁.res.world, ev1⟩) (s₂ :=
      ⟨r.st₂.world, d₂.res.world, ev2⟩) prem.rel.world hworld' hev1 hev2
  dsimp only at hev1 hev2
  cases name <;> simp only [calleeOf] at hc₁ hc₂ lk₁ lk₂ <;>
    simp only [Exp.leak, hv₁, hv₂, hp₁, hp₂, hc₁, hc₂, hwr₁, hwr₂, hev1, hev2, List.reverse_append,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.head?_cons,
      Option.some.injEq] at lk₁ lk₂ <;>
    rw [← lk₁, ← lk₂, heq]

/-- Calls accepted by `ctCheck` satisfy `LeakLock`. -/
private theorem call_leak_eq {c : CtCtx} (ok : LockEnvAssumptions c.toLockCtx) (hd : CallHead) :
    LeakLock c (.call hd.callee hd.sig hd.args) := by
  intro r prem
  cases hcal : hd.callee with
  | fn sym =>
    rw [hcal] at prem
    exact call_fn_leak_eq ok (hd := ⟨sym, hd.sig, hd.args⟩) prem
  | externC sym => exact call_extern_leak_eq ok (hd := hd) ⟨.cfn sym, hcal⟩ prem
  | syscall n => exact call_extern_leak_eq ok (hd := hd) ⟨.syscall n, hcal⟩ prem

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

/-- Unpacked bound data for `letIn_ref_leak_eq`. This is data. -/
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

/-- Visits of a `letIn` body are typed after a normal initializer evaluation. -/
private theorem visits_letIn_body_typed {ctx : Ctx} {ty : Ty} {bound body : Exp} {st : State}
    (ht : ∀ x ∈ visits ctx (.letIn ty bound body) st, Typed ctx x) :
    ∀ {v : Val} {st' : State},
      bound.eval ctx st.tick = some ⟨.normal v, st'⟩ →
        ∀ x ∈ visits ctx body (st'.push v), Typed ctx x := by
  intro v st' hb x hx
  apply ht x
  dsimp only [visits]
  rw [hb]
  exact .tail _ (List.mem_append_right _ hx)

/-- Reference-binding case of `letIn_leak_eq`. -/
private theorem letIn_ref_leak_eq {c : CtCtx} {r : LeakRun} {s : CtLetRefStep}
    (ihBody : LeakLock c s.body)
    (prem : LeakPremises c (expTarget c (.letIn s.ty s.bound s.body) r) r)
    (refOk : CtLetRefOk c r s) : r.tr₁ = r.tr₂ := by
  have ev₁ := prem.ev₁
  have ev₂ := prem.ev₂
  have lk₁ := prem.lk₁
  have lk₂ := prem.lk₂
  simp only [Exp.eval, Exp.leak] at ev₁ ev₂ lk₁ lk₂
  cases hb₁ : s.bound.eval c.ctx₁ r.st₁.tick with
  | none => simp [hb₁] at ev₁
  | some x₁ =>
    cases hb₂ : s.bound.eval c.ctx₂ r.st₂.tick with
    | none => simp [hb₂] at ev₂
    | some x₂ =>
      cases hlb₁ : s.bound.leak c.lctx₁ r.st₁.tick with
      | none => simp [hb₁, hlb₁] at lk₁
      | some lb₁ =>
        cases hlb₂ : s.bound.leak c.lctx₂ r.st₂.tick with
        | none => simp [hb₂, hlb₂] at lk₂
        | some
          lb₂ =>
          obtain ⟨w₁, hw₁, _⟩ :=
            refBound_run (s := ⟨r.cells, s.bound, s.cell, s.direct, c.ctx₁, r.st₁.tick, x₁⟩)
              refOk.hrb prem.rel.holds₁.tick hb₁
          obtain ⟨w₂, hw₂, _⟩ :=
            refBound_run (s := ⟨r.cells, s.bound, s.cell, s.direct, c.ctx₂, r.st₂.tick, x₂⟩)
              refOk.hrb prem.rel.holds₂.tick hb₂
          dsimp only at hw₁ hw₂
          subst hw₁ hw₂
          have hlb₁' :=
            refBound_leak_nil (s := ⟨c.lctx₁, r.cells, s.bound, r.st₁.tick, lb₁⟩)
              (by simp [refOk.hrb]) hlb₁
          have hlb₂' :=
            refBound_leak_nil (s := ⟨c.lctx₂, r.cells, s.bound, r.st₂.tick, lb₂⟩)
              (by simp [refOk.hrb]) hlb₂
          dsimp only at hlb₁' hlb₂'
          subst hlb₁' hlb₂'
          have eq_view : s.cell.label.allSecret = false → w₁ = w₂ := fun pub => by
            have h' :=
              prem.rel.tick.refBound_eq_view (s :=
                ⟨.w64, c.env c.oracle₁, c.env c.oracle₂, c.oracle₁, c.oracle₂, s.bound, s.cell,
                  s.direct⟩)
                refOk.hrb pub
            rw [hb₁, hb₂] at h'
            simpa [Outcome.value] using h'
          have relPush :=
            refBound_rel (s :=
              ⟨c.toLockCtx, r.cells, s.bound, s.cell, s.direct, r.st₁, r.st₂, w₁, w₂,
                r.st₁.tick.tick, r.st₂.tick.tick⟩)
              ⟨refOk.hrb, prem.rel, hb₁, hb₂⟩ eq_view
          simp only [hb₁, hb₂, hlb₁, hlb₂] at ev₁ ev₂ lk₁ lk₂
          obtain ⟨y₁, hy₁, htr₁⟩ := Option.map_eq_some_iff.mp lk₁
          obtain ⟨y₂, hy₂, htr₂⟩ := Option.map_eq_some_iff.mp lk₂
          obtain ⟨z₁, hz₁, _⟩ := Option.map_eq_some_iff.mp ev₁
          obtain ⟨z₂, hz₂, _⟩ := Option.map_eq_some_iff.mp ev₂
          rw [← htr₁, ← htr₂]
          exact
            ihBody ⟨s.cell :: r.cells, r.out, _, _, z₁, z₂, y₁, y₂⟩
              ⟨letIn_ref_body_ok refOk.hbody, relPush, visits_letIn_body_typed prem.typed₁ hb₁,
                visits_letIn_body_typed prem.typed₂ hb₂, fun sym sig m =>
                prem.calls sym sig (List.mem_append_right _ m), fun sym sig m =>
                prem.callsLeak sym sig (List.mem_append_right _ m), hz₁, hz₂, hy₁, hy₂⟩

/-- Composes a first-stage evaluation and leak trace with a normal-exit continuation. -/
private def thenLeak (ev : Option Outcome) (lk : Option LeakTrace)
    (cont : Val → State → LeakTrace → Option LeakTrace) : Option LeakTrace :=
  match ev, lk with
  | some ⟨.normal v, st'⟩, some l => cont v st' l
  | some _, some l => some l
  | _, _ => none

/-- `Exp.leak` on `.letIn` unfolds into `thenLeak`. -/
private theorem leak_letIn_unfold (ctx : LeakCtx) (ty : Ty) (bound body : Exp) (st : State) :
    (Exp.letIn ty bound body).leak ctx st =
      thenLeak (bound.eval ctx.ctx st.tick) (bound.leak ctx st.tick)
        (fun v st' l => (body.leak ctx (st'.push v)).map (l ++ ·)) := by
  simp only [Exp.leak, thenLeak]
  cases bound.eval ctx.ctx st.tick with
  | none => rfl
  | some x =>
    rcases x with ⟨sig, st'⟩
    cases sig <;> cases bound.leak ctx st.tick <;> rfl

/-- `Exp.leak` on `.assign` unfolds into `thenLeak`. -/
private theorem leak_assign_unfold (ctx : LeakCtx) (p : Place) (rhs : Exp) (st : State) :
    (Exp.assign p rhs).leak ctx st =
      thenLeak (rhs.eval ctx.ctx st.tick) (rhs.leak ctx st.tick)
        (fun v st' l =>
          match p.resolve ctx.ctx.width st', p.leak ctx.ctx.width st' with
          | some path, some pl => (st'.set path v).map fun _ => l ++ pl
          | _, _ => none) := by
  simp only [Exp.leak, thenLeak]
  cases rhs.eval ctx.ctx st.tick with
  | none => rfl
  | some x =>
    rcases x with ⟨sig, st'⟩
    cases sig <;> cases rhs.leak ctx st.tick <;> rfl

/-- `Exp.leak` on `.seq` unfolds into `thenLeak`. -/
private theorem leak_seq_unfold (ctx : LeakCtx) (first second : Exp) (st : State) :
    (Exp.seq first second).leak ctx st =
      thenLeak (first.eval ctx.ctx st.tick) (first.leak ctx st.tick)
        (fun _ st' l => (second.leak ctx st').map (l ++ ·)) := by
  simp only [Exp.leak, thenLeak]
  cases first.eval ctx.ctx st.tick with
  | none => rfl
  | some x =>
    rcases x with ⟨sig, st'⟩
    cases sig <;> cases first.leak ctx st.tick <;> rfl

/-- Data for two-stage sequential leakage proofs for `letIn`, `assign`, and `seq`. This is
data. -/
private structure LeakThenSite where
  /-- the first subexpression -/
  first : Exp
  /-- the checked outcome of `first` -/
  firstOut : Out
  /-- the outer expression's leakage run -/
  run : LeakRun
  /-- the first run's continuation leakage after a normal first step -/
  cont₁ : Val → State → LeakTrace → Option LeakTrace
  /-- the second run's continuation leakage after a normal first step -/
  cont₂ : Val → State → LeakTrace → Option LeakTrace

/-- Premises for `leak_then`. This is proof-only evidence. -/
private structure LeakThenOk (c : CtCtx) (s : LeakThenSite) : Prop where
  /-- `ctCheck` accepts `s.first` with `s.firstOut` -/
  firstOk : ctCheck c.scope s.run.cells false s.first = .ok s.firstOut
  /-- the outer starting stores satisfy `Rel` -/
  rel : Rel ⟨c.scope.labels, s.run.cells⟩ s.run.st₁ s.run.st₂
  /-- every visit of `s.first` in the first run is typed -/
  typed₁ : ∀ x ∈ visits c.ctx₁ s.first s.run.st₁.tick, Typed c.ctx₁ x
  /-- every visit of `s.first` in the second run is typed -/
  typed₂ : ∀ x ∈ visits c.ctx₂ s.first s.run.st₂.tick, Typed c.ctx₂ x
  /-- call sites of `s.first` satisfy functional noninterference -/
  calls :
    ∀ sym sig,
      (sym, sig) ∈ Lower.callSites s.first →
        ∀ own inst,
          c.scope.labels (.fn sym) = some own →
            Noninterferes c.scope.labels sig.params (own.at inst) (fun o => c.env o sym)
  /-- call sites of `s.first` satisfy leakage noninterference -/
  callsLeak :
    ∀ sym sig,
      (sym, sig) ∈ Lower.callSites s.first →
        ∀ own inst,
          c.scope.labels (.fn sym) = some own →
            CtNoninterferes c.scope.labels sig.params (own.at inst) (fun o => c.env o sym)
              (fun o => c.fnLeak o sym)
  /-- the first run's outer leakage dispatches on `s.first`'s outcome and trace -/
  lk₁ :
    thenLeak (s.first.eval c.ctx₁ s.run.st₁.tick) (s.first.leak c.lctx₁ s.run.st₁.tick) s.cont₁ =
      some s.run.tr₁
  /-- the second run's outer leakage dispatches on `s.first`'s outcome and trace -/
  lk₂ :
    thenLeak (s.first.eval c.ctx₂ s.run.st₂.tick) (s.first.leak c.lctx₂ s.run.st₂.tick) s.cont₂ =
      some s.run.tr₂
  /-- when both first stages finish normally with equal trace `l`, the continuations emit equal
  traces -/
  onNormal :
    ∀ (v₁ v₂ : Val) (st₁' st₂' : State) (l : LeakTrace),
      s.first.eval c.ctx₁ s.run.st₁.tick = some ⟨.normal v₁, st₁'⟩ →
        s.first.eval c.ctx₂ s.run.st₂.tick = some ⟨.normal v₂, st₂'⟩ →
        s.first.leak c.lctx₁ s.run.st₁.tick = some l →
        s.first.leak c.lctx₂ s.run.st₂.tick = some l →
        Rel ⟨c.scope.labels, s.run.cells⟩ st₁' st₂' →
        ValAgree s.firstOut.tree v₁ v₂ →
        s.cont₁ v₁ st₁' l = some s.run.tr₁ →
        s.cont₂ v₂ st₂' l = some s.run.tr₂ → s.run.tr₁ = s.run.tr₂

/-- Two-stage sequential leakage composition evaluates `s.first` in lockstep, handles early exits
uniformly, and delegates both-normal continuations to `ok.onNormal`. -/
private theorem leak_then {c : CtCtx} (assm : LockEnvAssumptions c.toLockCtx) {s : LeakThenSite}
    (ihFirst : LeakLock c s.first) (ok : LeakThenOk c s) : s.run.tr₁ = s.run.tr₂ := by
  have lk₁ := ok.lk₁
  have lk₂ := ok.lk₂
  simp only [thenLeak] at lk₁ lk₂
  cases h₁ : s.first.eval c.ctx₁ s.run.st₁.tick with
  | none => simp [h₁] at lk₁
  | some x₁ =>
    cases h₂ : s.first.eval c.ctx₂ s.run.st₂.tick with
    | none => simp [h₂] at lk₂
    | some x₂ =>
      cases hl₁ : s.first.leak c.lctx₁ s.run.st₁.tick with
      | none => simp [h₁, hl₁] at lk₁
      | some l₁ =>
        cases hl₂ : s.first.leak c.lctx₂ s.run.st₂.tick with
        | none => simp [h₂, hl₂] at lk₂
        | some
          l₂ =>
          have hleq : l₁ = l₂ :=
            ihFirst ⟨s.run.cells, s.firstOut, s.run.st₁.tick, s.run.st₂.tick, x₁, x₂, l₁, l₂⟩
              ⟨ok.firstOk, ok.rel.tick, ok.typed₁, ok.typed₂, ok.calls, ok.callsLeak, h₁, h₂, hl₁,
                hl₂⟩
          subst hleq
          have lk :=
            lock (s :=
              ⟨c.toLockCtx, s.first, s.run.cells, s.firstOut, s.run.st₁.tick, s.run.st₂.tick, x₁,
                x₂⟩)
              (ctCheck_implies_check ok.firstOk) ok.rel.tick
              ⟨assm.envOk, assm.ext, assm.agree, ok.typed₁, ok.typed₂, ok.calls, h₁, h₂⟩
          have hag :=
            lk.agree (ctCheck_exit_false c.scope s.run.cells s.first s.firstOut ok.firstOk)
          simp only [h₁, h₂, hl₁, hl₂] at lk₁ lk₂
          rcases x₁ with ⟨sig₁, st₁'⟩
          rcases x₂ with ⟨sig₂, st₂'⟩
          cases sig₁ <;> cases sig₂ <;> simp only [Agree] at hag
          · exact ok.onNormal _ _ st₁' st₂' l₁ h₁ h₂ hl₁ hl₂ lk.rel hag lk₁ lk₂
          · simp only [Option.some.injEq] at lk₁ lk₂
            rw [← lk₁, ← lk₂]
          · simp only [Option.some.injEq] at lk₁ lk₂
            rw [← lk₁, ← lk₂]
          · simp only [Option.some.injEq] at lk₁ lk₂
            rw [← lk₁, ← lk₂]

/-- Visits of the second half of a `.seq` are typed after a normal first evaluation. -/
private theorem visits_seq_second_typed {ctx : Ctx} {first second : Exp} {st st' : State} {v : Val}
    (hf : first.eval ctx st.tick = some ⟨.normal v, st'⟩)
    (ht : ∀ x ∈ visits ctx (.seq first second) st, Typed ctx x) :
    ∀ x ∈ visits ctx second st', Typed ctx x := fun x hx =>
  ht x
    (by
      dsimp only [visits]
      rw [hf]
      exact .tail _ (List.mem_append_right _ hx))

/-- Let bindings accepted by `ctCheck` satisfy `LeakLock`. -/
private theorem letIn_leak_eq {c : CtCtx} (ok : LockEnvAssumptions c.toLockCtx) {ty : Ty}
    {bound body : Exp} (ihBound : LeakLock c bound) (ihBody : LeakLock c body) :
    LeakLock c (.letIn ty bound body) := by
  intro r prem
  have h := prem.checked
  simp only [ctCheck] at h
  split at h
  · rename_i hrb
    obtain ⟨cd, hlab, hbody⟩ := bind_eq_ok' h
    exact
      letIn_ref_leak_eq (s := ⟨bound, body, ty, cd.1, cd.2⟩) ihBody prem ⟨by rw [hrb, hlab], hbody⟩
  · obtain ⟨b, hb, hbody⟩ := bind_eq_ok' h
    have hbe := ctCheck_exit_false c.scope r.cells bound b hb
    simp only [hbe, Bool.false_or] at hbody
    obtain ⟨o, ho, _⟩ := bind_eq_ok' hbody
    obtain ⟨t', mono, ho'⟩ := retryBody_ctCheck_mono ho
    refine
      leak_then ok (s :=
        ⟨bound, b, r, fun v st l => (body.leak c.lctx₁ (st.push v)).map (l ++ ·), fun v st l =>
          (body.leak c.lctx₂ (st.push v)).map (l ++ ·)⟩)
        ihBound
        ⟨hb, prem.rel, fun x hx => prem.typed₁ x (.tail _ (List.mem_append_left _ hx)), fun x hx =>
          prem.typed₂ x (.tail _ (List.mem_append_left _ hx)), fun sym sig m =>
          prem.calls sym sig (List.mem_append_left _ m), fun sym sig m =>
          prem.callsLeak sym sig (List.mem_append_left _ m), by
          simpa only [leak_letIn_unfold] using prem.lk₁, by
          simpa only [leak_letIn_unfold] using prem.lk₂,
          fun v₁ v₂ st₁' st₂' l hb₁ hb₂ _ _ hrel hag lk₁ lk₂ => ?_⟩
    have hbc := ctCheck_implies_check hb
    have free₁ :=
      (runMode (s :=
          ⟨.w64, c.oracle₁, ⟨c.scope, r.cells, none, false⟩, bound, b, r.st₁.tick,
            ⟨.normal v₁, st₁'⟩⟩)
          ok.envOk hbc prem.rel.holds₁.tick hb₁).free
    have free₂ :=
      (runMode (s :=
          ⟨.w64, c.oracle₂, ⟨c.scope, r.cells, none, false⟩, bound, b, r.st₂.tick,
            ⟨.normal v₂, st₂'⟩⟩)
          ok.envOk hbc prem.rel.holds₂.tick hb₂).free
    have ev₁ := prem.ev₁
    have ev₂ := prem.ev₂
    simp only [Exp.eval, hb₁, hb₂] at ev₁ ev₂
    obtain ⟨y₁, hy₁, htr₁⟩ := Option.map_eq_some_iff.mp lk₁
    obtain ⟨y₂, hy₂, htr₂⟩ := Option.map_eq_some_iff.mp lk₂
    obtain ⟨z₁, hz₁, _⟩ := Option.map_eq_some_iff.mp ev₁
    obtain ⟨z₂, hz₂, _⟩ := Option.map_eq_some_iff.mp ev₂
    have hbodyEq : y₁ = y₂ :=
      ihBody ⟨⟨t', false⟩ :: r.cells, o, _, _, z₁, z₂, y₁, y₂⟩
        ⟨ho', hrel.push_free (p := ⟨t', v₁, v₂⟩) ⟨free₁, free₂, mono v₁ v₂ hag⟩,
          visits_letIn_body_typed prem.typed₁ hb₁, visits_letIn_body_typed prem.typed₂ hb₂,
          fun sym sig m => prem.calls sym sig (List.mem_append_right _ m), fun sym sig m =>
          prem.callsLeak sym sig (List.mem_append_right _ m), hz₁, hz₂, hy₁, hy₂⟩
    rw [← htr₁, ← htr₂, hbodyEq]

/-- Place assignments accepted by `ctCheck` satisfy `LeakLock`. -/
private theorem assign_leak_eq {c : CtCtx} (ok : LockEnvAssumptions c.toLockCtx) {p : Place}
    {rhs : Exp} (ihRhs : LeakLock c rhs) : LeakLock c (.assign p rhs) := by
  intro r prem
  have h := prem.checked
  simp only [ctCheck] at h
  obtain ⟨rOut, hr, h⟩ := bind_eq_ok' h
  obtain ⟨l, hl, h⟩ := bind_eq_ok' h
  obtain ⟨hidx, -⟩ := guard_ok h
  refine
    leak_then ok (s :=
      ⟨rhs, rOut, r, fun v st tr =>
        match p.resolve .w64 st, p.leak .w64 st with
        | some path, some pl => (st.set path v).map fun _ => tr ++ pl
        | _, _ => none,
        fun v st tr =>
        match p.resolve .w64 st, p.leak .w64 st with
        | some path, some pl => (st.set path v).map fun _ => tr ++ pl
        | _, _ => none⟩)
      ihRhs
      ⟨hr, prem.rel, fun x hx => prem.typed₁ x (.tail _ hx), fun x hx => prem.typed₂ x (.tail _ hx),
        prem.calls, prem.callsLeak, by simpa only [leak_assign_unfold] using prem.lk₁, by
        simpa only [leak_assign_unfold] using prem.lk₂,
        fun v₁ v₂ st₁' st₂' tr hf₁ _ _ _ hrel _ lk₁ lk₂ => ?_⟩
  dsimp only at lk₁ lk₂
  rw [Place.leak_eq (width := .w64) hrel p l hl hidx] at lk₁
  cases hp₁ : p.resolve .w64 st₁' <;> rw [hp₁] at lk₁ <;> try cases lk₁
  cases hp₂ : p.resolve .w64 st₂' <;> rw [hp₂] at lk₂ <;> try cases lk₂
  cases hpl : p.leak .w64 st₂' <;> rw [hpl] at lk₁ lk₂ <;> try cases lk₁
  obtain ⟨_, _, htr₁⟩ := Option.map_eq_some_iff.mp lk₁
  obtain ⟨_, _, htr₂⟩ := Option.map_eq_some_iff.mp lk₂
  rw [← htr₁, ← htr₂]

/-- Sequential compositions accepted by `ctCheck` satisfy `LeakLock`. -/
private theorem seq_leak_eq {c : CtCtx} (ok : LockEnvAssumptions c.toLockCtx) {first second : Exp}
    (ihFirst : LeakLock c first) (ihSecond : LeakLock c second) :
    LeakLock c (.seq first second) := by
  intro r prem
  have h := prem.checked
  simp only [ctCheck] at h
  obtain ⟨a, ha, h⟩ := bind_eq_ok' h
  have hae := ctCheck_exit_false c.scope r.cells first a ha
  simp only [hae, Bool.false_or] at h
  obtain ⟨b, hb, _⟩ := bind_eq_ok' h
  refine
    leak_then ok (s :=
      ⟨first, a, r, fun _ st l => (second.leak c.lctx₁ st).map (l ++ ·), fun _ st l =>
        (second.leak c.lctx₂ st).map (l ++ ·)⟩)
      ihFirst
      ⟨ha, prem.rel, fun x hx => prem.typed₁ x (.tail _ (List.mem_append_left _ hx)), fun x hx =>
        prem.typed₂ x (.tail _ (List.mem_append_left _ hx)), fun sym sig m =>
        prem.calls sym sig (List.mem_append_left _ m), fun sym sig m =>
        prem.callsLeak sym sig (List.mem_append_left _ m), by
        simpa only [leak_seq_unfold] using prem.lk₁, by simpa only [leak_seq_unfold] using prem.lk₂,
        fun _ _ st₁' st₂' l hf₁ hf₂ _ _ hrel _ lk₁ lk₂ => ?_⟩
  have ev₁ := prem.ev₁
  have ev₂ := prem.ev₂
  simp only [Exp.eval, hf₁, hf₂] at ev₁ ev₂
  obtain ⟨ls₁, hls₁, htr₁⟩ := Option.map_eq_some_iff.mp lk₁
  obtain ⟨ls₂, hls₂, htr₂⟩ := Option.map_eq_some_iff.mp lk₂
  have hsecEq : ls₁ = ls₂ :=
    ihSecond ⟨r.cells, b, st₁', st₂', r.res₁, r.res₂, ls₁, ls₂⟩
      ⟨hb, hrel, visits_seq_second_typed hf₁ prem.typed₁, visits_seq_second_typed hf₂ prem.typed₂,
        fun sym sig m => prem.calls sym sig (List.mem_append_right _ m), fun sym sig m =>
        prem.callsLeak sym sig (List.mem_append_right _ m), ev₁, ev₂, hls₁, hls₂⟩
  rw [← htr₁, ← htr₂, hsecEq]

/-- Visits of the taken conditional branch are typed when the conditional visit list is typed. -/
private theorem visits_ite_branch {ctx : Ctx} {cond : Atom} {t e : Exp} {st : State}
    (ht : ∀ x ∈ visits ctx (.ite cond t e) st, Typed ctx x) :
    ∀ {b : Bool},
      cond.evalScalar ctx.width st.cells .bool = some (if b then 1 else 0) →
        ∀ x ∈ visits ctx (if b then t else e) st.tick, Typed ctx x := by
  intro b hc x hx
  apply ht x
  dsimp only [visits]
  cases b <;> simp only [hc] at hx ⊢ <;> exact .tail _ hx

/-- Conditionals accepted by `ctCheck` satisfy `LeakLock`. -/
private theorem ite_leak_eq {c : CtCtx} {cond : Atom} {t e : Exp} (ihT : LeakLock c t)
    (ihE : LeakLock c e) : LeakLock c (.ite cond t e) := by
  intro r prem
  have h := prem.checked
  simp only [ctCheck] at h
  obtain ⟨lc, hlc, h⟩ := bind_eq_ok' h
  obtain ⟨hpub, h⟩ := guard_ok h
  obtain ⟨ot, hot, h⟩ := bind_eq_ok' h
  obtain ⟨oe, hoe, _⟩ := bind_eq_ok' h
  have hc_eq := prem.rel.atom_scalar (q := ⟨.w64, cond, lc⟩) (ty := .bool) ⟨hlc, hpub⟩
  have ev₁ := prem.ev₁
  have ev₂ := prem.ev₂
  have lk₁ := prem.lk₁
  have lk₂ := prem.lk₂
  simp only [Exp.eval, Exp.leak] at ev₁ ev₂ lk₁ lk₂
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
      rw [← htr₁, ← htr₂]
      exact
        congrArg _
          (ihE ⟨r.cells, oe, r.st₁.tick, r.st₂.tick, r.res₁, r.res₂, le₁, le₂⟩
            ⟨hoe, prem.rel.tick, visits_ite_branch prem.typed₁ (b := false) hc₁,
              visits_ite_branch prem.typed₂ (b := false) hc, fun sym sig m =>
              prem.calls sym sig (List.mem_append_right _ m), fun sym sig m =>
              prem.callsLeak sym sig (List.mem_append_right _ m), ev₁, ev₂, hle₁, hle₂⟩)
    | succ v' =>
      cases v' with
      | zero =>
        obtain ⟨lt₁, hlt₁, htr₁⟩ := Option.map_eq_some_iff.mp lk₁
        obtain ⟨lt₂, hlt₂, htr₂⟩ := Option.map_eq_some_iff.mp lk₂
        rw [← htr₁, ← htr₂]
        exact
          congrArg _
            (ihT ⟨r.cells, ot, r.st₁.tick, r.st₂.tick, r.res₁, r.res₂, lt₁, lt₂⟩
              ⟨hot, prem.rel.tick, visits_ite_branch prem.typed₁ (b := true) hc₁,
                visits_ite_branch prem.typed₂ (b := true) hc, fun sym sig m =>
                prem.calls sym sig (List.mem_append_left _ m), fun sym sig m =>
                prem.callsLeak sym sig (List.mem_append_left _ m), ev₁, ev₂, hlt₁, hlt₂⟩)
      | succ _ => simp at ev₁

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
  rw [← htr₁, ← htr₂]
  exact
    congrArg _
      (ihArms s.tag ⟨⟨.leaf false, false⟩ :: r.cells, s.armsOut, _, _, y₁, y₂, la₁, la₂⟩
        ⟨ok.armsOk, relPush, ta₁, ta₂, prem.calls, prem.callsLeak, hy₁, hy₂, hla₁, hla₂⟩)

/-- Enum matches accepted by `ctCheck` satisfy `LeakLock`. -/
private theorem matchEnum_leak_eq {c : CtCtx} {p : Place} {arms : ExpList}
    (ihArms : ArmsLeakLock c arms) : LeakLock c (.matchEnum p arms) := by
  intro r prem
  have h := prem.checked
  simp only [ctCheck] at h
  obtain ⟨l, hl, h⟩ := bind_eq_ok' h
  obtain ⟨hpub, h⟩ := guard_ok h
  obtain ⟨htree, hidx⟩ := Bool.or_eq_false_iff.mp hpub
  obtain ⟨o, ho, _⟩ := bind_eq_ok' h
  have hpeq := Place.leak_eq (width := .w64) prem.rel p l hl hidx
  obtain ⟨hres, hget⟩ :=
    place_eq_ct (pc := ⟨.w64, p, l⟩) prem.rel
      ⟨hl, LabelTree.not_allSecret_of_not_isSecret htree, hidx⟩ htree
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
              ⟨hl, unbind_ok ho, hp₁, hp₂, hg, hval, by rw [hpeq, hlp₂], hlp₂⟩
        | _ => simp at ev₁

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
  have h := prem.checked
  simp only [ctCheck] at h
  obtain ⟨la, hla, h⟩ := bind_eq_ok' h
  obtain ⟨hpub, h⟩ := guard_ok h
  obtain ⟨oa, hoa, h⟩ := bind_eq_ok' h
  obtain ⟨od, hod, _⟩ := bind_eq_ok' h
  have ha_eq := prem.rel.atom_nat (q := ⟨.w64, sw.head.scrut, la⟩) ⟨hla, hpub⟩
  have ev₁ := prem.ev₁
  have ev₂ := prem.ev₂
  have lk₁ := prem.lk₁
  have lk₂ := prem.lk₂
  simp only [Exp.eval, Exp.leak] at ev₁ ev₂ lk₁ lk₂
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
      rw [← htr₁, ← htr₂]
      exact
        congrArg _
          (ihDflt ⟨r.cells, od, r.st₁.tick, r.st₂.tick, r.res₁, r.res₂, ld₁, ld₂⟩
            ⟨hod, prem.rel.tick, tb₁.1 hfc, tb₂.1 hfc, fun sym sig m =>
              prem.calls sym sig (List.mem_append_right _ m), fun sym sig m =>
              prem.callsLeak sym sig (List.mem_append_right _ m), ev₁, ev₂, hld₁, hld₂⟩)
    | some k =>
      simp only [hfc] at ev₁ ev₂ lk₁ lk₂
      obtain ⟨la₁, hla₁, htr₁⟩ := Option.map_eq_some_iff.mp lk₁
      obtain ⟨la₂, hla₂, htr₂⟩ := Option.map_eq_some_iff.mp lk₂
      rw [← htr₁, ← htr₂]
      exact
        congrArg _
          (ihArms k ⟨r.cells, oa, r.st₁.tick, r.st₂.tick, r.res₁, r.res₂, la₁, la₂⟩
            ⟨hoa, prem.rel.tick, tb₁.2 k hfc, tb₂.2 k hfc, fun sym sig m =>
              prem.calls sym sig (List.mem_append_left _ m), fun sym sig m =>
              prem.callsLeak sym sig (List.mem_append_left _ m), ev₁, ev₂, hla₁, hla₂⟩)

/-- Loops accepted by `ctCheck` satisfy `LeakLock`. -/
private theorem loop_leak_eq {c : CtCtx} (ok : LockEnvAssumptions c.toLockCtx) {lp : LoopParts}
    (ihBody : LeakLock c lp.body) : LeakLock c (.loop lp.ty lp.lo lp.hi lp.limit lp.body) := by
  intro r prem
  have h := prem.checked
  simp only [ctCheck] at h
  obtain ⟨llo, hllo, h⟩ := bind_eq_ok' h
  obtain ⟨lhi, hlhi, h⟩ := bind_eq_ok' h
  obtain ⟨hpub, h⟩ := guard_ok h
  obtain ⟨hlo, hhi⟩ := Bool.or_eq_false_iff.mp hpub
  obtain ⟨o, ho, _⟩ := bind_eq_ok' h
  have hlo_eq := prem.rel.atom_scalar (q := ⟨.w64, lp.lo, llo⟩) (ty := lp.ty) ⟨hllo, hlo⟩
  have hhi_eq := prem.rel.atom_scalar (q := ⟨.w64, lp.hi, lhi⟩) (ty := lp.ty) ⟨hlhi, hhi⟩
  have ev₁ := prem.ev₁
  have ev₂ := prem.ev₂
  have lk₁ := prem.lk₁
  have lk₂ := prem.lk₂
  simp only [Exp.eval, Exp.leak] at ev₁ ev₂ lk₁ lk₂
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
        rw [← htr₁, ← htr₂]
        exact
          congrArg _
            (iterateLeak_eq ok (rng := ⟨lp.ty, lp.body, hi_v - l, l⟩) ihBody (r :=
              ⟨r.cells, o, r.st₁.tick, r.st₂.tick, r.res₁, r.res₂, lb₁, lb₂⟩)
              ⟨unbind_ok ho, prem.rel.tick, fun x hx =>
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
                prem.calls, prem.callsLeak, ev₁, ev₂, hlb₁, hlb₂⟩)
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

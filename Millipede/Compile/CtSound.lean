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
  let params := own.params.map (·.at inst)
  let result := own.result.at inst
  if own.params.length != f.sig.params.length then
    refuse "the labels do not fit the parameters"
  else if own.finals != exclusiveLabels f.sig.params own.params then
    refuse "the final values do not have their parameters' labels"
  else if !slicesFit own.slices f.sig.params then
    refuse "the labels do not say which parameters are slices"
  else
    let out ← ctCheck ⟨labels, result⟩ (LabelCheck.entryCells f.sig.params params) false f.body
    if out.value && !result then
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

private theorem unbind_raise {α : Type} {r : Result α} {idx : Nat}
    (h : unbind r = .error (.raise idx)) : r = .error (.raise (idx + 1)) := by
  unfold unbind at h
  cases r with
  | ok _ => cases h
  | error e => cases e with | refuse _ => cases h | raise n => cases n <;> simp_all [refuse]

private theorem bind_eq_raise {α β : Type} {x : Result α} {f : α → Result β} {idx : Nat}
    (h : (x >>= f) = .error (.raise idx)) :
    x = .error (.raise idx) ∨ ∃ a, x = .ok a ∧ f a = .error (.raise idx) := by
  cases x with
  | error e => simp [bind, Except.bind] at h; cases h; exact .inl rfl
  | ok a => exact .inr ⟨a, rfl, h⟩

private theorem Result.agree_bind {α β : Type} {x y : Result α} {f g : α → Result β}
    (hxy : (∀ a, x = .ok a → y = .ok a) ∧ (∀ idx, x = .error (.raise idx) → y = .error (.raise idx)))
    (hfg : ∀ a, (∀ b, f a = .ok b → g a = .ok b) ∧ (∀ idx, f a = .error (.raise idx) → g a = .error (.raise idx))) :
    (∀ b, (x >>= f) = .ok b → (y >>= g) = .ok b) ∧
      (∀ idx, (x >>= f) = .error (.raise idx) → (y >>= g) = .error (.raise idx)) := by
  constructor
  · intro b hb
    obtain ⟨a, ha, hfa⟩ := bind_eq_ok' hb
    rw [hxy.1 a ha]; exact (hfg a).1 b hfa
  · intro idx hi
    rcases bind_eq_raise hi with hx | ⟨a, ha, hfa⟩
    · rw [hxy.2 idx hx]; rfl
    · rw [hxy.1 a ha]; exact (hfg a).2 idx hfa

private theorem Result.agree_unbind {α : Type} {x y : Result α}
    (hxy : (∀ a, x = .ok a → y = .ok a) ∧ (∀ idx, x = .error (.raise idx) → y = .error (.raise idx))) :
    (∀ a, unbind x = .ok a → unbind y = .ok a) ∧
      (∀ idx, unbind x = .error (.raise idx) → unbind y = .error (.raise idx)) := by
  constructor
  · intro a ha; simp only [unbind, hxy.1 a (unbind_ok ha)]
  · intro idx hi; simp only [unbind, hxy.2 (idx + 1) (unbind_raise hi)]

private theorem atomLabel_ne_raise {cells : List Cell} {a : Atom} {idx : Nat} :
    atomLabel cells a ≠ .error (.raise idx) := by
  cases a with
  | var i =>
    simp only [atomLabel]
    cases cells[i]? with
    | none => simp [refuse]
    | some c => cases hcr : c.ref <;> simp [hcr, refuse]
  | lit _ _ | unit => simp [atomLabel]

private theorem placeLabel_ne_raise {cells : List Cell} :
    ∀ {p : Place} {idx : Nat}, placeLabel cells p ≠ .error (.raise idx)
  | .var i, idx => by
    simp only [placeLabel]
    cases cells[i]? with
    | none => simp [refuse]
    | some c => cases hcr : c.ref <;> simp [hcr, refuse]
  | .field b _, idx => placeLabel_ne_raise (p := b)
  | .deref (.var i), idx => by
    simp only [placeLabel, refLabel]
    cases cells[i]? with
    | none => simp [refuse, bind, Except.bind]
    | some c => cases hcr : c.ref <;> simp [hcr, refuse, bind, Except.bind, pure, Except.pure]
  | .deref (.field _ _), _ | .deref (.index _ _), _ | .deref (.deref _), _ => by
    simp [placeLabel, refuse]
  | .index b a, idx => by
    simp only [placeLabel]
    cases ha : atomLabel cells a with
    | error e =>
      intro h; simp [bind, Except.bind] at h; cases h
      exact atomLabel_ne_raise ha
    | ok li =>
      cases b with
      | var i =>
        simp only [bind, Except.bind]
        cases hc : cells[i]? <;> simp [hc, viewLabel, refuse, pure, Except.pure]
      | field b k =>
        have ih := placeLabel_ne_raise (cells := cells) (p := .field b k) (idx := idx)
        simp only [bind, Except.bind]
        cases hb : placeLabel cells (.field b k) with
        | error e => intro h; cases h; exact ih hb
        | ok _ => simp [pure, Except.pure]
      | index b j =>
        have ih := placeLabel_ne_raise (cells := cells) (p := .index b j) (idx := idx)
        simp only [bind, Except.bind]
        cases hb : placeLabel cells (.index b j) with
        | error e => intro h; cases h; exact ih hb
        | ok _ => simp [pure, Except.pure]
      | deref b =>
        have ih := placeLabel_ne_raise (cells := cells) (p := .deref b) (idx := idx)
        simp only [bind, Except.bind]
        cases hb : placeLabel cells (.deref b) with
        | error e => intro h; cases h; exact ih hb
        | ok _ => simp [pure, Except.pure]

mutual
private theorem ctCheck_ok_and_raise (scope : Scope) :
    ∀ (cells : List Cell) (pc : Bool) (e : Exp),
      (∀ out, ctCheck scope cells pc e = .ok out → check scope cells pc e = .ok out) ∧
        (∀ idx, ctCheck scope cells pc e = .error (.raise idx) → check scope cells pc e = .error (.raise idx))
  | _, _, .atom _ => ⟨fun _ h => h, fun _ h => h⟩
  | cells, pc, .bin _ _ a b => by
    constructor <;> intro _ h
    · simp only [ctCheck] at h
      obtain ⟨la, hla, h⟩ := bind_eq_ok' h; obtain ⟨lb, hlb, h⟩ := bind_eq_ok' h
      split at h <;> simp_all [check, refuse, bind, Except.bind]
    · simp only [ctCheck] at h
      rcases bind_eq_raise h with ha | ⟨la, hla, h⟩
      · simp [check, ha, bind, Except.bind]
      · rcases bind_eq_raise h with hb | ⟨lb, hlb, h⟩
        · simp [check, hla, hb, bind, Except.bind]
        · split at h <;> simp_all [refuse, pure, Except.pure]
  | _, _, .checked _ _ _ _ => ⟨fun _ h => h, fun _ h => h⟩
  | _, _, .un _ _ _ => ⟨fun _ h => h, fun _ h => h⟩
  | cells, pc, .read p => by
    constructor <;> intro _ h
    · simp only [ctCheck] at h; obtain ⟨l, hl, h⟩ := bind_eq_ok' h
      split at h
      · simp [refuse] at h
      · rename_i hidx
        have hidx' : l.index = false := by simp_all
        simpa [check, hl, hidx', bind, Except.bind, pure, Except.pure] using h
    · simp only [ctCheck] at h
      rcases bind_eq_raise h with hp | ⟨l, hl, h⟩
      · simp [check, hp, bind, Except.bind]
      · split at h <;> simp_all [refuse, pure, Except.pure]
  | _, _, .borrow .. | _, _, .borrow2 .. | _, _, .slice .. =>
    ⟨fun _ h => by simp [ctCheck, refuse] at h, fun _ h => by simp [ctCheck, refuse] at h⟩
  | cells, pc, .len p => by
    constructor <;> intro _ h
    · simp only [ctCheck] at h; obtain ⟨l, hl, h⟩ := bind_eq_ok' h
      split at h
      · simp [refuse] at h
      · obtain ⟨ll, hll, h⟩ := bind_eq_ok' h
        simpa [check, hll, bind, Except.bind] using h
    · simp only [ctCheck] at h
      rcases bind_eq_raise h with hp | ⟨l, hl, h⟩
      · -- placeLabel failed, so viewPlace / lenLabel? Wait: lenLabel calls viewPlace.
        -- placeLabel can only raise if refLabel/atomLabel raises, actually placeLabel never raises!
        -- Wait: placeLabel calls viewLabel / atomLabel / refLabel, none of which raise!
        -- Still, `lenLabel` is `viewPlace`: if `placeLabel` fails with `.raise`, `viewPlace`?
        -- Let's check: `len` in `ctCheck` calls `placeLabel`, in `check` calls `lenLabel` (`viewPlace`).
        -- Can `placeLabel` ever return `.error (.raise _)`? Let's check `refLabel`/`atomLabel`!
        exact absurd hp placeLabel_ne_raise
      · split at h
        · simp [refuse] at h
        · rcases bind_eq_raise h with hll | ⟨ll, hll, h⟩
          · simp [check, hll, bind, Except.bind]
          · simp [pure, Except.pure] at h
  | _, _, .mk _ _ => ⟨fun _ h => h, fun _ h => h⟩
  | _, _, .ctor _ _ _ => ⟨fun _ h => h, fun _ h => h⟩
  | _, _, .call .. => ⟨fun _ h => h, fun _ h => h⟩
  | cells, pc, .letIn _ bound body => by
    simp only [ctCheck, check]
    split
    · rename_i label _
      apply Result.agree_bind ⟨fun _ h => h, fun _ h => h⟩
      intro ⟨cell, direct⟩
      have ih := ctCheck_ok_and_raise scope (cell :: cells) pc body
      cases direct with
      | none =>
        constructor <;> intro _ h <;> cases hc : ctCheck scope (cell :: cells) pc body with
        | ok o =>
          rw [hc] at h; rw [ih.1 o hc]; exact h
        | error e =>
          cases e with
          | refuse _ => rw [hc] at h; cases h
          | raise n =>
            cases n with
            | zero => rw [hc] at h; cases h
            | succ m =>
              rw [hc] at h; rw [ih.2 (m + 1) hc]; exact h
      | some idx =>
        constructor
        · intro out h
          cases hc : ctCheck scope (cell :: cells) pc body with
          | ok o => rw [hc] at h; rw [ih.1 o hc]; exact h
          | error e => cases e with | refuse _ => rw [hc] at h; cases h | raise n => cases n <;> rw [hc] at h <;> simp [unbind] at h
        · intro ridx h
          cases hc : ctCheck scope (cell :: cells) pc body with
          | ok o => rw [hc] at h; cases h
          | error e =>
            cases e with
            | refuse _ => rw [hc] at h; cases h
            | raise n =>
              cases n with
              | zero => rw [hc] at h; cases h; rw [ih.2 0 hc]; rfl
              | succ m => rw [hc] at h; simp [unbind] at h; cases h; rw [ih.2 (ridx + 1) hc]; simp [unbind]
    · apply Result.agree_bind (ctCheck_ok_and_raise scope cells pc bound)
      intro b
      have ih1 := ctCheck_ok_and_raise scope (⟨b.value, false⟩ :: cells) (pc || b.exit) body
      have ih2 := ctCheck_ok_and_raise scope (⟨true, false⟩ :: cells) (pc || b.exit) body
      constructor
      · intro out h
        cases hc : ctCheck scope (⟨b.value, false⟩ :: cells) (pc || b.exit) body with
        | ok o =>
          rw [hc] at h
          have hc' := ih1.1 o hc
          simp only [hc']
          simpa [unbind] using h
        | error e =>
          cases e with
          | refuse _ => rw [hc] at h; cases h
          | raise n =>
            cases n with
            | zero =>
              rw [hc] at h
              have hc' := ih1.2 0 hc
              simp only [hc']
              exact (Result.agree_bind (Result.agree_unbind ih2) (fun _ => ⟨fun _ h => h, fun _ h => h⟩)).1 out h
            | succ m => rw [hc] at h; cases h
      · intro ridx h
        cases hc : ctCheck scope (⟨b.value, false⟩ :: cells) (pc || b.exit) body with
        | ok o => rw [hc] at h; simp [unbind, bind, Except.bind, pure, Except.pure] at h
        | error e =>
          cases e with
          | refuse _ => rw [hc] at h; cases h
          | raise n =>
            cases n with
            | zero =>
              rw [hc] at h
              have hc' := ih1.2 0 hc
              simp only [hc']
              exact (Result.agree_bind (Result.agree_unbind ih2) (fun _ => ⟨fun _ h => h, fun _ h => h⟩)).2 ridx h
            | succ m =>
              rw [hc] at h
              have hc' := ih1.2 (m + 1) hc
              simp only [hc']
              simpa [unbind] using h
  | cells, pc, .assign p rhs => by
    simp only [ctCheck, check]
    apply Result.agree_bind (ctCheck_ok_and_raise scope cells pc rhs)
    intro r
    apply Result.agree_bind ⟨fun _ h => h, fun _ h => h⟩
    intro l
    constructor <;> intro _ h <;> split at h <;> try simp [refuse] at h
    · rename_i hidx; have hidx' : l.index = false := by simp_all
      simpa [hidx', refuse] using h
    · rename_i hidx; have hidx' : l.index = false := by simp_all
      simpa [hidx', refuse] using h
  | cells, pc, .seq first second => by
    simp only [ctCheck, check]
    apply Result.agree_bind (ctCheck_ok_and_raise scope cells pc first)
    intro a
    exact Result.agree_bind (ctCheck_ok_and_raise scope cells (pc || a.exit) second)
      fun _ => ⟨fun _ h => h, fun _ h => h⟩
  | cells, pc, .ite c t e => by
    simp only [ctCheck, check]
    apply Result.agree_bind ⟨fun _ h => h, fun _ h => h⟩
    intro lc
    constructor <;> intro _ h
    · split at h
      · simp [refuse] at h
      · rename_i hcf; have hlc' : lc = false := by simp_all
        subst hlc'; simp only [Bool.or_false]
        exact (Result.agree_bind (ctCheck_ok_and_raise scope cells pc t)
          fun _ => Result.agree_bind (ctCheck_ok_and_raise scope cells pc e)
            fun _ => ⟨fun _ h => h, fun _ h => h⟩).1 _ h
    · split at h
      · simp [refuse] at h
      · rename_i hcf; have hlc' : lc = false := by simp_all
        subst hlc'; simp only [Bool.or_false]
        exact (Result.agree_bind (ctCheck_ok_and_raise scope cells pc t)
          fun _ => Result.agree_bind (ctCheck_ok_and_raise scope cells pc e)
            fun _ => ⟨fun _ h => h, fun _ h => h⟩).2 _ h
  | cells, pc, .matchEnum p arms => by
    simp only [ctCheck, check]
    apply Result.agree_bind ⟨fun _ h => h, fun _ h => h⟩
    intro l
    constructor <;> intro _ h <;> split at h <;> try simp [refuse] at h
    · rename_i hri
      have hl' : l.root = false ∧ l.index = false := by
        cases a : l.root <;> cases b : l.index <;> simp_all
      simp only [hl'.1, hl'.2, Bool.or_false]
      have ih := Result.agree_unbind (ctCheckArms_ok_and_raise scope (⟨pc, false⟩ :: cells) pc arms)
      cases hu : unbind (ctCheckArms scope (⟨pc, false⟩ :: cells) pc arms) with
      | ok a =>
        rw [hu] at h; rw [ih.1 a hu]
        simp only [Functor.map, Except.map] at h ⊢
        cases h; cases pc <;> simp [Out.at] <;> rfl
      | error e =>
        cases e with
        | refuse _ => rw [hu] at h; cases h
        | raise idx => rw [hu] at h; cases h
    · rename_i hri
      have hl' : l.root = false ∧ l.index = false := by
        cases a : l.root <;> cases b : l.index <;> simp_all
      simp only [hl'.1, hl'.2, Bool.or_false]
      have ih := Result.agree_unbind (ctCheckArms_ok_and_raise scope (⟨pc, false⟩ :: cells) pc arms)
      cases hu : unbind (ctCheckArms scope (⟨pc, false⟩ :: cells) pc arms) with
      | ok a => rw [hu] at h; cases h
      | error e =>
        cases e with
        | refuse _ => rw [hu] at h; cases h
        | raise idx =>
          rw [hu] at h; rw [ih.2 idx hu]
          simpa [Functor.map, Except.map] using h
  | cells, pc, .switch a _ arms dflt => by
    simp only [ctCheck, check]
    apply Result.agree_bind ⟨fun _ h => h, fun _ h => h⟩
    intro la
    constructor <;> intro _ h
    · split at h
      · simp [refuse] at h
      · rename_i haf; have hla' : la = false := by simp_all
        subst hla'; simp only [Bool.or_false]
        exact (Result.agree_bind (ctCheckArms_ok_and_raise scope cells pc arms)
          fun _ => Result.agree_bind (ctCheck_ok_and_raise scope cells pc dflt)
            fun _ => ⟨fun _ h => h, fun _ h => h⟩).1 _ h
    · split at h
      · simp [refuse] at h
      · rename_i haf; have hla' : la = false := by simp_all
        subst hla'; simp only [Bool.or_false]
        exact (Result.agree_bind (ctCheckArms_ok_and_raise scope cells pc arms)
          fun _ => Result.agree_bind (ctCheck_ok_and_raise scope cells pc dflt)
            fun _ => ⟨fun _ h => h, fun _ h => h⟩).2 _ h
  | cells, pc, .loop _ lo hi _ body => by
    simp only [ctCheck, check]
    apply Result.agree_bind ⟨fun _ h => h, fun _ h => h⟩
    intro llo
    apply Result.agree_bind ⟨fun _ h => h, fun _ h => h⟩
    intro lhi
    constructor <;> intro _ h
    · split at h
      · simp [refuse] at h
      · rename_i hbounds
        have hll' : llo = false ∧ lhi = false := by cases a : llo <;> cases b : lhi <;> simp_all
        simp only [hll'.1, hll'.2, Bool.or_false]
        apply (Result.agree_bind (Result.agree_unbind (ctCheck_ok_and_raise scope (⟨pc, false⟩ :: cells) pc body)) ?_).1 _ h
        intro o
        split
        · exact Result.agree_bind (Result.agree_unbind (ctCheck_ok_and_raise scope (⟨true, false⟩ :: cells) true body))
            fun _ => ⟨fun _ h => h, fun _ h => h⟩
        · exact ⟨fun _ h => h, fun _ h => h⟩
    · split at h
      · simp [refuse] at h
      · rename_i hbounds
        have hll' : llo = false ∧ lhi = false := by cases a : llo <;> cases b : lhi <;> simp_all
        simp only [hll'.1, hll'.2, Bool.or_false]
        apply (Result.agree_bind (Result.agree_unbind (ctCheck_ok_and_raise scope (⟨pc, false⟩ :: cells) pc body)) ?_).2 _ h
        intro o
        split
        · exact Result.agree_bind (Result.agree_unbind (ctCheck_ok_and_raise scope (⟨true, false⟩ :: cells) true body))
            fun _ => ⟨fun _ h => h, fun _ h => h⟩
        · exact ⟨fun _ h => h, fun _ h => h⟩
  | _, _, .brk | _, _, .cont | _, _, .ret _ => ⟨fun _ h => h, fun _ h => h⟩

private theorem ctCheckArms_ok_and_raise (scope : Scope) :
    ∀ (cells : List Cell) (pc : Bool) (arms : ExpList),
      (∀ out, ctCheckArms scope cells pc arms = .ok out → checkArms scope cells pc arms = .ok out) ∧
        (∀ idx, ctCheckArms scope cells pc arms = .error (.raise idx) → checkArms scope cells pc arms = .error (.raise idx))
  | _, _, .nil => ⟨fun _ h => h, fun _ h => h⟩
  | cells, pc, .cons e es => by
    simp only [ctCheckArms, checkArms]
    apply Result.agree_bind (ctCheck_ok_and_raise scope cells pc e)
    intro _
    exact Result.agree_bind (ctCheckArms_ok_and_raise scope cells pc es)
      fun _ => ⟨fun _ h => h, fun _ h => h⟩
end

/-- Any term accepted by `ctCheck` is also accepted by `LabelCheck.check` with the same outcome. -/
public theorem ctCheck_implies_check (scope : Scope) (cells : List Cell) (pc : Bool) (e : Exp)
    (out : Out) (h : ctCheck scope cells pc e = .ok out) : check scope cells pc e = .ok out :=
  (ctCheck_ok_and_raise scope cells pc e).1 out h

mutual
/-- Under a public program counter (`pc = false`), `ctCheck` never allows an early exit
(`out.exit = false`). -/
public theorem ctCheck_exit_false (scope : Scope) :
    ∀ (cells : List Cell) (e : Exp) (out : Out),
      ctCheck scope cells false e = .ok out → out.exit = false
  | _, .atom _, _, h => by
    simp only [ctCheck] at h; obtain ⟨_, _, h⟩ := bind_eq_ok' h; cases h; rfl
  | cells, .bin op _ a b, _, h => by
    simp only [ctCheck] at h
    obtain ⟨_, _, h⟩ := bind_eq_ok' h; obtain ⟨_, _, h⟩ := bind_eq_ok' h
    split at h <;> simp_all [refuse, pure, Except.pure]
    subst h; rfl
  | _, .checked _ _ _ _, _, h => by
    simp only [ctCheck] at h; obtain ⟨_, _, h⟩ := bind_eq_ok' h; obtain ⟨_, _, h⟩ := bind_eq_ok' h
    cases h; rfl
  | _, .un _ _ _, _, h => by
    simp only [ctCheck] at h; obtain ⟨_, _, h⟩ := bind_eq_ok' h; cases h; rfl
  | _, .read _, _, h => by
    simp only [ctCheck] at h; obtain ⟨_, _, h⟩ := bind_eq_ok' h
    split at h <;> simp_all [refuse, pure, Except.pure]
    subst h; rfl
  | _, .borrow .., _, h | _, .borrow2 .., _, h | _, .slice .., _, h => by
    simp [ctCheck, refuse] at h
  | _, .len _, _, h => by
    simp only [ctCheck] at h; obtain ⟨_, _, h⟩ := bind_eq_ok' h
    split at h
    · simp [refuse] at h
    · obtain ⟨_, _, h⟩ := bind_eq_ok' h; cases h; rfl
  | _, .mk _ _, _, h => by
    simp only [ctCheck] at h; obtain ⟨_, _, h⟩ := bind_eq_ok' h; cases h; rfl
  | _, .ctor _ _ _, _, h => by
    simp only [ctCheck] at h; obtain ⟨_, _, h⟩ := bind_eq_ok' h; cases h; rfl
  | _, .call .., _, h => by
    simp only [ctCheck] at h; obtain ⟨_, _, h⟩ := bind_eq_ok' h; cases h; rfl
  | cells, .letIn _ bound body, out, h => by
    simp only [ctCheck] at h
    split at h
    · obtain ⟨⟨cell, _⟩, _, h⟩ := bind_eq_ok' h
      split at h
      · cases h
      · exact ctCheck_exit_false scope (cell :: cells) body out (unbind_ok h)
    · obtain ⟨b, hb, h⟩ := bind_eq_ok' h
      have hbe := ctCheck_exit_false scope cells bound b hb
      simp only [hbe, Bool.false_or] at h
      split at h
      · obtain ⟨o, ho, h⟩ := bind_eq_ok' h
        have hoe := ctCheck_exit_false scope (⟨true, false⟩ :: cells) body o (unbind_ok ho)
        cases h; simp [hoe, Out.at]
      · obtain ⟨o, ho, h⟩ := bind_eq_ok' h
        have hoe := ctCheck_exit_false scope (⟨b.value, false⟩ :: cells) body o (unbind_ok ho)
        cases h; simp [hoe, Out.at]
  | cells, .assign _ rhs, out, h => by
    simp only [ctCheck] at h
    obtain ⟨r, hr, h⟩ := bind_eq_ok' h
    obtain ⟨_, _, h⟩ := bind_eq_ok' h
    have hre := ctCheck_exit_false scope cells rhs r hr
    split at h
    · simp [refuse] at h
    · split at h
      · split at h <;> cases h <;> simp [hre, Out.at]
      · simp_all [pure, Except.pure]; subst h; rfl
  | cells, .seq first second, out, h => by
    simp only [ctCheck] at h
    obtain ⟨a, ha, h⟩ := bind_eq_ok' h
    have hae := ctCheck_exit_false scope cells first a ha
    simp only [hae, Bool.false_or] at h
    obtain ⟨b, hb, h⟩ := bind_eq_ok' h
    have hbe := ctCheck_exit_false scope cells second b hb
    cases h; simp [hbe, Out.at]
  | cells, .ite _ t e, out, h => by
    simp only [ctCheck] at h
    obtain ⟨_, _, h⟩ := bind_eq_ok' h
    split at h
    · simp [refuse] at h
    · obtain ⟨ot, hot, h⟩ := bind_eq_ok' h
      obtain ⟨oe, hoe, h⟩ := bind_eq_ok' h
      have hte := ctCheck_exit_false scope cells t ot hot
      have hee := ctCheck_exit_false scope cells e oe hoe
      cases h; simp [hte, hee, Out.at]
  | cells, .matchEnum _ arms, out, h => by
    simp only [ctCheck] at h
    obtain ⟨_, _, h⟩ := bind_eq_ok' h
    split at h
    · simp [refuse] at h
    · obtain ⟨o, ho, h⟩ := bind_eq_ok' h
      have hoe := ctCheckArms_exit_false scope (⟨false, false⟩ :: cells) arms o (unbind_ok ho)
      cases h; simp [hoe, Out.at]
  | cells, .switch _ _ arms dflt, out, h => by
    simp only [ctCheck] at h
    obtain ⟨_, _, h⟩ := bind_eq_ok' h
    split at h
    · simp [refuse] at h
    · obtain ⟨oa, hoa, h⟩ := bind_eq_ok' h
      obtain ⟨od, hod, h⟩ := bind_eq_ok' h
      have hae := ctCheckArms_exit_false scope cells arms oa hoa
      have hde := ctCheck_exit_false scope cells dflt od hod
      cases h; simp [hae, hde, Out.at]
  | cells, .loop _ _ _ _ body, out, h => by
    simp only [ctCheck] at h
    obtain ⟨_, _, h⟩ := bind_eq_ok' h; obtain ⟨_, _, h⟩ := bind_eq_ok' h
    split at h
    · simp [refuse] at h
    · obtain ⟨o, ho, h⟩ := bind_eq_ok' h
      have hoe := ctCheck_exit_false scope (⟨false, false⟩ :: cells) body o (unbind_ok ho)
      simp only [hoe, Bool.false_and, Bool.false_eq_true, ite_false] at h
      cases h; rfl
  | _, .brk, _, h | _, .cont, _, h => by
    simp only [ctCheck] at h; obtain ⟨_, _, h⟩ := bind_eq_ok' h; cases h; rfl
  | _, .ret _, _, h => by
    simp only [ctCheck] at h; obtain ⟨_, _, h⟩ := bind_eq_ok' h
    split at h <;> simp_all [refuse, pure, Except.pure]
    subst h; rfl

/-- Under a public program counter (`pc = false`), `ctCheckArms` never allows an early exit. -/
public theorem ctCheckArms_exit_false (scope : Scope) :
    ∀ (cells : List Cell) (arms : ExpList) (out : Out),
      ctCheckArms scope cells false arms = .ok out → out.exit = false
  | _, .nil, _, h => by cases h; rfl
  | cells, .cons e es, out, h => by
    simp only [ctCheckArms] at h
    obtain ⟨o, ho, h⟩ := bind_eq_ok' h
    obtain ⟨os, hos, h⟩ := bind_eq_ok' h
    have hoe := ctCheck_exit_false scope cells e o ho
    have hose := ctCheckArms_exit_false scope cells es os hos
    cases h; simp [hoe, hose]
end

/-! ## Places and `matchEnum` -/

/-- When `placeLabel` accepts a place `p` with `l.index = false`, every array or slice index
inside `p` is public, so `Place.leak` emits the same index trace in two related stores. -/
private theorem Place.leak_eq {labels : Callee → Option FnLabels} {cells : List Cell}
    {st₁ st₂ : State} {width : Width} (rel : Rel labels cells st₁ st₂) :
    ∀ (p : Place) (l : PlaceLabel),
      placeLabel cells p = .ok l → l.index = false → p.leak width st₁ = p.leak width st₂
  | .var idx, _, _, _ => by simp [Place.leak, rel.length]
  | .field base _, l, hl, hidx => Place.leak_eq rel base l hl hidx
  | .deref (.var idx), _, _, _ => by simp [Place.leak, rel.length]
  | .deref (.field _ _), _, hl, _ | .deref (.index _ _), _, hl, _ | .deref (.deref _), _, hl, _ => by
    simp [placeLabel, refuse] at hl
  | .index base a, l, hl, hidx => by
    simp only [placeLabel] at hl
    obtain ⟨li, hli, hl⟩ := bind_eq_ok' hl
    have base_eq : base.leak width st₁ = base.leak width st₂ ∧ li = false := by
      cases base with
      | var idx =>
        simp only at hl
        cases hc : cells[idx]? with
        | none => simp [hc, viewLabel, refuse, Functor.map, Except.map] at hl
        | some c =>
          simp only [hc, viewLabel, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hl
          subst hl; exact ⟨by simp [Place.leak, rel.length], hidx⟩
      | field b k =>
        simp only at hl
        obtain ⟨view, hv, hl⟩ := bind_eq_ok' hl
        simp only [pure, Except.pure, Except.ok.injEq] at hl
        subst hl; simp only at hidx
        obtain ⟨hvi, hli'⟩ := Bool.or_eq_false_iff.mp hidx
        exact ⟨Place.leak_eq rel (.field b k) view hv hvi, hli'⟩
      | index b j =>
        simp only at hl
        obtain ⟨view, hv, hl⟩ := bind_eq_ok' hl
        simp only [pure, Except.pure, Except.ok.injEq] at hl
        subst hl; simp only at hidx
        obtain ⟨hvi, hli'⟩ := Bool.or_eq_false_iff.mp hidx
        exact ⟨Place.leak_eq rel (.index b j) view hv hvi, hli'⟩
      | deref b =>
        simp only at hl
        obtain ⟨view, hv, hl⟩ := bind_eq_ok' hl
        simp only [pure, Except.pure, Except.ok.injEq] at hl
        subst hl; simp only at hidx
        obtain ⟨hvi, hli'⟩ := Bool.or_eq_false_iff.mp hidx
        exact ⟨Place.leak_eq rel (.deref b) view hv hvi, hli'⟩
    obtain ⟨ih, rfl⟩ := base_eq
    have ha := rel.atom_scalar (ty := .usize) (width := width) hli
    simp only [Place.leak, ih, ha]
termination_by p => sizeOf p

/-- When `placeLabel` accepts a place `p` with `l.root = false` and `l.index = false`, two
related stores resolve `p` to the same path and read the same value there. -/
private theorem place_resolve_eq {labels : Callee → Option FnLabels} {cells : List Cell}
    {st₁ st₂ : State} {width : Width} (rel : Rel labels cells st₁ st₂) :
    ∀ (p : Place) (l : PlaceLabel),
      placeLabel cells p = .ok l → l.root = false → l.index = false →
      p.resolve width st₁ = p.resolve width st₂
  | .var idx, _, _, _, _ => by simp [Place.resolve, rel.length]
  | .field base _, l, hl, hroot, hidx => by
    simp only [Place.resolve]; rw [place_resolve_eq rel base l hl hroot hidx]
  | .deref (.var idx), l, hl, hroot, _ => by
    simp only [placeLabel] at hl
    cases hr : refLabel cells idx with
    | error e => simp [hr, bind, Except.bind] at hl
    | ok lr =>
      simp [hr, bind, Except.bind, pure, Except.pure] at hl; subst hl
      simp only [Place.resolve, rel.length]
      by_cases hlt : idx < st₂.cells.length
      · simp only [hlt, ite_true]
        have hc : ∃ c, cells[idx]? = some c ∧ c.secret = false := by
          simp only [refLabel] at hr
          cases hc' : cells[idx]? with
          | none => simp [hc', refuse] at hr
          | some c =>
            cases hcr : c.ref <;> simp [hc', hcr, refuse] at hr
            subst hr; exact ⟨c, rfl, hroot⟩
        obtain ⟨c, hc, pub⟩ := hc
        have hget : st₁.get { root := st₁.cells.length - 1 - idx, sel := [] } =
            st₂.get { root := st₁.cells.length - 1 - idx, sel := [] } := by
          have hlen : st₁.cells.length = st₂.cells.length := rel.length
          simp only [State.get, State.cellAt, show st₁.cells.length - 1 - idx < st₁.cells.length by omega,
            show st₁.cells.length - 1 - idx < st₂.cells.length by omega, ite_true,
            show st₁.cells.length - 1 - (st₁.cells.length - 1 - idx) = idx by omega,
            show st₂.cells.length - 1 - (st₁.cells.length - 1 - idx) = idx by omega,
            rel.same idx c hc pub]
        rw [← rel.length]; simp only [hget]
      · simp only [hlt, ite_false]
  | .deref (.field _ _), _, hl, _, _ | .deref (.index _ _), _, hl, _, _ |
    .deref (.deref _), _, hl, _, _ => by simp [placeLabel, refuse] at hl
  | .index base a, l, hl, hroot, hidx => by
    simp only [placeLabel] at hl
    obtain ⟨li, hli, hl⟩ := bind_eq_ok' hl
    have base_ok : (base.resolve width st₁ = base.resolve width st₂ ∧
        ∀ path, base.resolve width st₁ = some path → st₁.get path = st₂.get path) ∧ li = false := by
      cases base with
      | var idx =>
        simp only at hl
        cases hc : cells[idx]? with
        | none => simp [hc, viewLabel, refuse, Functor.map, Except.map] at hl
        | some c =>
          simp only [hc, viewLabel, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hl
          subst hl
          refine ⟨⟨by simp [Place.resolve, rel.length], fun path hp => ?_⟩, hidx⟩
          by_cases hlt : idx < st₁.cells.length
          · simp only [Place.resolve, hlt, ite_true, Option.some.injEq] at hp; subst hp
            have l₁ := rel.holds₁.length; have l₂ := rel.holds₂.length
            simp only [State.get, State.cellAt, show st₁.cells.length - 1 - idx < st₁.cells.length by omega,
              show st₁.cells.length - 1 - idx < st₂.cells.length by omega, ite_true, Val.get]
            rw [show st₁.cells.length - 1 - (st₁.cells.length - 1 - idx) = idx by omega,
                show st₂.cells.length - 1 - (st₁.cells.length - 1 - idx) = idx by omega,
                rel.same idx c hc hroot]
          · simp [Place.resolve, hlt] at hp
      | field b k =>
        simp only at hl
        obtain ⟨view, hv, hl⟩ := bind_eq_ok' hl
        simp only [pure, Except.pure, Except.ok.injEq] at hl
        subst hl; simp only at hroot hidx
        obtain ⟨hvi, hli'⟩ := Bool.or_eq_false_iff.mp hidx
        refine ⟨⟨place_resolve_eq rel (.field b k) view hv hroot hvi, fun path hp => ?_⟩, hli'⟩
        obtain ⟨lt, hc⟩ := rel.holds₁.resolve hv hp
        rw [hroot] at hc
        have l₁ := rel.holds₁.length; have l₂ := rel.holds₂.length
        rw [get_eq (by omega : path.root < st₁.cells.length),
            get_eq (by omega : path.root < st₂.cells.length), l₁, l₂, rel.same _ _ hc rfl]
      | index b j =>
        simp only at hl
        obtain ⟨view, hv, hl⟩ := bind_eq_ok' hl
        simp only [pure, Except.pure, Except.ok.injEq] at hl
        subst hl; simp only at hroot hidx
        obtain ⟨hvi, hli'⟩ := Bool.or_eq_false_iff.mp hidx
        refine ⟨⟨place_resolve_eq rel (.index b j) view hv hroot hvi, fun path hp => ?_⟩, hli'⟩
        obtain ⟨lt, hc⟩ := rel.holds₁.resolve hv hp
        rw [hroot] at hc
        have l₁ := rel.holds₁.length; have l₂ := rel.holds₂.length
        rw [get_eq (by omega : path.root < st₁.cells.length),
            get_eq (by omega : path.root < st₂.cells.length), l₁, l₂, rel.same _ _ hc rfl]
      | deref b =>
        simp only at hl
        obtain ⟨view, hv, hl⟩ := bind_eq_ok' hl
        simp only [pure, Except.pure, Except.ok.injEq] at hl
        subst hl; simp only at hroot hidx
        obtain ⟨hvi, hli'⟩ := Bool.or_eq_false_iff.mp hidx
        refine ⟨⟨place_resolve_eq rel (.deref b) view hv hroot hvi, fun path hp => ?_⟩, hli'⟩
        obtain ⟨lt, hc⟩ := rel.holds₁.resolve hv hp
        rw [hroot] at hc
        have l₁ := rel.holds₁.length; have l₂ := rel.holds₂.length
        rw [get_eq (by omega : path.root < st₁.cells.length),
            get_eq (by omega : path.root < st₂.cells.length), l₁, l₂, rel.same _ _ hc rfl]
    obtain ⟨⟨hres, hget⟩, rfl⟩ := base_ok
    have ha := rel.atom_scalar (ty := .usize) (width := width) hli
    simp only [Place.resolve, hres, ha]
    cases hr : base.resolve width st₂ with
    | none => rfl
    | some path =>
      cases ha' : a.evalScalar width st₂.cells .usize with
      | none => rfl
      | some i => simp only [hget path (by rw [hres, hr])]
termination_by p => sizeOf p

private theorem place_eq_ct {labels : Callee → Option FnLabels} {cells : List Cell}
    {st₁ st₂ : State} {width : Width} (rel : Rel labels cells st₁ st₂) {p : Place} {l : PlaceLabel}
    (hl : placeLabel cells p = .ok l) (hroot : l.root = false) (hidx : l.index = false) :
    p.resolve width st₁ = p.resolve width st₂ ∧
      ∀ path, p.resolve width st₁ = some path → st₁.get path = st₂.get path := by
  refine ⟨place_resolve_eq rel p l hl hroot hidx, fun path hp => ?_⟩
  have l₁ := rel.holds₁.resolve hl hp
  rw [hroot] at l₁
  obtain ⟨lt, hc⟩ := l₁
  have len₁ := rel.holds₁.length; have len₂ := rel.holds₂.length
  rw [get_eq (by omega : path.root < st₁.cells.length),
      get_eq (by omega : path.root < st₂.cells.length),
      len₁, len₂, rel.same _ _ hc rfl]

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
    ∀ {tys : List Ty} {args : List Atom} {ls : List Bool},
      argLabels cells tys args = .ok ls → ls.length = tys.length
  | [], [], _, h => by simp only [argLabels] at h; cases h; rfl
  | _ :: _, _ :: _, _, h => by
    simp only [argLabels] at h; obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨_, hrest, h⟩ := bind_eq_ok h; cases h; simp [argLabels_length hrest]
  | [], _ :: _, _, h | _ :: _, [], _, h => by cases h

private theorem flowsAll_getElem :
    ∀ {ls ps : List Bool} {k : Nat} {p : Bool},
      flowsAll ls ps = true → ps[k]? = some p → ∃ l, ls[k]? = some l ∧ (!l || p) = true
  | [], [], _, _, _, hp => by simp at hp
  | l :: _, p :: _, k, _, h, hp => by
    simp only [flowsAll, Bool.and_eq_true] at h
    cases k with
    | zero => simp at hp; subst hp; exact ⟨l, rfl, h.1⟩
    | succ _ => simpa using flowsAll_getElem h.2 (by simpa using hp)
  | [], _ :: _, _, _, h, _ | _ :: _, [], _, _, h, _ => by simp [flowsAll] at h

private theorem atomLabel_var {cells : List Cell} {idx : Nat} {l : Bool}
    (h : atomLabel cells (.var idx) = .ok l) :
    ∃ c, cells[idx]? = some c ∧ c.ref = false ∧ c.secret = l := by
  simp only [atomLabel] at h
  cases hc : cells[idx]? with
  | none => simp [hc, refuse] at h
  | some c =>
    cases hcr : c.ref <;> simp [hc, hcr, refuse] at h
    subst h; exact ⟨c, rfl, hcr, rfl⟩

private theorem argLabel_var {cells : List Cell} {ty : Ty} {idx : Nat} {l : Bool}
    (byRef : ty.isByRef = true) (h : argLabel cells ty (.var idx) = .ok l) :
    ∃ c, cells[idx]? = some c ∧ c.ref = true ∧ c.secret = l := by
  simp only [argLabel, byRef, ite_true, refLabel] at h
  cases hc : cells[idx]? with
  | none => simp [hc, refuse] at h
  | some c =>
    cases hcr : c.ref <;> simp [hc, hcr, refuse] at h
    subst h; exact ⟨c, rfl, hcr, rfl⟩

private theorem get_same_ct {labels : Callee → Option FnLabels} {cells : List Cell} {st₁ st₂ : State}
    {path : Path} (rel : Rel labels cells st₁ st₂) (lies : LiesIn cells path false) :
    st₁.get path = st₂.get path := by
  have l₁ := rel.holds₁.length; have l₂ := rel.holds₂.length; obtain ⟨lt, cell⟩ := lies
  rw [get_eq (by omega : path.root < st₁.cells.length),
      get_eq (by omega : path.root < st₂.cells.length), l₁, l₂, rel.same _ _ cell rfl]

private theorem arg_eq_ct {labels : Callee → Option FnLabels} {cells : List Cell} {st₁ st₂ : State}
    {width : Width} {ty : Ty} {a : Atom} (rel : Rel labels cells st₁ st₂)
    (h : argLabel cells ty a = .ok false) :
    a.eval width st₁.cells = a.eval width st₂.cells := by
  by_cases byRef : ty.isByRef = true
  · cases a with
    | var idx => obtain ⟨c, hc, -, pub⟩ := argLabel_var byRef h; exact rel.same idx c hc pub
    | _ => simp [argLabel, byRef, refuse] at h
  · simp only [argLabel, byRef, Bool.false_eq_true, ite_false] at h; exact rel.atom_eq h

private theorem passArg_eq_ct {labels : Callee → Option FnLabels} {cells : List Cell}
    {st₁ st₂ : State} {ty : Ty} {v : Val} {path : Path} (rel : Rel labels cells st₁ st₂)
    (points : v.target = some path) (lies : LiesIn cells path false) :
    st₁.passArg ty v = st₂.passArg ty v := by
  cases v <;> simp only [Val.target, Option.some.injEq, reduceCtorEq] at points <;> subst points <;>
    cases hb : ty.isByRef <;>
    simp [State.passArg, hb, get_same_ct rel lies]

private theorem passed_agree_ct {labels : Callee → Option FnLabels} {cells : List Cell}
    {width : Width} {st₁ st₂ : State} {tys : List Ty} {args : List Atom} {vals₁ vals₂ passed₁ passed₂ : List Val}
    {ls ps : List Bool} (rel : Rel labels cells st₁ st₂) (hls : argLabels cells tys args = .ok ls)
    (flows : flowsAll ls ps = true) (hv₁ : args.mapM (Atom.eval width st₁.cells) = some vals₁)
    (hv₂ : args.mapM (Atom.eval width st₂.cells) = some vals₂)
    (hp₁ : st₁.passArgs tys vals₁ = some passed₁) (hp₂ : st₂.passArgs tys vals₂ = some passed₂) :
    PublicAgree ps passed₁ passed₂ := by
  obtain ⟨len₁, plen₁, at₁⟩ := passArgs_at hp₁; obtain ⟨len₂, plen₂, at₂⟩ := passArgs_at hp₂
  refine ⟨by rw [plen₁, plen₂], fun k hk => ?_⟩
  obtain ⟨l, hl, fl⟩ := flowsAll_getElem flows hk
  have lt : k < tys.length := by
    rw [← argLabels_length hls]; exact (List.getElem?_eq_some_iff.mp hl).1
  have hty := List.getElem?_eq_getElem lt
  have h₁ := List.getElem?_eq_getElem (show k < vals₁.length by omega)
  have h₂ := List.getElem?_eq_getElem (show k < vals₂.length by omega)
  obtain ⟨a, ha, e₁⟩ := rel.holds₁.args hv₁ hls k tys[k] vals₁[k] hty h₁
  obtain ⟨a', _, ha', e₂, hl', hal, r₁, -⟩ := rel.holds₁.args hv₁ hls k tys[k] vals₁[k] hty h₁
  obtain ⟨a₂, l₂, ha₂, ev₂, hl₂, _, r₂, -⟩ := rel.holds₂.args hv₂ hls k tys[k] vals₂[k] hty h₂
  rw [ha₂, Option.some.injEq] at ha'; subst ha'
  rw [hl, Option.some.injEq] at hl'; subst hl'
  obtain rfl : l = false := by simpa using fl
  have same : vals₁[k] = vals₂[k] := by
    rw [arg_eq_ct rel hal, ev₂, Option.some.injEq] at e₂; exact e₂.symm
  rw [at₁ k _ _ hty h₁, at₂ k _ _ hty h₂, same]
  cases hb : tys[k].isByRef
  · simp [State.passArg, hb]
  · obtain ⟨p₁, t₁, lies₁⟩ := r₁ hb
    rw [same] at t₁
    exact passArg_eq_ct rel t₁ lies₁

private theorem passed_shape_ct {labels : Callee → Option FnLabels} {cells : List Cell}
    {width : Width} {st₁ st₂ : State} {callee : Callee} {sig : Sig} {args : List Atom}
    {vals₁ vals₂ passed₁ passed₂ : List Val} {ls : List Bool} {ctx₁ ctx₂ : Ctx}
    (typed₁ : Typed ctx₁ ⟨.call callee sig args, st₁⟩)
    (typed₂ : Typed ctx₂ ⟨.call callee sig args, st₂⟩) (rel : Rel labels cells st₁ st₂)
    (hls : argLabels cells sig.params args = .ok ls)
    (hv₁ : args.mapM (Atom.eval width st₁.cells) = some vals₁)
    (hv₂ : args.mapM (Atom.eval width st₂.cells) = some vals₂)
    (hp₁ : st₁.passArgs sig.params vals₁ = some passed₁)
    (hp₂ : st₂.passArgs sig.params vals₂ = some passed₂) :
    ShapeAgree (sig.params.map Inline.isSlice) passed₁ passed₂ := by
  obtain ⟨_, -, at₁⟩ := passArgs_at hp₁; obtain ⟨_, -, at₂⟩ := passArgs_at hp₂
  intro k e₁ e₂ hk g₁ g₂
  obtain ⟨ty, hty, sl⟩ : ∃ ty, sig.params[k]? = some ty ∧ Inline.isSlice ty = true := by
    simp only [List.getElem?_map] at hk; cases h : sig.params[k]? <;> simp_all
  have isRef : ty.isByRef = true := by cases ty <;> simp_all [Inline.isSlice, Ty.isByRef]
  have lt : k < sig.params.length := (List.getElem?_eq_some_iff.mp hty).1
  have h₁ : ∃ v, vals₁[k]? = some v := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have h₂ : ∃ v, vals₂[k]? = some v := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨v₁, hv₁k⟩ := h₁; obtain ⟨v₂, hv₂k⟩ := h₂
  obtain ⟨a, l, ha, ev₁, hl, hal, -⟩ := rel.holds₁.args hv₁ hls k ty v₁ hty hv₁k
  obtain ⟨a', _, ha', ev₂, -⟩ := rel.holds₂.args hv₂ hls k ty v₂ hty hv₂k
  rw [ha', Option.some.injEq] at ha; subst ha
  rw [at₁ k ty v₁ hty hv₁k] at g₁; rw [at₂ k ty v₂ hty hv₂k] at g₂
  cases a' with
  | var idx =>
    simp only [Atom.eval] at ev₁ ev₂
    obtain ⟨a₁, s₁, n₁, rfl⟩ := typed₁.call_slice hty sl ha' ev₁
    obtain ⟨a₂, s₂, n₂, rfl⟩ := typed₂.call_slice hty sl ha' ev₂
    have eqLen := rel.sliceLen idx a₁ a₂ s₁ s₂ n₁ n₂ ev₁ ev₂
    obtain ⟨_, got₁, _⟩ := typed₁.within idx a₁ s₁ n₁ ev₁
    obtain ⟨_, got₂, _⟩ := typed₂.within idx a₂ s₂ n₂ ev₂
    simp only [State.passArg, isRef, got₁, Option.some.injEq, Val.agg.injEq] at g₁
    simp only [State.passArg, isRef, got₂, Option.some.injEq, Val.agg.injEq] at g₂
    subst g₁ g₂; simp only [List.length_take, List.length_drop]; omega
  | _ => simp [argLabel, isRef, refuse] at hal

/-! ## Leakage trace equivalence for expressions -/

private theorem refBound_rel {labels : Callee → Option FnLabels} {cells : List Cell}
    {bound : Exp} {cell : Cell} {direct : Option Nat} {st₁ st₂ : State}
    {v₁ v₂ : Val} {s₁ s₂ : State} {width : Width} {env₁ env₂ : Env} {o₁ o₂ : Oracle}
    (hl : refBound cells bound = some (.ok (cell, direct)))
    (rel : Rel labels cells st₁ st₂)
    (ev₁ : bound.eval ⟨width, env₁, o₁⟩ st₁.tick = some ⟨.normal v₁, s₁⟩)
    (ev₂ : bound.eval ⟨width, env₂, o₂⟩ st₂.tick = some ⟨.normal v₂, s₂⟩)
    (eq_view : cell.secret = false → v₁ = v₂) :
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
        have hlo' : blo = false := by cases blo <;> cases bhi <;> simp_all
        have hhi' : bhi = false := by cases blo <;> cases bhi <;> simp_all
        subst hlo' hhi'
        have el := rel.tick.atom_scalar (ty := .usize) (width := width) hlo
        have eh := rel.tick.atom_scalar (ty := .usize) (width := width) hhi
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
  exact rel.tick.tick.push top₁ top₂ eq_view sliceLen

/-- Evaluation of `bound` when `refBound` succeeds emits an empty leakage trace. -/
private theorem refBound_leak_nil {lctx : LeakCtx} {cells : List Cell} {bound : Exp}
    {cell : Cell} {direct : Option Nat} {st : State} {tr : LeakTrace}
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

private theorem iterateLeak_eq {scope : Scope} {env : Oracle → Env}
    {fnLeak : Oracle → String → List Val → World → Option LeakTrace} {o₁ o₂ : Oracle}
    (envOk : EnvLabelled scope.labels env) (ext : ExternsNoninterfere .w64 scope.labels)
    (agree : OraclesAgree scope.labels o₁ o₂) {ty : Scalar} {body : Exp}
    (ihBody : LeakLock scope env fnLeak o₁ o₂ body) :
    ∀ (count counter : Nat) (cells : List Cell) (o : Out) (st₁ st₂ : State)
      (r₁ r₂ : Outcome) (tr₁ tr₂ : LeakTrace),
      ctCheck scope (⟨false, false⟩ :: cells) false body = .ok o →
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
        have relPush : Rel scope.labels (⟨false, false⟩ :: cells)
            (st₁.push (.scalar ty counter)) (st₂.push (.scalar ty counter)) :=
          rel.push ⟨fun _ => rfl, nofun⟩ ⟨fun _ => rfl, nofun⟩ (fun _ => rfl) (by nofun)
        have tb₁ : ∀ x ∈ visits ⟨.w64, env o₁, o₁⟩ body (st₁.push (.scalar ty counter)),
            Typed ⟨.w64, env o₁, o₁⟩ x := fun x hx => by
          apply tv₁ x; dsimp only [visitIterate]; rw [hb₁]; exact List.mem_append_left _ hx
        have tb₂ : ∀ x ∈ visits ⟨.w64, env o₂, o₂⟩ body (st₂.push (.scalar ty counter)),
            Typed ⟨.w64, env o₂, o₂⟩ x := fun x hx => by
          apply tv₂ x; dsimp only [visitIterate]; rw [hb₂]; exact List.mem_append_left _ hx
        have hcheck := ctCheck_implies_check scope (⟨false, false⟩ :: cells) false body o hbody
        have hexit := ctCheck_exit_false scope (⟨false, false⟩ :: cells) body o hbody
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
              ihBody (⟨false, false⟩ :: cells) o _ _ x₁ x₂ l₁ l₂ hbody relPush tb₁ tb₂ calls
                callsLeak hb₁ hb₂ hlk₁ hlk₂
            subst heq_head
            simp only [hb₁, hb₂, hlk₁, hlk₂, Option.map_some] at ev₁ ev₂ lk₁ lk₂
            rcases x₁ with ⟨sig₁, x₁st⟩; rcases x₂ with ⟨sig₂, x₂st⟩
            cases sig₁ <;> cases sig₂ <;> simp only [Agree] at hag
            · -- normal, normal
              simp only [Outcome.pop] at ev₁ ev₂ lk₁ lk₂
              obtain ⟨rest₁, hrest₁, rfl⟩ := Option.map_eq_some_iff.mp lk₁
              obtain ⟨rest₂, hrest₂, rfl⟩ := Option.map_eq_some_iff.mp lk₂
              have tv₁' : ∀ x ∈ visitIterate
                  (fun i s => visits ⟨.w64, env o₁, o₁⟩ body (s.push (.scalar ty i)))
                  (fun i s => (body.eval ⟨.w64, env o₁, o₁⟩ (s.push (.scalar ty i))).map Outcome.pop)
                  count (counter + 1) x₁st.pop,
                  Typed ⟨.w64, env o₁, o₁⟩ x := fun x hx => by
                apply tv₁ x; dsimp only [visitIterate]; rw [hb₁]; simp only [Option.map_some, Outcome.pop]
                exact List.mem_append_right _ hx
              have tv₂' : ∀ x ∈ visitIterate
                  (fun i s => visits ⟨.w64, env o₂, o₂⟩ body (s.push (.scalar ty i)))
                  (fun i s => (body.eval ⟨.w64, env o₂, o₂⟩ (s.push (.scalar ty i))).map Outcome.pop)
                  count (counter + 1) x₂st.pop,
                  Typed ⟨.w64, env o₂, o₂⟩ x := fun x hx => by
                apply tv₂ x; dsimp only [visitIterate]; rw [hb₂]; simp only [Option.map_some, Outcome.pop]
                exact List.mem_append_right _ hx
              have heq_rest := iterateLeak_eq envOk ext agree ihBody count (counter + 1) cells o
                x₁st.pop x₂st.pop r₁ r₂ rest₁ rest₂ hbody hrel' tv₁' tv₂' calls callsLeak
                ev₁ ev₂ hrest₁ hrest₂
              rw [heq_rest]
            · -- brk, brk
              cases lk₁; cases lk₂; rfl
            · -- cont, cont
              simp only [Outcome.pop] at ev₁ ev₂ lk₁ lk₂
              obtain ⟨rest₁, hrest₁, rfl⟩ := Option.map_eq_some_iff.mp lk₁
              obtain ⟨rest₂, hrest₂, rfl⟩ := Option.map_eq_some_iff.mp lk₂
              have tv₁' : ∀ x ∈ visitIterate
                  (fun i s => visits ⟨.w64, env o₁, o₁⟩ body (s.push (.scalar ty i)))
                  (fun i s => (body.eval ⟨.w64, env o₁, o₁⟩ (s.push (.scalar ty i))).map Outcome.pop)
                  count (counter + 1) x₁st.pop,
                  Typed ⟨.w64, env o₁, o₁⟩ x := fun x hx => by
                apply tv₁ x; dsimp only [visitIterate]; rw [hb₁]; simp only [Option.map_some, Outcome.pop]
                exact List.mem_append_right _ hx
              have tv₂' : ∀ x ∈ visitIterate
                  (fun i s => visits ⟨.w64, env o₂, o₂⟩ body (s.push (.scalar ty i)))
                  (fun i s => (body.eval ⟨.w64, env o₂, o₂⟩ (s.push (.scalar ty i))).map Outcome.pop)
                  count (counter + 1) x₂st.pop,
                  Typed ⟨.w64, env o₂, o₂⟩ x := fun x hx => by
                apply tv₂ x; dsimp only [visitIterate]; rw [hb₂]; simp only [Option.map_some, Outcome.pop]
                exact List.mem_append_right _ hx
              have heq_rest := iterateLeak_eq envOk ext agree ihBody count (counter + 1) cells o
                x₁st.pop x₂st.pop r₁ r₂ rest₁ rest₂ hbody hrel' tv₁' tv₂' calls callsLeak
                ev₁ ev₂ hrest₁ hrest₂
              rw [heq_rest]
            · -- ret, ret
              cases lk₁; cases lk₂; rfl

mutual
/-- Every two runs of a `ctCheck`-accepted term under related stores and agreeing oracles emit
identical leakage traces. -/
private theorem exp_leak_eq {scope : Scope} {env : Oracle → Env}
    {fnLeak : Oracle → String → List Val → World → Option LeakTrace} {o₁ o₂ : Oracle}
    (envOk : EnvLabelled scope.labels env) (ext : ExternsNoninterfere .w64 scope.labels)
    (agree : OraclesAgree scope.labels o₁ o₂) :
    (e : Exp) → LeakLock scope env fnLeak o₁ o₂ e
  | .atom _ => fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ lk₁ lk₂ => by
    simp only [Exp.leak] at lk₁ lk₂
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp lk₁
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp lk₂
    rfl
  | .bin op ty lhs rhs => fun cells out st₁ st₂ _ _ tr₁ tr₂ h rel _ _ _ _ _ _ lk₁ lk₂ => by
    cases hvar : isVarLatencyOp op
    · have hne : op ≠ .div ∧ op ≠ .mod := by cases op <;> simp_all [isVarLatencyOp]
      simp only [Exp.leak] at lk₁ lk₂
      split at lk₁ <;> try cases lk₁
      split at lk₂ <;> try cases lk₂
      obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp lk₁
      obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp lk₂
      cases op <;> simp_all
    · obtain ⟨hla, hlb⟩ := ctCheck_bin_sound scope cells false op ty lhs rhs out h hvar
      have ha := rel.atom_scalar (ty := ty) (width := .w64) hla
      have hb := rel.atom_scalar (ty := ty) (width := .w64) hlb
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
  | .checked _ _ _ _ => fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ lk₁ lk₂ => by
    simp only [Exp.leak] at lk₁ lk₂
    split at lk₁ <;> try cases lk₁
    split at lk₂ <;> try cases lk₂
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp lk₁
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp lk₂
    rfl
  | .un _ _ _ => fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ lk₁ lk₂ => by
    simp only [Exp.leak] at lk₁ lk₂
    split at lk₁ <;> try cases lk₁
    split at lk₂ <;> try cases lk₂
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp lk₁
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp lk₂
    rfl
  | .read p => fun cells _ st₁ st₂ _ _ tr₁ tr₂ h rel _ _ _ _ _ _ lk₁ lk₂ => by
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
  | .borrow .. | .borrow2 .. | .slice .. => fun _ _ _ _ _ _ _ _ h => by
    simp [ctCheck, refuse] at h
  | .len p => fun cells _ st₁ st₂ _ _ tr₁ tr₂ h rel _ _ _ _ _ _ lk₁ lk₂ => by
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
  | .mk _ _ => fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ lk₁ lk₂ => by
    simp only [Exp.leak] at lk₁ lk₂
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp lk₁
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp lk₂
    rfl
  | .ctor _ _ _ => fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ lk₁ lk₂ => by
    simp only [Exp.leak] at lk₁ lk₂
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp lk₁
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp lk₂
    rfl
  | .call callee sig args =>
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
                have hct := callsLeak sym sig (.head _) own (instOf own.params ls) hown
                  o₁ o₂ passed₁ passed₂ st₁.world st₂.world res₁ res₂ l₁ l₂ agree rel.world
                  (passed_agree_ct rel hls (by simpa [FnLabels.at] using hflows) hv₁ hv₂ hp₁ hp₂)
                  (ShapeAgree.congr (fun k => by simp only [FnLabels.at]; exact (slicesFit_iff (by simpa using hslices) k).symm)
                    (passed_shape_ct t₁ t₂ rel hls hv₁ hv₂ hp₁ hp₂))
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
  | .letIn _ bound body =>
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
              simp only [ctCheck] at h
              split at h
              · obtain ⟨⟨cell, direct⟩, hlab, hbody⟩ := bind_eq_ok' h
                rename_i hrb
                have hbody' : ctCheck scope (cell :: cells) false body = .ok out := by
                  split at hbody
                  · cases hbody
                  · exact unbind_ok hbody
                have hlb1_nil := refBound_leak_nil (by rw [hrb, hlab]) hlb₁
                have hlb2_nil := refBound_leak_nil (by rw [hrb, hlab]) hlb₂
                subst hlb1_nil hlb2_nil
                obtain ⟨w₁, hw₁, top₁⟩ := refBound_run (by rw [hrb, hlab]) rel.holds₁.tick hb₁
                obtain ⟨w₂, hw₂, top₂⟩ := refBound_run (by rw [hrb, hlab]) rel.holds₂.tick hb₂
                simp only [hb₁, hb₂, hlb₁, hlb₂] at ev₁ ev₂ lk₁ lk₂
                rw [hw₁] at ev₁ lk₁; rw [hw₂] at ev₂ lk₂
                obtain ⟨y₁, hy₁, rfl⟩ := Option.map_eq_some_iff.mp lk₁
                obtain ⟨y₂, hy₂, rfl⟩ := Option.map_eq_some_iff.mp lk₂
                obtain ⟨z₁, hz₁, rfl⟩ := Option.map_eq_some_iff.mp ev₁
                obtain ⟨z₂, hz₂, rfl⟩ := Option.map_eq_some_iff.mp ev₂
                have eq_view : cell.secret = false → w₁ = w₂ := fun pub => by
                  have h' := rel.tick.refBound_eq_view (width := .w64) (o₁ := o₁) (o₂ := o₂)
                    (e₁ := env o₁) (e₂ := env o₂) (by rw [hrb, hlab]) pub
                  rw [hb₁, hb₂, hw₁, hw₂] at h'; simpa [Outcome.value] using h'
                have relPush := refBound_rel (by rw [hrb, hlab]) rel (hw₁ ▸ hb₁) (hw₂ ▸ hb₂) eq_view
                have tb₁ : ∀ x ∈ visits ⟨.w64, env o₁, o₁⟩ body (st₁.tick.tick.push w₁),
                    Typed ⟨.w64, env o₁, o₁⟩ x := fun x hx => by
                  apply typed₁ x; dsimp only [visits]; rw [hb₁, hw₁]; exact .tail _ (List.mem_append_right _ hx)
                have tb₂ : ∀ x ∈ visits ⟨.w64, env o₂, o₂⟩ body (st₂.tick.tick.push w₂),
                    Typed ⟨.w64, env o₂, o₂⟩ x := fun x hx => by
                  apply typed₂ x; dsimp only [visits]; rw [hb₂, hw₂]; exact .tail _ (List.mem_append_right _ hx)
                have heq := exp_leak_eq envOk ext agree body (cell :: cells) out _ _ z₁ z₂ y₁ y₂ hbody'
                  relPush tb₁ tb₂
                  (fun sym sig m => calls sym sig (List.mem_append_right _ m))
                  (fun sym sig m => callsLeak sym sig (List.mem_append_right _ m))
                  hz₁ hz₂ hy₁ hy₂
                simpa using heq
              · obtain ⟨b, hb, hbody⟩ := bind_eq_ok' h
                have hbe := ctCheck_exit_false scope cells bound b hb
                simp only [hbe, Bool.false_or] at hbody
                have hlb_eq : lb₁ = lb₂ :=
                  exp_leak_eq envOk ext agree bound cells b st₁.tick st₂.tick x₁ x₂ lb₁ lb₂ hb
                    rel.tick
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
                simp only [hb₁, hb₂, hlb₁, hlb₂] at ev₁ ev₂ lk₁ lk₂
                rcases x₁ with ⟨sig₁, x₁st⟩; rcases x₂ with ⟨sig₂, x₂st⟩
                cases sig₁ <;> cases sig₂ <;> simp only [Agree] at hag
                · -- normal, normal
                  obtain ⟨y₁, hy₁, rfl⟩ := Option.map_eq_some_iff.mp lk₁
                  obtain ⟨y₂, hy₂, rfl⟩ := Option.map_eq_some_iff.mp lk₂
                  obtain ⟨z₁, hz₁, rfl⟩ := Option.map_eq_some_iff.mp ev₁
                  obtain ⟨z₂, hz₂, rfl⟩ := Option.map_eq_some_iff.mp ev₂
                  have free₁ := (run envOk hbc rel.holds₁.tick hb₁).free
                  have free₂ := (run envOk hbc rel.holds₂.tick hb₂).free
                  simp only [Signal.free] at free₁ free₂
                  -- Extract `body` check result
                  have hbody_ok : ∃ (secret : Bool) (o : Out),
                      ctCheck scope (⟨secret, false⟩ :: cells) false body = .ok o ∧
                        (b.value = true → secret = true) := by
                    split at hbody
                    · obtain ⟨o, ho, _⟩ := bind_eq_ok' hbody
                      exact ⟨true, o, unbind_ok ho, fun _ => rfl⟩
                    · obtain ⟨o, ho, _⟩ := bind_eq_ok' hbody
                      exact ⟨b.value, o, unbind_ok ho, id⟩
                  obtain ⟨secret, o, ho, hsec⟩ := hbody_ok
                  have relPush : Rel scope.labels (⟨secret, false⟩ :: cells)
                      (x₁st.push _) (x₂st.push _) :=
                    lk.rel.push ⟨fun _ => free₁, nofun⟩ ⟨fun _ => free₂, nofun⟩
                      (fun pub => by
                        have hbv : b.value = false := by
                          cases hv : b.value <;> simp_all
                        exact hag hbv)
                      (fun _ _ _ _ _ _ h1 _ => by subst h1; simp [refFree, Borrow.NoAlias.pointsBelow] at free₁)
                  have tb₁ : ∀ x ∈ visits ⟨.w64, env o₁, o₁⟩ body (x₁st.push _),
                      Typed ⟨.w64, env o₁, o₁⟩ x := fun x hx => by
                    apply typed₁ x; dsimp only [visits]; rw [hb₁]
                    exact .tail _ (List.mem_append_right _ hx)
                  have tb₂ : ∀ x ∈ visits ⟨.w64, env o₂, o₂⟩ body (x₂st.push _),
                      Typed ⟨.w64, env o₂, o₂⟩ x := fun x hx => by
                    apply typed₂ x; dsimp only [visits]; rw [hb₂]
                    exact .tail _ (List.mem_append_right _ hx)
                  have heq := exp_leak_eq envOk ext agree body (⟨secret, false⟩ :: cells) o _ _ z₁ z₂ y₁ y₂
                    ho relPush tb₁ tb₂
                    (fun sym sig m => calls sym sig (List.mem_append_right _ m))
                    (fun sym sig m => callsLeak sym sig (List.mem_append_right _ m))
                    hz₁ hz₂ hy₁ hy₂
                  rw [heq]
                · cases lk₁; cases lk₂; rfl
                · cases lk₁; cases lk₂; rfl
                · cases lk₁; cases lk₂; rfl
  | .assign p rhs =>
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
                have hlr_eq := exp_leak_eq envOk ext agree rhs cells r st₁.tick st₂.tick x₁ x₂ lr₁ lr₂
                  hr rel.tick
                  (fun x hx => typed₁ x (.tail _ hx))
                  (fun x hx => typed₂ x (.tail _ hx))
                  (fun sym sig m => calls sym sig m)
                  (fun sym sig m => callsLeak sym sig m)
                  hr₁ hr₂ hlr₁ hlr₂
                subst hlr_eq
                have hrc := ctCheck_implies_check scope cells false rhs r hr
                have hre := ctCheck_exit_false scope cells rhs r hr
                have lk := lock envOk ext agree hrc rel.tick
                  (fun x hx => typed₁ x (.tail _ hx))
                  (fun x hx => typed₂ x (.tail _ hx))
                  (fun sym sig m => calls sym sig m)
                  hr₁ hr₂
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
  | .seq first second =>
    fun cells out st₁ st₂ r₁ r₂ tr₁ tr₂ h rel typed₁ typed₂ calls callsLeak ev₁ ev₂ lk₁ lk₂ => by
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
              have hlf_eq := exp_leak_eq envOk ext agree first cells a st₁.tick st₂.tick x₁ x₂ lf₁ lf₂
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
                have hls_eq := exp_leak_eq envOk ext agree second cells b x₁st x₂st r₁ r₂ ls₁ ls₂
                  hb lk.rel ts₁ ts₂
                  (fun sym sig m => calls sym sig (List.mem_append_right _ m))
                  (fun sym sig m => callsLeak sym sig (List.mem_append_right _ m))
                  ev₁ ev₂ hls₁ hls₂
                rw [hls_eq]
              · cases lk₁; cases lk₂; rfl
              · cases lk₁; cases lk₂; rfl
              · cases lk₁; cases lk₂; rfl
  | .ite c t e =>
    fun cells _ st₁ st₂ r₁ r₂ tr₁ tr₂ h rel typed₁ typed₂ calls callsLeak ev₁ ev₂ lk₁ lk₂ => by
      simp only [ctCheck] at h
      obtain ⟨lc, hlc, h⟩ := bind_eq_ok' h
      split at h
      · simp [refuse] at h
      · rename_i hcf
        have hlc' : lc = false := by simp_all
        subst hlc'
        obtain ⟨ot, hot, h⟩ := bind_eq_ok' h
        obtain ⟨oe, hoe, _⟩ := bind_eq_ok' h
        have hc_eq := rel.atom_scalar (ty := .bool) (width := .w64) hlc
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
            have heq := exp_leak_eq envOk ext agree e cells oe st₁.tick st₂.tick r₁ r₂ le₁ le₂
              hoe rel.tick te₁ te₂
              (fun sym sig m => calls sym sig (List.mem_append_right _ m))
              (fun sym sig m => callsLeak sym sig (List.mem_append_right _ m))
              ev₁ ev₂ hle₁ hle₂
            rw [heq]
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
              have heq := exp_leak_eq envOk ext agree t cells ot st₁.tick st₂.tick r₁ r₂ lt₁ lt₂
                hot rel.tick tt₁ tt₂
                (fun sym sig m => calls sym sig (List.mem_append_left _ m))
                (fun sym sig m => callsLeak sym sig (List.mem_append_left _ m))
                ev₁ ev₂ hlt₁ hlt₂
              rw [heq]
            | succ _ => simp at ev₁
  | .matchEnum p arms =>
    fun cells _ st₁ st₂ r₁ r₂ tr₁ tr₂ h rel typed₁ typed₂ calls callsLeak ev₁ ev₂ lk₁ lk₂ => by
      simp only [ctCheck] at h
      obtain ⟨l, hl, h⟩ := bind_eq_ok' h
      split at h
      · simp [refuse] at h
      · rename_i hri
        have hl' : l.root = false ∧ l.index = false := by
          cases a : l.root <;> cases b : l.index <;> simp_all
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
                  simpa [Borrow.NoAlias.pointsBelow] using rel.holds₂.get_free (hl'.1 ▸ rel.holds₂.resolve hl hp₂) hval
                have relPush := rel.tick.push (c := ⟨false, false⟩)
                  ⟨fun _ => free, fun h => by cases h⟩
                  ⟨fun _ => free, fun h => by cases h⟩ (fun _ => rfl)
                  (fun _ _ _ _ _ _ h1 _ => by subst h1; simp [refFree, Borrow.NoAlias.pointsBelow] at free)
                have ta₁ : ∀ x ∈ visitArm ⟨.w64, env o₁, o₁⟩ arms tag (st₁.tick.push payload),
                    Typed ⟨.w64, env o₁, o₁⟩ x := fun x hx => by
                  apply typed₁ x; dsimp only [visits]; simp only [hp₁, hg, hval]; exact .tail _ hx
                have ta₂ : ∀ x ∈ visitArm ⟨.w64, env o₂, o₂⟩ arms tag (st₂.tick.push payload),
                    Typed ⟨.w64, env o₂, o₂⟩ x := fun x hx => by
                  apply typed₂ x; dsimp only [visits]; simp only [hp₂, hval]; exact .tail _ hx
                have hla_eq := expList_leakArm_eq envOk ext agree arms tag (⟨false, false⟩ :: cells)
                  o _ _ y₁ y₂ la₁ la₂ ho' relPush ta₁ ta₂ calls callsLeak hy₁ hy₂ hla₁ hla₂
                rw [hla_eq]
              | _ => simp at ev₁
  | .switch a cases arms dflt =>
    fun cells _ st₁ st₂ r₁ r₂ tr₁ tr₂ h rel typed₁ typed₂ calls callsLeak ev₁ ev₂ lk₁ lk₂ => by
      simp only [ctCheck] at h
      obtain ⟨la, hla, h⟩ := bind_eq_ok' h
      split at h
      · simp [refuse] at h
      · rename_i haf
        have hla' : la = false := by simp_all
        subst hla'
        obtain ⟨oa, hoa, h⟩ := bind_eq_ok' h
        obtain ⟨od, hod, _⟩ := bind_eq_ok' h
        have ha_eq := rel.atom_nat (width := .w64) hla
        simp only [Exp.eval] at ev₁ ev₂
        simp only [Exp.leak] at lk₁ lk₂
        rw [ha_eq] at ev₁ lk₁
        cases hn : a.evalNat .w64 st₂.cells with
        | none => simp [hn] at ev₁
        | some n =>
          rw [hn] at ev₁ ev₂ lk₁ lk₂
          cases hfc : firstCase cases n with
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
            have heq := exp_leak_eq envOk ext agree dflt cells od st₁.tick st₂.tick r₁ r₂ ld₁ ld₂
              hod rel.tick td₁ td₂
              (fun sym sig m => calls sym sig (List.mem_append_right _ m))
              (fun sym sig m => callsLeak sym sig (List.mem_append_right _ m))
              ev₁ ev₂ hld₁ hld₂
            rw [heq]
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
            have heq := expList_leakArm_eq envOk ext agree arms k cells oa st₁.tick st₂.tick r₁ r₂
              la₁ la₂ hoa rel.tick ta₁ ta₂
              (fun sym sig m => calls sym sig (List.mem_append_left _ m))
              (fun sym sig m => callsLeak sym sig (List.mem_append_left _ m))
              ev₁ ev₂ hla₁ hla₂
            rw [heq]
  | .loop ty lo hi limit body =>
    fun cells _ st₁ st₂ r₁ r₂ tr₁ tr₂ h rel typed₁ typed₂ calls callsLeak ev₁ ev₂ lk₁ lk₂ => by
      simp only [ctCheck] at h
      obtain ⟨llo, hllo, h1⟩ := bind_eq_ok' h
      obtain ⟨lhi, hlhi, h2⟩ := bind_eq_ok' h1
      split at h2
      · simp [refuse] at h2
      · rename_i hbounds
        have hll' : llo = false ∧ lhi = false := by
          cases a : llo <;> cases b : lhi <;> simp_all
        rcases hll' with ⟨rfl, rfl⟩
        cases hbody : ctCheck scope (⟨false, false⟩ :: cells) false body with
        | error e =>
          cases e with
          | refuse _ => simp [hbody, unbind, bind, Except.bind] at h2
          | raise n =>
            cases n <;> simp [hbody, unbind, bind, Except.bind] at h2
            try (simp only [refuse] at h2; cases h2)
        | ok o =>
          have hlo_eq := rel.atom_scalar (ty := ty) (width := .w64) hllo
          have hhi_eq := rel.atom_scalar (ty := ty) (width := .w64) hlhi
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
                have heq := iterateLeak_eq envOk ext agree (exp_leak_eq envOk ext agree body)
                  (hi_v - l) l cells o st₁.tick st₂.tick r₁ r₂ lb₁ lb₂ hbody rel.tick tv₁ tv₂
                  calls callsLeak ev₁ ev₂ hlb₁ hlb₂
                rw [heq]
              · cases ev₁
  | .brk => fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ lk₁ lk₂ => by
    simp only [Exp.leak, Option.some.injEq] at lk₁ lk₂; subst lk₁ lk₂; rfl
  | .cont => fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ lk₁ lk₂ => by
    simp only [Exp.leak, Option.some.injEq] at lk₁ lk₂; subst lk₁ lk₂; rfl
  | .ret _ => fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ lk₁ lk₂ => by
    simp only [Exp.leak] at lk₁ lk₂
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp lk₁
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp lk₂
    rfl

/-- Every two runs of an arm list accepted by `ctCheckArms` emit identical leakage traces. -/
private theorem expList_leakArm_eq {scope : Scope} {env : Oracle → Env}
    {fnLeak : Oracle → String → List Val → World → Option LeakTrace} {o₁ o₂ : Oracle}
    (envOk : EnvLabelled scope.labels env) (ext : ExternsNoninterfere .w64 scope.labels)
    (agree : OraclesAgree scope.labels o₁ o₂) :
    ∀ (arms : ExpList) (k : Nat) (cells : List Cell) (out : Out) (st₁ st₂ : State)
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

private theorem any_congr {xs : List Nat} {i j : Nat → Bool} (h : ∀ v ∈ xs, i v = j v) :
    xs.any i = xs.any j := by
  induction xs with
  | nil => rfl
  | cons x _ ih => simp only [List.any_cons, h x (by simp), ih fun v hv => h v (by simp [hv])]

private theorem FnLabels.at_congr {own : FnLabels} {i j : Nat → Bool} (closed : own.closed = true)
    (h : ∀ v < own.vars, i v = j v) : own.at i = own.at j := by
  have each : ∀ l ∈ own.result :: own.params ++ own.finals, l.at i = l.at j := fun l hl => by
    have below := List.all_eq_true.mp closed l hl
    simp only [SigLabel.at]
    rw [any_congr fun v hv => h v (by simpa using List.all_eq_true.mp below v hv)]
  simp only [FnLabels.at, CallLabels.mk.injEq]
  exact
    ⟨List.map_congr_left fun l hl => each l (by simp [hl]),
      List.map_congr_left fun l hl => each l (by simp [hl]), each _ (by simp), trivial⟩

private theorem ctFnAt_ok {labels : Callee → Option FnLabels} {f : Fn} {own : FnLabels}
    {inst : Nat → Bool} (h : ctFnAt labels f own inst = .ok ()) :
    own.params.length = f.sig.params.length ∧
      slicesFit own.slices f.sig.params = true ∧
      ∃ out,
        ctCheck ⟨labels, own.result.at inst⟩
          (LabelCheck.entryCells f.sig.params (own.params.map (·.at inst))) false f.body = .ok out := by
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
              have len : (own.params.map (·.at inst')).length = f.sig.params.length := by
                simpa using plen
              have srel := start_rel len pub (ShapeAgree.congr (slicesFit_iff hslices) shape)
                free₁ free₂ he₁ he₂ trace
              exact exp_leak_eq prem.envOk (externs_noninterfere .w64 labels) agree f.body
                (LabelCheck.entryCells f.sig.params (own.params.map (·.at inst'))) out _ _ x₁ x₂
                tr₁ tr₂ hbody srel (fnTyped o₁ fit₁ he₁) (fnTyped o₂ fit₂ he₂)
                (fun sym sig member own' inst'' hown => prem.callees sym sig member own' hown inst'')
                (fun sym sig member own' inst'' hown => prem.calleesLeak sym sig member own' hown inst'')
                hx₁ hx₂ htr₁ htr₂

end Millipede.CtSound

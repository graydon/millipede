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

The proof shows that `ctCheck` refines `LabelCheck.check` (`ctCheck_implies_check`) and forbids
secret-dependent early exits (`ctCheck_exit_false`), then delegates directly to the
`Lock × Leakage` relational Hoare product `LabelSound.lockCt`.
-/

namespace Millipede.CtSound

open Millipede.Core
open Millipede.Core.Noninterference
open Millipede.Core.Leakage
open Millipede.LabelCheck
open Millipede.LabelSound
open Millipede.Borrow.NoAlias (bind_eq_ok refFree)
open Millipede.TypeSound (Each PassedFits MeaningFits)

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

/-- A `raise` error after `unbind` comes from a shifted `raise` error before `unbind`. -/
private theorem unbind_raise {α : Type} {r : Result α} {idx : Nat} {sel : List Nat}
    {need : LabelTree} (h : unbind r = .error (.raise idx sel need)) :
    r = .error (.raise (idx + 1) sel need) := by
  cases r with
  | ok _ => cases h
  | error e =>
    cases e with
    | refuse _ => cases h
    | raise n _ _ => cases n <;> simp_all [unbind, refuse]

/-- An error from monadic `Result` bind originates in either the left or the right computation. -/
private theorem bind_eq_error {α β : Type} {x : Result α} {f : α → Result β} {err : Fail}
    (h : (x >>= f) = .error err) : x = .error err ∨ ∃ a, x = .ok a ∧ f a = .error err := by
  cases x with
  | error e => exact .inl (by simpa [bind, Except.bind] using h)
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
    (hxy : CheckAgree x y) (hfg : ∀ a, CheckAgree (f a) (g a)) : CheckAgree (x >>= f) (y >>= g) :=
  ⟨fun b hb =>
    let ⟨a, ha, hfa⟩ := bind_eq_ok hb
    by simpa [hxy.1 a ha, bind, Except.bind] using (hfg a).1 b hfa,
    fun idx sel need hi =>
    (bind_eq_error hi).elim (fun hx => by simp [hxy.2 idx sel need hx, bind, Except.bind])
      fun ⟨a, ha, hfa⟩ => by simpa [hxy.1 a ha, bind, Except.bind] using (hfg a).2 idx sel need hfa⟩

/-- `CheckAgree` is preserved by `unbind`. -/
private theorem Result.agree_unbind {α : Type} {x y : Result α} (hxy : CheckAgree x y) :
    CheckAgree (unbind x) (unbind y) :=
  ⟨fun a ha => by simp only [unbind, hxy.1 a (unbind_ok ha)], fun idx sel need hi => by
    simp only [unbind, hxy.2 (idx + 1) sel need (unbind_raise hi)]⟩

/-- Guarding a result with a refusal preserves `CheckAgree` when unguarded branches agree. -/
private theorem CheckAgree.of_guard {α : Type} {cond : Bool} {msg : String} {x y : Result α}
    (h : cond = false → CheckAgree x y) : CheckAgree (if cond then refuse msg else x) y := by
  cases hc : cond
  · simpa using h hc
  · exact ⟨fun _ h' => by simp [refuse] at h', fun _ _ _ h' => by simp [refuse] at h'⟩

/-- A guarded refusal succeeds only when the guard is false and the inner result succeeds. -/
private theorem guard_ok {α : Type} {cond : Bool} {msg : String} {x : Result α} {a : α}
    (h : (if cond then refuse msg else x) = .ok a) : cond = false ∧ x = .ok a := by
  cases hc : cond <;> simp [hc, refuse] at h
  exact ⟨rfl, h⟩

/-- `CheckAgree` is preserved by `retryBody`. -/
private theorem retryBody_agree {f g : LabelTree → Result Out} (hfg : ∀ t, CheckAgree (f t) (g t)) :
    ∀ n t, CheckAgree (retryBody f n t) (retryBody g n t)
  | 0, t => Result.agree_unbind (hfg t)
  | n + 1, t => by
    simp only [retryBody]
    cases hf : f t with
    | ok o' =>
      rw [(hfg t).1 o' hf]
      exact CheckAgree.refl _
    | error e =>
      cases e with
      | refuse _ => exact ⟨fun _ h => by simp [unbind] at h, fun _ _ _ h => by simp [unbind] at h⟩
      | raise idx sel need =>
        rw [(hfg t).2 idx sel need hf]
        cases idx with
        | zero =>
          simp only
          split
          · exact CheckAgree.refl _
          · exact retryBody_agree hfg n _
        | succ _ => exact CheckAgree.refl _

/-- `atomLabel` never emits a `raise` error. -/
private theorem atomLabel_ne_raise {cells : List Cell} {a : Atom} {idx : Nat} {sel : List Nat}
    {need : LabelTree} : atomLabel cells a ≠ .error (.raise idx sel need) := by
  cases a with
  | var i =>
    simp only [atomLabel]
    cases cells[i]? with
    | none => simp [refuse]
    | some c => cases h : c.ref <;> simp [h, refuse]
  | lit _ _
  | unit => simp [atomLabel]

/-- Monadic `Result` bind avoids `.error err` when neither computation can produce it. -/
private theorem bind_ne_error {α β : Type} {x : Result α} {f : α → Result β} {err : Fail}
    (hx : x ≠ .error err) (hf : ∀ a, f a ≠ .error err) : (x >>= f) ≠ .error err := fun h =>
  (bind_eq_error h).elim hx fun ⟨a, _, hf'⟩ => hf a hf'

/-- `placeLabel` never emits a `raise` error. -/
private theorem placeLabel_ne_raise {cells : List Cell} :
    ∀ {p : Place} {idx : Nat} {sel : List Nat} {need : LabelTree},
      placeLabel cells p ≠ .error (.raise idx sel need)
  | .var i, _, _, _ => by
    simp only [placeLabel]
    cases cells[i]? <;> simp [refuse]
    rename_i c
    cases c.ref <;> simp
  | .field b _, _, _, _ =>
    bind_ne_error (placeLabel_ne_raise (cells := cells) (p := b)) fun _ => by
      simp [pure, Except.pure]
  | .deref (.var i), _, _, _ => by
    simp only [placeLabel, refLabel]
    cases cells[i]? <;> simp [refuse, bind, Except.bind]
    rename_i c
    cases c.ref <;> simp [pure, Except.pure]
  | .deref (.field _ _), _, _, _ | .deref (.index _ _), _, _, _ | .deref (.deref _), _, _, _ => by
    simp [placeLabel, refuse]
  | .index b _, _, _, _ => by
    simp only [placeLabel]
    refine bind_ne_error atomLabel_ne_raise fun _ => ?_
    cases b with
    | var i =>
      simp only [bind, Except.bind]
      cases hc : cells[i]? <;> simp [hc, viewLabel, refuse]
      rename_i c
      cases c.label <;> simp [pure, Except.pure]
    | _ =>
      exact
        bind_ne_error (placeLabel_ne_raise (cells := cells)) fun v => by
          cases v.tree <;> simp [pure, Except.pure, refuse]

/-- Raising a tree by `pc` inside `Out.at pc` is idempotent. -/
private theorem Out.at_raise_self (pc : Bool) (t : LabelTree) (ex : Bool) :
    Out.at pc (t.raise pc) ex = Out.at pc t ex := by
  cases pc <;> cases t <;> simp [Out.at, LabelTree.raise]

/-- `ctCheck` agrees with `check` on length queries. -/
private theorem ctCheck_len_agree (scope : Scope) (cells : List Cell) (pc : Bool) (p : Place) :
    CheckAgree (ctCheck scope cells pc (.len p)) (check scope cells pc (.len p)) :=
  ⟨fun _ h => by
    obtain ⟨_, _, h⟩ := bind_eq_ok (by simpa only [ctCheck] using h)
    obtain ⟨_, hll, h⟩ := bind_eq_ok (guard_ok h).2
    simpa [check, checkMode, lenLabelMode, hll, bind, Except.bind] using h, fun _ _ _ h => by
    rcases bind_eq_error (by simpa only [ctCheck] using h) with hp | ⟨_, _, h⟩
    · exact absurd hp placeLabel_ne_raise
    · split at h
      · simp [refuse] at h
      · rcases bind_eq_error h with hll | ⟨_, hll, h⟩
        · simp [check, checkMode, lenLabelMode, hll, bind, Except.bind]
        · simp [pure, Except.pure] at h⟩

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
    cases hx : x with
    | ok o =>
      rw [hxy.1 o hx]
      exact CheckAgree.refl _
    | error e =>
      cases e with
      | refuse _ => exact ⟨fun _ h => by simp [unbind] at h, fun _ _ _ h => by simp [unbind] at h⟩
      | raise n _ _ =>
        rw [hxy.2 n _ _ hx]
        exact CheckAgree.refl _

/-- `ctCheck` agrees with `check` on `.loop` given body agreement at `pc` and `true`. -/
private theorem ctCheck_loop_agree {scope : Scope} {cells : List Cell} {pc : Bool} {hd : LoopHead}
    {body : Exp}
    (ih :
      ∀ b,
        CheckAgree (ctCheck scope (⟨.leaf b, false⟩ :: cells) b body)
          (check scope (⟨.leaf b, false⟩ :: cells) b body)) :
    CheckAgree (ctCheck scope cells pc (.loop hd.ty hd.lo hd.hi hd.limit body))
      (check scope cells pc (.loop hd.ty hd.lo hd.hi hd.limit body)) := by
  simp only [ctCheck, check, checkMode, checkLoopWith]
  refine
    Result.agree_bind (CheckAgree.refl _) fun _ =>
      Result.agree_bind (CheckAgree.refl _) fun _ => CheckAgree.of_guard fun hb => ?_
  obtain ⟨h1, h2⟩ := Bool.or_eq_false_iff.mp hb
  simp only [h1, h2, Bool.or_false, pushMode]
  refine Result.agree_bind (Result.agree_unbind (ih pc)) fun _ => ?_
  split
  · exact Result.agree_bind (Result.agree_unbind (ih true)) fun _ => CheckAgree.refl _
  · exact CheckAgree.refl _

mutual
/-- `ctCheck` agrees with `check` on every expression. -/
private theorem ctCheck_ok_and_raise (scope : Scope) :
    ∀ (cells : List Cell) (pc : Bool) (e : Exp),
      CheckAgree (ctCheck scope cells pc e) (check scope cells pc e)
  | _, _, .atom _ | _, _, .checked .. | _, _, .un .. | _, _, .mk .. | _, _, .ctor .. | _, _,
    .call .. | _, _, .brk | _, _, .cont | _, _, .ret _ => CheckAgree.refl _
  | _, _, .borrow .. | _, _, .borrow2 .. | _, _, .slice .. =>
    ⟨fun _ h => by simp [ctCheck, refuse] at h, fun _ _ _ h => by simp [ctCheck, refuse] at h⟩
  | _, _, .bin .. =>
    Result.agree_bind (CheckAgree.refl _) fun _ =>
      Result.agree_bind (CheckAgree.refl _) fun _ => CheckAgree.of_guard fun _ => CheckAgree.refl _
  | _, _, .read _ =>
    Result.agree_bind (CheckAgree.refl _) fun _ =>
      CheckAgree.of_guard fun h => by simpa [h, LabelTree.raise_false] using CheckAgree.refl _
  | cells, pc, .len p => ctCheck_len_agree scope cells pc p
  | cells, pc, .letIn ty bound body => by
    simp only [ctCheck, check, checkMode, pushMode]
    split
    · exact
        Result.agree_bind (CheckAgree.refl _) fun ⟨cell, direct⟩ =>
          ctCheck_letIn_ref_agree _ _ direct (ctCheck_ok_and_raise scope (cell :: cells) pc body)
    · exact
        Result.agree_bind (ctCheck_ok_and_raise scope cells pc bound) fun b =>
          Result.agree_bind
            (retryBody_agree
              (fun t => ctCheck_ok_and_raise scope (⟨t, false⟩ :: cells) (pc || b.exit) body)
              (tyLeafCount ty + 1) b.tree)
            fun _ => CheckAgree.refl _
  | cells, pc, .assign _ rhs =>
    Result.agree_bind (ctCheck_ok_and_raise scope cells pc rhs) fun _ =>
      Result.agree_bind (CheckAgree.refl _) fun _ =>
        CheckAgree.of_guard fun h => by simpa [h, LabelTree.raise_false] using CheckAgree.refl _
  | cells, pc, .seq first second =>
    Result.agree_bind (ctCheck_ok_and_raise scope cells pc first) fun a =>
      Result.agree_bind (ctCheck_ok_and_raise scope cells (pc || a.exit) second) fun _ =>
        CheckAgree.refl _
  | cells, pc, .ite _ t e => by
    simp only [ctCheck, check, checkMode, checkIteWith]
    refine Result.agree_bind (CheckAgree.refl _) fun _ => CheckAgree.of_guard fun h => ?_
    simpa only [h, Bool.or_false, LabelTree.raise_false] using
      Result.agree_bind (ctCheck_ok_and_raise scope cells pc t) fun _ =>
        Result.agree_bind (ctCheck_ok_and_raise scope cells pc e) fun _ => CheckAgree.refl _
  | cells, pc, .matchEnum _ arms => by
    simp only [ctCheck, check, checkMode, checkMatchEnumWith]
    refine Result.agree_bind (CheckAgree.refl _) fun _ => CheckAgree.of_guard fun hl => ?_
    obtain ⟨h1, h2⟩ := Bool.or_eq_false_iff.mp hl
    simpa only [h1, h2, Bool.or_false, pushMode, Out.at_raise_self] using
      Result.agree_bind
        (Result.agree_unbind (ctCheckArms_ok_and_raise scope (⟨.leaf pc, false⟩ :: cells) pc arms))
        fun _ => CheckAgree.refl _
  | cells, pc, .switch _ _ arms dflt => by
    simp only [ctCheck, check, checkMode, checkSwitchWith]
    refine Result.agree_bind (CheckAgree.refl _) fun _ => CheckAgree.of_guard fun h => ?_
    simpa only [h, Bool.or_false, LabelTree.raise_false] using
      Result.agree_bind (ctCheckArms_ok_and_raise scope cells pc arms) fun _ =>
        Result.agree_bind (ctCheck_ok_and_raise scope cells pc dflt) fun _ => CheckAgree.refl _
  | cells, pc, .loop ty lo hi limit body =>
    ctCheck_loop_agree (hd := ⟨ty, lo, hi, limit⟩) fun b =>
      ctCheck_ok_and_raise scope (⟨.leaf b, false⟩ :: cells) b body
/-- `ctCheckArms` agrees with `checkArms` on every arm list. -/
private theorem ctCheckArms_ok_and_raise (scope : Scope) :
    ∀ (cells : List Cell) (pc : Bool) (arms : ExpList),
      CheckAgree (ctCheckArms scope cells pc arms) (checkArms scope cells pc arms)
  | _, _, .nil => CheckAgree.refl _
  | cells, pc, .cons e es => by
    simp only [ctCheckArms, checkArms, checkArmsMode]
    exact
      Result.agree_bind (ctCheck_ok_and_raise scope cells pc e) fun _ =>
        Result.agree_bind (ctCheckArms_ok_and_raise scope cells pc es) fun _ => CheckAgree.refl _
end

/-- Any term accepted by `ctCheck` is also accepted by `LabelCheck.check` with the same outcome. -/
public theorem ctCheck_implies_check {scope : Scope} {cells : List Cell} {pc : Bool} {e : Exp}
    {out : Out} (h : ctCheck scope cells pc e = .ok out) : check scope cells pc e = .ok out :=
  (ctCheck_ok_and_raise scope cells pc e).1 out h

/-- `ctCheck` under `pc = false` leaves `out.exit = false` for `.letIn`. -/
private theorem ctCheck_letIn_exit_false {scope : Scope} {cells : List Cell} {ty : Ty}
    {bound body : Exp} (hbound : ∀ o, ctCheck scope cells false bound = .ok o → o.exit = false)
    (hbody : ∀ c o, ctCheck scope (c :: cells) false body = .ok o → o.exit = false) :
    ∀ out, ctCheck scope cells false (.letIn ty bound body) = .ok out → out.exit = false := by
  intro out h
  simp only [ctCheck] at h
  split at h
  · obtain ⟨cd, _, h⟩ := bind_eq_ok h
    split at h
    · cases h
    · exact hbody cd.1 out (unbind_ok h)
  · obtain ⟨b, hb, h⟩ := bind_eq_ok h
    simp only [hbound b hb, Bool.false_or] at h
    obtain ⟨o, ho, h⟩ := bind_eq_ok h
    obtain ⟨t', _, ho'⟩ := retryBody_mono ho
    cases h
    simp [hbody ⟨t', false⟩ o ho', Out.at]

mutual
/-- Under a public program counter, `ctCheck` never allows an early exit. -/
public theorem ctCheck_exit_false (scope : Scope) :
    ∀ (cells : List Cell) (e : Exp) (out : Out),
      ctCheck scope cells false e = .ok out → out.exit = false
  | _, .atom _, _, h | _, .un .., _, h | _, .mk .., _, h | _, .ctor .., _, h | _, .call .., _, h |
    _, .brk, _, h | _, .cont, _, h | _, .checked .., _, h => by
    simp only [ctCheck] at h
    repeat obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases h
    rfl
  | _, .bin .., _, h | _, .read _, _, h | _, .ret _, _, h | _, .len _, _, h => by
    simp only [ctCheck] at h
    repeat obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨-, h⟩ := guard_ok h
    repeat obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases h
    rfl
  | _, .borrow .., _, h | _, .borrow2 .., _, h | _, .slice .., _, h => by
    simp [ctCheck, refuse] at h
  | cells, .letIn _ bound body, out, h =>
    ctCheck_letIn_exit_false (ctCheck_exit_false scope cells bound)
      (fun c => ctCheck_exit_false scope (c :: cells) body) out h
  | cells, .assign _ rhs, _, h => by
    obtain ⟨r, hr, h⟩ := bind_eq_ok (by simpa only [ctCheck] using h)
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    have h' := (guard_ok h).2
    split at h'
    · split at h' <;> cases h'
    · cases h'
      exact ctCheck_exit_false scope cells rhs r hr
  | cells, .seq first second, _, h => by
    obtain ⟨a, ha, h⟩ := bind_eq_ok (by simpa only [ctCheck] using h)
    simp only [ctCheck_exit_false scope cells first a ha, Bool.false_or] at h
    obtain ⟨b, hb, h⟩ := bind_eq_ok h
    cases h
    simp [ctCheck_exit_false scope cells second b hb, Out.at]
  | cells, .ite _ t e, _, h => by
    obtain ⟨_, _, h⟩ := bind_eq_ok (by simpa only [ctCheck] using h)
    obtain ⟨o1, h1, h⟩ := bind_eq_ok (guard_ok h).2
    obtain ⟨o2, h2, h⟩ := bind_eq_ok h
    cases h
    simp [ctCheck_exit_false scope cells t o1 h1, ctCheck_exit_false scope cells e o2 h2, Out.at]
  | cells, .switch _ _ arms dflt, _, h => by
    obtain ⟨_, _, h⟩ := bind_eq_ok (by simpa only [ctCheck] using h)
    obtain ⟨o1, h1, h⟩ := bind_eq_ok (guard_ok h).2
    obtain ⟨o2, h2, h⟩ := bind_eq_ok h
    cases h
    simp [ctCheckArms_exit_false scope cells arms o1 h1, ctCheck_exit_false scope cells dflt o2 h2,
      Out.at]
  | cells, .matchEnum _ arms, _, h => by
    obtain ⟨_, _, h⟩ := bind_eq_ok (by simpa only [ctCheck] using h)
    obtain ⟨o, ho, h⟩ := bind_eq_ok (guard_ok h).2
    cases h
    simp [ctCheckArms_exit_false scope (⟨.leaf false, false⟩ :: cells) arms o (unbind_ok ho),
      Out.at]
  | cells, .loop _ty _ _ _ body, _, h => by
    obtain ⟨_, _, h⟩ := bind_eq_ok (by simpa only [ctCheck] using h)
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨o, ho, h⟩ := bind_eq_ok (guard_ok h).2
    simp only [ctCheck_exit_false scope (⟨.leaf false, false⟩ :: cells) body o (unbind_ok ho),
      Bool.false_and, Bool.false_eq_true, ite_false] at h
    cases h
    rfl
/-- Under a public program counter, `ctCheckArms` never allows an early exit. -/
public theorem ctCheckArms_exit_false (scope : Scope) :
    ∀ (cells : List Cell) (arms : ExpList) (out : Out),
      ctCheckArms scope cells false arms = .ok out → out.exit = false
  | _, .nil, _, h => by
    cases h
    rfl
  | cells, .cons e es, _, h => by
    obtain ⟨o, ho, h⟩ := bind_eq_ok (by simpa only [ctCheckArms] using h)
    obtain ⟨os, hos, h⟩ := bind_eq_ok h
    cases h
    simp [ctCheck_exit_false scope cells e o ho, ctCheckArms_exit_false scope cells es os hos]
end

/-! ## Function-level constant-time soundness -/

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
  generalize (fun v => ((List.range t.own.vars).map inst).getD v false) = inst' at hat ⊢
  dsimp only [ctFnAt] at hat
  repeat' split at hat
  all_goals try cases hat
  obtain ⟨out, hbody, hret⟩ := bind_eq_ok hat
  have hparamLen : t.own.paramTreesList.length = t.fn.sig.params.length := by simp_all
  have hslices : slicesFit t.own.slices t.fn.sig.params = true := by simp_all
  intro o₁ o₂ args₁ args₂ w₁ w₂ _ _ tr₁ tr₂ agree trace pub shape fit₁ fit₂ _ _ lk₁ lk₂
  simp only [Fn.leak] at lk₁ lk₂
  split at lk₁ <;> try cases lk₁
  rename_i e₁ he₁
  split at lk₁ <;> try cases lk₁
  rename_i o₁' _ ho₁ hlk₁
  split at lk₁ <;> cases lk₁
  split at lk₂ <;> try cases lk₂
  rename_i e₂ he₂
  split at lk₂ <;> try cases lk₂
  rename_i o₂' _ ho₂ hlk₂
  split at lk₂ <;> cases lk₂
  have tprem : FnTypedPremises t.labels t.env t.fn :=
    ⟨prem.checked, prem.borrowed, prem.fits, prem.envOk⟩
  let paramTrees := t.own.paramTreesList.map (·.at inst')
  have srel :=
    start_rel (s := ⟨t.labels, t.fn.sig.params, paramTrees, args₁, args₂, e₁, e₂, w₁, w₂⟩)
      ⟨by simpa [paramTrees] using hparamLen, by simpa [FnLabels.at, paramTrees] using pub,
        ShapeAgree.congr (slicesFit_iff hslices) shape, fit₁.mem fun _ _ fits => fits.refFree,
        fit₂.mem fun _ _ fits => fits.refFree, he₁, he₂, trace⟩
  exact
    (lockCt (s :=
        ⟨⟨⟨t.labels, t.own.resTree.at inst'⟩, t.env, .w64, o₁, o₂⟩, t.fn.body,
          LabelCheck.entryCells t.fn.sig.params paramTrees, out,
          { cells := e₁.params.reverse ++ e₁.targets.reverse, world := w₁, steps := 0 },
          { cells := e₂.params.reverse ++ e₂.targets.reverse, world := w₂, steps := 0 }, o₁', o₂'⟩)
        srel
        ⟨prem.envOk, externs_noninterfere .w64 t.labels, agree, fn_visits_typed tprem o₁ fit₁ he₁,
          fn_visits_typed tprem o₂ fit₂ he₂, fun sym sig m own' inst'' hown =>
          prem.callees sym sig m own' hown inst'', ho₁, ho₂⟩
        ⟨hbody, ⟨ctCheck_implies_check, fun {cells e out} => ctCheck_exit_false _ cells e out⟩,
          fun sym sig m own' inst'' hown => prem.calleesLeak sym sig m own' hown inst'', hlk₁,
          hlk₂⟩).2

end Millipede.CtSound

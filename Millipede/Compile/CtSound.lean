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
secret-dependent early exits (`ctCheck_exit_false`), then lifts `exp_leak_eq` onto `LabelSound.lock`,
`Pair`, `lock_iterate_rel`, `callLabel_ok`, and `Ctx.callExtern_event`.
-/

namespace Millipede.CtSound

open Millipede.Core
open Millipede.Core.Noninterference
open Millipede.Core.Leakage
open Millipede.LabelCheck
open Millipede.LabelSound
open Millipede.Borrow.NoAlias (bind_eq_ok refFree Visit visits visitArm visitIterate)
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
    | raise n _ _ => cases n <;> simp_all [refuse]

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
    obtain ⟨a, ha, hfa⟩ := bind_eq_ok hb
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
    CheckAgree (unbind x) (unbind y) :=
  ⟨fun a ha => by simp only [unbind, hxy.1 a (unbind_ok ha)], fun idx sel need hi => by
    simp only [unbind, hxy.2 (idx + 1) sel need (unbind_raise hi)]⟩

/-- Guarding a result with a refusal preserves `CheckAgree` when unguarded branches agree. -/
private theorem CheckAgree.of_guard {α : Type} {cond : Bool} {msg : String} {x y : Result α}
    (h : cond = false → CheckAgree x y) : CheckAgree (if cond then refuse msg else x) y := by
  cases hc : cond with
  | true => exact ⟨fun _ h' => by simp [refuse] at h', fun _ _ _ h' => by simp [refuse] at h'⟩
  | false => simpa using h hc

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
      | refuse _ =>
        exact ⟨(fun _ h => by simp [unbind] at h), (fun _ _ _ h => by simp [unbind] at h)⟩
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
    CheckAgree (ctCheck scope cells pc (.len p)) (check scope cells pc (.len p)) := by
  refine ⟨fun _ h => ?_, fun _ _ _ h => ?_⟩
  · simp only [ctCheck] at h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨-, h⟩ := guard_ok h
    obtain ⟨_, hll, h⟩ := bind_eq_ok h
    simpa [check, checkMode, lenLabelMode, hll, bind, Except.bind] using h
  · simp only [ctCheck] at h
    rcases bind_eq_error h with hp | ⟨_, _, h⟩
    · exact absurd hp placeLabel_ne_raise
    · split at h
      · simp [refuse] at h
      · rcases bind_eq_error h with hll | ⟨_, hll, h⟩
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

/-- `ctCheck` agrees with `check` on loops given agreement on the body under `pc` and `true`. -/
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

/-- `ctCheck` agrees with `check` on enum matches given agreement on their arms. -/
private theorem ctCheck_matchEnum_agree {scope : Scope} {cells : List Cell} {pc : Bool} {p : Place}
    {arms : ExpList}
    (ih :
      CheckAgree (ctCheckArms scope (⟨.leaf pc, false⟩ :: cells) pc arms)
        (checkArms scope (⟨.leaf pc, false⟩ :: cells) pc arms)) :
    CheckAgree (ctCheck scope cells pc (.matchEnum p arms))
      (check scope cells pc (.matchEnum p arms)) := by
  simp only [ctCheck, check, checkMode, checkMatchEnumWith]
  refine Result.agree_bind (CheckAgree.refl _) fun _ => CheckAgree.of_guard fun hl => ?_
  obtain ⟨h1, h2⟩ := Bool.or_eq_false_iff.mp hl
  simpa only [h1, h2, Bool.or_false, pushMode, Out.at_raise_self] using
    Result.agree_bind (Result.agree_unbind ih) fun _ => CheckAgree.refl _

mutual
/-- `ctCheck` agrees with `check` on every expression. -/
private theorem ctCheck_ok_and_raise (scope : Scope) :
    ∀ (cells : List Cell) (pc : Bool) (e : Exp),
      CheckAgree (ctCheck scope cells pc e) (check scope cells pc e)
  | _, _, .atom _ | _, _, .checked .. | _, _, .un .. | _, _, .mk .. | _, _, .ctor .. | _, _,
    .call .. | _, _, .brk | _, _, .cont | _, _, .ret _ => CheckAgree.refl _
  | _, _, .borrow .. | _, _, .borrow2 .. | _, _, .slice .. =>
    ⟨fun _ h => by simp [ctCheck, refuse] at h, fun _ _ _ h => by simp [ctCheck, refuse] at h⟩
  | _, _, .bin .. => by
    simp only [ctCheck, check, checkMode, checkBinOp]
    exact
      Result.agree_bind (CheckAgree.refl _) fun _ =>
        Result.agree_bind (CheckAgree.refl _) fun _ =>
          CheckAgree.of_guard fun _ => CheckAgree.refl _
  | _, _, .read _ => by
    simp only [ctCheck, check, checkMode]
    exact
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
  | cells, pc, .assign _ rhs => by
    simp only [ctCheck, check, checkMode, checkAssignWith]
    exact
      Result.agree_bind (ctCheck_ok_and_raise scope cells pc rhs) fun _ =>
        Result.agree_bind (CheckAgree.refl _) fun _ =>
          CheckAgree.of_guard fun h => by simpa [h, LabelTree.raise_false] using CheckAgree.refl _
  | cells, pc, .seq first second => by
    simp only [ctCheck, check, checkMode]
    exact
      Result.agree_bind (ctCheck_ok_and_raise scope cells pc first) fun a =>
        Result.agree_bind (ctCheck_ok_and_raise scope cells (pc || a.exit) second) fun _ =>
          CheckAgree.refl _
  | cells, pc, .ite _ t e => by
    simp only [ctCheck, check, checkMode, checkIteWith]
    refine Result.agree_bind (CheckAgree.refl _) fun _ => CheckAgree.of_guard fun h => ?_
    simpa only [h, Bool.or_false, LabelTree.raise_false] using
      Result.agree_bind (ctCheck_ok_and_raise scope cells pc t) fun _ =>
        Result.agree_bind (ctCheck_ok_and_raise scope cells pc e) fun _ => CheckAgree.refl _
  | cells, pc, .matchEnum _ arms =>
    ctCheck_matchEnum_agree (ctCheckArms_ok_and_raise scope (⟨.leaf pc, false⟩ :: cells) pc arms)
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

/-- `retryBody` preserves `out.exit = false` when its body function does. -/
private theorem retryBody_exit_false {f : LabelTree → Result Out}
    (hf : ∀ t o, f t = .ok o → o.exit = false) :
    ∀ n t o, retryBody f n t = .ok o → o.exit = false := fun _ _ _ h =>
  let ⟨t', _, h'⟩ := retryBody_mono h
  hf t' _ h'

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
    cases h
    simp [retryBody_exit_false (fun t => hbody ⟨t, false⟩) _ _ _ ho, Out.at]

/-- `ctCheck` under `pc = false` leaves `out.exit = false` for `.loop`. -/
private theorem ctCheck_loop_exit_false {scope : Scope} {cells : List Cell} {hd : LoopHead}
    {body : Exp}
    (hbody :
      ∀ o, ctCheck scope (⟨.leaf false, false⟩ :: cells) false body = .ok o → o.exit = false) :
    ∀ out,
      ctCheck scope cells false (.loop hd.ty hd.lo hd.hi hd.limit body) = .ok out →
        out.exit = false := by
  intro out h
  simp only [ctCheck] at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨-, h⟩ := guard_ok h
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  simp only [hbody o (unbind_ok ho), Bool.false_and, Bool.false_eq_true, ite_false] at h
  cases h
  rfl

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
    simp only [ctCheck] at h
    obtain ⟨r, hr, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨-, h⟩ := guard_ok h
    split at h
    · split at h <;> cases h
    · cases h
      exact ctCheck_exit_false scope cells rhs r hr
  | cells, .seq first second, _, h => by
    simp only [ctCheck] at h
    obtain ⟨a, ha, h⟩ := bind_eq_ok h
    simp only [ctCheck_exit_false scope cells first a ha, Bool.false_or] at h
    obtain ⟨b, hb, h⟩ := bind_eq_ok h
    cases h
    simp [ctCheck_exit_false scope cells second b hb, Out.at]
  | cells, .ite _ t e, _, h | cells, .switch _ _ t e, _, h => by
    simp only [ctCheck] at h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨-, h⟩ := guard_ok h
    obtain ⟨o1, h1, h⟩ := bind_eq_ok h
    obtain ⟨o2, h2, h⟩ := bind_eq_ok h
    cases h
    first
    | simp [ctCheck_exit_false scope cells t o1 h1, ctCheck_exit_false scope cells e o2 h2, Out.at]
    |
      simp [ctCheckArms_exit_false scope cells t o1 h1, ctCheck_exit_false scope cells e o2 h2,
        Out.at]
  | cells, .matchEnum _ arms, _, h => by
    simp only [ctCheck] at h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨-, h⟩ := guard_ok h
    obtain ⟨o, ho, h⟩ := bind_eq_ok h
    cases h
    simp [ctCheckArms_exit_false scope (⟨.leaf false, false⟩ :: cells) arms o (unbind_ok ho),
      Out.at]
  | cells, .loop ty lo hi limit body, out, h =>
    ctCheck_loop_exit_false (hd := ⟨ty, lo, hi, limit⟩)
      (ctCheck_exit_false scope (⟨.leaf false, false⟩ :: cells) body) out h
/-- Under a public program counter, `ctCheckArms` never allows an early exit. -/
public theorem ctCheckArms_exit_false (scope : Scope) :
    ∀ (cells : List Cell) (arms : ExpList) (out : Out),
      ctCheckArms scope cells false arms = .ok out → out.exit = false
  | _, .nil, _, h => by
    cases h
    rfl
  | cells, .cons e es, _, h => by
    simp only [ctCheckArms] at h
    obtain ⟨o, ho, h⟩ := bind_eq_ok h
    obtain ⟨os, hos, h⟩ := bind_eq_ok h
    cases h
    simp [ctCheck_exit_false scope cells e o ho, ctCheckArms_exit_false scope cells es os hos]
end

/-! ## Places and reference bindings -/

/-- When `placeLabel` accepts a place `p` with `l.index = false`, every array or slice index
inside `p` is public, so `Place.leak` emits the same index trace in two related stores. -/
private theorem Place.leak_eq {env : RelEnv} {st₁ st₂ : State} {width : Width}
    (rel : Rel env st₁ st₂) :
    ∀ (p : Place) (l : PlaceLabel),
      placeLabel env.cells p = .ok l → l.index = false → p.leak width st₁ = p.leak width st₂
  | .var _, _, _, _ | .deref (.var _), _, _, _ => by simp [Place.leak, rel.length]
  | .field base _, l, hl, hidx => by
    obtain ⟨lb, hlb, hl⟩ := bind_eq_ok (by simpa only [placeLabel] using hl)
    cases hl
    exact Place.leak_eq rel base lb hlb hidx
  | .deref (.field _ _), _, hl, _ | .deref (.index _ _), _, hl, _ | .deref (.deref _), _, hl, _ =>
    by simp [placeLabel, refuse] at hl
  | .index base a, l, hl, hidx => by
    obtain ⟨info, ok⟩ := placeLabel_index hl
    have hidx' := ok.indexEq
    rw [hidx] at hidx'
    obtain ⟨hvi, hli⟩ := Bool.or_eq_false_iff.mp hidx'.symm
    have hbase : base.leak width st₁ = base.leak width st₂ := by
      cases base with
      | var _ => simp [Place.leak, rel.length]
      | _ => exact Place.leak_eq rel _ info.view ok.viewOk hvi
    simp only [Place.leak, hbase,
      rel.atom_scalar (q := ⟨width, a, info.idxLabel⟩) (ty := .usize) ⟨ok.idxOk, hli⟩]
termination_by p => sizeOf p

/-- Evaluation of `bound` when `refBound` succeeds emits an empty leakage trace. -/
private theorem refBound_leak_nil {lctx : LeakCtx} {cells : List Cell} {bound : Exp} :
    ∀ {st : State} {tr : LeakTrace},
      (refBound cells bound).isSome = true → bound.leak lctx st = some tr → tr = [] := by
  intro st tr hl lk
  match bound with
  | .borrow _ _ | .atom (.var _) =>
    simp only [Exp.leak] at lk
    exact (Option.map_eq_some_iff.mp lk).choose_spec.2.symm
  | .slice .. =>
    simp only [Exp.leak] at lk
    repeat' split at lk
    all_goals try simp only [reduceCtorEq] at lk
    all_goals exact (Option.some.inj lk).symm
  | .read (.var _) =>
    simp only [Exp.leak, Place.leak] at lk
    split at lk <;> try simp only [reduceCtorEq] at lk
    rename_i _ heq2
    split at heq2 <;> try simp only [reduceCtorEq] at heq2
    obtain ⟨_, _, htr⟩ := Option.map_eq_some_iff.mp lk
    rw [← Option.some.inj heq2] at htr
    exact htr.symm
  | .atom (.lit ..) | .atom .unit | .read (.field ..) | .read (.index ..) | .read (.deref ..) |
    .bin .. | .checked .. | .un .. | .borrow2 .. | .len .. | .mk .. | .ctor .. | .call .. |
    .letIn .. | .assign .. | .seq .. | .ite .. | .matchEnum .. | .switch .. | .loop .. | .brk |
    .cont | .ret .. => simp [refBound] at hl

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
  /-- the starting stores of both runs -/
  st : Pair State
  /-- the evaluation outcomes of both runs -/
  res : Pair Outcome
  /-- the emitted leakage traces of both runs -/
  tr : Pair LeakTrace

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

/-- Functional and constant-time noninterference assumptions for every callee in `sites`. -/
private abbrev CallsCtOk (c : CtCtx) (sites : List (String × Sig)) : Prop :=
  (∀ sym sig,
      (sym, sig) ∈ sites →
        ∀ own inst,
          c.scope.labels (.fn sym) = some own →
            Noninterferes c.scope.labels sig.params (own.at inst) (fun o => c.env o sym)) ∧
    (∀ sym sig,
      (sym, sig) ∈ sites →
        ∀ own inst,
          c.scope.labels (.fn sym) = some own →
            CtNoninterferes c.scope.labels sig.params (own.at inst) (fun o => c.env o sym)
              (fun o => c.fnLeak o sym))

/-- Restricts `CallsCtOk` to the left half of an appended call-site list. -/
private theorem CallsCtOk.left {c : CtCtx} {a b : List (String × Sig)} (h : CallsCtOk c (a ++ b)) :
    CallsCtOk c a :=
  ⟨fun s g m => h.1 s g (List.mem_append_left _ m), fun s g m => h.2 s g (List.mem_append_left _ m)⟩

/-- Restricts `CallsCtOk` to the right half of an appended call-site list. -/
private theorem CallsCtOk.right {c : CtCtx} {a b : List (String × Sig)} (h : CallsCtOk c (a ++ b)) :
    CallsCtOk c b :=
  ⟨fun s g m => h.1 s g (List.mem_append_right _ m), fun s g m =>
    h.2 s g (List.mem_append_right _ m)⟩

/-- Shared hypotheses for proving leakage equality across expressions, arm lists, and loop
iterations. This is proof-only evidence. -/
private structure LeakPremises (c : CtCtx) (t : LeakTarget) (r : LeakRun) : Prop where
  /-- the target passes `ctCheck` or `ctCheckArms` -/
  checked : t.checked
  /-- the two starting stores are related under `Rel` -/
  rel : Rel ⟨c.scope.labels, r.cells⟩ r.st.left r.st.right
  /-- every visit of the first run is well-typed -/
  typed₁ : ∀ x ∈ t.visits₁, Typed c.ctx₁ x
  /-- every visit of the second run is well-typed -/
  typed₂ : ∀ x ∈ t.visits₂, Typed c.ctx₂ x
  /-- every callee reached in `t.callSites` satisfies functional and CT noninterference -/
  calls : CallsCtOk c t.callSites
  /-- the first run evaluates to `r.res.left` -/
  ev₁ : t.eval₁ = some r.res.left
  /-- the second run evaluates to `r.res.right` -/
  ev₂ : t.eval₂ = some r.res.right
  /-- the first run emits `r.tr.left` -/
  lk₁ : t.leak₁ = some r.tr.left
  /-- the second run emits `r.tr.right` -/
  lk₂ : t.leak₂ = some r.tr.right

/-- Leakage target for a single Core expression. -/
private abbrev expTarget (c : CtCtx) (e : Exp) (r : LeakRun) : LeakTarget :=
  ⟨ctCheck c.scope r.cells false e = .ok r.out, Lower.callSites e, visits c.ctx₁ e r.st.left,
    visits c.ctx₂ e r.st.right, e.eval c.ctx₁ r.st.left, e.eval c.ctx₂ r.st.right,
    e.leak c.lctx₁ r.st.left, e.leak c.lctx₂ r.st.right⟩

/-- Leakage target for evaluating arm `k` of an arm list. -/
private abbrev armTarget (c : CtCtx) (arms : ExpList) (k : Nat) (r : LeakRun) : LeakTarget :=
  ⟨ctCheckArms c.scope r.cells false arms = .ok r.out, Lower.callSites.armSites arms,
    visitArm c.ctx₁ arms k r.st.left, visitArm c.ctx₂ arms k r.st.right,
    arms.evalArm c.ctx₁ k r.st.left, arms.evalArm c.ctx₂ k r.st.right,
    arms.leakArm c.lctx₁ k r.st.left, arms.leakArm c.lctx₂ k r.st.right⟩

/-- Leakage target for `count` loop iterations starting at `counter`. -/
private abbrev iterTarget (c : CtCtx) (ty : Scalar) (body : Exp) (count counter : Nat)
    (r : LeakRun) : LeakTarget :=
  ⟨ctCheck c.scope (⟨.leaf false, false⟩ :: r.cells) false body = .ok r.out, Lower.callSites body,
    visitIterate (fun i s => visits c.ctx₁ body (s.push (.scalar ty i)))
      (fun i s => (body.eval c.ctx₁ (s.push (.scalar ty i))).map Outcome.pop) count counter
      r.st.left,
    visitIterate (fun i s => visits c.ctx₂ body (s.push (.scalar ty i)))
      (fun i s => (body.eval c.ctx₂ (s.push (.scalar ty i))).map Outcome.pop) count counter
      r.st.right,
    Exp.iterate (fun i s => (body.eval c.ctx₁ (s.push (.scalar ty i))).map Outcome.pop) count
      counter r.st.left,
    Exp.iterate (fun i s => (body.eval c.ctx₂ (s.push (.scalar ty i))).map Outcome.pop) count
      counter r.st.right,
    Exp.iterateLeak (fun i s => (body.eval c.ctx₁ (s.push (.scalar ty i))).map Outcome.pop)
      (fun i s => body.leak c.lctx₁ (s.push (.scalar ty i))) count counter r.st.left,
    Exp.iterateLeak (fun i s => (body.eval c.ctx₂ (s.push (.scalar ty i))).map Outcome.pop)
      (fun i s => body.leak c.lctx₂ (s.push (.scalar ty i))) count counter r.st.right⟩

/-- Inductive leakage noninterference invariant for expressions. This is a `Prop`. -/
private abbrev LeakLock (c : CtCtx) (e : Exp) : Prop :=
  ∀ r : LeakRun, LeakPremises c (expTarget c e r) r → r.tr.left = r.tr.right

/-- Inductive leakage noninterference invariant for arm lists. This is a `Prop`. -/
private abbrev ArmsLeakLock (c : CtCtx) (arms : ExpList) : Prop :=
  ∀ (k : Nat) (r : LeakRun), LeakPremises c (armTarget c arms k r) r → r.tr.left = r.tr.right

/-- Decomposition of one non-zero `Exp.iterateLeak` step with head trace `hd` according to
`pt.stepOut.signal.goesOn`. This is proof-only evidence. -/
private structure IterLeakStep (step : Nat → State → Option Outcome)
    (leak : Nat → State → Option LeakTrace) (pt : IterPoint) (tr hd : LeakTrace) : Prop where
  /-- `leak` at `pt.counter` and `pt.st` yields `hd` -/
  leakEq : leak pt.counter pt.st = some hd
  /-- when the loop continues, `tr` appends the remaining iterations' leakage trace -/
  onGo :
    pt.stepOut.signal.goesOn = true →
      ∃ rest,
        Exp.iterateLeak step leak pt.count (pt.counter + 1) pt.stepOut.state = some rest ∧
          tr = hd ++ rest
  /-- when the loop stops, `tr` equals `hd` -/
  onStop : pt.stepOut.signal.goesOn = false → tr = hd

/-- One non-zero step of `Exp.iterateLeak` splits according to `pt.stepOut.signal.goesOn`. -/
private theorem iterateLeak_succ {step : Nat → State → Option Outcome}
    {leak : Nat → State → Option LeakTrace} {pt : IterPoint} {tr : LeakTrace}
    (hs : step pt.counter pt.st = some pt.stepOut)
    (hl : Exp.iterateLeak step leak (pt.count + 1) pt.counter pt.st = some tr) :
    ∃ hd, IterLeakStep step leak pt tr hd := by
  rcases pt with ⟨count, counter, st, ⟨sig, st'⟩⟩
  simp only [Exp.iterateLeak, hs] at hl
  rcases hlk : leak counter st with _ | hd
  · simp [hlk] at hl
  simp only [hlk] at hl
  cases sig <;> simp only [Option.map_eq_some_iff, Option.some.injEq] at hl <;>
    first
    | ( obtain ⟨rest, hrest, rfl⟩ := hl
        exact ⟨hd, ⟨hlk, fun _ => ⟨rest, hrest, rfl⟩, nofun⟩⟩)
    | exact ⟨hd, ⟨hlk, nofun, fun _ => hl.symm⟩⟩

/-- Loop invariant maintained before each paired iteration of `iterateLeak_eq`. This is proof-only
evidence. -/
private structure IterLeakInv (c : CtCtx) (ty : Scalar) (body : Exp) (cells : List Cell)
    (rp : IterRunPair) : Prop where
  /-- starting stores are related under `Rel` -/
  rel : Rel ⟨c.scope.labels, cells⟩ rp.st₁ rp.st₂
  /-- all remaining first-run visits are well-typed -/
  typed₁ :
    ∀
      x ∈
        visitIterate (fun i s => visits c.ctx₁ body (s.push (.scalar ty i)))
          (fun i s => (body.eval c.ctx₁ (s.push (.scalar ty i))).map Outcome.pop) rp.count
          rp.counter rp.st₁,
      Typed c.ctx₁ x
  /-- all remaining second-run visits are well-typed -/
  typed₂ :
    ∀
      x ∈
        visitIterate (fun i s => visits c.ctx₂ body (s.push (.scalar ty i)))
          (fun i s => (body.eval c.ctx₂ (s.push (.scalar ty i))).map Outcome.pop) rp.count
          rp.counter rp.st₂,
      Typed c.ctx₂ x

/-- Mid-step invariant established by one paired iteration of `iterateLeak_eq`. This is proof-only
evidence. -/
private structure IterLeakMid (c : CtCtx) (ty : Scalar) (body : Exp) (cells : List Cell) (out : Out)
    (pr : IterStepPair) : Prop where
  /-- post-step stores remain related under `Rel` -/
  rel : Rel ⟨c.scope.labels, cells⟩ pr.out₁.state pr.out₂.state
  /-- step signals agree at `out.tree` -/
  agree : Agree c.scope out.tree pr.out₁.signal pr.out₂.signal
  /-- body leakage traces are equal -/
  leakEq :
    ∀ l₁ l₂,
      body.leak c.lctx₁ (pr.st₁.push (.scalar ty pr.counter)) = some l₁ →
        body.leak c.lctx₂ (pr.st₂.push (.scalar ty pr.counter)) = some l₂ → l₁ = l₂

/-- Premises for `iterateLeak_oneStep`. This is proof-only evidence. -/
private structure IterLeakStepPremises (c : CtCtx) (ty : Scalar) (body : Exp) (count counter : Nat)
    (r : LeakRun) (pr : IterStepPair) : Prop where
  /-- overall loop leakage premises -/
  loop : LeakPremises c (iterTarget c ty body count counter r) r
  /-- pre-step invariant holds at `(pr.count + 1, pr.counter)` -/
  inv : IterLeakInv c ty body r.cells ⟨pr.count + 1, pr.counter, pr.st₁, pr.st₂⟩
  /-- first-run body evaluates and pops to `pr.out₁` -/
  ev₁ : (body.eval c.ctx₁ (pr.st₁.push (.scalar ty pr.counter))).map Outcome.pop = some pr.out₁
  /-- second-run body evaluates and pops to `pr.out₂` -/
  ev₂ : (body.eval c.ctx₂ (pr.st₂.push (.scalar ty pr.counter))).map Outcome.pop = some pr.out₂

/-- One paired loop-body evaluation keeps stores related, agrees on signals, and emits equal
body leakage traces. -/
private theorem iterateLeak_oneStep {c : CtCtx} {ty : Scalar} {body : Exp}
    (ok : LockEnvAssumptions c.toLockCtx) (ihBody : LeakLock c body) :
    ∀ {count counter : Nat} {r : LeakRun} {pr : IterStepPair},
      IterLeakStepPremises c ty body count counter r pr →
        IterLeakMid c ty body r.cells r.out pr := by
  intro count counter r pr step
  obtain ⟨x₁, hb₁, hx₁⟩ := Option.map_eq_some_iff.mp step.ev₁
  obtain ⟨x₂, hb₂, hx₂⟩ := Option.map_eq_some_iff.mp step.ev₂
  have relPush :=
    step.inv.rel.push_free (p := ⟨.leaf false, .scalar ty pr.counter, .scalar ty pr.counter⟩)
      ⟨rfl, rfl, ValAgree.refl _ _⟩
  have tb₁ : ∀ x ∈ visits c.ctx₁ body (pr.st₁.push (.scalar ty pr.counter)), Typed c.ctx₁ x :=
    fun x hx => step.inv.typed₁ x (by simp [visitIterate, hx])
  have tb₂ : ∀ x ∈ visits c.ctx₂ body (pr.st₂.push (.scalar ty pr.counter)), Typed c.ctx₂ x :=
    fun x hx => step.inv.typed₂ x (by simp [visitIterate, hx])
  have lk :=
    lock (s :=
      ⟨c.toLockCtx, body, ⟨.leaf false, false⟩ :: r.cells, r.out,
        pr.st₁.push (.scalar ty pr.counter), pr.st₂.push (.scalar ty pr.counter), x₁, x₂⟩)
      (ctCheck_implies_check step.loop.checked) relPush
      ⟨ok.envOk, ok.ext, ok.agree, tb₁, tb₂, step.loop.calls.1, hb₁, hb₂⟩
  refine
    ⟨by
      rw [← hx₁, ← hx₂]
      exact Rel.pop (env := ⟨c.scope.labels, r.cells⟩) (c := ⟨.leaf false, false⟩) lk.rel, by
      rw [← hx₁, ← hx₂]
      exact
        lk.agree
          (ctCheck_exit_false c.scope (⟨.leaf false, false⟩ :: r.cells) body r.out
            step.loop.checked),
      fun l₁ l₂ hlk₁ hlk₂ =>
      ihBody ⟨⟨.leaf false, false⟩ :: r.cells, r.out, ⟨_, _⟩, ⟨x₁, x₂⟩, ⟨l₁, l₂⟩⟩
        ⟨step.loop.checked, relPush, tb₁, tb₂, step.loop.calls, hb₁, hb₂, hlk₁, hlk₂⟩⟩

/-- Two runs of `Exp.iterateLeak` over a `ctCheck`-accepted loop body emit identical leakage
traces. -/
private theorem iterateLeak_eq {c : CtCtx} (ok : LockEnvAssumptions c.toLockCtx) {ty : Scalar}
    {body : Exp} (ihBody : LeakLock c body) :
    ∀ {count counter : Nat} {r : LeakRun},
      LeakPremises c (iterTarget c ty body count counter r) r → r.tr.left = r.tr.right := by
  intro count counter r p
  let vis₁ := fun i (s : State) => visits c.ctx₁ body (s.push (.scalar ty i))
  let vis₂ := fun i (s : State) => visits c.ctx₂ body (s.push (.scalar ty i))
  let step₁ := fun i (s : State) => (body.eval c.ctx₁ (s.push (.scalar ty i))).map Outcome.pop
  let step₂ := fun i (s : State) => (body.eval c.ctx₂ (s.push (.scalar ty i))).map Outcome.pop
  let leak₁ := fun i (s : State) => body.leak c.lctx₁ (s.push (.scalar ty i))
  let leak₂ := fun i (s : State) => body.leak c.lctx₂ (s.push (.scalar ty i))
  let spec : IterateRelSpec :=
    { step₁ := step₁
      step₂ := step₂
      inv := IterLeakInv c ty body r.cells
      mid := IterLeakMid c ty body r.cells r.out
      post := fun rp _ _ =>
        ∀ tr₁ tr₂,
          Exp.iterateLeak step₁ leak₁ rp.count rp.counter rp.st₁ = some tr₁ →
            Exp.iterateLeak step₂ leak₂ rp.count rp.counter rp.st₂ = some tr₂ → tr₁ = tr₂ }
  refine
    lock_iterate_rel (s := spec)
      ⟨fun k _ _ _ tr₁ tr₂ hl₁ hl₂ => by
        simp only [Exp.iterateLeak, Option.some.injEq] at hl₁ hl₂
        rw [← hl₁, ← hl₂], fun pr inv hy₁ hy₂ => iterateLeak_oneStep ok ihBody ⟨p, inv, hy₁, hy₂⟩,
        fun pr _ _ rdy g₁ g₂ _ _ ih tr₁ tr₂ hl₁ hl₂ => by
        obtain ⟨hd₁, s₁⟩ :=
          iterateLeak_succ (pt := ⟨pr.count, pr.counter, pr.st₁, pr.out₁⟩) rdy.step₁ hl₁
        obtain ⟨hd₂, s₂⟩ :=
          iterateLeak_succ (pt := ⟨pr.count, pr.counter, pr.st₂, pr.out₂⟩) rdy.step₂ hl₂
        obtain ⟨rest₁, hrest₁, rfl⟩ := s₁.onGo g₁
        obtain ⟨rest₂, hrest₂, rfl⟩ := s₂.onGo g₂
        have htail :=
          ih
            ⟨rdy.mid.rel,
              visitIterate_tail (fns := ⟨vis₁, step₁⟩) (pt :=
                ⟨pr.count, pr.counter, pr.st₁, pr.out₁⟩) rdy.inv.typed₁ ⟨rdy.step₁, g₁⟩,
              visitIterate_tail (fns := ⟨vis₂, step₂⟩) (pt :=
                ⟨pr.count, pr.counter, pr.st₂, pr.out₂⟩) rdy.inv.typed₂ ⟨rdy.step₂, g₂⟩⟩
            rest₁ rest₂ hrest₁ hrest₂
        rw [rdy.mid.leakEq hd₁ hd₂ s₁.leakEq s₂.leakEq, htail], fun pr _ rdy g₁ g₂ it tr₁ _ _ _ =>
        absurd rdy.mid.agree.goesOn (by simp [g₁, g₂]), fun pr _ rdy g₁ g₂ it tr₁ _ _ _ =>
        absurd rdy.mid.agree.goesOn (by simp [g₁, g₂]), fun pr rdy g₁ g₂ tr₁ tr₂ hl₁ hl₂ => by
        obtain ⟨hd₁, s₁⟩ :=
          iterateLeak_succ (pt := ⟨pr.count, pr.counter, pr.st₁, pr.out₁⟩) rdy.step₁ hl₁
        obtain ⟨hd₂, s₂⟩ :=
          iterateLeak_succ (pt := ⟨pr.count, pr.counter, pr.st₂, pr.out₂⟩) rdy.step₂ hl₂
        rw [s₁.onStop g₁, s₂.onStop g₂, rdy.mid.leakEq hd₁ hd₂ s₁.leakEq s₂.leakEq]⟩
      count counter r.st.left r.st.right r.res.left r.res.right ⟨p.rel, p.typed₁, p.typed₂⟩ p.ev₁
      p.ev₂ r.tr.left r.tr.right p.lk₁ p.lk₂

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

/-- Binary expressions accepted by `ctCheck` satisfy `LeakLock`. -/
private theorem bin_leak_eq {c : CtCtx} (op : BinOp) (ty : Scalar) (lhs rhs : Atom) :
    LeakLock c (.bin op ty lhs rhs) := by
  intro r p
  have lk₁ := p.lk₁
  have lk₂ := p.lk₂
  simp only [Exp.leak] at lk₁ lk₂
  cases hvar : isVarLatencyOp op
  · split at lk₁ <;> try cases lk₁
    split at lk₂ <;> try cases lk₂
    obtain ⟨_, _, htr₁⟩ := Option.map_eq_some_iff.mp lk₁
    obtain ⟨_, _, htr₂⟩ := Option.map_eq_some_iff.mp lk₂
    rw [← htr₁, ← htr₂]
    cases op <;> simp_all [isVarLatencyOp]
  · obtain ⟨la, lb, opPub⟩ :=
      ctCheck_bin_sound ⟨c.scope, r.cells, false, op, ty, lhs, rhs⟩ p.checked hvar
    rw [p.rel.atom_scalar (q := ⟨.w64, lhs, la⟩) (ty := ty) ⟨opPub.lhsOk, opPub.lhsPublic⟩,
      p.rel.atom_scalar (q := ⟨.w64, rhs, lb⟩) (ty := ty) ⟨opPub.rhsOk, opPub.rhsPublic⟩] at lk₁
    cases h1 : lhs.evalScalar .w64 r.st.right.cells ty <;>
      cases h2 : rhs.evalScalar .w64 r.st.right.cells ty <;>
      simp only [h1, h2] at lk₁ lk₂ <;>
      try cases lk₁
    obtain ⟨_, _, htr₁⟩ := Option.map_eq_some_iff.mp lk₁
    obtain ⟨_, _, htr₂⟩ := Option.map_eq_some_iff.mp lk₂
    rw [← htr₁, ← htr₂]

/-- Lifting equality across `Option.map` on leakage traces. -/
private theorem map_leak_eq {f : LeakTrace → LeakTrace} {o₁ o₂ : Option LeakTrace}
    {tr : Pair LeakTrace} (h₁ : o₁.map f = some tr.left) (h₂ : o₂.map f = some tr.right)
    (heq : ∀ a₁ a₂, o₁ = some a₁ → o₂ = some a₂ → a₁ = a₂) : tr.left = tr.right := by
  obtain ⟨a₁, ha₁, htr₁⟩ := Option.map_eq_some_iff.mp h₁
  obtain ⟨a₂, ha₂, htr₂⟩ := Option.map_eq_some_iff.mp h₂
  rw [← htr₁, ← htr₂]
  exact congrArg f (heq a₁ a₂ ha₁ ha₂)

/-- Place reads and length queries accepted by `ctCheck` satisfy `LeakLock`. -/
private theorem place_query_leak_eq {c : CtCtx} (p : Place) (isLen : Bool) :
    LeakLock c (if isLen then .len p else .read p) := by
  intro r prem
  have h := prem.checked
  have lk₁ := prem.lk₁
  have lk₂ := prem.lk₂
  have hpeq : p.leak .w64 r.st.left = p.leak .w64 r.st.right := by
    cases isLen <;> simp only [Bool.false_eq_true, ite_false, ite_true, ctCheck] at h <;>
      · obtain ⟨l, hl, h⟩ := bind_eq_ok h
        exact Place.leak_eq (width := .w64) prem.rel p l hl (guard_ok h).1
  cases isLen <;> simp only [Bool.false_eq_true, ite_false, ite_true, Exp.leak] at lk₁ lk₂ <;>
    · rw [hpeq] at lk₁
      cases hp₁ : p.resolve .w64 r.st.left <;> rw [hp₁] at lk₁ <;> try cases lk₁
      cases hp₂ : p.resolve .w64 r.st.right <;> rw [hp₂] at lk₂ <;> try cases lk₂
      cases hpl : p.leak .w64 r.st.right <;> rw [hpl] at lk₁ lk₂ <;> try cases lk₁
      simp only at lk₁ lk₂
      first
      | ( obtain ⟨_, _, htr₁⟩ := Option.map_eq_some_iff.mp lk₁
          obtain ⟨_, _, htr₂⟩ := Option.map_eq_some_iff.mp lk₂
          rw [← htr₁, ← htr₂])
      | ( split at lk₁ <;> simp only [reduceCtorEq, Option.some.injEq] at lk₁
          all_goals split at lk₂ <;> simp only [reduceCtorEq, Option.some.injEq] at lk₂
          all_goals rw [← lk₁, ← lk₂])

/-- Direct Core function calls emit equal leakage traces in two related runs. -/
private theorem call_fn_leak_eq {c : CtCtx} (ok : LockEnvAssumptions c.toLockCtx) {sym : String}
    {sig : Sig} {args : List Atom} : LeakLock c (.call (.fn sym) sig args) := by
  intro r prem
  have t₁ := prem.typed₁ ⟨.call (.fn sym) sig args, r.st.left⟩ (.head _)
  have t₂ := prem.typed₂ ⟨.call (.fn sym) sig args, r.st.right⟩ (.head _)
  obtain ⟨d₁, ok₁⟩ := evalCall_some (hd := ⟨.fn sym, sig, args⟩) prem.ev₁
  obtain ⟨d₂, ok₂⟩ := evalCall_some (hd := ⟨.fn sym, sig, args⟩) prem.ev₂
  have lk₁ := prem.lk₁
  have lk₂ := prem.lk₂
  simp only [Exp.leak, ok₁.valsEq, ok₂.valsEq, ok₁.passedEq, ok₂.passedEq, ok₁.callEq, ok₂.callEq,
    ok₁.writeEq, ok₂.writeEq] at lk₁ lk₂
  obtain ⟨value, hcl, _⟩ := bind_eq_ok (by simpa only [ctCheck] using prem.checked)
  obtain ⟨info, cok⟩ :=
    callLabel_ok (s := ⟨c.scope.labels, r.cells, false, .fn sym, sig, args, value⟩) hcl
  have fit₁ := t₁.passed (call := ⟨.fn sym, sig, args, r.st.left⟩) ok₁.valsEq ok₁.passedEq
  have fit₂ := t₂.passed (call := ⟨.fn sym, sig, args, r.st.right⟩) ok₂.valsEq ok₂.passedEq
  obtain ⟨l₁, hl₁, htr₁⟩ := Option.map_eq_some_iff.mp lk₁
  obtain ⟨l₂, hl₂, htr₂⟩ := Option.map_eq_some_iff.mp lk₂
  let inst := instOf info.own.paramTreesList info.argTrees
  have hpa :=
    prem.rel.passed_agree (ctx₂ := c.ctx₂) (s :=
      ⟨.w64, .fn sym, sig, args, d₁.vals, d₂.vals, d₁.passed, d₂.passed, info.argTrees,
        (info.own.at inst).params⟩)
      ⟨t₂, rfl, cok.argsOk, by simpa [FnLabels.at, inst] using cok.flows, ok₁.valsEq, ok₂.valsEq,
        ok₁.passedEq, ok₂.passedEq⟩
  have hps :=
    prem.rel.passed_shape (ctx₁ := c.ctx₁) (ctx₂ := c.ctx₂) (s :=
      ⟨.w64, .fn sym, sig, args, d₁.vals, d₂.vals, d₁.passed, d₂.passed, info.argTrees⟩)
      ⟨t₁, t₂, cok.argsOk, ok₁.valsEq, ok₂.valsEq, ok₁.passedEq, ok₂.passedEq⟩
  have hct :=
    prem.calls.2 sym sig (.head _) info.own inst cok.found c.oracle₁ c.oracle₂ d₁.passed d₂.passed
      r.st.left.world r.st.right.world d₁.res d₂.res l₁ l₂ ok.agree prem.rel.world hpa
      (ShapeAgree.congr (fun k => (slicesFit_iff cok.slicesOk k).symm) hps) fit₁ fit₂ ok₁.callEq
      ok₂.callEq hl₁ hl₂
  rw [← htr₁, ← htr₂, hct]

/-- Extern `externC` and `syscall` calls emit equal leakage traces in two related runs. -/
private theorem call_extern_leak_eq {c : CtCtx} (ok : LockEnvAssumptions c.toLockCtx)
    {hd : CallHead} {r : LeakRun} (isExt : ∃ name, hd.callee = calleeOf name)
    (prem : LeakPremises c (expTarget c (.call hd.callee hd.sig hd.args) r) r) :
    r.tr.left = r.tr.right := by
  obtain ⟨name, hExt⟩ := isExt
  have lkk :=
    lock (s :=
      ⟨c.toLockCtx, .call hd.callee hd.sig hd.args, r.cells, r.out, r.st.left, r.st.right,
        r.res.left, r.res.right⟩)
      (ctCheck_implies_check prem.checked) prem.rel
      ⟨ok.envOk, ok.ext, ok.agree, prem.typed₁, prem.typed₂, prem.calls.1, prem.ev₁, prem.ev₂⟩
  obtain ⟨d₁, ok₁⟩ := evalCall_some (hd := hd) prem.ev₁
  obtain ⟨d₂, ok₂⟩ := evalCall_some (hd := hd) prem.ev₂
  have lk₁ := prem.lk₁
  have lk₂ := prem.lk₂
  obtain ⟨ev1, -, hev1⟩ :=
    Ctx.callExtern_event ⟨c.ctx₁, name, hd.sig, d₁.passed, r.st.left.world⟩
      (by cases name <;> simpa [calleeOf, Ctx.call, hExt] using ok₁.callEq)
  obtain ⟨ev2, -, hev2⟩ :=
    Ctx.callExtern_event ⟨c.ctx₂, name, hd.sig, d₂.passed, r.st.right.world⟩
      (by cases name <;> simpa [calleeOf, Ctx.call, hExt] using ok₂.callEq)
  have heq : publicEvent c.scope.labels ev1 = publicEvent c.scope.labels ev2 := by
    have hworld' :
      publicTrace c.scope.labels d₁.res.world = publicTrace c.scope.labels d₂.res.world := by
      simpa [ok₁.outEq, ok₂.outEq, Outcome.value] using lkk.rel.world
    rw [hev1, hev2] at hworld'
    have hw := prem.rel.world
    simp only [publicTrace, List.map_append, List.map_cons, List.map_nil] at hw hworld'
    rw [hw] at hworld'
    simpa using List.append_cancel_left hworld'
  have hc₁ := ok₁.callEq
  have hc₂ := ok₂.callEq
  cases name <;> simp only [calleeOf] at hExt <;> rw [hExt] at hc₁ hc₂ lk₁ lk₂ <;>
    simp only [Exp.leak, ok₁.valsEq, ok₂.valsEq, ok₁.passedEq, ok₂.passedEq, hc₁, hc₂, ok₁.writeEq,
      ok₂.writeEq, hev1, hev2, List.reverse_append, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append, List.head?_cons, Option.some.injEq] at lk₁ lk₂ <;>
    rw [← lk₁, ← lk₂, heq]

/-- A succeeding remapped reference-binding `letIn` body check implies the inner check succeeds. -/
private theorem letIn_ref_body_ok {r : Result Out} {direct : Option (Nat × List Nat)} {out : Out}
    (h :
      (match r, direct with
        | .error (.raise 0 innerSel need), some (idx, sel) =>
          Except.error (Fail.raise idx (sel ++ innerSel) need)
        | res, _ => unbind res) =
        .ok out) :
    r = .ok out := by
  split at h
  · cases h
  · exact unbind_ok h

/-- Reference-binding case of `letIn_leak_eq`. -/
private theorem letIn_ref_leak_eq {c : CtCtx} {ty : Ty} {bound body : Exp} {r : LeakRun}
    (ihBody : LeakLock c body) :
    ∀ {cell : Cell} {direct : Option (Nat × List Nat)},
      LeakPremises c (expTarget c (.letIn ty bound body) r) r →
        refBound r.cells bound = some (.ok (cell, direct)) →
        (match ctCheck c.scope (cell :: r.cells) false body, direct with
          | .error (.raise 0 innerSel need), some (idx, sel) =>
            Except.error (Fail.raise idx (sel ++ innerSel) need)
          | res, _ => unbind res) =
          .ok r.out →
        r.tr.left = r.tr.right := by
  intro cell direct prem hrb hbody
  have ev₁ := prem.ev₁
  have ev₂ := prem.ev₂
  have lk₁ := prem.lk₁
  have lk₂ := prem.lk₂
  simp only [Exp.eval, Exp.leak] at ev₁ ev₂ lk₁ lk₂
  rcases hb₁ : bound.eval c.ctx₁ r.st.left.tick with _ | x₁ <;> simp only [hb₁] at ev₁ lk₁ <;>
    try cases ev₁
  rcases hb₂ : bound.eval c.ctx₂ r.st.right.tick with _ | x₂ <;> simp only [hb₂] at ev₂ lk₂ <;>
    try cases ev₂
  rcases hlb₁ : bound.leak c.lctx₁ r.st.left.tick with _ | lb₁ <;> simp only [hlb₁] at lk₁ <;>
    try cases lk₁
  rcases hlb₂ : bound.leak c.lctx₂ r.st.right.tick with _ | lb₂ <;> simp only [hlb₂] at lk₂ <;>
    try cases lk₂
  obtain ⟨w₁, hw₁, -⟩ :=
    refBound_run (s := ⟨r.cells, bound, cell, direct, c.ctx₁, r.st.left.tick, x₁⟩) hrb
      prem.rel.holds₁.tick hb₁
  obtain ⟨w₂, hw₂, -⟩ :=
    refBound_run (s := ⟨r.cells, bound, cell, direct, c.ctx₂, r.st.right.tick, x₂⟩) hrb
      prem.rel.holds₂.tick hb₂
  dsimp only at hw₁ hw₂
  subst hw₁ hw₂
  rw [refBound_leak_nil (cells := r.cells) (by simp [hrb]) hlb₁] at lk₁
  rw [refBound_leak_nil (cells := r.cells) (by simp [hrb]) hlb₂] at lk₂
  obtain ⟨z₁, hz₁, _⟩ := Option.map_eq_some_iff.mp ev₁
  obtain ⟨z₂, hz₂, _⟩ := Option.map_eq_some_iff.mp ev₂
  exact
    map_leak_eq lk₁ lk₂ fun y₁ y₂ hy₁ hy₂ =>
      ihBody ⟨cell :: r.cells, r.out, ⟨_, _⟩, ⟨z₁, z₂⟩, ⟨y₁, y₂⟩⟩
        ⟨letIn_ref_body_ok hbody,
          prem.rel.tick.tick.push
            (prem.rel.tick.refBound_pushOk (sp := r.st.tick) (ctxs := ⟨c.ctx₁, c.ctx₂⟩) (vp :=
              ⟨w₁, w₂⟩) ⟨rfl, rfl, hrb, hb₁, hb₂⟩),
          visits_letBody prem.typed₁ hb₁ rfl, visits_letBody prem.typed₂ hb₂ rfl, prem.calls.right,
          hz₁, hz₂, hy₁, hy₂⟩

/-- Composes a first-stage evaluation and leak trace with a normal-exit continuation, matching the
exact structure of `Exp.leak` on `.letIn`, `.assign`, and `.seq`. -/
private abbrev thenLeak (ev : Option Outcome) (lk : Option LeakTrace)
    (cont : Val → State → LeakTrace → Option LeakTrace) : Option LeakTrace :=
  match ev, lk with
  | some ⟨.normal v, st'⟩, some l => cont v st' l
  | some _, some l => some l
  | _, _ => none

/-- Premises for the two-stage sequential leakage combinator `leak_then`. This is proof-only
evidence. -/
private structure LeakThenPremises (c : CtCtx) (first : Exp) (firstOut : Out) (r : LeakRun)
    (contp : Pair (Val → State → LeakTrace → Option LeakTrace)) : Prop where
  /-- `first` passes `ctCheck` with `firstOut` -/
  firstOk : ctCheck c.scope r.cells false first = .ok firstOut
  /-- starting stores are related under `Rel` -/
  rel : Rel ⟨c.scope.labels, r.cells⟩ r.st.left r.st.right
  /-- all first-run visits of `first` are well-typed -/
  typed₁ : ∀ x ∈ visits c.ctx₁ first r.st.left.tick, Typed c.ctx₁ x
  /-- all second-run visits of `first` are well-typed -/
  typed₂ : ∀ x ∈ visits c.ctx₂ first r.st.right.tick, Typed c.ctx₂ x
  /-- all call sites inside `first` satisfy functional and CT noninterference -/
  calls : CallsCtOk c (Lower.callSites first)
  /-- first-run composed leakage yields `r.tr.left` -/
  lk₁ :
    thenLeak (first.eval c.ctx₁ r.st.left.tick) (first.leak c.lctx₁ r.st.left.tick) contp.left =
      some r.tr.left
  /-- second-run composed leakage yields `r.tr.right` -/
  lk₂ :
    thenLeak (first.eval c.ctx₂ r.st.right.tick) (first.leak c.lctx₂ r.st.right.tick) contp.right =
      some r.tr.right

/-- Two-stage sequential leakage composition evaluates `first` in lockstep, handles early exits
uniformly, and delegates both-normal continuations to `onNormal`. -/
private theorem leak_then {c : CtCtx} {first : Exp} {firstOut : Out}
    (assm : LockEnvAssumptions c.toLockCtx) (ihFirst : LeakLock c first) :
    ∀ {r : LeakRun} {contp : Pair (Val → State → LeakTrace → Option LeakTrace)},
      LeakThenPremises c first firstOut r contp →
        (∀ (vp : Pair Val) (sp' : Pair State) (l : LeakTrace),
          first.eval c.ctx₁ r.st.left.tick = some ⟨.normal vp.left, sp'.left⟩ →
            first.eval c.ctx₂ r.st.right.tick = some ⟨.normal vp.right, sp'.right⟩ →
            first.leak c.lctx₁ r.st.left.tick = some l →
            first.leak c.lctx₂ r.st.right.tick = some l →
            Rel ⟨c.scope.labels, r.cells⟩ sp'.left sp'.right →
            ValAgree firstOut.tree vp.left vp.right →
            contp.left vp.left sp'.left l = some r.tr.left →
            contp.right vp.right sp'.right l = some r.tr.right → r.tr.left = r.tr.right) →
        r.tr.left = r.tr.right := by
  intro r contp pre onNormal
  have lk₁ := pre.lk₁
  have lk₂ := pre.lk₂
  simp only [thenLeak] at lk₁ lk₂
  rcases h₁ : first.eval c.ctx₁ r.st.left.tick with _ | ⟨sig₁, st₁'⟩ <;>
    rcases h₂ : first.eval c.ctx₂ r.st.right.tick with _ | ⟨sig₂, st₂'⟩ <;>
    rcases hl₁ : first.leak c.lctx₁ r.st.left.tick with _ | l₁ <;>
    rcases hl₂ : first.leak c.lctx₂ r.st.right.tick with _ | l₂ <;>
    simp only [h₁, h₂, hl₁, hl₂] at lk₁ lk₂ <;>
    first
    | cases lk₁
    | cases lk₂
    | skip
  obtain rfl : l₁ = l₂ :=
    ihFirst ⟨r.cells, firstOut, r.st.tick, ⟨⟨sig₁, st₁'⟩, ⟨sig₂, st₂'⟩⟩, ⟨l₁, l₂⟩⟩
      ⟨pre.firstOk, pre.rel.tick, pre.typed₁, pre.typed₂, pre.calls, h₁, h₂, hl₁, hl₂⟩
  have lk :=
    lock (s :=
      ⟨c.toLockCtx, first, r.cells, firstOut, r.st.left.tick, r.st.right.tick, ⟨sig₁, st₁'⟩,
        ⟨sig₂, st₂'⟩⟩)
      (ctCheck_implies_check pre.firstOk) pre.rel.tick
      ⟨assm.envOk, assm.ext, assm.agree, pre.typed₁, pre.typed₂, pre.calls.1, h₁, h₂⟩
  have hag := lk.agree (ctCheck_exit_false c.scope r.cells first firstOut pre.firstOk)
  cases sig₁ <;> cases sig₂ <;> simp only [Agree] at hag
  · exact onNormal ⟨_, _⟩ ⟨st₁', st₂'⟩ l₁ h₁ h₂ hl₁ hl₂ lk.rel hag lk₁ lk₂
  all_goals
    simp only [Option.some.injEq] at lk₁ lk₂
    rw [← lk₁, ← lk₂]

/-- Let bindings accepted by `ctCheck` satisfy `LeakLock`. -/
private theorem letIn_leak_eq {c : CtCtx} (ok : LockEnvAssumptions c.toLockCtx) {ty : Ty}
    {bound body : Exp} (ihBound : LeakLock c bound) (ihBody : LeakLock c body) :
    LeakLock c (.letIn ty bound body) := by
  intro r prem
  have h := prem.checked
  simp only [ctCheck] at h
  split at h
  · rename_i hrb
    obtain ⟨cd, hlab, hbody⟩ := bind_eq_ok h
    exact letIn_ref_leak_eq ihBody prem (by rw [hrb, hlab]) hbody
  · obtain ⟨b, hb, hbody⟩ := bind_eq_ok h
    simp only [ctCheck_exit_false c.scope r.cells bound b hb, Bool.false_or] at hbody
    obtain ⟨o, ho, _⟩ := bind_eq_ok hbody
    obtain ⟨t', mono, ho'⟩ := retryBody_mono ho
    have toThen {ctx : LeakCtx} {st : State} {tr : LeakTrace}
      (hl : (Exp.letIn ty bound body).leak ctx st = some tr) :
      thenLeak (bound.eval ctx.ctx st.tick) (bound.leak ctx st.tick)
          (fun v s l => (body.leak ctx (s.push v)).map (l ++ ·)) =
        some tr := by
      simp only [Exp.leak, thenLeak] at hl ⊢
      revert hl
      rcases bound.eval ctx.ctx st.tick with _ | ⟨_, _⟩ <;> exact id
    refine
      leak_then ok ihBound (contp :=
        ⟨fun v st l => (body.leak c.lctx₁ (st.push v)).map (l ++ ·), fun v st l =>
          (body.leak c.lctx₂ (st.push v)).map (l ++ ·)⟩)
        ⟨hb, prem.rel, fun x hx => prem.typed₁ x (.tail _ (List.mem_append_left _ hx)), fun x hx =>
          prem.typed₂ x (.tail _ (List.mem_append_left _ hx)), prem.calls.left, toThen prem.lk₁,
          toThen prem.lk₂⟩
        fun vp sp' _ hb₁ hb₂ _ _ hrel hag lk₁ lk₂ => ?_
    have hbc := ctCheck_implies_check hb
    have free₁ :=
      (runMode (s :=
          ⟨.w64, c.oracle₁, ⟨c.scope, r.cells, none, false⟩, bound, b, r.st.left.tick,
            ⟨.normal vp.left, sp'.left⟩⟩)
          ok.envOk hbc prem.rel.holds₁.tick hb₁).free
    have free₂ :=
      (runMode (s :=
          ⟨.w64, c.oracle₂, ⟨c.scope, r.cells, none, false⟩, bound, b, r.st.right.tick,
            ⟨.normal vp.right, sp'.right⟩⟩)
          ok.envOk hbc prem.rel.holds₂.tick hb₂).free
    have ev₁ := prem.ev₁
    have ev₂ := prem.ev₂
    simp only [Exp.eval, hb₁, hb₂] at ev₁ ev₂
    obtain ⟨z₁, hz₁, _⟩ := Option.map_eq_some_iff.mp ev₁
    obtain ⟨z₂, hz₂, _⟩ := Option.map_eq_some_iff.mp ev₂
    exact
      map_leak_eq lk₁ lk₂ fun y₁ y₂ hy₁ hy₂ =>
        ihBody ⟨⟨t', false⟩ :: r.cells, o, sp'.push vp, ⟨z₁, z₂⟩, ⟨y₁, y₂⟩⟩
          ⟨ho',
            hrel.push_free (p := ⟨t', vp.left, vp.right⟩) ⟨free₁, free₂, mono vp.left vp.right hag⟩,
            visits_letBody prem.typed₁ hb₁ rfl, visits_letBody prem.typed₂ hb₂ rfl,
            prem.calls.right, hz₁, hz₂, hy₁, hy₂⟩

/-- Place assignments accepted by `ctCheck` satisfy `LeakLock`. -/
private theorem assign_leak_eq {c : CtCtx} (ok : LockEnvAssumptions c.toLockCtx) {p : Place}
    {rhs : Exp} (ihRhs : LeakLock c rhs) : LeakLock c (.assign p rhs) := by
  intro r prem
  have h := prem.checked
  simp only [ctCheck] at h
  obtain ⟨rOut, hr, h⟩ := bind_eq_ok h
  obtain ⟨l, hl, h⟩ := bind_eq_ok h
  obtain ⟨hidx, -⟩ := guard_ok h
  let cont := fun v (st : State) (tr : LeakTrace) =>
    match p.resolve .w64 st, p.leak .w64 st with
    | some path, some pl => (st.set path v).map fun _ => tr ++ pl
    | _, _ => none
  have toThen {ctx : LeakCtx} {st : State} {tr : LeakTrace} (hw : ctx.ctx.width = .w64)
    (hl : (Exp.assign p rhs).leak ctx st = some tr) :
    thenLeak (rhs.eval ctx.ctx st.tick) (rhs.leak ctx st.tick) cont = some tr := by
    simp only [Exp.leak, thenLeak, cont, hw] at hl ⊢
    revert hl
    rcases rhs.eval ctx.ctx st.tick with _ | ⟨_, _⟩ <;> exact id
  refine
    leak_then ok ihRhs (contp := ⟨cont, cont⟩)
      ⟨hr, prem.rel, fun x hx => prem.typed₁ x (.tail _ hx), fun x hx => prem.typed₂ x (.tail _ hx),
        prem.calls, toThen rfl prem.lk₁, toThen rfl prem.lk₂⟩
      fun _ sp' _ hf₁ _ _ _ hrel _ lk₁ lk₂ => ?_
  dsimp only [cont] at lk₁ lk₂
  rw [Place.leak_eq (width := .w64) hrel p l hl hidx] at lk₁
  cases hp₁ : p.resolve .w64 sp'.left <;> rw [hp₁] at lk₁ <;> try cases lk₁
  cases hp₂ : p.resolve .w64 sp'.right <;> rw [hp₂] at lk₂ <;> try cases lk₂
  cases hpl : p.leak .w64 sp'.right <;> rw [hpl] at lk₁ lk₂ <;> try cases lk₁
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
  obtain ⟨a, ha, h⟩ := bind_eq_ok h
  simp only [ctCheck_exit_false c.scope r.cells first a ha, Bool.false_or] at h
  obtain ⟨b, hb, _⟩ := bind_eq_ok h
  have toThen {ctx : LeakCtx} {st : State} {tr : LeakTrace}
    (hl : (Exp.seq first second).leak ctx st = some tr) :
    thenLeak (first.eval ctx.ctx st.tick) (first.leak ctx st.tick)
        (fun _ s l => (second.leak ctx s).map (l ++ ·)) =
      some tr := by
    simp only [Exp.leak, thenLeak] at hl ⊢
    revert hl
    rcases first.eval ctx.ctx st.tick with _ | ⟨_, _⟩ <;> exact id
  refine
    leak_then ok ihFirst (contp :=
      ⟨fun _ st l => (second.leak c.lctx₁ st).map (l ++ ·), fun _ st l =>
        (second.leak c.lctx₂ st).map (l ++ ·)⟩)
      ⟨ha, prem.rel, fun x hx => prem.typed₁ x (.tail _ (List.mem_append_left _ hx)), fun x hx =>
        prem.typed₂ x (.tail _ (List.mem_append_left _ hx)), prem.calls.left, toThen prem.lk₁,
        toThen prem.lk₂⟩
      fun _ sp' _ hf₁ hf₂ _ _ hrel _ lk₁ lk₂ => ?_
  have ev₁ := prem.ev₁
  have ev₂ := prem.ev₂
  simp only [Exp.eval, hf₁, hf₂] at ev₁ ev₂
  exact
    map_leak_eq lk₁ lk₂ fun ls₁ ls₂ hls₁ hls₂ =>
      ihSecond ⟨r.cells, b, sp', r.res, ⟨ls₁, ls₂⟩⟩
        ⟨hb, hrel, fun x hx => prem.typed₁ x (by simp [visits, hf₁, hx]), fun x hx =>
          prem.typed₂ x (by simp [visits, hf₂, hx]), prem.calls.right, ev₁, ev₂, hls₁, hls₂⟩

/-- Conditionals accepted by `ctCheck` satisfy `LeakLock`. -/
private theorem ite_leak_eq {c : CtCtx} {cond : Atom} {t e : Exp} (ihT : LeakLock c t)
    (ihE : LeakLock c e) : LeakLock c (.ite cond t e) := by
  intro r prem
  obtain ⟨lc, hlc, h⟩ := bind_eq_ok (by simpa only [ctCheck] using prem.checked)
  obtain ⟨hpub, h⟩ := guard_ok h
  obtain ⟨ot, hot, h⟩ := bind_eq_ok h
  obtain ⟨oe, hoe, _⟩ := bind_eq_ok h
  have hc_eq := prem.rel.atom_scalar (q := ⟨.w64, cond, lc⟩) (ty := .bool) ⟨hlc, hpub⟩
  have ev₁ := prem.ev₁
  have ev₂ := prem.ev₂
  have lk₁ := prem.lk₁
  have lk₂ := prem.lk₂
  simp only [Exp.eval, Exp.leak] at ev₁ ev₂ lk₁ lk₂
  rw [hc_eq] at ev₁ lk₁
  rcases hc : cond.evalScalar .w64 r.st.right.cells .bool with _ | v <;> rw [hc] at ev₁ ev₂ lk₁ lk₂
  · cases ev₁
  match v with
  | 0 =>
    exact
      map_leak_eq lk₁ lk₂ fun le₁ le₂ hle₁ hle₂ =>
        ihE ⟨r.cells, oe, r.st.tick, r.res, ⟨le₁, le₂⟩⟩
          ⟨hoe, prem.rel.tick, fun x hx => prem.typed₁ x (by simp [visits, hc_eq, hc, hx]),
            fun x hx => prem.typed₂ x (by simp [visits, hc, hx]), prem.calls.right, ev₁, ev₂, hle₁,
            hle₂⟩
  | 1 =>
    exact
      map_leak_eq lk₁ lk₂ fun lt₁ lt₂ hlt₁ hlt₂ =>
        ihT ⟨r.cells, ot, r.st.tick, r.res, ⟨lt₁, lt₂⟩⟩
          ⟨hot, prem.rel.tick, fun x hx => prem.typed₁ x (by simp [visits, hc_eq, hc, hx]),
            fun x hx => prem.typed₂ x (by simp [visits, hc, hx]), prem.calls.left, ev₁, ev₂, hlt₁,
            hlt₂⟩
  | _ + 2 => simp at ev₁

/-- Enum matches accepted by `ctCheck` satisfy `LeakLock`. -/
private theorem matchEnum_leak_eq {c : CtCtx} {p : Place} {arms : ExpList}
    (ihArms : ArmsLeakLock c arms) : LeakLock c (.matchEnum p arms) := by
  intro r prem
  obtain ⟨l, hl, h⟩ := bind_eq_ok (by simpa only [ctCheck] using prem.checked)
  obtain ⟨hpub, h⟩ := guard_ok h
  obtain ⟨htree, hidx⟩ := Bool.or_eq_false_iff.mp hpub
  obtain ⟨o, ho, _⟩ := bind_eq_ok h
  have hpeq := Place.leak_eq (width := .w64) prem.rel p l hl hidx
  have hres :=
    prem.rel.resolve_eq (pc := ⟨.w64, p, l⟩)
      ⟨hl, LabelTree.not_allSecret_of_not_isSecret htree, hidx⟩
  have ev₁ := prem.ev₁
  have ev₂ := prem.ev₂
  have lk₁ := prem.lk₁
  have lk₂ := prem.lk₂
  simp only [Exp.eval, Exp.leak] at ev₁ ev₂ lk₁ lk₂
  rcases hp₁ : p.resolve .w64 r.st.left with _ | path <;> rw [hp₁] at ev₁ lk₁ <;>
    try simp only [reduceCtorEq] at ev₁
  have hp₂ : p.resolve .w64 r.st.right = some path := by rw [← hres, hp₁]
  have hg := prem.rel.lies (q := ⟨.w64, p, l, path⟩) ⟨hl, hp₁⟩ htree
  rw [hp₂] at ev₂ lk₂
  rw [hpeq] at lk₁
  rcases hlp₂ : p.leak .w64 r.st.right with _ | lp₂ <;> simp only [hlp₂] at lk₂ <;>
    try simp only [reduceCtorEq] at lk₂
  simp only [hlp₂, hg] at ev₁ lk₁
  rcases hval : r.st.right.get path with _ | v <;> simp only [hval] at ev₁ <;>
    try simp only [reduceCtorEq] at ev₁
  cases v <;> try simp only [reduceCtorEq] at ev₁
  rename_i tag payload
  simp only [hval] at ev₂ lk₁ lk₂
  obtain ⟨y₁, hy₁, _⟩ := Option.map_eq_some_iff.mp ev₁
  obtain ⟨y₂, hy₂, _⟩ := Option.map_eq_some_iff.mp ev₂
  have free : refFree payload = true := by
    simpa [Borrow.NoAlias.pointsBelow] using
      prem.rel.holds₂.get_free (pr := ⟨path, l.tree, .enum tag payload⟩)
        (prem.rel.holds₂.resolve (q := ⟨.w64, p, l, path⟩) ⟨hl, hp₂⟩) hval
  exact
    map_leak_eq lk₁ lk₂ fun la₁ la₂ hla₁ hla₂ =>
      ihArms tag
        ⟨⟨.leaf false, false⟩ :: r.cells, o, r.st.tick.push ⟨payload, payload⟩, ⟨y₁, y₂⟩,
          ⟨la₁, la₂⟩⟩
        ⟨unbind_ok ho,
          prem.rel.tick.push_free (p := ⟨.leaf false, payload, payload⟩)
            ⟨free, free, ValAgree.refl _ _⟩,
          fun x hx => prem.typed₁ x (by simp [visits, hp₁, hg, hval, hx]), fun x hx =>
          prem.typed₂ x (by simp [visits, hp₂, hval, hx]), prem.calls, hy₁, hy₂, hla₁, hla₂⟩

/-- Switches accepted by `ctCheck` satisfy `LeakLock`. -/
private theorem switch_leak_eq {c : CtCtx} {sw : TypeSound.SwitchExpr}
    (ihArms : ArmsLeakLock c sw.arms) (ihDflt : LeakLock c sw.dflt) :
    LeakLock c (.switch sw.head.scrut sw.head.cases sw.arms sw.dflt) := by
  intro r prem
  obtain ⟨la, hla, h⟩ := bind_eq_ok (by simpa only [ctCheck] using prem.checked)
  obtain ⟨hpub, h⟩ := guard_ok h
  obtain ⟨oa, hoa, h⟩ := bind_eq_ok h
  obtain ⟨od, hod, _⟩ := bind_eq_ok h
  have ha_eq := prem.rel.atom_nat (q := ⟨.w64, sw.head.scrut, la⟩) ⟨hla, hpub⟩
  have ev₁ := prem.ev₁
  have ev₂ := prem.ev₂
  have lk₁ := prem.lk₁
  have lk₂ := prem.lk₂
  simp only [Exp.eval, Exp.leak] at ev₁ ev₂ lk₁ lk₂
  rw [ha_eq] at ev₁ lk₁
  rcases hn : sw.head.scrut.evalNat .w64 r.st.right.cells with _ | n <;> rw [hn] at ev₁ ev₂ lk₁ lk₂
  · cases ev₁
  rcases hfc : firstCase sw.head.cases n with _ | k <;> simp only [hfc] at ev₁ ev₂ lk₁ lk₂
  · exact
      map_leak_eq lk₁ lk₂ fun ld₁ ld₂ hld₁ hld₂ =>
        ihDflt ⟨r.cells, od, r.st.tick, r.res, ⟨ld₁, ld₂⟩⟩
          ⟨hod, prem.rel.tick, fun x hx => prem.typed₁ x (by simp [visits, ha_eq, hn, hfc, hx]),
            fun x hx => prem.typed₂ x (by simp [visits, hn, hfc, hx]), prem.calls.right, ev₁, ev₂,
            hld₁, hld₂⟩
  · exact
      map_leak_eq lk₁ lk₂ fun la₁ la₂ hla₁ hla₂ =>
        ihArms k ⟨r.cells, oa, r.st.tick, r.res, ⟨la₁, la₂⟩⟩
          ⟨hoa, prem.rel.tick, fun x hx => prem.typed₁ x (by simp [visits, ha_eq, hn, hfc, hx]),
            fun x hx => prem.typed₂ x (by simp [visits, hn, hfc, hx]), prem.calls.left, ev₁, ev₂,
            hla₁, hla₂⟩

/-- Loops accepted by `ctCheck` satisfy `LeakLock`. -/
private theorem loop_leak_eq {c : CtCtx} (ok : LockEnvAssumptions c.toLockCtx) {hd : LoopHead}
    {body : Exp} (ihBody : LeakLock c body) :
    LeakLock c (.loop hd.ty hd.lo hd.hi hd.limit body) := by
  intro r prem
  obtain ⟨llo, hllo, h⟩ := bind_eq_ok (by simpa only [ctCheck] using prem.checked)
  obtain ⟨lhi, hlhi, h⟩ := bind_eq_ok h
  obtain ⟨hpub, h⟩ := guard_ok h
  obtain ⟨hlo, hhi⟩ := Bool.or_eq_false_iff.mp hpub
  obtain ⟨o, ho, _⟩ := bind_eq_ok h
  have hlo_eq := prem.rel.atom_scalar (q := ⟨.w64, hd.lo, llo⟩) (ty := hd.ty) ⟨hllo, hlo⟩
  have hhi_eq := prem.rel.atom_scalar (q := ⟨.w64, hd.hi, lhi⟩) (ty := hd.ty) ⟨hlhi, hhi⟩
  have ev₁ := prem.ev₁
  have ev₂ := prem.ev₂
  have lk₁ := prem.lk₁
  have lk₂ := prem.lk₂
  simp only [Exp.eval, Exp.leak] at ev₁ ev₂ lk₁ lk₂
  rw [hlo_eq, hhi_eq] at ev₁ lk₁
  rcases hl : hd.lo.evalScalar .w64 r.st.right.cells hd.ty with _ | l <;>
    rcases hh : hd.hi.evalScalar .w64 r.st.right.cells hd.ty with _ | hi_v <;>
    rw [hl, hh] at ev₁ ev₂ lk₁ lk₂
  all_goals try cases ev₁
  by_cases hlim : hi_v - l ≤ hd.limit <;> simp only [hlim, ite_true, ite_false] at ev₁ ev₂ lk₁ lk₂
  · exact
      map_leak_eq lk₁ lk₂ fun lb₁ lb₂ hlb₁ hlb₂ =>
        iterateLeak_eq ok ihBody (count := hi_v - l) (counter := l) (r :=
          ⟨r.cells, o, r.st.tick, r.res, ⟨lb₁, lb₂⟩⟩)
          ⟨unbind_ok ho, prem.rel.tick, fun x hx =>
            prem.typed₁ x (by simp [visits, hlo_eq, hhi_eq, hl, hh, hlim, hx]), fun x hx =>
            prem.typed₂ x (by simp [visits, hl, hh, hlim, hx]), prem.calls, ev₁, ev₂, hlb₁, hlb₂⟩
  · cases ev₁

mutual
/-- Every two runs of a `ctCheck`-accepted term under related stores and agreeing oracles emit
identical leakage traces. -/
private theorem exp_leak_eq {c : CtCtx} (ok : LockEnvAssumptions c.toLockCtx) :
    (e : Exp) → LeakLock c e
  | .atom _ | .checked .. | .un .. | .mk .. | .ctor .. | .brk | .cont | .ret _ => fun _ p => by
    rw [const_exp_leak_nil rfl p.lk₁, const_exp_leak_nil rfl p.lk₂]
  | .bin op ty lhs rhs => bin_leak_eq op ty lhs rhs
  | .read p => place_query_leak_eq p false
  | .borrow .. | .borrow2 .. | .slice .. => fun _ p => by
    have h := p.checked
    simp [ctCheck, refuse] at h
  | .len p => place_query_leak_eq p true
  | .call (.fn _) _ _ => call_fn_leak_eq ok
  | .call (.externC sym) sig args => fun _ prem =>
    call_extern_leak_eq ok (hd := ⟨.externC sym, sig, args⟩) ⟨.cfn sym, rfl⟩ prem
  | .call (.syscall n) sig args => fun _ prem =>
    call_extern_leak_eq ok (hd := ⟨.syscall n, sig, args⟩) ⟨.syscall n, rfl⟩ prem
  | .letIn _ bound body => letIn_leak_eq ok (exp_leak_eq ok bound) (exp_leak_eq ok body)
  | .assign _ rhs => assign_leak_eq ok (exp_leak_eq ok rhs)
  | .seq first second => seq_leak_eq ok (exp_leak_eq ok first) (exp_leak_eq ok second)
  | .ite _ t e => ite_leak_eq (exp_leak_eq ok t) (exp_leak_eq ok e)
  | .matchEnum _ arms => matchEnum_leak_eq (expList_leakArm_eq ok arms)
  | .switch a cs arms dflt =>
    switch_leak_eq (sw := ⟨⟨a, cs⟩, arms, dflt⟩) (expList_leakArm_eq ok arms) (exp_leak_eq ok dflt)
  | .loop ty lo hi limit body => loop_leak_eq ok (hd := ⟨ty, lo, hi, limit⟩) (exp_leak_eq ok body)
/-- Every two runs of an arm list accepted by `ctCheckArms` emit identical leakage traces. -/
private theorem expList_leakArm_eq {c : CtCtx} (ok : LockEnvAssumptions c.toLockCtx) :
    (arms : ExpList) → ArmsLeakLock c arms
  | .nil, _, _, p => by
    have ev₁ := p.ev₁
    simp [ExpList.evalArm] at ev₁
  | .cons e _, 0, r, p => by
    obtain ⟨o, ho, _⟩ := bind_eq_ok (by simpa only [ctCheckArms] using p.checked)
    exact
      exp_leak_eq ok e ⟨r.cells, o, r.st, r.res, r.tr⟩
        ⟨ho, p.rel, p.typed₁, p.typed₂, p.calls.left, p.ev₁, p.ev₂, p.lk₁, p.lk₂⟩
  | .cons _ es, k + 1, r, p => by
    obtain ⟨_, _, h⟩ := bind_eq_ok (by simpa only [ctCheckArms] using p.checked)
    obtain ⟨os, hos, _⟩ := bind_eq_ok h
    exact
      expList_leakArm_eq ok es k ⟨r.cells, os, r.st, r.res, r.tr⟩
        ⟨hos, p.rel, p.typed₁, p.typed₂, p.calls.right, p.ev₁, p.ev₂, p.lk₁, p.lk₂⟩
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
    exp_leak_eq (c := ⟨⟨t.labels, t.own.resTree.at inst'⟩, t.env, t.fnLeak, o₁, o₂⟩)
      ⟨prem.envOk, externs_noninterfere .w64 t.labels, agree⟩ t.fn.body
      ⟨LabelCheck.entryCells t.fn.sig.params paramTrees, out, ⟨_, _⟩, ⟨o₁', o₂'⟩, ⟨tr₁, tr₂⟩⟩
      ⟨hbody, srel, fn_visits_typed tprem o₁ fit₁ he₁, fn_visits_typed tprem o₂ fit₂ he₂,
        ⟨fun sym sig m own' inst'' hown => prem.callees sym sig m own' hown inst'',
          fun sym sig m own' inst'' hown => prem.calleesLeak sym sig m own' hown inst''⟩,
        ho₁, ho₂, hlk₁, hlk₂⟩

end Millipede.CtSound

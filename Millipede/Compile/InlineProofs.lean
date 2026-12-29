module

public import Millipede.Compile.Inline
public import Millipede.Core.SemSteps
public import Millipede.Compile.BorrowSoundParts

/-!
# The inliner keeps the meaning of a function

`statement_of_call` proves `Inline.Statement` from a claim about single functions,
`Call.Statement`, which says that each substitute the inliner makes runs as the call it replaces,
from a state in which the call passes a reference for each reference parameter and values without
references. Every call in a run of a checked function does so when its arguments and its callees'
results hold no reference, by `Borrow.NoAlias.callArgs`. The proof
follows the run of the body through `inlineExp_eval`: every node but a substituted call runs as
before, from a state whose cells and world are the same, and a substituted call runs as the call.
Runs are compared by their signals, cells and world, because a substitute counts other steps than
the call it replaces, which `Core.Exp.eval_same` allows.

`tailValue_eval` says that a body whose `return`s are all in tail position runs as the body with
each `return` made a value, which is how a substitute ends normally where the callee returned.
-/

namespace Millipede.Inline

open Millipede.Core

/-! ## Tail returns -/

/-- A signal with `return` made a normal end. -/
@[expose]
public def unretSignal : Signal → Signal
  | .ret v => .normal v
  | signal => signal

/-- An outcome with `return` made a normal end. -/
@[expose]
public def unretOutcome (out : Core.Outcome) : Core.Outcome :=
  { out with signal := unretSignal out.signal }

/-- Iterating a loop body whose outcomes never return never returns. -/
private theorem iterate_unret {body : Nat → State → Option Core.Outcome}
    (noReturn : ∀ i st, (body i st).map unretOutcome = body i st) :
    ∀ (count counter : Nat) (st : State),
      (Exp.iterate body count counter st).map unretOutcome = Exp.iterate body count counter st
  | 0, _, _ => rfl
  | count + 1, counter, st => by
    simp only [Exp.iterate]
    have one := noReturn counter st
    cases found : body counter st with
    | none => rfl
    | some o =>
      rw [found] at one
      obtain ⟨signal, st'⟩ := o
      cases signal
      case ret v => simp [unretOutcome, unretSignal] at one
      all_goals
        first
        | rfl
        | exact iterate_unret noReturn count (counter + 1) st'

/-- Ending a scope keeps an outcome that never returns. -/
private theorem map_unret_pop {x : Option Core.Outcome} (h : x.map unretOutcome = x) :
    (x.map Outcome.pop).map unretOutcome = x.map Outcome.pop := by
  rw [Option.map_map, show unretOutcome ∘ Outcome.pop = Outcome.pop ∘ unretOutcome from rfl, ←
    Option.map_map, h]

private theorem unret_map {α : Type} {x : Option α} {f : α → Core.Outcome}
    (hf : ∀ a, unretOutcome (f a) = f a) : (x.map f).map unretOutcome = x.map f := by
  cases x with
  | none => rfl
  | some a => simp [hf a]

private theorem unret_leaf (ctx : Ctx) (e : Exp) (st : State)
    (h :
      (match e with
        | .ret _ | .letIn .. | .assign .. | .seq .. | .ite .. | .matchEnum .. | .switch .. |
          .loop .. => false
        | _ => true) =
        true) :
    (e.eval ctx st).map unretOutcome = e.eval ctx st := by
  cases e <;>
    first
    | ( cases h
        done)
    | ( simp only [Exp.eval]
        repeat' split
        all_goals
          first
          | rfl
          | exact unret_map (fun _ => rfl))

private theorem unret_ne_ret {o : Option Core.Outcome} {v : Val} {st' : State}
    (found : o = some ⟨.ret v, st'⟩) (h : o.map unretOutcome = o) : False := by
  subst found
  simp [unretOutcome, unretSignal] at h

private def stepOutcome (x : Option Core.Outcome) (k : Val → State → Option Core.Outcome) :
    Option Core.Outcome :=
  match x with
  | some ⟨.normal v, st'⟩ => k v st'
  | some ⟨sig, st'⟩ => some ⟨sig, st'⟩
  | none => none

private theorem unret_step {x : Option Core.Outcome} {k : Val → State → Option Core.Outcome}
    (hx : x.map unretOutcome = x)
    (hk : ∀ v st', x = some ⟨.normal v, st'⟩ → (k v st').map unretOutcome = k v st') :
    (stepOutcome x k).map unretOutcome = stepOutcome x k := by
  cases x with
  | none => rfl
  | some o =>
    rcases o with ⟨sig, st'⟩
    cases sig <;>
      first
      | rfl
      | exact absurd hx (unret_ne_ret rfl)
      | exact hk _ _ rfl

private theorem tail_step {x : Option Core.Outcome} {k k' : Val → State → Option Core.Outcome}
    (hx : x.map unretOutcome = x)
    (hk : ∀ v st', x = some ⟨.normal v, st'⟩ → k' v st' = (k v st').map unretOutcome) :
    stepOutcome x k' = (stepOutcome x k).map unretOutcome := by
  cases x with
  | none => rfl
  | some o =>
    rcases o with ⟨sig, _⟩
    cases sig <;>
      first
      | rfl
      | exact hx.symm
      | exact hk _ _ rfl

private theorem pop_unret (x : Option Core.Outcome) :
    (x.map unretOutcome).map Outcome.pop = (x.map Outcome.pop).map unretOutcome := by
  simp only [Option.map_map]
  rfl

mutual
/-- A term without `return` never returns. -/
public theorem noRet_eval (ctx : Ctx) :
    ∀ (e : Exp) (st : State), noRet e = true → (e.eval ctx st).map unretOutcome = e.eval ctx st
  | .ret _, _, h => by simp [noRet] at h
  | .letIn _ bound body, st, h => by
    simp only [noRet, Bool.and_eq_true] at h
    exact
      unret_step (noRet_eval ctx bound st.tick h.1) fun _ _ _ =>
        map_unret_pop (noRet_eval ctx body _ h.2)
  | .assign p rhs, st, h => by
    simp only [noRet] at h
    refine unret_step (noRet_eval ctx rhs st.tick h) fun _ st' _ => ?_
    cases p.resolve ctx.width st' with
    | none => rfl
    | some _ => exact unret_map (fun _ => rfl)
  | .seq a b, st, h => by
    simp only [noRet, Bool.and_eq_true] at h
    exact unret_step (noRet_eval ctx a st.tick h.1) fun _ st' _ => noRet_eval ctx b st' h.2
  | .ite c a b, st, h => by
    simp only [noRet, Bool.and_eq_true] at h
    simp only [Exp.eval]
    split <;>
      first
      | exact noRet_eval ctx a _ h.1
      | exact noRet_eval ctx b _ h.2
      | rfl
  | .matchEnum p arms, st, h => by
    simp only [noRet] at h
    simp only [Exp.eval]
    split <;>
      first
      |
        (split <;>
            first
            | exact map_unret_pop (armsNoRet_eval ctx arms _ _ h)
            | rfl)
      | rfl
  | .switch a cases arms dflt, st, h => by
    simp only [noRet, Bool.and_eq_true] at h
    simp only [Exp.eval]
    split <;>
      first
      |
        (split <;>
            first
            | exact armsNoRet_eval ctx arms _ _ h.1
            | exact noRet_eval ctx dflt _ h.2)
      | rfl
  | .loop ty lo hi limit body, st, h => by
    simp only [noRet] at h
    simp only [Exp.eval]
    split <;>
      first
      |
        (split <;>
            first
            | exact iterate_unret (fun i s => map_unret_pop (noRet_eval ctx body _ h)) _ _ _
            | rfl)
      | rfl
  | .atom _, st, _ | .bin .., st, _ | .checked .., st, _ | .un .., st, _ | .read _, st, _ |
    .borrow .., st, _ | .borrow2 .., st, _ | .slice .., st, _ | .len _, st, _ | .mk .., st, _ |
    .ctor .., st, _ | .call .., st, _ | .brk, st, _ | .cont, st, _ => unret_leaf ctx _ st rfl
/-- Arms without `return` never return. -/
private theorem armsNoRet_eval (ctx : Ctx) :
    ∀ (arms : ExpList) (k : Nat) (st : State),
      armsNoRet arms = true → (arms.evalArm ctx k st).map unretOutcome = arms.evalArm ctx k st
  | .nil, _, _, _ => rfl
  | .cons arm rest, k, st, h => by
    simp only [armsNoRet, Bool.and_eq_true] at h
    cases k with
    | zero => exact noRet_eval ctx arm st h.1
    | succ k => exact armsNoRet_eval ctx rest k st h.2
end

/-- A `guard` that passes holds. -/
public theorem guard_some {p : Prop} [Decidable p] {u : Unit}
    (h : (guard p : Option Unit) = some u) : p := by
  unfold guard at h
  split at h
  · assumption
  · cases h

private theorem tail_guard_bind {p : Prop} [Decidable p] {α : Type} {f : Unit → Option α} {y : α}
    (h : ((guard p : Option Unit) >>= f) = some y) : p ∧ f () = some y := by
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, hp, hy⟩ := h
  exact ⟨guard_some hp, hy⟩

private theorem tail_guard_self {e e' : Exp} {p : Bool}
    (h :
      (do
          guard (p = true)
          pure e) =
        some e') :
    p = true ∧ e = e' := by
  obtain ⟨hp, eq⟩ := tail_guard_bind h
  exact ⟨hp, Option.some.inj eq⟩

private theorem option_bind_pure {α β : Type} {x : Option α} {f : α → β} {y : β}
    (h : (x >>= fun a => pure (f a)) = some y) : ∃ a, x = some a ∧ f a = y := by
  simpa only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] using h

/-- Evidence from a successful two-step `Option` bind followed by `pure`. This is proof-only
evidence. -/
private structure OptionBind2 {α β γ : Type} (x : Option α) (y : Option β) (f : α → β → γ) (z : γ)
    (a : α) (b : β) : Prop where
  /-- the first option produces `a` -/
  fst : x = some a
  /-- the second option produces `b` -/
  snd : y = some b
  /-- combining `a` and `b` yields `z` -/
  eq : f a b = z

/-- A two-step `Option` bind followed by `pure` succeeds only when both operands succeed. -/
private theorem option_bind2_pure {α β γ : Type} {x : Option α} {y : Option β} {f : α → β → γ}
    {z : γ} (h : (x >>= fun a => y >>= fun b => pure (f a b)) = some z) :
    ∃ a b, OptionBind2 x y f z a b := by
  cases hx : x with
  | none => simp [hx] at h
  | some a =>
    cases hy : y with
    | none => simp [hx, hy] at h
    | some
      b =>
      simp only [hx, hy, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
        Option.some.injEq] at h
      exact ⟨a, b, rfl, rfl, h⟩

mutual
/-- A term with its tail `return`s made values runs as the term, ending normally where the
term returned. The parts of the term that are not in tail position have no `return`, so they
run as before by `noRet_eval`. -/
public theorem tailValue_eval (ctx : Ctx) :
    ∀ (e e' : Exp) (st : State),
      tailValue e = some e' → e'.eval ctx st = (e.eval ctx st).map unretOutcome
  | .ret a, e', st, h => by
    simp only [tailValue, Option.some.injEq] at h
    subst h
    simp only [Exp.eval, Option.map_map]
    rfl
  | .letIn ty bound body, e', st, h => by
    obtain ⟨plain, tail⟩ := tail_guard_bind (by simpa only [tailValue] using h)
    obtain ⟨body', tail', rfl⟩ := option_bind_pure tail
    exact
      tail_step (noRet_eval ctx bound st.tick plain) fun _ _ _ => by
        rw [tailValue_eval ctx body body' _ tail', pop_unret]
  | .seq a b, e', st, h => by
    obtain ⟨plain, tail⟩ := tail_guard_bind (by simpa only [tailValue] using h)
    obtain ⟨b', tail', rfl⟩ := option_bind_pure tail
    exact tail_step (noRet_eval ctx a st.tick plain) fun _ _ _ => tailValue_eval ctx b b' _ tail'
  | .ite c a b, e', st, h => by
    obtain ⟨a', b', inv⟩ := option_bind2_pure (by simpa only [tailValue] using h)
    rw [← inv.eq]
    simp only [Exp.eval]
    split
    · exact tailValue_eval ctx a a' _ inv.fst
    · exact tailValue_eval ctx b b' _ inv.snd
    · rfl
  | .matchEnum p arms, e', st, h => by
    obtain ⟨arms', tail, rfl⟩ := option_bind_pure (by simpa only [tailValue] using h)
    simp only [Exp.eval]
    split
    · split
      · simp only [tailArms_eval ctx arms arms' _ _ tail, Option.map_map]
        rfl
      · rfl
    · rfl
  | .switch a cases arms dflt, e', st, h => by
    obtain ⟨arms', dflt', inv⟩ := option_bind2_pure (by simpa only [tailValue] using h)
    rw [← inv.eq]
    simp only [Exp.eval]
    split
    · split
      · exact tailArms_eval ctx arms arms' _ _ inv.fst
      · exact tailValue_eval ctx dflt dflt' _ inv.snd
    · rfl
  | .assign p rhs, e', st, h => by
    obtain ⟨plain, rfl⟩ := tail_guard_self (by simpa only [tailValue] using h)
    exact (noRet_eval ctx (.assign p rhs) st plain).symm
  | .loop ty lo hi limit body, e', st, h => by
    obtain ⟨plain, rfl⟩ := tail_guard_self (by simpa only [tailValue] using h)
    exact (noRet_eval ctx (.loop ty lo hi limit body) st plain).symm
  | .atom _, e', st, h | .bin .., e', st, h | .checked .., e', st, h | .un .., e', st, h | .read _,
    e', st, h | .borrow .., e', st, h | .borrow2 .., e', st, h | .slice .., e', st, h | .len _, e',
    st, h | .mk .., e', st, h | .ctor .., e', st, h | .call .., e', st, h | .brk, e', st, h | .cont,
    e', st, h => by
    simp only [tailValue, Option.some.injEq] at h
    subst h
    exact (noRet_eval ctx _ st rfl).symm
/-- Arms with their tail `return`s made values run as the arms, as `tailValue_eval` says. -/
private theorem tailArms_eval (ctx : Ctx) :
    ∀ (arms arms' : ExpList) (k : Nat) (st : State),
      tailArms arms = some arms' → arms'.evalArm ctx k st = (arms.evalArm ctx k st).map unretOutcome
  | .nil, arms', k, st, h => by
    simp only [tailArms, Option.some.injEq] at h
    subst h
    rfl
  | .cons arm rest, arms', k, st, h => by
    obtain ⟨arm', rest', inv⟩ := option_bind2_pure (by simpa only [tailArms] using h)
    rw [← inv.eq]
    cases k with
    | zero => exact tailValue_eval ctx arm arm' st inv.fst
    | succ k => exact tailArms_eval ctx rest rest' k st inv.snd
end

/-! ## Runs of the inlined term -/

open Borrow.NoAlias (Visit visits visitArm visitIterate)

/-- A call passes what a substitute reads: a reference for each reference parameter, a slice for
each slice parameter, and values without references. This is a `Prop`. -/
@[expose]
public def ArgsPassed (width : Width) (st : State) (sig : Sig) (args : List Atom) : Prop :=
  ∀ vals,
    args.mapM (Atom.eval width st.cells) = some vals →
      (∀ (i : Nat) (exclusive : Bool) (target : Ty) (v : Val),
          sig.params[i]? = some (.ref exclusive target) →
            vals[i]? = some v → ∃ path, v = .ref path) ∧
        (∀ (i : Nat) (exclusive : Bool) (target : Ty) (v : Val),
          sig.params[i]? = some (.slice exclusive target) →
            vals[i]? = some v → ∃ array start len, v = .slice array start len) ∧
        ∀ passed,
          st.passArgs sig.params vals = some passed → ∀ v ∈ passed, Borrow.NoAlias.refFree v = true

/-- A visit that is a call passes what a substitute reads. This is a `Prop`. -/
@[expose]
public def passesArgs (width : Width) (visit : Visit) : Prop :=
  match visit.exp with
  | .call _ sig args => ArgsPassed width visit.state sig args
  | _ => True

/-- The parameters fixed across one inlining pass: the Core context, the recursive transform
applied to each inlined callee body, and the list of inlinable functions. This is data. -/
private structure StepCtx where
  /-- the Core evaluation context -/
  ctx : Ctx
  /-- the transform applied to each substituted callee's body -/
  step : Exp → Exp
  /-- the functions eligible for inlining -/
  inlinable : List Fn

/-- Each substitute the inliner makes for a call of `sym`, transforming the callee's tail-valued
body with `stepCtx.step`, runs as the call does from a state in which the call passes what the
substitute reads, to the same signal, cells and world. This is a `Prop`. -/
private def CallSim (stepCtx : StepCtx) (sym : String) : Prop :=
  ∀ (sig : Sig) (args : List Atom) (e : Exp),
    substituteWith stepCtx.step stepCtx.inlinable sym sig args = some e →
      ∀ (st : State) (out : Core.Outcome),
        ArgsPassed stepCtx.ctx.width st sig args →
          (Exp.call (.fn sym) sig args).eval stepCtx.ctx st = some out →
          ∃ out', e.eval stepCtx.ctx st = some out' ∧ out.Same out'

/-- What a run gives the inliner, for the symbols `syms` its term calls and the visits `run` of
its run: each substitute for a call of those symbols runs as the call, and each call passes what
a substitute reads. This is proof-only evidence. -/
private structure Sound (stepCtx : StepCtx) (syms : List String) (run : List Visit) : Prop where
  /-- each substitute for a call of the symbols runs as the call -/
  calls : ∀ sym ∈ syms, CallSim stepCtx sym
  /-- each call of the run passes what a substitute reads -/
  args : ∀ visit ∈ run, passesArgs stepCtx.ctx.width visit

private theorem sameTick {a b : State} (same : a.Same b) : a.tick.Same b.tick :=
  same

public theorem samePush {a b : State} (same : a.Same b) (v : Val) : (a.push v).Same (b.push v) :=
  ⟨by simp [State.push, same.1], same.2⟩

public theorem samePop {a b : Core.Outcome} (same : a.Same b) : a.pop.Same b.pop :=
  ⟨same.1, by simp [Outcome.pop, State.pop, same.2.1], same.2.2⟩

/-- States with the same cells resolve every place alike. -/
private theorem resolve_same {width : Width} {a b : State} (same : a.Same b) (p : Place) :
    p.resolve width b = p.resolve width a := by
  rw [State.eq_addSteps a, State.eq_addSteps b, Place.resolve_addSteps, Place.resolve_addSteps]
  cases a
  cases b
  simp only [State.Same] at same
  simp [same.1, same.2]

/-- States with the same cells and world set a place alike. -/
private theorem set_same {a b : State} (same : a.Same b) (path : Path) (v : Val) :
    ∀ a', a.set path v = some a' → ∃ b', b.set path v = some b' ∧ a'.Same b' := by
  intro a' written
  rw [State.eq_addSteps a, State.addSteps_set] at written
  rw [State.eq_addSteps b, State.addSteps_set]
  have reset : ({ a with steps := 0 } : State) = { b with steps := 0 } := by
    cases a
    cases b
    simp only [State.Same] at same
    simp [same.1, same.2]
  rw [reset] at written
  cases found : ({ b with steps := 0 } : State).set path v with
  | none =>
    rw [found] at written
    cases written
  | some s =>
    rw [found] at written
    obtain rfl := Option.some.inj written
    exact ⟨_, rfl, rfl, rfl⟩

/-- Iterating loop bodies that run alike from states that differ only in their counts runs
alike, when each iteration's visits satisfy what the bodies assume. -/
private theorem iterate_same {small large : Nat → State → Option Core.Outcome}
    {visitBody : Nat → State → List Visit} {good : Visit → Prop}
    (alike :
      ∀ i st out,
        (∀ visit ∈ visitBody i st, good visit) →
          small i st = some out →
          ∀ st', st.Same st' → ∃ out', large i st' = some out' ∧ out.Same out') :
    ∀ (count counter : Nat) (st : State) (out : Core.Outcome),
      (∀ visit ∈ visitIterate visitBody small count counter st, good visit) →
        Exp.iterate small count counter st = some out →
        ∀ st', st.Same st' → ∃ out', Exp.iterate large count counter st' = some out' ∧ out.Same out'
  | 0, _, st, out, _, h, st', same => by
    simp only [Exp.iterate, Option.some.injEq] at h ⊢
    subst h
    exact ⟨_, rfl, rfl, same⟩
  | count + 1, counter, st, out, goodAll, h, st', same => by
    simp only [visitIterate, List.mem_append] at goodAll
    simp only [Exp.iterate] at h ⊢
    cases found : small counter st with
    | none => simp [found] at h
    | some o =>
      rw [found] at h
      obtain ⟨o', ran, sameO⟩ := alike _ _ _ (fun _ m => goodAll _ (.inl m)) found st' same
      rw [ran]
      rcases o with ⟨sig, s⟩
      rcases o' with ⟨sig', s'⟩
      obtain ⟨rfl, sameS⟩ := sameO
      cases sig with
      | normal _
      | cont =>
        exact
          iterate_same alike count (counter + 1) s out
            (fun _ m =>
              goodAll _
                (.inr
                  (by
                    rw [found]
                    exact m)))
            h s' sameS
      | brk
      | ret _ =>
        cases h
        exact ⟨_, rfl, rfl, sameS⟩

private theorem Sound.sub {stepCtx : StepCtx} {syms syms' : List String} {run run' : List Visit}
    (sound : Sound stepCtx syms run) (hSyms : ∀ sym ∈ syms', sym ∈ syms)
    (hRun : ∀ v ∈ run', v ∈ run) : Sound stepCtx syms' run' :=
  ⟨fun sym m => sound.calls sym (hSyms sym m), fun v m => sound.args v (hRun v m)⟩

private theorem inlineExp_step {x x' : Option Core.Outcome}
    {k k' : Val → State → Option Core.Outcome} {out : Core.Outcome}
    (hx : ∀ o, x = some o → ∃ o', x' = some o' ∧ o.Same o') (h : stepOutcome x k = some out)
    (hk :
      ∀ v s s',
        x = some ⟨.normal v, s⟩ →
          s.Same s' → k v s = some out → ∃ out', k' v s' = some out' ∧ out.Same out') :
    ∃ out', stepOutcome x' k' = some out' ∧ out.Same out' := by
  cases x with
  | none => cases h
  | some o =>
    obtain ⟨o', ran, sameO⟩ := hx o rfl
    rcases o with ⟨sig, s⟩
    rcases o' with ⟨sig', s'⟩
    obtain ⟨rfl, sameS⟩ := sameO
    dsimp only [stepOutcome]
    rw [ran]
    cases sig
    case normal v => exact hk v s s' rfl sameS h
    all_goals
      cases h
      exact ⟨_, rfl, rfl, sameS⟩

/-- State and outcome data shared by one case of `inlineExpStep_eval`. This is data. -/
private structure StepGoal where
  /-- the inlining pass context -/
  stepCtx : StepCtx
  /-- the source state before evaluating the term -/
  st : State
  /-- the matching state before evaluating the inlined term -/
  st' : State
  /-- the outcome produced by the source term -/
  out : Core.Outcome

/-- Same-state, soundness, and evaluation hypotheses for `e` at a `StepGoal`. This is proof-only
evidence. -/
private structure StepPrem (goal : StepGoal) (e : Exp) : Prop where
  /-- the two starting states share cells and world -/
  same : goal.st.Same goal.st'
  /-- `e` is sound under `goal.stepCtx` -/
  sound : Sound goal.stepCtx e.callees (visits goal.stepCtx.ctx e goal.st)
  /-- `e` evaluates from `goal.st` to `goal.out` -/
  eval : e.eval goal.stepCtx.ctx goal.st = some goal.out

/-- One inlining pass preserves assignment evaluation when it preserves the right-hand side. -/
private theorem inlineExpStep_assign {goal : StepGoal} {p : Place} {rhs : Exp}
    (prem : StepPrem goal (.assign p rhs))
    (hRhs :
      Sound goal.stepCtx rhs.callees (visits goal.stepCtx.ctx rhs goal.st.tick) →
        ∀ o,
          rhs.eval goal.stepCtx.ctx goal.st.tick = some o →
            ∃ o',
              (inlineExpStep goal.stepCtx.step goal.stepCtx.inlinable rhs).eval goal.stepCtx.ctx
                    goal.st'.tick =
                  some o' ∧
                o.Same o') :
    ∃ out',
      (inlineExpStep goal.stepCtx.step goal.stepCtx.inlinable (.assign p rhs)).eval goal.stepCtx.ctx
            goal.st' =
          some out' ∧
        goal.out.Same out' := by
  have h := prem.eval
  simp only [Exp.eval, inlineExpStep] at h ⊢
  refine
    inlineExp_step (hRhs (prem.sound.sub (fun _ m => m) (fun _ m => by simp [visits, m]))) h
      fun v s s' _ sameS h => ?_
  rw [resolve_same sameS]
  cases res : p.resolve goal.stepCtx.ctx.width s with
  | none => simp [res] at h
  | some path =>
    simp only [res, Option.map_eq_some_iff] at h ⊢
    obtain ⟨s2, written, hEq⟩ := h
    obtain ⟨s2', written', same2⟩ := set_same sameS path v s2 written
    rw [← hEq]
    exact ⟨_, ⟨s2', written', rfl⟩, rfl, same2⟩

/-- One inlining pass preserves enum-match evaluation when it preserves the matched arm. -/
private theorem inlineExpStep_matchEnum {goal : StepGoal} {scrut : Place} {arms : ExpList}
    (prem : StepPrem goal (.matchEnum scrut arms))
    (hArms :
      ∀ path tag payload o,
        Sound goal.stepCtx arms.callees
            (visitArm goal.stepCtx.ctx arms tag (goal.st.tick.push payload)) →
          scrut.resolve goal.stepCtx.ctx.width goal.st = some path →
          goal.st.get path = some (.enum tag payload) →
          arms.evalArm goal.stepCtx.ctx tag (goal.st.tick.push payload) = some o →
          ∃ o',
            (inlineArmsStep goal.stepCtx.step goal.stepCtx.inlinable arms).evalArm goal.stepCtx.ctx
                  tag (goal.st'.tick.push payload) =
                some o' ∧
              o.Same o') :
    ∃ out',
      (inlineExpStep goal.stepCtx.step goal.stepCtx.inlinable (.matchEnum scrut arms)).eval
            goal.stepCtx.ctx goal.st' =
          some out' ∧
        goal.out.Same out' := by
  have h := prem.eval
  simp only [Exp.eval, inlineExpStep, resolve_same prem.same] at h ⊢
  split at h
  · rename_i path resolved
    rw [show goal.st'.get path = goal.st.get path by
        simp only [State.get, State.cellAt, prem.same.1]]
    split at h
    · rename_i tag payload got
      obtain ⟨o, ran, hEq⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨o', ran', sameO⟩ :=
        hArms path tag payload o
          (prem.sound.sub (fun _ m => m) (fun _ m => by simp [visits, resolved, got, m])) resolved
          got ran
      rw [← hEq]
      exact ⟨o'.pop, by simp only [ran', Option.map_some], samePop sameO⟩
    · cases h
  · cases h

/-- One inlining pass preserves `let` evaluation when it preserves both the bound term and body. -/
private theorem inlineExpStep_letIn {goal : StepGoal} {ty : Ty} {bound body : Exp}
    (prem : StepPrem goal (.letIn ty bound body))
    (hBound :
      Sound goal.stepCtx bound.callees (visits goal.stepCtx.ctx bound goal.st.tick) →
        ∀ o,
          bound.eval goal.stepCtx.ctx goal.st.tick = some o →
            ∃ o',
              (inlineExpStep goal.stepCtx.step goal.stepCtx.inlinable bound).eval goal.stepCtx.ctx
                    goal.st'.tick =
                  some o' ∧
                o.Same o')
    (hBody :
      ∀ (v : Val) (s s' : State) (o2 : Core.Outcome),
        Sound goal.stepCtx body.callees (visits goal.stepCtx.ctx body (s.push v)) →
          s.Same s' →
          body.eval goal.stepCtx.ctx (s.push v) = some o2 →
          ∃ o2',
            (inlineExpStep goal.stepCtx.step goal.stepCtx.inlinable body).eval goal.stepCtx.ctx
                  (s'.push v) =
                some o2' ∧
              o2.Same o2') :
    ∃ out',
      (inlineExpStep goal.stepCtx.step goal.stepCtx.inlinable (.letIn ty bound body)).eval
            goal.stepCtx.ctx goal.st' =
          some out' ∧
        goal.out.Same out' := by
  have h := prem.eval
  simp only [Exp.eval, inlineExpStep] at h ⊢
  refine
    inlineExp_step
      (hBound
        (prem.sound.sub (fun _ m => by simp [Exp.callees, m]) (fun _ m => by simp [visits, m])))
      h fun v s s' found sameS h => ?_
  obtain ⟨o2, ran2, hEq⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨o2', ran2', same2⟩ :=
    hBody v s s' o2
      (prem.sound.sub (fun _ m => by simp [Exp.callees, m]) (fun _ m => by simp [visits, found, m]))
      sameS ran2
  rw [← hEq]
  exact ⟨o2'.pop, by simp only [ran2', Option.map_some], samePop same2⟩

/-- One inlining pass preserves direct function calls by applying the callee's `CallSim`
hypothesis when substituted and `Exp.eval_same` otherwise. -/
private theorem inlineExpStep_call {goal : StepGoal} {sym : String} {sig : Sig} {args : List Atom}
    (prem : StepPrem goal (.call (.fn sym) sig args)) :
    ∃ out',
      (inlineExpStep goal.stepCtx.step goal.stepCtx.inlinable (.call (.fn sym) sig args)).eval
            goal.stepCtx.ctx goal.st' =
          some out' ∧
        goal.out.Same out' := by
  simp only [inlineExpStep]
  cases found : substituteWith goal.stepCtx.step goal.stepCtx.inlinable sym sig args with
  | none => exact Exp.eval_same prem.same prem.eval
  | some
    e =>
    have refs : ArgsPassed goal.stepCtx.ctx.width goal.st sig args := by
      simpa [passesArgs] using
        prem.sound.args ⟨.call (.fn sym) sig args, goal.st⟩ (by simp [visits])
    obtain ⟨out', ran, sameO⟩ :=
      prem.sound.calls sym (by simp [Exp.callees]) sig args e found goal.st goal.out refs prem.eval
    obtain ⟨out'', ran', sameO'⟩ := Exp.eval_same prem.same ran
    exact ⟨out'', ran', sameO.trans sameO'⟩

/-- One inlining pass preserves conditional evaluation when it preserves both branches. -/
private theorem inlineExpStep_ite {goal : StepGoal} {cond : Atom} {thenBr elseBr : Exp}
    (prem : StepPrem goal (.ite cond thenBr elseBr))
    (hTrue :
      Sound goal.stepCtx thenBr.callees (visits goal.stepCtx.ctx thenBr goal.st.tick) →
        thenBr.eval goal.stepCtx.ctx goal.st.tick = some goal.out →
        ∃ out',
          (inlineExpStep goal.stepCtx.step goal.stepCtx.inlinable thenBr).eval goal.stepCtx.ctx
                goal.st'.tick =
              some out' ∧
            goal.out.Same out')
    (hFalse :
      Sound goal.stepCtx elseBr.callees (visits goal.stepCtx.ctx elseBr goal.st.tick) →
        elseBr.eval goal.stepCtx.ctx goal.st.tick = some goal.out →
        ∃ out',
          (inlineExpStep goal.stepCtx.step goal.stepCtx.inlinable elseBr).eval goal.stepCtx.ctx
                goal.st'.tick =
              some out' ∧
            goal.out.Same out') :
    ∃ out',
      (inlineExpStep goal.stepCtx.step goal.stepCtx.inlinable (.ite cond thenBr elseBr)).eval
            goal.stepCtx.ctx goal.st' =
          some out' ∧
        goal.out.Same out' := by
  have h := prem.eval
  simp only [Exp.eval, inlineExpStep, ← prem.same.1] at h ⊢
  split at h <;> try cases h
  · exact
      hTrue (prem.sound.sub (fun _ m => by simp [Exp.callees, m]) (fun _ m => by simp [visits, *]))
        h
  · exact
      hFalse (prem.sound.sub (fun _ m => by simp [Exp.callees, m]) (fun _ m => by simp [visits, *]))
        h

/-- One inlining pass preserves sequential composition when it preserves both subterms. -/
private theorem inlineExpStep_seq {goal : StepGoal} {first second : Exp}
    (prem : StepPrem goal (.seq first second))
    (hFirst :
      Sound goal.stepCtx first.callees (visits goal.stepCtx.ctx first goal.st.tick) →
        ∀ o,
          first.eval goal.stepCtx.ctx goal.st.tick = some o →
            ∃ o',
              (inlineExpStep goal.stepCtx.step goal.stepCtx.inlinable first).eval goal.stepCtx.ctx
                    goal.st'.tick =
                  some o' ∧
                o.Same o')
    (hSecond :
      ∀ (s s' : State),
        Sound goal.stepCtx second.callees (visits goal.stepCtx.ctx second s) →
          s.Same s' →
          second.eval goal.stepCtx.ctx s = some goal.out →
          ∃ out',
            (inlineExpStep goal.stepCtx.step goal.stepCtx.inlinable second).eval goal.stepCtx.ctx
                  s' =
                some out' ∧
              goal.out.Same out') :
    ∃ out',
      (inlineExpStep goal.stepCtx.step goal.stepCtx.inlinable (.seq first second)).eval
            goal.stepCtx.ctx goal.st' =
          some out' ∧
        goal.out.Same out' := by
  have h := prem.eval
  simp only [Exp.eval, inlineExpStep] at h ⊢
  exact
    inlineExp_step
      (hFirst
        (prem.sound.sub (fun _ m => by simp [Exp.callees, m]) (fun _ m => by simp [visits, m])))
      h fun _ s s' found sameS h =>
      hSecond s s'
        (prem.sound.sub (fun _ m => by simp [Exp.callees, m])
          (fun _ m => by simp [visits, found, m]))
        sameS h

/-- Iterating an inlined loop body runs alike when each iteration of the body does. -/
private theorem iterate_same_loop {stepCtx : StepCtx} {ty : Scalar} {body : Exp}
    (hBody :
      ∀ (i : Nat) (s : State) (o : Core.Outcome),
        (∀ visit ∈ visits stepCtx.ctx body (s.push (.scalar ty i)),
            passesArgs stepCtx.ctx.width visit) →
          body.eval stepCtx.ctx (s.push (.scalar ty i)) = some o →
          ∀ s',
            s.Same s' →
              ∃ o',
                (inlineExpStep stepCtx.step stepCtx.inlinable body).eval stepCtx.ctx
                      (s'.push (.scalar ty i)) =
                    some o' ∧
                  o.Same o') :
    ∀ (count counter : Nat) (st : State) (out : Core.Outcome),
      (∀
          visit ∈
            visitIterate (fun i s => visits stepCtx.ctx body (s.push (.scalar ty i)))
              (fun i s => (body.eval stepCtx.ctx (s.push (.scalar ty i))).map Outcome.pop) count
              counter st,
          passesArgs stepCtx.ctx.width visit) →
        Exp.iterate (fun i s => (body.eval stepCtx.ctx (s.push (.scalar ty i))).map Outcome.pop)
            count counter st =
          some out →
        ∀ st',
          st.Same st' →
            ∃ out',
              Exp.iterate
                    (fun i s =>
                      ((inlineExpStep stepCtx.step stepCtx.inlinable body).eval stepCtx.ctx
                            (s.push (.scalar ty i))).map
                        Outcome.pop)
                    count counter st' =
                  some out' ∧
                out.Same out' :=
  iterate_same fun i st out goodBody ran st' same => by
    obtain ⟨o', ranB, rfl⟩ := Option.map_eq_some_iff.mp ran
    obtain ⟨o'', ran', sameO⟩ := hBody i st o' goodBody ranB st' same
    exact ⟨o''.pop, by simp only [ran', Option.map_some], samePop sameO⟩

mutual
/-- One inlining pass preserves term meaning. A term whose calls pass valid arguments and
whose substituted calls run as their substitutes runs after `inlineExpStep` from any state with
the same cells and world to an outcome with the same signal, cells and world. -/
private theorem inlineExpStep_eval (stepCtx : StepCtx) :
    ∀ (e : Exp) (st : State) (out : Core.Outcome),
      Sound stepCtx e.callees (visits stepCtx.ctx e st) →
        e.eval stepCtx.ctx st = some out →
        ∀ st',
          st.Same st' →
            ∃ out',
              (inlineExpStep stepCtx.step stepCtx.inlinable e).eval stepCtx.ctx st' = some out' ∧
                out.Same out'
  | .call (.fn sym) sig args, st, out, sound, h, st', same =>
    inlineExpStep_call (goal := ⟨stepCtx, st, st', out⟩) ⟨same, sound, h⟩
  | .letIn ty bound body, st, out, sound, h, st', same =>
    inlineExpStep_letIn (goal := ⟨stepCtx, st, st', out⟩) ⟨same, sound, h⟩
      (fun sub _ f => inlineExpStep_eval stepCtx bound _ _ sub f _ (sameTick same))
      (fun v _ _ _ sub ss r => inlineExpStep_eval stepCtx body _ _ sub r _ (samePush ss v))
  | .assign p rhs, st, out, sound, h, st', same =>
    inlineExpStep_assign (goal := ⟨stepCtx, st, st', out⟩) ⟨same, sound, h⟩ fun sub _ f =>
      inlineExpStep_eval stepCtx rhs _ _ sub f _ (sameTick same)
  | .seq first second, st, out, sound, h, st', same =>
    inlineExpStep_seq (goal := ⟨stepCtx, st, st', out⟩) ⟨same, sound, h⟩
      (fun sub _ f => inlineExpStep_eval stepCtx first _ _ sub f _ (sameTick same))
      (fun _ _ sub ss r => inlineExpStep_eval stepCtx second _ _ sub r _ ss)
  | .ite cond a b, st, out, sound, h, st', same =>
    inlineExpStep_ite (goal := ⟨stepCtx, st, st', out⟩) ⟨same, sound, h⟩
      (fun sub r => inlineExpStep_eval stepCtx a _ _ sub r _ (sameTick same))
      (fun sub r => inlineExpStep_eval stepCtx b _ _ sub r _ (sameTick same))
  | .matchEnum scrut arms, st, out, sound, h, st', same =>
    inlineExpStep_matchEnum (goal := ⟨stepCtx, st, st', out⟩) ⟨same, sound, h⟩
      fun _ _ pl _ sub _ _ r =>
      inlineArmsStep_eval stepCtx arms _ _ _ sub r _ (samePush (sameTick same) pl)
  | .switch scrut brs arms dflt, st, out, sound, h, st', same => by
    simp only [Exp.eval, inlineExpStep, ← same.1] at h ⊢
    split at h <;> try cases h
    rename_i n found
    cases picked : firstCase brs n with
    | some k =>
      exact
        inlineArmsStep_eval stepCtx arms k _ _
          (sound.sub (fun _ m => by simp [Exp.callees, m])
            (fun _ m => by simp [visits, found, picked, m]))
          (by simpa [picked] using h) _ (sameTick same)
    | none =>
      exact
        inlineExpStep_eval stepCtx dflt _ _
          (sound.sub (fun _ m => by simp [Exp.callees, m])
            (fun _ m => by simp [visits, found, picked, m]))
          (by simpa [picked] using h) _ (sameTick same)
  | .loop ty lo hi limit body, st, out, sound, h, st', same => by
    simp only [Exp.eval, inlineExpStep, ← same.1] at sound h ⊢
    split at h <;> try cases h
    rename_i loVal hiVal lOk uOk
    split at h <;> try cases h
    rename_i fits
    rw [ite_eq_left fits]
    refine
      iterate_same_loop (fun i _ o gb r _ ss => ?_) (hiVal - loVal) loVal st.tick out
        (fun _ m =>
          sound.args _
            (by simpa only [visits, List.mem_cons, lOk, uOk, fits, ↓reduceIte] using Or.inr m))
        h st'.tick (sameTick same)
    exact
      inlineExpStep_eval stepCtx body _ o ⟨fun _ m => sound.calls _ (by simp [Exp.callees, m]), gb⟩
        r _ (samePush ss (.scalar ty i))
  | .atom _, _, _, _, h, _, same | .bin .., _, _, _, h, _, same | .checked .., _, _, _, h, _, same |
    .un .., _, _, _, h, _, same | .read _, _, _, _, h, _, same | .borrow .., _, _, _, h, _, same |
    .borrow2 .., _, _, _, h, _, same | .slice .., _, _, _, h, _, same | .len _, _, _, _, h, _,
    same | .mk .., _, _, _, h, _, same | .ctor .., _, _, _, h, _, same | .brk, _, _, _, h, _, same |
    .cont, _, _, _, h, _, same | .ret _, _, _, _, h, _, same | .call (.externC _) .., _, _, _, h, _,
    same | .call (.syscall _) .., _, _, _, h, _, same => Exp.eval_same same h
/-- One inlining pass over match arms preserves arm meaning. -/
private theorem inlineArmsStep_eval (stepCtx : StepCtx) :
    ∀ (arms : ExpList) (k : Nat) (st : State) (out : Core.Outcome),
      Sound stepCtx arms.callees (visitArm stepCtx.ctx arms k st) →
        arms.evalArm stepCtx.ctx k st = some out →
        ∀ st',
          st.Same st' →
            ∃ out',
              (inlineArmsStep stepCtx.step stepCtx.inlinable arms).evalArm stepCtx.ctx k st' =
                  some out' ∧
                out.Same out'
  | .nil, _, _, _, _, h, _, _ => by simp [ExpList.evalArm] at h
  | .cons arm rest, k, st, out, sound, h, st', same => by
    simp only [inlineArmsStep]
    cases k with
    | zero =>
      exact
        inlineExpStep_eval stepCtx arm _ _
          (sound.sub (fun _ m => by simp [ExpList.callees, m]) (fun _ m => by simp [visitArm, m])) h
          _ same
    | succ k =>
      exact
        inlineArmsStep_eval stepCtx rest k _ _
          (sound.sub (fun _ m => by simp [ExpList.callees, m]) (fun _ m => by simp [visitArm, m])) h
          _ same
end

/-! ## The theorem of a function -/

/-- Each substitute for a call of `g`, transforming its tail-valued body with `transform`, runs as
the call does from a state in which the call passes what the substitute reads. This is a `Prop`. -/
@[expose]
public def SubstitutesRunWith (ctx : Ctx) (transform : Exp → Exp) (g : Fn) : Prop :=
  ∀ (args : List Atom) (e : Exp),
    substituteFnWith transform g args = some e →
      ∀ (st : State) (out : Core.Outcome),
        ArgsPassed ctx.width st g.sig args →
          (Exp.call (.fn g.name) g.sig args).eval ctx st = some out →
          ∃ out', e.eval ctx st = some out' ∧ out.Same out'

/-- What `transform` must preserve on `g.body` for a transformed substitute to run as its call.
This is a `Prop`. -/
@[expose]
public def TransformSound (ctx : Ctx) (transform : Exp → Exp) (g : Fn) : Prop :=
  ∀ (st : State) (out : Core.Outcome),
    (∀ visit ∈ visits ctx g.body st, passesArgs ctx.width visit) →
      g.body.eval ctx st = some out →
      ∃ out', (transform g.body).eval ctx st = some out' ∧ out.Same out'

/-- A transformed substitute runs as the call it replaces: each substitute for a call of a
function that passes the checks, whose symbol means its body, which and whose callees give back
no reference when passed none, and whose body transform preserves meaning, runs as the call. -/
@[expose]
public def Call.Statement : Prop :=
  ∀ (ctx : Ctx) (callable : List (String × Sig)) (transform : Exp → Exp) (g : Fn),
    checked ctx.width callable g →
      ctx.env g.name = g.meaning ctx →
      (∀ sym ∈ g.name :: g.body.callees, RefFree (ctx.env sym)) →
      TransformSound ctx transform g → SubstitutesRunWith ctx transform g

/-- The final values of a function's parameters depend only on the cells. -/
private theorem finalValues_cells {a b : State} (cells : a.cells = b.cells) :
    ∀ (tys : List Ty) (next : Nat), finalValues a tys next = finalValues b tys next
  | [], _ => rfl
  | ty :: tys, next => by
    have cellAt : ∀ level, a.cellAt level = b.cellAt level := fun level => by
      simp only [State.cellAt, cells]
    simp only [finalValues, cellAt, finalValues_cells cells tys]

/-- Reachability of callees is monotone in the starting symbol list. -/
private theorem reachableSyms_mono {inlinable : List Fn} :
    ∀ (d : Nat) {s1 s2 : List String},
      (∀ sym ∈ s1, sym ∈ s2) →
        ∀ sym ∈ reachableSyms inlinable d s1, sym ∈ reachableSyms inlinable d s2
  | 0, _, _, sub, sym, m => sub sym m
  | d + 1, _, _, sub, sym, m =>
    reachableSyms_mono d
      (fun s ms => by
        simp only [List.mem_append, List.mem_flatMap, List.mem_filter, Bool.and_eq_true,
          List.contains_iff_mem] at ms ⊢
        exact
          ms.imp (sub s) fun ⟨g, ⟨⟨gm, gc, gs⟩, gcall⟩⟩ => ⟨g, ⟨⟨gm, gc, sub g.name gs⟩, gcall⟩⟩)
      sym m

/-- Every starting symbol stays in `reachableSyms`. -/
private theorem mem_reachableSyms_self {inlinable : List Fn} :
    ∀ (d : Nat) {syms : List String} {sym : String},
      sym ∈ syms → sym ∈ reachableSyms inlinable d syms
  | 0, _, _, m => m
  | d + 1, _, _, m => mem_reachableSyms_self d (List.mem_append_left _ m)

/-- Evidence that `g` is a direct inlinable callee among `syms` in `inlinable`. This is proof-only
evidence. -/
private structure InlinableCall (inlinable : List Fn) (syms : List String) (g : Fn) : Prop where
  /-- `g` belongs to the inlinable list -/
  mem : g ∈ inlinable
  /-- `g` passes the inlining eligibility predicate -/
  can : canInline g = true
  /-- `g`'s name is among the caller's symbols -/
  called : g.name ∈ syms

/-- Every symbol reachable from a direct inlinable callee in `d` steps is reachable from the caller
in `d + 1` steps. -/
private theorem reachableSyms_step {inlinable : List Fn} {d : Nat} {syms : List String} {g : Fn}
    (h : InlinableCall inlinable syms g) :
    ∀ sym ∈ reachableSyms inlinable d g.body.callees, sym ∈ reachableSyms inlinable (d + 1) syms :=
  reachableSyms_mono d fun _ ms =>
    List.mem_append_right _
      (List.mem_flatMap.mpr ⟨g, List.mem_filter.mpr ⟨h.mem, by simp [h.can, h.called]⟩, ms⟩)

/-- The context and inlinable function list fixed across transitive inlining. This is data. -/
private structure InlineCtx where
  /-- the Core evaluation context -/
  ctx : Ctx
  /-- the functions eligible for inlining -/
  inlinable : List Fn

/-- Premises needed to inline `depth` levels deep from a set of callee symbols `syms`. This is a
`Prop`. -/
private def FuelPremises (inlineCtx : InlineCtx) (depth : Nat) (syms : List String) : Prop :=
  let reach := reachableSyms inlineCtx.inlinable (depth - 1) syms
  (∀ g ∈ inlineCtx.inlinable,
      canInline g = true →
        g.name ∈ reach →
        inlineCtx.ctx.env g.name = g.meaning inlineCtx.ctx ∧
          ∃ calls, checked inlineCtx.ctx.width calls g) ∧
    ∀
      sym ∈
        syms ++
          (inlineCtx.inlinable.filter fun g => canInline g && reach.contains g.name).flatMap
            (·.body.callees),
      RefFree (inlineCtx.ctx.env sym)

/-- Stepping from a caller at depth `d + 2` into a direct inlinable callee `callee` gives
`FuelPremises` at depth `d + 1` for `callee.body.callees`. -/
private theorem fuelPremises_step {inlineCtx : InlineCtx} {d : Nat} {syms : List String}
    {callee : Fn} (prem : FuelPremises inlineCtx (d + 2) syms)
    (direct : InlinableCall inlineCtx.inlinable syms callee) :
    FuelPremises inlineCtx (d + 1) callee.body.callees :=
  ⟨fun f fm fc fs => prem.1 f fm fc (reachableSyms_step direct f.name fs), fun sym ms =>
    prem.2 sym
      (by
        simp only [List.mem_append, List.mem_flatMap, List.mem_filter, Bool.and_eq_true,
          List.contains_iff_mem] at ms ⊢
        exact
          ms.elim
            (fun gs =>
              .inr
                ⟨callee,
                  ⟨⟨direct.mem, direct.can, mem_reachableSyms_self (d + 1) direct.called⟩, gs⟩⟩)
            (fun ⟨f, ⟨⟨fm, fc, fs⟩, fcall⟩⟩ =>
              .inr ⟨f, ⟨⟨fm, fc, reachableSyms_step direct f.name fs⟩, fcall⟩⟩))⟩

/-- Decomposed witness for a successful `substituteWith` lookup. This is proof-only evidence. -/
private structure SubstituteHit (stepCtx : StepCtx) (sym : String) (sig : Sig) (args : List Atom)
    (e : Exp) (callee : Fn) : Prop where
  /-- `callee` belongs to the inlinable list -/
  mem : callee ∈ stepCtx.inlinable
  /-- `callee` passes `canInline` -/
  can : canInline callee = true
  /-- `callee`'s name equals `sym` -/
  nameEq : callee.name = sym
  /-- `callee`'s signature equals `sig` -/
  sigEq : callee.sig = sig
  /-- `substituteFnWith` produces `e` -/
  sub : substituteFnWith stepCtx.step callee args = some e

/-- A successful `substituteWith` lookup identifies an eligible callee in `stepCtx.inlinable`. -/
private theorem substituteWith_inv {stepCtx : StepCtx} {sym : String} {sig : Sig} {args : List Atom}
    {e : Exp} (h : substituteWith stepCtx.step stepCtx.inlinable sym sig args = some e) :
    ∃ callee, SubstituteHit stepCtx sym sig args e callee := by
  simp only [substituteWith] at h
  cases picked : stepCtx.inlinable.find? (fun g => canInline g && g.name == sym) with
  | none => simp [picked] at h
  | some callee =>
    simp only [picked, Option.bind_eq_bind, Option.bind_some] at h
    obtain ⟨sameSig, sub⟩ := tail_guard_bind h
    have chosen := List.find?_some picked
    simp only [Bool.and_eq_true, beq_iff_eq] at chosen sameSig
    exact ⟨callee, List.mem_of_find?_eq_some picked, chosen.1, chosen.2, sameSig, sub⟩

/-- Every call in a run of a checked function passes what a substitute reads, by
`Borrow.NoAlias.callArgs`. -/
public theorem fnVisits_pass {ctx : Ctx} {callable : List (String × Sig)} {f : Fn} {args : List Val}
    {world : World} (premises : Borrow.NoAlias.Premises ctx callable f args) :
    ∀ visit ∈ Borrow.NoAlias.fnVisits ctx f args world, passesArgs ctx.width visit := by
  intro visit member
  unfold passesArgs
  split
  · exact Borrow.NoAlias.callArgs ctx callable f args world premises visit member _ _ _ ‹_›
  · trivial

/-- Bounded transitive inlining preserves term evaluation, by induction on the fuel `depth`. -/
private theorem eval_fuel (call : Call.Statement) (inlineCtx : InlineCtx) :
    ∀ (depth : Nat) (e : Exp) (st : State) (out : Core.Outcome),
      FuelPremises inlineCtx depth e.callees →
        (∀ visit ∈ visits inlineCtx.ctx e st, passesArgs inlineCtx.ctx.width visit) →
        e.eval inlineCtx.ctx st = some out →
        ∀ st',
          st.Same st' →
            ∃ out',
              (inlineExpFuel inlineCtx.inlinable depth e).eval inlineCtx.ctx st' = some out' ∧
                out.Same out'
  | 0, _, _, _, _, _, ran, _, same => Exp.eval_same same ran
  | d + 1, e, st, out, prem, good, ran, st', same => by
    let stepCtx : StepCtx :=
      ⟨inlineCtx.ctx, inlineExpFuel inlineCtx.inlinable d, inlineCtx.inlinable⟩
    refine inlineExpStep_eval stepCtx e st out ⟨?_, good⟩ ran st' same
    intro sym called sig args' subExp found stC outC refs ranCall
    obtain ⟨callee, hit⟩ := substituteWith_inv (stepCtx := stepCtx) found
    have calleeCalled : callee.name ∈ e.callees := by rwa [hit.nameEq]
    have gReach := mem_reachableSyms_self (inlinable := inlineCtx.inlinable) d calleeCalled
    obtain ⟨gMeans, calls, gChecked⟩ := prem.1 callee hit.mem hit.can gReach
    have callRefFree : ∀ s ∈ callee.name :: callee.body.callees, RefFree (inlineCtx.ctx.env s) :=
      fun s ms =>
      (List.mem_cons.mp ms).elim
        (fun h => by simpa only [h, hit.nameEq] using prem.2 sym (List.mem_append_left _ called))
        (fun ms =>
          prem.2 s
            (List.mem_append_right _
              (List.mem_flatMap.mpr
                ⟨callee, List.mem_filter.mpr ⟨hit.mem, by simp [hit.can, gReach]⟩, ms⟩)))
    have transformOk : TransformSound inlineCtx.ctx (inlineExpFuel inlineCtx.inlinable d) callee :=
      fun stB outB visB ranB =>
      match d with
      | 0 => Exp.eval_same (State.Same.refl stB) ranB
      | d' + 1 =>
        eval_fuel call inlineCtx (d' + 1) callee.body stB outB
          (fuelPremises_step prem ⟨hit.mem, hit.can, calleeCalled⟩) visB ranB stB
          (State.Same.refl stB)
    rw [← hit.sigEq] at refs ranCall
    rw [← hit.nameEq] at ranCall
    exact
      call inlineCtx.ctx calls (inlineExpFuel inlineCtx.inlinable d) callee gChecked gMeans
        callRefFree transformOk args' subExp hit.sub stC outC refs ranCall

/-- The inliner keeps the meaning of a function, when every transformed substitute runs as the
call it replaces. The run of the inlined body follows the run of the body by `eval_fuel` at
`inlineDepth`. -/
public theorem statement_of_call (call : Call.Statement) : Statement := by
  intro ctx callable inlinable f args world r premises free called
  simp only [Fn.meaning] at called ⊢
  cases entryFound : entryCells f.sig.params args 0 with
  | none => simp [entryFound] at called
  | some entry =>
    simp only [entryFound] at called ⊢
    cases ran : f.body.eval ctx ⟨entry.params.reverse ++ entry.targets.reverse, world, 0⟩ with
    | none => simp [ran] at called
    | some out =>
      rw [ran] at called
      obtain ⟨out', ranInlined, same⟩ :=
        eval_fuel call ⟨ctx, inlinable⟩ inlineDepth f.body _ _
          ⟨fun g gm gc gs =>
            ⟨premises.envMeans g (List.mem_filter.mpr ⟨gm, by simp [gc, gs]⟩),
              premises.inlinableChecked g (List.mem_filter.mpr ⟨gm, by simp [gc, gs]⟩)⟩,
            premises.calleesRefFree⟩
          (fun visit member =>
            fnVisits_pass
              ⟨premises.fnChecked.1, premises.fnChecked.2, free, fun sym s =>
                premises.calleesRefFree sym (List.mem_append_left _ s)⟩
              visit (by simpa only [Borrow.NoAlias.fnVisits, entryFound] using member))
          ran _ (State.Same.refl _)
      simp only [inlineExp, ranInlined, ← same.1, finalValues_cells same.2.1.symm, ← same.2.2]
      exact congrArg (Option.map _) called

end Millipede.Inline

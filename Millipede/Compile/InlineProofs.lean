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
@[expose] public def unretSignal : Signal → Signal
  | .ret v => .normal v
  | signal => signal

/-- An outcome with `return` made a normal end. -/
@[expose] public def unretOutcome (out : Core.Outcome) : Core.Outcome :=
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
    | (cases h; done)
    | ( simp only [Exp.eval]; repeat' split
        all_goals
          first
          | rfl
          | exact unret_map (fun _ => rfl))

private theorem unret_ne_ret {o : Option Core.Outcome} {v : Val} {st' : State}
    (found : o = some ⟨.ret v, st'⟩) (h : o.map unretOutcome = o) : False := by
  subst found; simp [unretOutcome, unretSignal] at h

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
  simp only [Option.map_map]; rfl

mutual
/-- **A term without `return` never returns.** -/
public theorem noRet_eval (ctx : Ctx) :
    ∀ (e : Exp) (st : State), noRet e = true → (e.eval ctx st).map unretOutcome = e.eval ctx st
  | .ret _, _, h => by simp [noRet] at h
  | .letIn _ bound body, st, h => by
    simp only [noRet, Bool.and_eq_true] at h
    exact unret_step (noRet_eval ctx bound st.tick h.1) fun _ _ _ =>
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
    simp only [noRet, Bool.and_eq_true] at h; simp only [Exp.eval]
    split <;>
      first
      | exact noRet_eval ctx a _ h.1
      | exact noRet_eval ctx b _ h.2
      | rfl
  | .matchEnum p arms, st, h => by
    simp only [noRet] at h; simp only [Exp.eval]
    split <;> first | (split <;> first | exact map_unret_pop (armsNoRet_eval ctx arms _ _ h) | rfl) | rfl
  | .switch a cases arms dflt, st, h => by
    simp only [noRet, Bool.and_eq_true] at h; simp only [Exp.eval]
    split <;> first | (split <;> first | exact armsNoRet_eval ctx arms _ _ h.1 | exact noRet_eval ctx dflt _ h.2) | rfl
  | .loop ty lo hi limit body, st, h => by
    simp only [noRet] at h; simp only [Exp.eval]
    split <;> first | (split <;> first | exact iterate_unret (fun i s => map_unret_pop (noRet_eval ctx body _ h)) _ _ _ | rfl) | rfl
  | .atom _, st, _ | .bin .., st, _ | .checked .., st, _ | .un .., st, _ | .read _, st, _ |
    .borrow .., st, _ | .borrow2 .., st, _ | .slice .., st, _ | .len _, st, _ | .mk .., st, _ |
    .ctor .., st, _ | .call .., st, _ | .brk, st, _ | .cont, st, _ => unret_leaf ctx _ st rfl
/-- **Arms without `return` never return.** -/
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
public theorem guard_some {p : Prop} [Decidable p] {u : Unit} (h : (guard p : Option Unit) = some u) :
    p := by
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
          guard (p = true);
          pure e) =
        some e') :
    p = true ∧ e = e' := by
  obtain ⟨hp, eq⟩ := tail_guard_bind h
  exact ⟨hp, Option.some.inj eq⟩

private theorem option_bind_pure {α β : Type} {x : Option α} {f : α → β} {y : β}
    (h : (x >>= fun a => pure (f a)) = some y) : ∃ a, x = some a ∧ f a = y := by
  simpa only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] using h

mutual
/-- **A term with its tail `return`s made values runs as the term, ending normally where the
term returned.** The parts of the term that are not in tail position have no `return`, so they
run as before by `noRet_eval`. -/
public theorem tailValue_eval (ctx : Ctx) :
    ∀ (e e' : Exp) (st : State),
      tailValue e = some e' → e'.eval ctx st = (e.eval ctx st).map unretOutcome
  | .ret a, e', st, h => by
    simp only [tailValue, Option.some.injEq] at h; subst h
    simp only [Exp.eval, Option.map_map]; rfl
  | .letIn ty bound body, e', st, h => by
    obtain ⟨plain, tail⟩ := tail_guard_bind (by simpa only [tailValue] using h)
    obtain ⟨body', tail', rfl⟩ := option_bind_pure tail
    exact tail_step (noRet_eval ctx bound st.tick plain) fun _ _ _ => by
      rw [tailValue_eval ctx body body' _ tail', pop_unret]
  | .seq a b, e', st, h => by
    obtain ⟨plain, tail⟩ := tail_guard_bind (by simpa only [tailValue] using h)
    obtain ⟨b', tail', rfl⟩ := option_bind_pure tail
    exact tail_step (noRet_eval ctx a st.tick plain) fun _ _ _ =>
      tailValue_eval ctx b b' _ tail'
  | .ite c a b, e', st, h => by
    simp only [tailValue, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨a', tailA, b', tailB, rfl⟩ := h
    simp only [Exp.eval]; split
    · exact tailValue_eval ctx a a' _ tailA
    · exact tailValue_eval ctx b b' _ tailB
    · rfl
  | .matchEnum p arms, e', st, h => by
    obtain ⟨arms', tail, rfl⟩ := option_bind_pure (by simpa only [tailValue] using h)
    simp only [Exp.eval]; split
    · split
      · simp only [tailArms_eval ctx arms arms' _ _ tail, Option.map_map]; rfl
      · rfl
    · rfl
  | .switch a cases arms dflt, e', st, h => by
    simp only [tailValue, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨arms', tailArms', dflt', tailDflt, rfl⟩ := h
    simp only [Exp.eval]; split
    · split
      · exact tailArms_eval ctx arms arms' _ _ tailArms'
      · exact tailValue_eval ctx dflt dflt' _ tailDflt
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
    simp only [tailValue, Option.some.injEq] at h; subst h
    exact (noRet_eval ctx _ st rfl).symm
/-- Arms with their tail `return`s made values run as the arms, as `tailValue_eval` says. -/
private theorem tailArms_eval (ctx : Ctx) :
    ∀ (arms arms' : ExpList) (k : Nat) (st : State),
      tailArms arms = some arms' → arms'.evalArm ctx k st = (arms.evalArm ctx k st).map unretOutcome
  | .nil, arms', k, st, h => by
    simp only [tailArms, Option.some.injEq] at h; subst h; rfl
  | .cons arm rest, arms', k, st, h => by
    simp only [tailArms, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨arm', tailArm, rest', tailRest, rfl⟩ := h
    cases k with
    | zero => exact tailValue_eval ctx arm arm' st tailArm
    | succ k => exact tailArms_eval ctx rest rest' k st tailRest
end

/-! ## Runs of the inlined term -/

open Borrow.NoAlias (Visit visits visitArm visitIterate)

/-- A call passes what a substitute reads: a reference for each reference parameter, a slice for
each slice parameter, and values without references. This is a `Prop`. -/
@[expose] public def ArgsPassed (width : Width) (st : State) (sig : Sig) (args : List Atom) : Prop :=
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
@[expose] public def passesArgs (width : Width) (visit : Visit) : Prop :=
  match visit.exp with
  | .call _ sig args => ArgsPassed width visit.state sig args
  | _ => True

/-- Each substitute the inliner makes for a call of `sym`, transforming the callee's tail-valued
body with `step`, runs as the call does from a state in which the call passes what the substitute
reads, to the same signal, cells and world. This is a `Prop`. -/
private def CallSim (ctx : Ctx) (step : Exp → Exp) (inlinable : List Fn) (sym : String) : Prop :=
  ∀ (sig : Sig) (args : List Atom) (e : Exp),
    substituteWith step inlinable sym sig args = some e →
      ∀ (st : State) (out : Core.Outcome),
        ArgsPassed ctx.width st sig args →
          (Exp.call (.fn sym) sig args).eval ctx st = some out →
          ∃ out', e.eval ctx st = some out' ∧ out.Same out'

/-- What a run gives the inliner, for the symbols `syms` its term calls and the visits `run` of
its run: each substitute for a call of those symbols runs as the call, and each call passes what
a substitute reads. This is proof-only evidence. -/
private structure Sound (ctx : Ctx) (step : Exp → Exp) (inlinable : List Fn) (syms : List String)
    (run : List Visit) : Prop where
  /-- each substitute for a call of the symbols runs as the call -/
  calls : ∀ sym ∈ syms, CallSim ctx step inlinable sym
  /-- each call of the run passes what a substitute reads -/
  args : ∀ visit ∈ run, passesArgs ctx.width visit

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
  cases a; cases b; simp only [State.Same] at same; simp [same.1, same.2]

/-- States with the same cells and world set a place alike. -/
private theorem set_same {a b : State} (same : a.Same b) (path : Path) (v : Val) :
    ∀ a', a.set path v = some a' → ∃ b', b.set path v = some b' ∧ a'.Same b' := by
  intro a' written
  rw [State.eq_addSteps a, State.addSteps_set] at written
  rw [State.eq_addSteps b, State.addSteps_set]
  have reset : ({ a with steps := 0 } : State) = { b with steps := 0 } := by
    cases a; cases b; simp only [State.Same] at same; simp [same.1, same.2]
  rw [reset] at written
  cases found : ({ b with steps := 0 } : State).set path v with
  | none =>
    rw [found] at written; cases written
  | some s =>
    rw [found] at written
    obtain rfl := Option.some.inj written
    exact ⟨_, rfl, rfl, rfl⟩

private theorem Core.Outcome.Same.unpack {o o' : Core.Outcome} (h : o.Same o') :
    ∃ sig s s', o = ⟨sig, s⟩ ∧ o' = ⟨sig, s'⟩ ∧ s.Same s' := by
  rcases o with ⟨sig, s⟩; rcases o' with ⟨sig', s'⟩; obtain ⟨rfl, sameS⟩ := h
  exact ⟨sig, s, s', rfl, rfl, sameS⟩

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
    simp only [Exp.iterate, Option.some.injEq] at h ⊢; subst h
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
      obtain ⟨sig, s, s', rfl, rfl, sameS⟩ := Core.Outcome.Same.unpack sameO
      cases sig with
      | normal _ | cont =>
        exact iterate_same alike count (counter + 1) s out
          (fun _ m => goodAll _ (.inr (by rw [found]; exact m))) h s' sameS
      | brk | ret _ => cases h; exact ⟨_, rfl, rfl, sameS⟩

-- readability-allow: binders (monotonicity of `Sound` in callee symbols and visits)
private theorem Sound.sub {ctx : Ctx} {step : Exp → Exp} {inlinable : List Fn}
    {syms syms' : List String} {run run' : List Visit} (s : Sound ctx step inlinable syms run)
    (hSyms : ∀ sym ∈ syms', sym ∈ syms) (hRun : ∀ v ∈ run', v ∈ run) :
    Sound ctx step inlinable syms' run' :=
  ⟨fun sym m => s.calls sym (hSyms sym m), fun v m => s.args v (hRun v m)⟩

private theorem inlineExp_step {x x' : Option Core.Outcome}
    {k k' : Val → State → Option Core.Outcome} {out : Core.Outcome}
    (hx : ∀ o, x = some o → ∃ o', x' = some o' ∧ o.Same o') (h : stepOutcome x k = some out)
    (hk : ∀ v s s', x = some ⟨.normal v, s⟩ → s.Same s' → k v s = some out →
      ∃ out', k' v s' = some out' ∧ out.Same out') :
    ∃ out', stepOutcome x' k' = some out' ∧ out.Same out' := by
  cases x with
  | none => cases h
  | some o =>
    obtain ⟨o', ran, sameO⟩ := hx o rfl
    obtain ⟨sig, s, s', rfl, rfl, sameS⟩ := Core.Outcome.Same.unpack sameO
    dsimp only [stepOutcome]; rw [ran]
    cases sig
    case normal v => exact hk v s s' rfl sameS h
    all_goals (cases h; exact ⟨_, rfl, rfl, sameS⟩)

-- readability-allow: binders (leaf-term preservation helper for `inlineExpStep_eval`)
private theorem inlineExp_eval_eq {ctx : Ctx} {step : Exp → Exp} {inlinable : List Fn} {e : Exp}
    {st st' : State} {out : Core.Outcome} (eq : inlineExpStep step inlinable e = e)
    (h : e.eval ctx st = some out) (same : st.Same st') :
    ∃ out', (inlineExpStep step inlinable e).eval ctx st' = some out' ∧ out.Same out' := by
  rw [eq]
  exact Exp.eval_same same h

mutual
/-- **One inlining pass preserves term meaning.** A term whose calls pass valid arguments and
whose substituted calls run as their substitutes runs after `inlineExpStep` from any state with
the same cells and world to an outcome with the same signal, cells and world. -/
-- readability-allow: length (case split over all `Exp` constructors)
private theorem inlineExpStep_eval (ctx : Ctx) (step : Exp → Exp) (inlinable : List Fn) :
    ∀ (e : Exp) (st : State) (out : Core.Outcome),
      Sound ctx step inlinable e.callees (visits ctx e st) →
        e.eval ctx st = some out →
        ∀ st',
          st.Same st' →
            ∃ out', (inlineExpStep step inlinable e).eval ctx st' = some out' ∧ out.Same out'
  | .atom _, _, _, _, h, _, same | .bin .., _, _, _, h, _, same | .checked .., _, _, _, h, _, same
  | .un .., _, _, _, h, _, same | .read _, _, _, _, h, _, same | .borrow .., _, _, _, h, _, same
  | .borrow2 .., _, _, _, h, _, same | .slice .., _, _, _, h, _, same | .len _, _, _, _, h, _, same
  | .mk .., _, _, _, h, _, same | .ctor .., _, _, _, h, _, same | .brk, _, _, _, h, _, same
  | .cont, _, _, _, h, _, same | .ret _, _, _, _, h, _, same | .call (.externC _) .., _, _, _, h, _, same
  | .call (.syscall _) .., _, _, _, h, _, same => inlineExp_eval_eq rfl h same
  | .call (.fn sym) sig args, st, out, ⟨calls, good⟩, h, st', same => by
    simp only [inlineExpStep]
    cases found : substituteWith step inlinable sym sig args with
    | none => exact Exp.eval_same same h
    | some e =>
      have refs : ArgsPassed ctx.width st sig args := by
        simpa [passesArgs] using good ⟨.call (.fn sym) sig args, st⟩ (by simp [visits])
      obtain ⟨out', ran, sameO⟩ := calls sym (by simp [Exp.callees]) sig args e found st out refs h
      obtain ⟨out'', ran', sameO'⟩ := Exp.eval_same same ran
      exact ⟨out'', ran', sameO.trans sameO'⟩
  | .letIn ty bound body, st, out, sound, h, st', same => by
    simp only [Exp.eval, inlineExpStep] at h ⊢
    refine inlineExp_step (fun _ found => inlineExpStep_eval ctx step inlinable bound _ _
      (sound.sub (fun _ m => by simp [Exp.callees, m]) (fun _ m => by simp [visits, m])) found _ (sameTick same))
      h fun v _ _ found sameS h => ?_
    obtain ⟨o2, ran2, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨o2', ran2', same2⟩ := inlineExpStep_eval ctx step inlinable body _ _
      (sound.sub (fun _ m => by simp [Exp.callees, m]) (fun _ m => by simp [visits, found, m]))
      ran2 _ (samePush sameS v)
    exact ⟨o2'.pop, by simp only [ran2', Option.map_some], samePop same2⟩
  | .assign p rhs, st, out, sound, h, st', same => by
    simp only [Exp.eval, inlineExpStep] at h ⊢
    refine inlineExp_step (fun _ found => inlineExpStep_eval ctx step inlinable rhs _ _
      (sound.sub (fun _ m => m) (fun _ m => by simp [visits, m])) found _ (sameTick same))
      h fun v s s' _ sameS h => ?_
    rw [resolve_same sameS]
    cases res : p.resolve ctx.width s with
    | none => simp [res] at h
    | some path =>
      simp only [res, Option.map_eq_some_iff] at h ⊢
      obtain ⟨s2, written, rfl⟩ := h
      obtain ⟨s2', written', same2⟩ := set_same sameS path v s2 written
      exact ⟨_, ⟨s2', written', rfl⟩, rfl, same2⟩
  | .seq first second, st, out, sound, h, st', same => by
    simp only [Exp.eval, inlineExpStep] at h ⊢
    exact inlineExp_step (fun _ found => inlineExpStep_eval ctx step inlinable first _ _
      (sound.sub (fun _ m => by simp [Exp.callees, m]) (fun _ m => by simp [visits, m])) found _ (sameTick same))
      h fun _ _ _ found sameS h => inlineExpStep_eval ctx step inlinable second _ _
        (sound.sub (fun _ m => by simp [Exp.callees, m]) (fun _ m => by simp [visits, found, m])) h _ sameS
  | .ite cond a b, st, out, sound, h, st', same => by
    simp only [Exp.eval, inlineExpStep, ← same.1] at h ⊢
    split at h
    · rename_i isTrue
      exact inlineExpStep_eval ctx step inlinable a _ _
        (sound.sub (fun _ m => by simp [Exp.callees, m]) (fun _ m => by simp [visits, isTrue, m])) h _ (sameTick same)
    · rename_i isFalse
      exact inlineExpStep_eval ctx step inlinable b _ _
        (sound.sub (fun _ m => by simp [Exp.callees, m]) (fun _ m => by simp [visits, isFalse, m])) h _ (sameTick same)
    · cases h
  | .matchEnum scrut arms, st, out, sound, h, st', same => by
    simp only [Exp.eval, inlineExpStep, resolve_same same] at h ⊢
    split at h
    · rename_i path resolved
      rw [show st'.get path = st.get path by simp only [State.get, State.cellAt, same.1]]
      split at h
      · rename_i tag payload got
        obtain ⟨o, ran, rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨o', ran', sameO⟩ := inlineArmsStep_eval ctx step inlinable arms _ _ _
          (sound.sub (fun _ m => m) (fun _ m => by simp [visits, resolved, got, m])) ran _ (samePush (sameTick same) payload)
        exact ⟨o'.pop, by simp only [ran', Option.map_some], samePop sameO⟩
      · cases h
    · cases h
  | .switch scrut brs arms dflt, st, out, sound, h, st', same => by
    simp only [Exp.eval, inlineExpStep, ← same.1] at h ⊢
    split at h
    · rename_i n found
      cases picked : firstCase brs n with
      | some k =>
        exact inlineArmsStep_eval ctx step inlinable arms _ _ _
          (sound.sub (fun _ m => by simp [Exp.callees, m]) (fun _ m => by simp [visits, found, picked, m]))
          (by simpa [picked] using h) _ (sameTick same)
      | none =>
        exact inlineExpStep_eval ctx step inlinable dflt _ _
          (sound.sub (fun _ m => by simp [Exp.callees, m]) (fun _ m => by simp [visits, found, picked, m]))
          (by simpa [picked] using h) _ (sameTick same)
    · cases h
  | .loop ty lo hi limit body, st, out, sound, h, st', same => by
    simp only [Exp.eval, inlineExpStep, ← same.1] at h ⊢
    split at h
    · rename_i l u lOk uOk
      split at h
      · rename_i fits
        rw [ite_eq_left fits]
        refine iterate_same (good := passesArgs ctx.width) (fun i s o goodBody ran s' sameS => ?_)
          (u - l) l st.tick out
          (fun _ m => sound.args _ (by simpa only [visits, List.mem_cons, lOk, uOk, fits, ↓reduceIte] using Or.inr m))
          h st'.tick (sameTick same)
        obtain ⟨o', ranB, rfl⟩ := Option.map_eq_some_iff.mp ran
        obtain ⟨o'', ran', sameO⟩ := inlineExpStep_eval ctx step inlinable body _ o'
          ⟨fun sym m => sound.calls sym (by simp [Exp.callees, m]), goodBody⟩ ranB _ (samePush sameS _)
        exact ⟨o''.pop, by simp only [ran', Option.map_some], samePop sameO⟩
      · cases h
    · cases h
/-- One inlining pass over match arms preserves arm meaning. -/
private theorem inlineArmsStep_eval (ctx : Ctx) (step : Exp → Exp) (inlinable : List Fn) :
    ∀ (arms : ExpList) (k : Nat) (st : State) (out : Core.Outcome),
      Sound ctx step inlinable arms.callees (visitArm ctx arms k st) →
        arms.evalArm ctx k st = some out →
        ∀ st',
          st.Same st' →
            ∃ out', (inlineArmsStep step inlinable arms).evalArm ctx k st' = some out' ∧ out.Same out'
  | .nil, _, _, _, _, h, _, _ => by simp [ExpList.evalArm] at h
  | .cons arm rest, k, st, out, sound, h, st', same => by
    simp only [inlineArmsStep]
    cases k with
    | zero =>
      exact inlineExpStep_eval ctx step inlinable arm _ _
        (sound.sub (fun _ m => by simp [ExpList.callees, m]) (fun _ m => by simp [visitArm, m])) h _ same
    | succ k =>
      exact inlineArmsStep_eval ctx step inlinable rest k _ _
        (sound.sub (fun _ m => by simp [ExpList.callees, m]) (fun _ m => by simp [visitArm, m])) h _ same
end

/-! ## The theorem of a function -/

/-- Each substitute for a call of `g`, transforming its tail-valued body with `transform`, runs as
the call does from a state in which the call passes what the substitute reads. This is a `Prop`. -/
@[expose] public def SubstitutesRunWith (ctx : Ctx) (transform : Exp → Exp) (g : Fn) : Prop :=
  ∀ (args : List Atom) (e : Exp),
    substituteFnWith transform g args = some e →
      ∀ (st : State) (out : Core.Outcome),
        ArgsPassed ctx.width st g.sig args →
          (Exp.call (.fn g.name) g.sig args).eval ctx st = some out →
          ∃ out', e.eval ctx st = some out' ∧ out.Same out'

/-- What `transform` must preserve on `g.body` for a transformed substitute to run as its call.
This is a `Prop`. -/
@[expose] public def TransformSound (ctx : Ctx) (transform : Exp → Exp) (g : Fn) : Prop :=
  ∀ (st : State) (out : Core.Outcome),
    (∀ visit ∈ visits ctx g.body st, passesArgs ctx.width visit) →
    g.body.eval ctx st = some out →
    ∃ out', (transform g.body).eval ctx st = some out' ∧ out.Same out'

/-- **A transformed substitute runs as the call it replaces**: each substitute for a call of a
function that passes the checks, whose symbol means its body, which and whose callees give back
no reference when passed none, and whose body transform preserves meaning, runs as the call. -/
@[expose] public def Call.Statement : Prop :=
  ∀ (ctx : Ctx) (callable : List (String × Sig)) (transform : Exp → Exp) (g : Fn),
    checked ctx.width callable g →
      ctx.env g.name = g.meaning ctx →
      (∀ sym ∈ g.name :: g.body.callees, RefFree (ctx.env sym)) →
      TransformSound ctx transform g →
      SubstitutesRunWith ctx transform g

/-- The final values of a function's parameters depend only on the cells. -/
private theorem finalValues_cells {a b : State} (cells : a.cells = b.cells) :
    ∀ (tys : List Ty) (next : Nat), finalValues a tys next = finalValues b tys next
  | [], _ => rfl
  | ty :: tys, next => by
    have cellAt : ∀ level, a.cellAt level = b.cellAt level := fun level => by simp only [State.cellAt, cells]
    simp only [finalValues, cellAt, finalValues_cells cells tys]

/-- Reachability of callees is monotone in the starting symbol list. -/
private theorem reachableSyms_mono {inlinable : List Fn} :
    ∀ (d : Nat) {s1 s2 : List String}, (∀ sym ∈ s1, sym ∈ s2) →
      ∀ sym ∈ reachableSyms inlinable d s1, sym ∈ reachableSyms inlinable d s2
  | 0, _, _, sub, sym, m => sub sym m
  | d + 1, _, _, sub, sym, m => reachableSyms_mono d (fun s ms => by
      simp only [List.mem_append, List.mem_flatMap, List.mem_filter, Bool.and_eq_true,
        List.contains_iff_mem] at ms ⊢
      exact ms.imp (sub s) fun ⟨g, ⟨⟨gm, gc, gs⟩, gcall⟩⟩ => ⟨g, ⟨⟨gm, gc, sub g.name gs⟩, gcall⟩⟩) sym m

/-- Every starting symbol stays in `reachableSyms`. -/
private theorem mem_reachableSyms_self {inlinable : List Fn} :
    ∀ (d : Nat) {syms : List String} {sym : String}, sym ∈ syms → sym ∈ reachableSyms inlinable d syms
  | 0, _, _, m => m
  | d + 1, _, _, m => mem_reachableSyms_self d (List.mem_append_left _ m)

/-- Every symbol reachable from a direct inlinable callee in `d` steps is reachable from the caller
in `d + 1` steps. -/
-- readability-allow: binders (one-step reachability lift across `inlinable` and `g`)
private theorem reachableSyms_step {inlinable : List Fn} {d : Nat} {syms : List String} {g : Fn}
    (mem : g ∈ inlinable) (ok : canInline g = true) (called : g.name ∈ syms) :
    ∀ sym ∈ reachableSyms inlinable d g.body.callees, sym ∈ reachableSyms inlinable (d + 1) syms :=
  reachableSyms_mono d fun _ ms =>
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨g, List.mem_filter.mpr ⟨mem, by simp [ok, called]⟩, ms⟩)

/-- Premises needed to inline `depth` levels deep from a set of callee symbols `syms`. This is a
`Prop`. -/
private def FuelPremises (ctx : Ctx) (inlinable : List Fn) (depth : Nat) (syms : List String) : Prop :=
  let reach := reachableSyms inlinable (depth - 1) syms
  (∀ g ∈ inlinable, canInline g = true → g.name ∈ reach →
    ctx.env g.name = g.meaning ctx ∧ ∃ calls, checked ctx.width calls g) ∧
  ∀ sym ∈ syms ++ (inlinable.filter fun g => canInline g && reach.contains g.name).flatMap
    (·.body.callees), RefFree (ctx.env sym)

/-- Stepping from a caller at depth `d + 2` into a direct inlinable callee `g` gives
`FuelPremises` at depth `d + 1` for `g.body.callees`. -/
-- readability-allow: binders (steps `FuelPremises` into a direct inlinable callee)
private theorem fuelPremises_step {ctx : Ctx} {inlinable : List Fn} {d : Nat} {syms : List String}
    {g : Fn} (p : FuelPremises ctx inlinable (d + 2) syms) (mem : g ∈ inlinable)
    (ok : canInline g = true) (called : g.name ∈ syms) :
    FuelPremises ctx inlinable (d + 1) g.body.callees :=
  ⟨fun h hm hc hs => p.1 h hm hc (reachableSyms_step mem ok called h.name hs), fun sym ms =>
    p.2 sym (by
      simp only [List.mem_append, List.mem_flatMap, List.mem_filter, Bool.and_eq_true,
        List.contains_iff_mem] at ms ⊢
      exact ms.elim
        (fun gs => .inr ⟨g, ⟨⟨mem, ok, mem_reachableSyms_self (d + 1) called⟩, gs⟩⟩)
        (fun ⟨h, ⟨⟨hm, hc, hs⟩, hcall⟩⟩ => .inr ⟨h, ⟨⟨hm, hc, reachableSyms_step mem ok called h.name hs⟩, hcall⟩⟩))⟩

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

/-- **Bounded transitive inlining preserves term evaluation**, by induction on the fuel `depth`. -/
private theorem eval_fuel (call : Call.Statement) (ctx : Ctx) (inlinable : List Fn) :
    ∀ (depth : Nat) (e : Exp) (st : State) (out : Core.Outcome),
      FuelPremises ctx inlinable depth e.callees →
      (∀ visit ∈ visits ctx e st, passesArgs ctx.width visit) →
      e.eval ctx st = some out →
      ∀ st', st.Same st' →
        ∃ out', (inlineExpFuel inlinable depth e).eval ctx st' = some out' ∧ out.Same out'
  | 0, _, _, _, _, _, ran, _, same => Exp.eval_same same ran
  | d + 1, e, st, out, prem, good, ran, st', same => by
    refine inlineExpStep_eval ctx (inlineExpFuel inlinable d) inlinable e st out ⟨?_, good⟩ ran st' same
    intro sym called sig args' subExp found stC outC refs ranCall
    simp only [substituteWith, Option.bind_eq_bind, Option.bind_eq_some_iff] at found
    obtain ⟨g, picked, rest⟩ := found
    obtain ⟨_, sameSig, sub⟩ := rest
    have gMem := List.mem_of_find?_eq_some picked
    have chosen := List.find?_some picked
    simp only [Bool.and_eq_true, beq_iff_eq] at chosen
    obtain rfl : g.name = sym := chosen.2
    obtain rfl : g.sig = sig := by simpa using guard_some sameSig
    have gReach := mem_reachableSyms_self (inlinable := inlinable) d called
    obtain ⟨gMeans, calls, gChecked⟩ := prem.1 g gMem chosen.1 gReach
    refine call ctx calls (inlineExpFuel inlinable d) g gChecked gMeans
      (fun s ms => (List.mem_cons.mp ms).elim
        (fun h => by simpa only [h] using prem.2 g.name (List.mem_append_left _ called))
        (fun ms => prem.2 s (List.mem_append_right _
          (List.mem_flatMap.mpr ⟨g, List.mem_filter.mpr ⟨gMem, by simp [chosen.1, gReach]⟩, ms⟩))))
      (fun stB outB visB ranB => match d with
        | 0 => Exp.eval_same (State.Same.refl stB) ranB
        | d' + 1 => eval_fuel call ctx inlinable (d' + 1) g.body stB outB
            (fuelPremises_step prem gMem chosen.1 called) visB ranB stB (State.Same.refl stB))
      args' subExp sub stC outC refs ranCall

/-- **The inliner keeps the meaning of a function**, when every transformed substitute runs as the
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
      obtain ⟨out', ranInlined, same⟩ := eval_fuel call ctx inlinable inlineDepth f.body _ _
        ⟨fun g gm gc gs =>
          ⟨premises.envMeans g (List.mem_filter.mpr ⟨gm, by simp [gc, gs]⟩),
           premises.inlinableChecked g (List.mem_filter.mpr ⟨gm, by simp [gc, gs]⟩)⟩,
         premises.calleesRefFree⟩
        (fun visit member => fnVisits_pass ⟨premises.fnChecked.1, premises.fnChecked.2, free,
          fun sym s => premises.calleesRefFree sym (List.mem_append_left _ s)⟩
          visit (by simpa only [Borrow.NoAlias.fnVisits, entryFound] using member))
        ran _ (State.Same.refl _)
      simp only [inlineExp, ranInlined, ← same.1, finalValues_cells same.2.1.symm, ← same.2.2]
      exact congrArg (Option.map _) called

end Millipede.Inline

module

public import Millipede.Compile.Inline
public import Millipede.Core.SemSteps
public import Millipede.Compile.BorrowSound

/-!
# The inliner keeps the meaning of a function

`statement_of_call` proves `Inline.Statement` from two claims about single functions.
`Call.Statement` says that each substitute the inliner makes runs as the call it replaces, from
a state in which the call passes a reference for each reference parameter and values without
references, and `RefArgs.Statement` says that every call in a run of a checked function does so
when its arguments and its callees' results hold no reference. The proof
follows the run of the body through `inlineExp_eval`: every node but a substituted call runs as
before, from a state whose cells and world are the same, and a substituted call runs as the call.
Runs are compared by their signals, cells and world, because a substitute counts other steps than
the call it replaces, which `Core.Exp.eval_same` allows.

`tailValue_eval` says that a body whose `return`s are all in tail position runs as the body with
each `return` made a value, which is how a substitute ends normally where the callee returned.
-/

@[expose] public section

namespace Millipede.Inline

open Millipede.Core

/-! ## Tail returns -/

/-- A signal with `return` made a normal end. -/
def unretSignal : Signal → Signal
  | .ret v => .normal v
  | signal => signal

/-- An outcome with `return` made a normal end. -/
def unretOutcome (out : Core.Outcome) : Core.Outcome := { out with signal := unretSignal out.signal }

/-- Iterating a loop body whose outcomes never return never returns. -/
theorem iterate_unret {body : Nat → State → Option Core.Outcome}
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
      all_goals first | rfl | exact iterate_unret noReturn count (counter + 1) st'

/-- Ending a scope keeps an outcome that never returns. -/
theorem map_unret_pop {x : Option Core.Outcome} (h : x.map unretOutcome = x) :
    (x.map Outcome.pop).map unretOutcome = x.map Outcome.pop := by
  rw [Option.map_map, show unretOutcome ∘ Outcome.pop = Outcome.pop ∘ unretOutcome from rfl,
    ← Option.map_map, h]

mutual
/-- **A term without `return` never returns.** -/
theorem noRet_eval (ctx : Ctx) :
    ∀ (e : Exp) (st : State), noRet e = true → (e.eval ctx st).map unretOutcome = e.eval ctx st
  | .ret _, _, h => by simp [noRet] at h
  | .atom _, _, _ | .bin .., _, _ | .checked .., _, _ | .un .., _, _ | .read _, _, _
  | .borrow .., _, _ | .borrow2 .., _, _ | .slice .., _, _ | .len _, _, _ | .mk .., _, _
  | .ctor .., _, _ | .call .., _, _ | .brk, _, _ | .cont, _, _ => by
    simp only [Exp.eval]
    repeat' split
    all_goals first | rfl | simp [Option.map_map, Function.comp_def, unretOutcome, unretSignal,
      Outcome.value]
  | .letIn _ bound body, st, h => by
    simp only [noRet, Bool.and_eq_true] at h
    have first := noRet_eval ctx bound st.tick h.1
    simp only [Exp.eval]
    split
    · exact map_unret_pop (noRet_eval ctx body _ h.2)
    · rename_i found; rw [found] at first; simp_all [unretOutcome, unretSignal]
    · rfl
  | .assign p rhs, st, h => by
    simp only [noRet] at h
    have first := noRet_eval ctx rhs st.tick h
    simp only [Exp.eval]
    split
    · split
      · simp only [Option.map_map]; rfl
      · rfl
    · rename_i found; rw [found] at first; simp_all [unretOutcome, unretSignal]
    · rfl
  | .seq a b, st, h => by
    simp only [noRet, Bool.and_eq_true] at h
    have first := noRet_eval ctx a st.tick h.1
    simp only [Exp.eval]
    split
    · exact noRet_eval ctx b _ h.2
    · rename_i found; rw [found] at first; simp_all [unretOutcome, unretSignal]
    · rfl
  | .ite c a b, st, h => by
    simp only [noRet, Bool.and_eq_true] at h
    simp only [Exp.eval]
    split
    · exact noRet_eval ctx a _ h.1
    · exact noRet_eval ctx b _ h.2
    · rfl
  | .matchEnum p arms, st, h => by
    simp only [noRet] at h
    simp only [Exp.eval]
    split
    · split
      · exact map_unret_pop (armsNoRet_eval ctx arms _ _ h)
      · rfl
    · rfl
  | .switch a cases arms dflt, st, h => by
    simp only [noRet, Bool.and_eq_true] at h
    simp only [Exp.eval]
    split
    · split
      · exact armsNoRet_eval ctx arms _ _ h.1
      · exact noRet_eval ctx dflt _ h.2
    · rfl
  | .loop ty lo hi limit body, st, h => by
    simp only [noRet] at h
    simp only [Exp.eval]
    split
    · split
      · refine iterate_unret (fun i s => ?_) _ _ _
        exact map_unret_pop (noRet_eval ctx body _ h)
      · rfl
    · rfl

/-- **Arms without `return` never return.** -/
theorem armsNoRet_eval (ctx : Ctx) :
    ∀ (arms : ExpList) (k : Nat) (st : State), armsNoRet arms = true →
      (arms.evalArm ctx k st).map unretOutcome = arms.evalArm ctx k st
  | .nil, _, _, _ => rfl
  | .cons arm rest, k, st, h => by
    simp only [armsNoRet, Bool.and_eq_true] at h
    cases k with
    | zero => exact noRet_eval ctx arm st h.1
    | succ k => exact armsNoRet_eval ctx rest k st h.2
end

/-- A `guard` that passes holds. -/
theorem guard_some {p : Prop} [Decidable p] {u : Unit} (h : (guard p : Option Unit) = some u) :
    p := by
  unfold guard at h
  split at h
  · assumption
  · cases h

mutual
/-- **A term with its tail `return`s made values runs as the term, ending normally where the
term returned.** The parts of the term that are not in tail position have no `return`, so they
run as before by `noRet_eval`. -/
theorem tailValue_eval (ctx : Ctx) :
    ∀ (e e' : Exp) (st : State), tailValue e = some e' →
      e'.eval ctx st = (e.eval ctx st).map unretOutcome
  | .ret a, e', st, h => by
    simp only [tailValue, Option.some.injEq] at h; subst h
    simp only [Exp.eval, Option.map_map]; rfl
  | .atom _, e', st, h | .bin .., e', st, h | .checked .., e', st, h | .un .., e', st, h
  | .read _, e', st, h | .borrow .., e', st, h | .borrow2 .., e', st, h | .slice .., e', st, h
  | .len _, e', st, h | .mk .., e', st, h | .ctor .., e', st, h | .call .., e', st, h
  | .brk, e', st, h | .cont, e', st, h => by
    simp only [tailValue, Option.some.injEq] at h; subst h
    exact (noRet_eval ctx _ st (by simp [noRet])).symm
  | .letIn ty bound body, e', st, h => by
    simp only [tailValue, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨_, plain, body', tail, rfl⟩ := h
    have first := noRet_eval ctx bound st.tick (guard_some plain)
    simp only [Exp.eval]
    split
    · rename_i found
      simp only [found, tailValue_eval ctx body body' _ tail, Option.map_map]; rfl
    · rename_i found; rw [found] at first; exact first.symm
    · rfl
  | .seq a b, e', st, h => by
    simp only [tailValue, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨_, plain, b', tail, rfl⟩ := h
    have first := noRet_eval ctx a st.tick (guard_some plain)
    simp only [Exp.eval]
    split
    · exact tailValue_eval ctx b b' _ tail
    · rename_i found; rw [found] at first; exact first.symm
    · rfl
  | .ite c a b, e', st, h => by
    simp only [tailValue, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨a', tailA, b', tailB, rfl⟩ := h
    simp only [Exp.eval]
    split
    · exact tailValue_eval ctx a a' _ tailA
    · exact tailValue_eval ctx b b' _ tailB
    · rfl
  | .matchEnum p arms, e', st, h => by
    simp only [tailValue, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨arms', tail, rfl⟩ := h
    simp only [Exp.eval]
    split
    · split
      · simp only [tailArms_eval ctx arms arms' _ _ tail, Option.map_map]; rfl
      · rfl
    · rfl
  | .switch a cases arms dflt, e', st, h => by
    simp only [tailValue, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨arms', tailArms', dflt', tailDflt, rfl⟩ := h
    simp only [Exp.eval]
    split
    · split
      · exact tailArms_eval ctx arms arms' _ _ tailArms'
      · exact tailValue_eval ctx dflt dflt' _ tailDflt
    · rfl
  | .assign p rhs, e', st, h => by
    simp only [tailValue, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨_, plain, rfl⟩ := h
    exact (noRet_eval ctx _ st (by simpa [noRet] using guard_some plain)).symm
  | .loop ty lo hi limit body, e', st, h => by
    simp only [tailValue, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨_, plain, rfl⟩ := h
    exact (noRet_eval ctx _ st (by simpa [noRet] using guard_some plain)).symm

/-- Arms with their tail `return`s made values run as the arms, as `tailValue_eval` says. -/
theorem tailArms_eval (ctx : Ctx) :
    ∀ (arms arms' : ExpList) (k : Nat) (st : State), tailArms arms = some arms' →
      arms'.evalArm ctx k st = (arms.evalArm ctx k st).map unretOutcome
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

/-- A call passes what a substitute reads: a reference for each reference parameter, and values
without references. This is a `Prop`. -/
def ArgsPassed (width : Width) (st : State) (sig : Sig) (args : List Atom) : Prop :=
  ∀ vals, args.mapM (Atom.eval width st.cells) = some vals →
    (∀ (i : Nat) (exclusive : Bool) (target : Ty) (v : Val),
      sig.params[i]? = some (.ref exclusive target) → vals[i]? = some v →
        ∃ path, v = .ref path) ∧
    ∀ passed, st.passArgs sig.params vals = some passed →
      ∀ v ∈ passed, Borrow.NoAlias.refFree v = true

/-- A visit that is a call passes what a substitute reads. This is a `Prop`. -/
def passesArgs (width : Width) (visit : Visit) : Prop :=
  match visit.exp with
  | .call _ sig args => ArgsPassed width visit.state sig args
  | _ => True

/-- Each substitute the inliner makes for a call of `sym` runs as the call does, from a state
in which the call passes what the substitute reads, to the same signal, cells and world. This is
a `Prop`. -/
def CallSim (ctx : Ctx) (inlinable : List Fn) (sym : String) : Prop :=
  ∀ (sig : Sig) (args : List Atom) (e : Exp), substitute inlinable sym sig args = some e →
    ∀ (st : State) (out : Core.Outcome), ArgsPassed ctx.width st sig args →
      (Exp.call (.fn sym) sig args).eval ctx st = some out →
        ∃ out', e.eval ctx st = some out' ∧ out.Same out'

/-- What a run gives the inliner, for the symbols `syms` its term calls and the visits `run` of
its run: each substitute for a call of those symbols runs as the call, and each call passes what
a substitute reads. This is proof-only evidence. -/
structure Sound (ctx : Ctx) (inlinable : List Fn) (syms : List String) (run : List Visit) :
    Prop where
  /-- each substitute for a call of the symbols runs as the call -/
  calls : ∀ sym ∈ syms, CallSim ctx inlinable sym
  /-- each call of the run passes what a substitute reads -/
  args : ∀ visit ∈ run, passesArgs ctx.width visit

theorem sameTick {a b : State} (same : a.Same b) : a.tick.Same b.tick := same

theorem samePush {a b : State} (same : a.Same b) (v : Val) : (a.push v).Same (b.push v) :=
  ⟨by simp [State.push, same.1], same.2⟩

theorem samePop {a b : Core.Outcome} (same : a.Same b) : a.pop.Same b.pop :=
  ⟨same.1, by simp [Outcome.pop, State.pop, same.2.1], same.2.2⟩

/-- States with the same cells resolve every place alike. -/
theorem resolve_same {width : Width} {a b : State} (same : a.Same b) (p : Place) :
    p.resolve width b = p.resolve width a := by
  rw [State.eq_addSteps a, State.eq_addSteps b, Place.resolve_addSteps, Place.resolve_addSteps]
  cases a; cases b; simp only [State.Same] at same; simp [same.1, same.2]

/-- States with the same cells and world set a place alike. -/
theorem set_same {a b : State} (same : a.Same b) (path : Path) (v : Val) :
    ∀ a', a.set path v = some a' → ∃ b', b.set path v = some b' ∧ a'.Same b' := by
  intro a' written
  rw [State.eq_addSteps a, State.addSteps_set] at written
  rw [State.eq_addSteps b, State.addSteps_set]
  have reset : ({ a with steps := 0 } : State) = { b with steps := 0 } := by
    cases a; cases b; simp only [State.Same] at same; simp [same.1, same.2]
  rw [reset] at written
  cases found : ({ b with steps := 0 } : State).set path v with
  | none => rw [found] at written; cases written
  | some s =>
    rw [found] at written
    obtain rfl := Option.some.inj written
    exact ⟨_, rfl, rfl, rfl⟩

/-- Iterating loop bodies that run alike from states that differ only in their counts runs
alike, when each iteration's visits satisfy what the bodies assume. -/
theorem iterate_same {small large : Nat → State → Option Core.Outcome}
    {visitBody : Nat → State → List Visit} {good : Visit → Prop}
    (alike : ∀ i st out, (∀ visit ∈ visitBody i st, good visit) → small i st = some out →
      ∀ st', st.Same st' → ∃ out', large i st' = some out' ∧ out.Same out') :
    ∀ (count counter : Nat) (st : State) (out : Core.Outcome),
      (∀ visit ∈ visitIterate visitBody small count counter st, good visit) →
      Exp.iterate small count counter st = some out → ∀ st', st.Same st' →
        ∃ out', Exp.iterate large count counter st' = some out' ∧ out.Same out'
  | 0, _, st, out, _, h, st', same => by
    simp only [Exp.iterate, Option.some.injEq] at h ⊢; subst h
    exact ⟨_, rfl, rfl, same⟩
  | count + 1, counter, st, out, goodAll, h, st', same => by
    simp only [visitIterate, List.mem_append] at goodAll
    simp only [Exp.iterate] at h ⊢
    cases found : small counter st with
    | none => rw [found] at h; cases h
    | some o =>
      rw [found] at h
      obtain ⟨o', ran, sameO⟩ :=
        alike _ _ _ (fun visit member => goodAll visit (.inl member)) found st' same
      rw [ran]
      obtain ⟨signal, s⟩ := o
      obtain ⟨signal', s'⟩ := o'
      obtain ⟨rfl, sameS⟩ := sameO
      cases signal
      case normal v =>
        exact iterate_same alike count (counter + 1) s out
          (fun visit member => goodAll visit (.inr (by rw [found]; exact member))) h s' sameS
      case cont =>
        exact iterate_same alike count (counter + 1) s out
          (fun visit member => goodAll visit (.inr (by rw [found]; exact member))) h s' sameS
      all_goals (cases h; exact ⟨_, rfl, rfl, sameS⟩)

mutual
/-- **The inlined term runs as the term.** A term that runs from a state to an outcome, whose
calls pass a reference for each reference parameter, and whose calls of functions the inliner
may substitute run as their substitutes, runs after inlining from any state with the same cells
and world to an outcome with the same signal, cells and world. The proof follows the term: a
substituted call runs by `CallSim`, and every other node runs as before by `Core.Exp.eval_same`. -/
theorem inlineExp_eval (ctx : Ctx) (inlinable : List Fn) :
    ∀ (e : Exp) (st : State) (out : Core.Outcome),
      Sound ctx inlinable e.callees (visits ctx e st) → e.eval ctx st = some out →
      ∀ st', st.Same st' →
        ∃ out', (inlineExp inlinable e).eval ctx st' = some out' ∧ out.Same out'
  | .atom _, _, _, _, h, _, same | .bin .., _, _, _, h, _, same
  | .checked .., _, _, _, h, _, same | .un .., _, _, _, h, _, same
  | .read _, _, _, _, h, _, same | .borrow .., _, _, _, h, _, same
  | .borrow2 .., _, _, _, h, _, same | .slice .., _, _, _, h, _, same
  | .len _, _, _, _, h, _, same | .mk .., _, _, _, h, _, same
  | .ctor .., _, _, _, h, _, same | .brk, _, _, _, h, _, same
  | .cont, _, _, _, h, _, same | .ret _, _, _, _, h, _, same
  | .call (.externC _) .., _, _, _, h, _, same
  | .call (.syscall _) .., _, _, _, h, _, same => by
    simp only [inlineExp]; exact Exp.eval_same same h
  | .call (.fn sym) sig args, st, out, ⟨calls, good⟩, h, st', same => by
    simp only [inlineExp]
    cases found : substitute inlinable sym sig args with
    | none => exact Exp.eval_same same h
    | some e =>
      have refs : ArgsPassed ctx.width st sig args := by
        simpa [passesArgs] using good ⟨.call (.fn sym) sig args, st⟩ (by simp [visits])
      obtain ⟨out', ran, sameO⟩ :=
        calls sym (by simp [Exp.callees]) sig args e found st out refs h
      obtain ⟨out'', ran', sameO'⟩ := Exp.eval_same same ran
      exact ⟨out'', ran', sameO.trans sameO'⟩
  | .letIn ty bound body, st, out, ⟨calls, good⟩, h, st', same => by
    simp only [Exp.callees, List.mem_append] at calls
    simp only [visits, List.mem_cons, List.mem_append] at good
    simp only [Exp.eval] at h
    simp only [inlineExp, Exp.eval]
    cases found : bound.eval ctx st.tick with
    | none => rw [found] at h; cases h
    | some o =>
      rw [found] at h
      obtain ⟨o', ran, sameO⟩ := inlineExp_eval ctx inlinable bound _ _
          ⟨fun sym member => calls sym (.inl member),
          fun visit member => good visit (.inl (.inr member))⟩ found _ (sameTick same)
      rw [ran]
      obtain ⟨signal, s⟩ := o
      obtain ⟨signal', s'⟩ := o'
      obtain ⟨rfl, sameS⟩ := sameO
      cases signal
      case normal v =>
        simp only [Option.map_eq_some_iff] at h ⊢
        obtain ⟨o2, ran2, rfl⟩ := h
        obtain ⟨o2', ran2', same2⟩ := inlineExp_eval ctx inlinable body _ _
          ⟨fun sym member => calls sym (.inr member),
          fun visit member => good visit (.inr (by rw [found]; exact member))⟩
          ran2 _ (samePush sameS v)
        exact ⟨o2'.pop, ⟨o2', ran2', rfl⟩, samePop same2⟩
      all_goals (cases h; exact ⟨_, rfl, rfl, sameS⟩)
  | .assign p rhs, st, out, ⟨calls, good⟩, h, st', same => by
    simp only [Exp.callees] at calls
    simp only [visits, List.mem_cons] at good
    simp only [Exp.eval] at h
    simp only [inlineExp, Exp.eval]
    cases found : rhs.eval ctx st.tick with
    | none => rw [found] at h; cases h
    | some o =>
      rw [found] at h
      obtain ⟨o', ran, sameO⟩ := inlineExp_eval ctx inlinable rhs _ _ ⟨calls,
          fun visit member => good visit (.inr member)⟩ found _ (sameTick same)
      rw [ran]
      obtain ⟨signal, s⟩ := o
      obtain ⟨signal', s'⟩ := o'
      obtain ⟨rfl, sameS⟩ := sameO
      cases signal
      case normal v =>
        simp only at h ⊢
        rw [resolve_same sameS]
        split at h
        · rename_i path resolved
          simp only [resolved, Option.map_eq_some_iff] at h ⊢
          obtain ⟨s2, written, rfl⟩ := h
          obtain ⟨s2', written', same2⟩ := set_same sameS path v s2 written
          exact ⟨_, ⟨s2', written', rfl⟩, rfl, same2⟩
        · cases h
      all_goals (cases h; exact ⟨_, rfl, rfl, sameS⟩)
  | .seq first second, st, out, ⟨calls, good⟩, h, st', same => by
    simp only [Exp.callees, List.mem_append] at calls
    simp only [visits, List.mem_cons, List.mem_append] at good
    simp only [Exp.eval] at h
    simp only [inlineExp, Exp.eval]
    cases found : first.eval ctx st.tick with
    | none => rw [found] at h; cases h
    | some o =>
      rw [found] at h
      obtain ⟨o', ran, sameO⟩ := inlineExp_eval ctx inlinable first _ _
          ⟨fun sym member => calls sym (.inl member),
          fun visit member => good visit (.inl (.inr member))⟩ found _ (sameTick same)
      rw [ran]
      obtain ⟨signal, s⟩ := o
      obtain ⟨signal', s'⟩ := o'
      obtain ⟨rfl, sameS⟩ := sameO
      cases signal
      case normal v =>
        exact inlineExp_eval ctx inlinable second _ _ ⟨fun sym member => calls sym (.inr member),
          fun visit member => good visit (.inr (by rw [found]; exact member))⟩ h _ sameS
      all_goals (cases h; exact ⟨_, rfl, rfl, sameS⟩)
  | .ite cond a b, st, out, ⟨calls, good⟩, h, st', same => by
    simp only [Exp.callees, List.mem_append] at calls
    simp only [visits, List.mem_cons] at good
    simp only [Exp.eval] at h
    simp only [inlineExp, Exp.eval]
    rw [← same.1]
    split at h
    · rename_i isTrue
      exact inlineExp_eval ctx inlinable a _ _ ⟨fun sym member => calls sym (.inl member),
          fun visit member => good visit (.inr (by rw [isTrue]; exact member))⟩ h _
        (sameTick same)
    · rename_i isFalse
      exact inlineExp_eval ctx inlinable b _ _ ⟨fun sym member => calls sym (.inr member),
          fun visit member => good visit (.inr (by rw [isFalse]; exact member))⟩ h _
        (sameTick same)
    · cases h
  | .matchEnum scrut arms, st, out, ⟨calls, good⟩, h, st', same => by
    simp only [Exp.callees] at calls
    simp only [visits, List.mem_cons] at good
    simp only [Exp.eval] at h
    simp only [inlineExp, Exp.eval]
    rw [resolve_same same]
    split at h
    · rename_i path resolved
      have get : st'.get path = st.get path := by
        simp only [State.get, State.cellAt, same.1]
      rw [get]
      split at h
      · rename_i tag payload got
        simp only [Option.map_eq_some_iff] at h ⊢
        obtain ⟨o, ran, rfl⟩ := h
        obtain ⟨o', ran', sameO⟩ := inlineArms_eval ctx inlinable arms _ _ _ ⟨calls,
          fun visit member => good visit (.inr (by rw [resolved]; simp only [got]; exact member))⟩
          ran _ (samePush (sameTick same) payload)
        exact ⟨o'.pop, ⟨o', ran', rfl⟩, samePop sameO⟩
      · cases h
    · cases h
  | .switch scrut cases arms dflt, st, out, ⟨calls, good⟩, h, st', same => by
    simp only [Exp.callees, List.mem_append] at calls
    simp only [visits, List.mem_cons] at good
    simp only [Exp.eval] at h
    simp only [inlineExp, Exp.eval]
    rw [← same.1]
    split at h
    · rename_i n found
      split at h
      · rename_i k picked
        exact inlineArms_eval ctx inlinable arms _ _ _ ⟨fun sym member => calls sym (.inl member),
          fun visit member => good visit (.inr (by rw [found]; simp only [picked]; exact member))⟩
          h _ (sameTick same)
      · rename_i none'
        exact inlineExp_eval ctx inlinable dflt _ _ ⟨fun sym member => calls sym (.inr member),
          fun visit member => good visit (.inr (by rw [found]; simp only [none']; exact member))⟩
          h _ (sameTick same)
    · cases h
  | .loop ty lo hi limit body, st, out, ⟨calls, good⟩, h, st', same => by
    simp only [Exp.callees] at calls
    simp only [visits, List.mem_cons] at good
    simp only [Exp.eval] at h
    simp only [inlineExp, Exp.eval]
    rw [← same.1]
    split at h
    · rename_i l u lOk uOk
      split at h
      · rename_i fits
        simp only [fits, ↓reduceIte]
        refine iterate_same (good := passesArgs ctx.width)
          (fun i s o goodBody ran s' sameS => ?_) _ _ _ _
          (fun visit member => good visit (.inr (by
            rw [lOk, uOk]; simp only [fits, ↓reduceIte]; exact member))) h _ (sameTick same)
        simp only [Option.map_eq_some_iff] at ran ⊢
        obtain ⟨o', ran, rfl⟩ := ran
        obtain ⟨o'', ran', sameO⟩ := inlineExp_eval ctx inlinable body _ _ ⟨calls,
          goodBody⟩ ran _
          (samePush sameS _)
        exact ⟨o''.pop, ⟨o'', ran', rfl⟩, samePop sameO⟩
      · cases h
    · cases h

/-- The inlined arms run as the arms, as `inlineExp_eval` says of a term. -/
theorem inlineArms_eval (ctx : Ctx) (inlinable : List Fn) :
    ∀ (arms : ExpList) (k : Nat) (st : State) (out : Core.Outcome),
      Sound ctx inlinable arms.callees (visitArm ctx arms k st) →
      arms.evalArm ctx k st = some out → ∀ st', st.Same st' →
        ∃ out', (inlineArms inlinable arms).evalArm ctx k st' = some out' ∧ out.Same out'
  | .nil, _, _, _, _, h, _, _ => by simp [ExpList.evalArm] at h
  | .cons arm rest, k, st, out, ⟨calls, good⟩, h, st', same => by
    simp only [ExpList.callees, List.mem_append] at calls
    simp only [inlineArms]
    cases k with
    | zero =>
      exact inlineExp_eval ctx inlinable arm _ _ ⟨fun sym member => calls sym (.inl member),
          fun visit member => good visit (by simp only [visitArm]; exact member)⟩ h _ same
    | succ k =>
      exact inlineArms_eval ctx inlinable rest k _ _ ⟨fun sym member => calls sym (.inr member),
          fun visit member => good visit (by simp only [visitArm]; exact member)⟩ h _ same
end

/-! ## The theorem of a function -/

/-- Each substitute for a call of `g` runs as the call does, from a state in which the call
passes what the substitute reads. This is a `Prop`. -/
def SubstitutesRun (ctx : Ctx) (g : Fn) : Prop :=
  ∀ (args : List Atom) (e : Exp), substituteFn g args = some e →
    ∀ (st : State) (out : Core.Outcome), ArgsPassed ctx.width st g.sig args →
      (Exp.call (.fn g.name) g.sig args).eval ctx st = some out →
      ∃ out', e.eval ctx st = some out' ∧ out.Same out'

/-- **A substitute runs as the call it replaces**: each substitute for a call of a function that
passes the checks, whose symbol means its body and whose callees give back no reference, runs as
the call, when the call passes a reference for each reference parameter and values without
references. -/
def Call.Statement : Prop :=
  ∀ (ctx : Ctx) (callable : List (String × Sig)) (g : Fn), checked ctx.width callable g →
    ctx.env g.name = g.meaning ctx → (∀ sym ∈ g.body.callees, RefFree (ctx.env sym)) →
    SubstitutesRun ctx g

/-- A run of a function: the context, the function, its arguments and the world it starts in.
This is data. -/
structure Run where
  /-- the context of the run -/
  ctx : Ctx
  /-- the function that runs -/
  fn : Fn
  /-- its arguments -/
  args : List Val
  /-- the world it starts in -/
  world : World

/-- What a run of a checked function assumes. This is proof-only evidence. -/
structure Run.Premises (run : Run) (callable : List (String × Sig)) : Prop where
  /-- the function passes the checks -/
  checked : checked run.ctx.width callable run.fn
  /-- the arguments hold no reference -/
  args : ∀ v ∈ run.args, Borrow.NoAlias.refFree v = true
  /-- the functions the body calls give back no reference when passed none -/
  calleesRefFree : ∀ sym ∈ run.fn.body.callees, RefFree (run.ctx.env sym)

/-- **A checked function passes what a substitute reads**: every call in a run of a function that
passes the checks, from arguments without references and with callees that give back none,
passes a reference for each reference parameter and values without references. -/
def RefArgs.Statement : Prop :=
  ∀ (run : Run) (callable : List (String × Sig)), run.Premises callable →
    ∀ visit ∈ Borrow.NoAlias.fnVisits run.ctx run.fn run.args run.world,
      passesArgs run.ctx.width visit

/-- The final values of a function's parameters depend only on the cells. -/
theorem finalValues_cells {a b : State} (cells : a.cells = b.cells) :
    ∀ (tys : List Ty) (next : Nat), finalValues a tys next = finalValues b tys next
  | [], _ => rfl
  | ty :: tys, next => by
    have cellAt : ∀ level, a.cellAt level = b.cellAt level := by
      intro level; simp only [State.cellAt, cells]
    simp only [finalValues, cellAt, finalValues_cells cells tys]

/-- The substitute for a call of a function the inliner may substitute is one for a function
that `callees` gives. -/
theorem substitute_callee {inlinable : List Fn} {f : Fn} {sym : String} {sig : Sig}
    {args : List Atom} {e : Exp} (called : sym ∈ f.body.callees)
    (found : substitute inlinable sym sig args = some e) :
    ∃ g ∈ callees inlinable f, g.name = sym ∧ g.sig = sig ∧ substituteFn g args = some e := by
  simp only [substitute, Option.bind_eq_bind, Option.bind_eq_some_iff] at found
  obtain ⟨g, picked, _, sameSig, sub⟩ := found
  have member := List.mem_of_find?_eq_some picked
  have chosen := List.find?_some picked
  simp only [Bool.and_eq_true, beq_iff_eq] at chosen
  refine ⟨g, ?_, chosen.2, by simpa using guard_some sameSig, sub⟩
  simp only [callees, List.mem_filter, member, chosen.1, chosen.2, Bool.true_and, true_and]
  simpa using called

/-- **The inliner keeps the meaning of a function**, when every substitute runs as the call it
replaces and every call of a checked function passes references where they are taken. The run
of the inlined body follows the run of the body by `inlineExp_eval`, so it ends with the same
signal, cells and world, and so with the same result, final values and world. -/
theorem statement_of_call (call : Call.Statement) (refArgs : RefArgs.Statement) : Statement := by
  intro ctx callable inlinable f args world r premises free called
  unfold Fn.meaning at called ⊢
  simp only
  cases entryFound : entryCells f.sig.params args 0 with
  | none => rw [entryFound] at called; cases called
  | some entry =>
    rw [entryFound] at called
    simp only at called ⊢
    cases ran : f.body.eval ctx
        { cells := entry.params.reverse ++ entry.targets.reverse, world, steps := 0 } with
    | none => rw [ran] at called; cases called
    | some out =>
      rw [ran] at called
      -- every substituted call runs as the call, and every call passes references
      have calls : ∀ sym ∈ f.body.callees, CallSim ctx inlinable sym := by
        intro sym member sig args' e found st o refs ranCall
        obtain ⟨g, isCallee, named, sameSig, sub⟩ := substitute_callee member found
        subst named sameSig
        exact call ctx callable g (premises.inlinableChecked g isCallee)
          (premises.envMeans g isCallee) (fun sym called => premises.calleesRefFree sym
            (List.mem_append_right _ (List.mem_flatMap.mpr ⟨g, isCallee, called⟩)))
          args' e sub st o refs ranCall
      have good : ∀ visit ∈ visits ctx f.body
          { cells := entry.params.reverse ++ entry.targets.reverse, world, steps := 0 },
          passesArgs ctx.width visit := by
        intro visit member
        exact refArgs ⟨ctx, f, args, world⟩ callable ⟨premises.fnChecked, free,
          fun sym called => premises.calleesRefFree sym (List.mem_append_left _ called)⟩ visit
          (by simp only [Borrow.NoAlias.fnVisits, entryFound]; exact member)
      obtain ⟨out', ranInlined, same⟩ :=
        inlineExp_eval ctx inlinable f.body _ _ ⟨calls,
          good⟩ ran _ (State.Same.refl _)
      rw [ranInlined]
      simp only
      rw [← same.1, finalValues_cells same.2.1.symm, ← same.2.2]
      simp only at called
      cases hasResult : out.signal.result with
      | none => rw [hasResult] at called; cases called
      | some result =>
        cases hasFinals : finalValues out.state f.sig.params 0 with
        | none => rw [hasResult, hasFinals] at called; cases called
        | some finals =>
          rw [hasResult, hasFinals] at called
          cases called
          rfl

end Millipede.Inline

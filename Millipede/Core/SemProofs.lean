module

public import Millipede.Core.Sem
public import Millipede.Core.Cost
public import Millipede.Core.LayoutProofs

/-!
# Facts about Core evaluation

This module holds the shared proof foundations for Core evaluation and the function-level
extensionality, world-relation, and extern-call theorems built on them.

- Monadic and list-mapping inversion lemmas: `mapM_option_cons_inv`, `mapM_option_length`,
  `mapM_option_getElem?`, `except_bind_eq_ok_iff`, and `except_map_eq_ok_iff`.
- Arm lookup and universal quantification over `ExpList`: `ExpList.armAt`, `ExpList.Forall`,
  `ExpList.evalArm_eq`, `ExpList.evalArm_of_armAt`, `ExpList.evalArm_eq_some_iff`,
  `ExpList.mem_of_armAt`, and `ExpList.all_of_armAt`.
- Loop iteration combinators: `IterateSpec`, `Exp.iterate_inv`, `Exp.iterate_congr`, and
  `Exp.iterate_map`.
- Structural Hoare induction on `Exp.eval`: `EvalRules` and `Exp.eval_hoare`.
- Call-boundary specifications: `State.passArgs_iff_forall₂`, `State.passArgs_length`,
  `State.writeBack_fold_inv`, `State.writeBack_rel`, `State.writeBack_map`, `EntryCellsSpec`, and
  `entryCells_spec`.
- Function extensionality and world preservation: `Fn.meaning_congr`, `Fn.meaning_keeps`,
  `Fn.meaning_world`, and `Fn.meaning_appendsOnly`, plus scalar extern-call lemmas
  `externParam_scalar` and `externResult_scalar`.
-/

namespace Millipede.Core

/-! ## Monadic and list-mapping inversion -/

/-- Mapping a partial function over a cons cell succeeds with a cons cell iff the head and tail
both succeed with the corresponding components. -/
public theorem mapM_option_cons_inv {α β : Type} {f : α → Option β} {a : α} {as : List α} {v : β}
    {vs : List β} : (a :: as).mapM f = some (v :: vs) ↔ f a = some v ∧ as.mapM f = some vs := by
  constructor
  · intro h
    simp only [List.mapM_cons, bind, Option.bind] at h
    cases ha : f a with
    | none => simp [ha] at h
    | some v' =>
      simp only [ha] at h
      cases has : as.mapM f with
      | none => simp [has] at h
      | some vs' =>
        simp only [has, pure, Option.some.injEq, List.cons.injEq] at h
        exact ⟨by simp [← h.1], by simp [← h.2]⟩
  · rintro ⟨ha, has⟩
    simp [List.mapM_cons, ha, has]

/-- A successful `List.mapM` into `Option` preserves list length. -/
public theorem mapM_option_length {α β : Type} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys → ys.length = xs.length
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [List.mapM_nil] at h
  | a :: as, [], h => by
    simp only [List.mapM_cons, bind, Option.bind] at h
    cases ha : f a with
    | none => simp [ha] at h
    | some _ =>
      simp only [ha] at h
      cases has : as.mapM f with
      | none => simp [has] at h
      | some _ => simp [has] at h
  | _ :: xs, _ :: ys, h => by
    have ⟨_, hys⟩ := mapM_option_cons_inv.mp h
    simp [mapM_option_length hys]

/-- Reading position `k` of a successful `Option`-valued `List.mapM` yields the mapped element from
position `k` of the input list. -/
public theorem mapM_option_getElem? {α β : Type} {f : α → Option β} {w : β} :
    ∀ {xs : List α} {vs : List β} {k : Nat},
      xs.mapM f = some vs → vs[k]? = some w → ∃ a, xs[k]? = some a ∧ f a = some w
  | [], [], _, _, hw => by cases hw
  | [], _ :: _, _, hm, _ | _ :: _, [], _, hm, _ => by
    have hlen := mapM_option_length hm
    simp at hlen
  | a :: as, v :: vs, k, hm, hw => by
    have ⟨hv, hvs⟩ := mapM_option_cons_inv.mp hm
    cases k with
    | zero =>
      cases hw
      exact ⟨a, rfl, hv⟩
    | succ k => exact mapM_option_getElem? (xs := as) hvs hw

/-- Binding an `Except` computation yields `.ok b` iff the first step yields `.ok a` and the
continuation yields `.ok b`. -/
public theorem except_bind_eq_ok_iff {ε α β : Type} {m : Except ε α} {f : α → Except ε β} {b : β} :
    (m >>= f) = .ok b ↔ ∃ a, m = .ok a ∧ f a = .ok b := by
  cases m with
  | error e => simp [bind, Except.bind]
  | ok a => simp [bind, Except.bind]

/-- Mapping a function over an `Except` computation yields `.ok b` iff the computation yields
`.ok a` with `f a = b`. -/
public theorem except_map_eq_ok_iff {ε α β : Type} {f : α → β} {m : Except ε α} {b : β} :
    (f <$> m) = .ok b ↔ ∃ a, m = .ok a ∧ f a = b := by
  cases m with
  | error e => simp [Functor.map, Except.map]
  | ok a => simp [Functor.map, Except.map]

/-! ## Arms of an `ExpList` -/

/-- Look up arm `k` of an `ExpList`, or `none` when `k` is out of range. -/
@[expose]
public def ExpList.armAt : ExpList → Nat → Option Exp
  | .nil, _ => none
  | .cons arm _, 0 => some arm
  | .cons _ rest, k + 1 => rest.armAt k

/-- Evaluating arm `k` matches looking up `armAt` and evaluating the resulting expression. -/
public theorem ExpList.evalArm_eq (ctx : Ctx) :
    ∀ (arms : ExpList) (k : Nat) (st : State),
      arms.evalArm ctx k st = (arms.armAt k).bind fun arm => arm.eval ctx st
  | .nil, _, _ => rfl
  | .cons _ _, 0, _ => rfl
  | .cons _ rest, k + 1, st => rest.evalArm_eq ctx k st

/-- Evaluating an arm present at index `k` reduces directly to evaluating that arm. -/
public theorem ExpList.evalArm_of_armAt {ctx : Ctx} {arms : ExpList} {k : Nat} {arm : Exp}
    {st : State} (hat : arms.armAt k = some arm) : arms.evalArm ctx k st = arm.eval ctx st := by
  rw [arms.evalArm_eq, hat]
  rfl

/-- Evaluating arm `k` produces `out` iff arm `k` exists and evaluates to `out`. -/
public theorem ExpList.evalArm_eq_some_iff {ctx : Ctx} {arms : ExpList} {k : Nat} {st : State}
    {out : Outcome} :
    arms.evalArm ctx k st = some out ↔
      ∃ arm, arms.armAt k = some arm ∧ arm.eval ctx st = some out := by
  rw [arms.evalArm_eq, Option.bind_eq_some_iff]

/-- Every arm of an `ExpList` satisfies `P`. This is a `Prop`. -/
@[expose]
public def ExpList.Forall (P : Exp → Prop) : ExpList → Prop
  | .nil => True
  | .cons arm rest => P arm ∧ rest.Forall P

/-- Extract `P arm` from `arms.Forall P` when `arms.armAt k = some arm`. -/
public theorem ExpList.Forall.at {P : Exp → Prop} :
    ∀ {arms : ExpList} {k : Nat} {arm : Exp}, arms.Forall P → arms.armAt k = some arm → P arm
  | .nil, _, _, _, hat => by cases hat
  | .cons _ _, 0, _, all, hat => by
    cases hat
    exact all.1
  | .cons _ rest, k + 1, _, all, hat => all.2.at hat

/-- Membership in a list collected recursively over `ExpList` follows from membership in any
indexed arm. -/
public theorem ExpList.mem_of_armAt {α : Type} {f : Exp → List α} {fs : ExpList → List α}
    (hcons : ∀ arm rest, fs (.cons arm rest) = f arm ++ fs rest) :
    ∀ {arms : ExpList} {k : Nat} {arm : Exp},
      arms.armAt k = some arm → ∀ {x : α}, x ∈ f arm → x ∈ fs arms
  | .nil, _, _, hat, _, _ => by cases hat
  | .cons _ rest, 0, _, hat, x, hx => by
    cases hat
    rw [hcons]
    exact List.mem_append_left _ hx
  | .cons _ rest, k + 1, _, hat, x, hx => by
    rw [hcons]
    exact List.mem_append_right _ (ExpList.mem_of_armAt (arms := rest) hcons hat hx)

/-- A boolean conjunction collected recursively over `ExpList` holds for any indexed arm. -/
public theorem ExpList.all_of_armAt {f : Exp → Bool} {fs : ExpList → Bool}
    (hcons : ∀ arm rest, fs (.cons arm rest) = (f arm && fs rest)) :
    ∀ {arms : ExpList} {k : Nat} {arm : Exp},
      arms.armAt k = some arm → fs arms = true → f arm = true
  | .nil, _, _, hat, _ => by cases hat
  | .cons _ rest, 0, _, hat, hall => by
    cases hat
    rw [hcons, Bool.and_eq_true] at hall
    exact hall.1
  | .cons _ rest, k + 1, _, hat, hall => by
    rw [hcons, Bool.and_eq_true] at hall
    exact ExpList.all_of_armAt (arms := rest) hcons hat hall.2

/-! ## Loop iteration combinators -/

/-- Specification for `Exp.iterate_inv`: `inv rem counter st` is maintained across continuing
iterations and implies `post` on exit by exhaustion, `break`, or `return`. This is proof-only
evidence. -/
public structure IterateSpec (body : Nat → State → Option Outcome) (inv : Nat → Nat → State → Prop)
    (post : Outcome → Prop) : Prop where
  /-- exhausting the remaining count establishes `post` with unit outcome -/
  done : ∀ {counter st}, inv 0 counter st → post ⟨.normal .unit, st⟩
  /-- a normal or `continue` iteration preserves `inv` for the next counter -/
  cont :
    ∀ {rem counter st out},
      inv (rem + 1) counter st →
        body counter st = some out →
        (out.signal = .cont ∨ ∃ v, out.signal = .normal v) → inv rem (counter + 1) out.state
  /-- a `break` iteration establishes `post` with unit outcome -/
  brk :
    ∀ {rem counter st st'},
      inv (rem + 1) counter st → body counter st = some ⟨.brk, st'⟩ → post ⟨.normal .unit, st'⟩
  /-- a `return` iteration establishes `post` with that return outcome -/
  ret :
    ∀ {rem counter st v st'},
      inv (rem + 1) counter st → body counter st = some ⟨.ret v, st'⟩ → post ⟨.ret v, st'⟩

/-- Build an `IterateSpec` from a counter-independent state invariant `P` preserved by every body
iteration. -/
public theorem IterateSpec.ofState {body : Nat → State → Option Outcome} {P : State → Prop}
    (step : ∀ i st out, P st → body i st = some out → P out.state) :
    IterateSpec body (fun _ _ st => P st) (fun out => P out.state)
    where
  done h := h
  cont h ran _ := step _ _ _ h ran
  brk h ran := step _ _ ⟨.brk, _⟩ h ran
  ret h ran := step _ _ ⟨.ret _, _⟩ h ran

/-- Parametric invariant theorem for `Exp.iterate`: if `spec` holds and `inv count counter st`
holds initially, then any outcome of `Exp.iterate body count counter st` satisfies `post`. -/
public theorem Exp.iterate_inv {body : Nat → State → Option Outcome}
    {inv : Nat → Nat → State → Prop} {post : Outcome → Prop} (spec : IterateSpec body inv post) :
    ∀ {count counter : Nat} {st : State} {out : Outcome},
      inv count counter st → Exp.iterate body count counter st = some out → post out
  | 0, _, _, _, init, ran => by
    cases ran
    exact spec.done init
  | count + 1, counter, st, out, init, ran => by
    simp only [Exp.iterate] at ran
    cases hb : body counter st with
    | none => simp [hb] at ran
    | some o =>
      rw [hb] at ran
      obtain ⟨signal, st'⟩ := o
      cases signal with
      | normal v => exact Exp.iterate_inv spec (spec.cont init hb (.inr ⟨v, rfl⟩)) ran
      | cont => exact Exp.iterate_inv spec (spec.cont init hb (.inl rfl)) ran
      | brk =>
        cases ran
        exact spec.brk init hb
      | ret v =>
        cases ran
        exact spec.ret init hb

/-- Iterating a loop body that agrees with another on states satisfying an invariant `P` and
preserves `P` produces the same outcome. -/
public theorem Exp.iterate_congr {body body' : Nat → State → Option Outcome} {P : State → Prop}
    (same : ∀ i st out, P st → body i st = some out → body' i st = some out)
    (keeps : ∀ i st out, P st → body i st = some out → P out.state) :
    ∀ {count counter : Nat} {st : State} {out : Outcome},
      P st →
        Exp.iterate body count counter st = some out → Exp.iterate body' count counter st = some out
  | 0, _, _, _, _, h => h
  | count + 1, counter, st, out, holds, h => by
    simp only [Exp.iterate] at h ⊢
    cases hb : body counter st with
    | none => simp [hb] at h
    | some o =>
      rw [hb] at h
      rw [same counter st o holds hb]
      obtain ⟨signal, st'⟩ := o
      cases signal <;>
        first
        | exact Exp.iterate_congr same keeps (keeps counter st _ holds hb) h
        | exact h

/-- Iterating a loop body that commutes with a state transformation `f` commutes with `f` on the
resulting outcome. -/
public theorem Exp.iterate_map {body : Nat → State → Option Outcome} (f : State → State)
    (comm : ∀ i st, body i (f st) = (body i st).map fun o => { o with state := f o.state }) :
    ∀ (count counter : Nat) (st : State),
      Exp.iterate body count counter (f st) =
        (Exp.iterate body count counter st).map fun o => { o with state := f o.state }
  | 0, _, _ => rfl
  | count + 1, counter, st => by
    simp only [Exp.iterate, comm]
    cases body counter st with
    | none => rfl
    | some o =>
      obtain ⟨signal, st'⟩ := o
      cases signal <;> simp only [Option.map_some] <;>
        first
        | rfl
        | exact Exp.iterate_map f comm count (counter + 1) st'

/-! ## Structural Hoare induction on `Exp.eval` -/

/-- Per-constructor obligations for `Exp.eval_hoare`, with each operational step of `Exp.eval`
already inverted into its component hypotheses. This is proof-only evidence. -/
public structure EvalRules (ctx : Ctx) (P : Exp → State → Outcome → Prop) : Prop where
  /-- leaf expressions satisfy `P` -/
  leaf :
    ∀ {e st out},
      (match e with
        | .call .. | .letIn .. | .assign .. | .seq .. | .ite .. | .matchEnum .. | .switch .. |
          .loop .. => False
        | _ => True) →
        e.eval ctx st = some out → P e st out
  /-- a call expression satisfies `P` given its evaluated arguments, passed values, call result,
  and write-back state -/
  call :
    ∀ {callee sig args st vals passed r st'},
      args.mapM (Atom.eval ctx.width st.cells) = some vals →
        st.passArgs sig.params vals = some passed →
        ctx.call callee sig passed st.world = some r →
        st.writeBack sig.params vals r.finals = some st' →
        P (.call callee sig args) st
          (.value r.result
            { st' with
              world := r.world, steps := st.steps + 1 })
  /-- a `letIn` whose bound expression finishes normally satisfies `P` -/
  letIn :
    ∀ {ty bound body st v st1 o},
      (∀ {s out}, bound.eval ctx s = some out → P bound s out) →
        (∀ {s out}, body.eval ctx s = some out → P body s out) →
        bound.eval ctx st.tick = some ⟨.normal v, st1⟩ →
        body.eval ctx (st1.push v) = some o → P (.letIn ty bound body) st o.pop
  /-- a `letIn` whose bound expression exits early satisfies `P` -/
  letInEarly :
    ∀ {ty bound body st out},
      (∀ {s o}, bound.eval ctx s = some o → P bound s o) →
        bound.eval ctx st.tick = some out →
        (∀ v, out.signal ≠ .normal v) → P (.letIn ty bound body) st out
  /-- an assignment whose right-hand side finishes normally satisfies `P` -/
  assign :
    ∀ {place rhs st v st1 path st2},
      (∀ {s o}, rhs.eval ctx s = some o → P rhs s o) →
        rhs.eval ctx st.tick = some ⟨.normal v, st1⟩ →
        place.resolve ctx.width st1 = some path →
        st1.set path v = some st2 → P (.assign place rhs) st (.value .unit st2)
  /-- an assignment whose right-hand side exits early satisfies `P` -/
  assignEarly :
    ∀ {place rhs st out},
      (∀ {s o}, rhs.eval ctx s = some o → P rhs s o) →
        rhs.eval ctx st.tick = some out →
        (∀ v, out.signal ≠ .normal v) → P (.assign place rhs) st out
  /-- a sequence whose first expression finishes normally satisfies `P` -/
  seq :
    ∀ {first second st v st1 out},
      (∀ {s o}, first.eval ctx s = some o → P first s o) →
        (∀ {s o}, second.eval ctx s = some o → P second s o) →
        first.eval ctx st.tick = some ⟨.normal v, st1⟩ →
        second.eval ctx st1 = some out → P (.seq first second) st out
  /-- a sequence whose first expression exits early satisfies `P` -/
  seqEarly :
    ∀ {first second st out},
      (∀ {s o}, first.eval ctx s = some o → P first s o) →
        first.eval ctx st.tick = some out →
        (∀ v, out.signal ≠ .normal v) → P (.seq first second) st out
  /-- a conditional taking its true branch satisfies `P` -/
  iteTrue :
    ∀ {cond thenBranch elseBranch st out},
      (∀ {s o}, thenBranch.eval ctx s = some o → P thenBranch s o) →
        cond.evalScalar ctx.width st.cells .bool = some 1 →
        thenBranch.eval ctx st.tick = some out → P (.ite cond thenBranch elseBranch) st out
  /-- a conditional taking its false branch satisfies `P` -/
  iteFalse :
    ∀ {cond thenBranch elseBranch st out},
      (∀ {s o}, elseBranch.eval ctx s = some o → P elseBranch s o) →
        cond.evalScalar ctx.width st.cells .bool = some 0 →
        elseBranch.eval ctx st.tick = some out → P (.ite cond thenBranch elseBranch) st out
  /-- an enum match satisfies `P` given the resolved scrutinee, tag, payload, and matched arm -/
  matchEnum :
    ∀ {scrut arms st path tag payload arm o},
      (∀ {s out}, arm.eval ctx s = some out → P arm s out) →
        scrut.resolve ctx.width st = some path →
        st.get path = some (.enum tag payload) →
        arms.armAt tag = some arm →
        arm.eval ctx (st.tick.push payload) = some o → P (.matchEnum scrut arms) st o.pop
  /-- a switch matching case `k` satisfies `P` given the matched arm -/
  switchCase :
    ∀ {scrut cases arms dflt st n k arm out},
      (∀ {s o}, arm.eval ctx s = some o → P arm s o) →
        scrut.evalNat ctx.width st.cells = some n →
        firstCase cases n = some k →
        arms.armAt k = some arm →
        arm.eval ctx st.tick = some out → P (.switch scrut cases arms dflt) st out
  /-- a switch falling through to its default branch satisfies `P` -/
  switchDefault :
    ∀ {scrut cases arms dflt st n out},
      (∀ {s o}, dflt.eval ctx s = some o → P dflt s o) →
        scrut.evalNat ctx.width st.cells = some n →
        firstCase cases n = none →
        dflt.eval ctx st.tick = some out → P (.switch scrut cases arms dflt) st out
  /-- a loop satisfies `P` given its evaluated bounds, limit check, and iteration outcome -/
  loop :
    ∀ {ty lo hi limit body st loVal hiVal out},
      (∀ {s o}, body.eval ctx s = some o → P body s o) →
        lo.evalScalar ctx.width st.cells ty = some loVal →
        hi.evalScalar ctx.width st.cells ty = some hiVal →
        hiVal - loVal ≤ limit →
        Exp.iterate (fun i s => (body.eval ctx (s.push (.scalar ty i))).map Outcome.pop)
            (hiVal - loVal) loVal st.tick =
          some out →
        P (.loop ty lo hi limit body) st out

mutual
/-- Structural induction on Core evaluation `Exp.eval`: if every constructor satisfies `rules`,
then `P e st out` holds for every run `e.eval ctx st = some out`. -/
public theorem Exp.eval_hoare {ctx : Ctx} {P : Exp → State → Outcome → Prop}
    (rules : EvalRules ctx P) :
    ∀ (e : Exp) (st : State) (out : Outcome), e.eval ctx st = some out → P e st out
  | .call .., _, _, h => by
    simp only [Exp.eval] at h
    (repeat' split at h) <;> try contradiction
    obtain ⟨_, written, rfl⟩ := Option.map_eq_some_iff.mp h
    exact rules.call ‹_› ‹_› ‹_› written
  | .letIn _ bound body, _, _, h => by
    simp only [Exp.eval] at h
    split at h <;> try contradiction
    · obtain ⟨_, ranBody, rfl⟩ := Option.map_eq_some_iff.mp h
      exact
        rules.letIn (fun ran => Exp.eval_hoare rules bound _ _ ran)
          (fun ran => Exp.eval_hoare rules body _ _ ran) ‹_› ranBody
    · rename_i notNorm ranBound
      cases h
      exact rules.letInEarly (fun ran => Exp.eval_hoare rules bound _ _ ran) ranBound notNorm
  | .assign _ rhs, _, _, h => by
    simp only [Exp.eval] at h
    split at h <;> try contradiction
    · split at h <;> try contradiction
      obtain ⟨_, hset, rfl⟩ := Option.map_eq_some_iff.mp h
      exact rules.assign (fun ran => Exp.eval_hoare rules rhs _ _ ran) ‹_› ‹_› hset
    · rename_i notNorm ranRhs
      cases h
      exact rules.assignEarly (fun ran => Exp.eval_hoare rules rhs _ _ ran) ranRhs notNorm
  | .seq first second, _, _, h => by
    simp only [Exp.eval] at h
    split at h <;> try contradiction
    · exact
        rules.seq (fun ran => Exp.eval_hoare rules first _ _ ran)
          (fun ran => Exp.eval_hoare rules second _ _ ran) ‹_› h
    · rename_i notNorm ranFirst
      cases h
      exact rules.seqEarly (fun ran => Exp.eval_hoare rules first _ _ ran) ranFirst notNorm
  | .ite _ a b, _, _, h => by
    simp only [Exp.eval] at h
    split at h <;> try contradiction
    · exact rules.iteTrue (fun ran => Exp.eval_hoare rules a _ _ ran) ‹_› h
    · exact rules.iteFalse (fun ran => Exp.eval_hoare rules b _ _ ran) ‹_› h
  | .matchEnum _ arms, _, _, h => by
    simp only [Exp.eval] at h
    (repeat' split at h) <;> try contradiction
    obtain ⟨_, ranArm, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨_, hat, ran⟩ := ExpList.evalArm_eq_some_iff.mp ranArm
    exact rules.matchEnum ((ExpList.evalArm_hoare rules arms).at hat) ‹_› ‹_› hat ran
  | .switch _ _ arms dflt, _, _, h => by
    simp only [Exp.eval] at h
    (repeat' split at h) <;> try contradiction
    · obtain ⟨_, hat, ran⟩ := ExpList.evalArm_eq_some_iff.mp h
      exact rules.switchCase ((ExpList.evalArm_hoare rules arms).at hat) ‹_› ‹_› hat ran
    · exact rules.switchDefault (fun ran => Exp.eval_hoare rules dflt _ _ ran) ‹_› ‹_› h
  | .loop _ _ _ limit body, _, _, h => by
    have _ := limit
    simp only [Exp.eval] at h
    (repeat' split at h) <;> try contradiction
    exact rules.loop (fun ran => Exp.eval_hoare rules body _ _ ran) ‹_› ‹_› ‹_› h
  | .atom _, _, _, h | .bin .., _, _, h | .checked .., _, _, h | .un .., _, _, h | .read _, _, _,
    h | .borrow .., _, _, h | .borrow2 .., _, _, h | .slice .., _, _, h | .len _, _, _, h | .mk ..,
    _, _, h | .ctor .., _, _, h | .brk, _, _, h | .cont, _, _, h | .ret _, _, _, h =>
    rules.leaf trivial h
/-- Lift `Exp.eval_hoare` to `ExpList.Forall` over every arm of an `ExpList`. -/
private theorem ExpList.evalArm_hoare {ctx : Ctx} {P : Exp → State → Outcome → Prop}
    (rules : EvalRules ctx P) :
    ∀ arms : ExpList, arms.Forall fun arm => ∀ {s o}, arm.eval ctx s = some o → P arm s o
  | .nil => trivial
  | .cons arm rest =>
    ⟨fun ran => Exp.eval_hoare rules arm _ _ ran, ExpList.evalArm_hoare rules rest⟩
end

/-! ## Call boundary specifications -/

/-- Pointwise lifting of a binary relation `R` to two lists of equal length. This is a `Prop`. -/
public inductive Forall₂ {α β : Type} (R : α → β → Prop) : List α → List β → Prop where
  /-- two empty lists are related -/
  | nil : Forall₂ R [] []
  /-- cons cells are related when their heads and tails are related -/
  |
  cons {a : α} {b : β} {as : List α} {bs : List β} :
    R a b → Forall₂ R as bs → Forall₂ R (a :: as) (b :: bs)

/-- Lists related by `Forall₂` have the same length. -/
public theorem Forall₂.length_eq {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : Forall₂ R xs ys) : xs.length = ys.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- `State.passArgs` succeeds with `passed` iff `tys` and `vals` have the same length and each
`(ty, val)` pair passes to the corresponding entry of `passed`. -/
public theorem State.passArgs_iff_forall₂ {st : State} :
    ∀ {tys : List Ty} {vals passed : List Val},
      st.passArgs tys vals = some passed ↔
        Forall₂ (fun p w => st.passArg p.1 p.2 = some w) (tys.zip vals) passed ∧
          tys.length = vals.length
  | [], [], passed => by
    cases passed with
    | nil => exact ⟨fun _ => ⟨.nil, rfl⟩, fun _ => rfl⟩
    | cons _ _ => exact ⟨fun h => (by cases h), fun ⟨hfa, _⟩ => (by cases hfa)⟩
  | [], _ :: _, _ | _ :: _, [], _ => by simp [State.passArgs]
  | ty :: tys, v :: vs, passed => by
    constructor
    · intro h
      simp only [State.passArgs] at h
      split at h <;> try contradiction
      rename_i w ws h1 hrest
      cases h
      have ⟨hfa, hlen⟩ := (State.passArgs_iff_forall₂ (st := st)).mp hrest
      exact ⟨Forall₂.cons h1 hfa, by simp [hlen]⟩
    · rintro ⟨hfa, hlen⟩
      cases hfa with
      | cons h1
        hrest =>
        have hrec := (State.passArgs_iff_forall₂ (st := st)).mpr ⟨hrest, Nat.succ.inj hlen⟩
        simp [State.passArgs, h1, hrec]

/-- A successful `State.passArgs` implies that the argument and passed lists have the same length
as the parameter type list. -/
public theorem State.passArgs_length {st : State} {tys : List Ty} {vals passed : List Val}
    (h : st.passArgs tys vals = some passed) :
    vals.length = tys.length ∧ passed.length = tys.length := by
  have ⟨hfa, hlen⟩ := State.passArgs_iff_forall₂.mp h
  have hplen := hfa.length_eq
  simp [List.length_zip, hlen] at hplen
  exact ⟨hlen.symm, hplen.symm.trans hlen.symm⟩

/-- Any state invariant `P` preserved by every exclusive `State.writeArg` step, under a
per-argument side condition `ArgOk` preserved across writes, is preserved by `State.writeBack`. -/
public theorem State.writeBack_fold_inv {P : State → Prop} {ArgOk : Ty → Val → State → Prop}
    (step :
      ∀ st st' ty v final,
        ty.isExclusive = true →
          P st →
          ArgOk ty v st →
          st.writeArg v final = some st' → P st' ∧ ∀ ty' v', ArgOk ty' v' st → ArgOk ty' v' st') :
    ∀ {st st' : State} {tys : List Ty} {vals finals : List Val},
      P st →
        (∀ ty v, (ty, v) ∈ tys.zip vals → ArgOk ty v st) →
        st.writeBack tys vals finals = some st' → P st'
  | _, _, [], [], [], hP, _, h => by
    cases h
    exact hP
  | _, _, [], [], _ :: _, _, _, h | _, _, [], _ :: _, _, _, _, h | _, _, _ :: _, [], _, _, _, h =>
    by cases h
  | st, st', ty :: tys, v :: vs, finals, hP, hArgs, h => by
    simp only [State.writeBack] at h
    split at h
    · rename_i hexcl
      cases finals with
      | nil => cases h
      | cons final rest =>
        dsimp only at h
        split at h <;> try contradiction
        rename_i st1 hwa
        have ⟨hP1, hKeep⟩ := step st st1 ty v final hexcl hP (hArgs ty v (by simp)) hwa
        exact
          State.writeBack_fold_inv step hP1
            (fun ty' v' hmem => hKeep ty' v' (hArgs ty' v' (List.mem_cons_of_mem _ hmem))) h
    · exact
        State.writeBack_fold_inv step hP
          (fun ty' v' hmem => hArgs ty' v' (List.mem_cons_of_mem _ hmem)) h

/-- Relating two `State.writeBack` runs when a state relation `R` is preserved by matching
`State.writeArg` steps on related argument and final values. -/
public theorem State.writeBack_rel {R : State → State → Prop} {V : Val → Val → Prop}
    (step :
      ∀ st₁ st₂ st₁' v₁ v₂ f₁ f₂,
        R st₁ st₂ →
          V v₁ v₂ →
          V f₁ f₂ →
          st₁.writeArg v₁ f₁ = some st₁' → ∃ st₂', st₂.writeArg v₂ f₂ = some st₂' ∧ R st₁' st₂') :
    ∀ {st₁ st₂ st₁' : State} {tys : List Ty} {vals₁ vals₂ finals₁ finals₂ : List Val},
      R st₁ st₂ →
        Forall₂ V vals₁ vals₂ →
        Forall₂ V finals₁ finals₂ →
        st₁.writeBack tys vals₁ finals₁ = some st₁' →
        ∃ st₂', st₂.writeBack tys vals₂ finals₂ = some st₂' ∧ R st₁' st₂'
  | _, st₂, _, [], [], vals₂, [], finals₂, hR, hv, hf, h => by
    cases hv
    cases hf
    cases h
    exact ⟨st₂, rfl, hR⟩
  | _, _, _, [], [], _, _ :: _, _, _, _, _, h | _, _, _, [], _ :: _, _, _, _, _, _, _, h | _, _, _,
    _ :: _, [], _, _, _, _, _, _, h => by cases h
  | st₁, st₂, st₁', ty :: tys, v₁ :: vs₁, vals₂, finals₁, finals₂, hR, hv, hf, h => by
    cases hv with
    | cons hv1 hvRest =>
      rename_i v₂ vs₂
      simp only [State.writeBack] at h ⊢
      split at h <;> rename_i hexcl <;> simp only [hexcl, ↓reduceIte]
      · cases finals₁ with
        | nil => cases h
        | cons f₁ fs₁ =>
          cases hf with
          | cons hf1 hfRest =>
            dsimp only at h ⊢
            split at h <;> try contradiction
            obtain ⟨st₂', hwa2, hR'⟩ := step st₁ st₂ _ v₁ v₂ f₁ _ hR hv1 hf1 ‹_›
            rw [hwa2]
            exact State.writeBack_rel step hR' hvRest hfRest h
      · exact State.writeBack_rel step hR hvRest hf h

/-- `State.writeBack` commutes with any state transformation `f` that commutes with
`State.writeArg`. -/
public theorem State.writeBack_map (f : State → State)
    (comm : ∀ st v final, (f st).writeArg v final = (st.writeArg v final).map f) :
    ∀ (st : State) (tys : List Ty) (vs finals : List Val),
      (f st).writeBack tys vs finals = (st.writeBack tys vs finals).map f
  | _, [], [], [] | _, [], [], _ :: _ | _, [], _ :: _, _ | _, _ :: _, [], _ => rfl
  | st, ty :: tys, v :: vs, finals => by
    simp only [State.writeBack]
    split <;> (try split) <;> try rfl
    · rw [comm]
      cases st.writeArg v _ with
      | none => rfl
      | some st' => exact State.writeBack_map f comm st' tys vs _
    · exact State.writeBack_map f comm st tys vs finals

/-- Target cell allocated for a by-reference parameter at function entry. This is proof-only
evidence. -/
public structure EntryTarget (next : Nat) (targets : List Val) (v : Val) (root : Nat) : Prop where
  /-- the target root is at least `next` -/
  geNext : next ≤ root
  /-- the target root lies below `next + targets.length` -/
  ltEnd : root < next + targets.length
  /-- the target cell holds `v` -/
  atTarget : targets[root - next]? = some v

/-- Evidence describing the entry cell and target allocated for a slice parameter. This is
proof-only evidence. -/
public structure EntrySliceAt (next : Nat) (targets : List Val) (v p : Val) (root : Nat) :
    Prop where
  /-- the argument is an aggregate and the parameter cell is a whole-array slice of `root` -/
  shape : ∃ elems, v = .agg elems ∧ p = .slice ⟨root, []⟩ 0 elems.length
  /-- the target cell lies in `[next, next + targets.length)` and holds `v` -/
  target : EntryTarget next targets v root

/-- Full pointwise specification of `entryCells tys vals next = some en`. This is proof-only
evidence. -/
public structure EntryCellsSpec (tys : List Ty) (vals : List Val) (next : Nat) (en : EntryCells) :
    Prop where
  /-- the argument list has the same length as the parameter list -/
  valsLen : vals.length = tys.length
  /-- one parameter cell is allocated per parameter -/
  paramsLen : en.params.length = tys.length
  /-- a reference parameter holds a `.ref` to its target cell -/
  atRef :
    ∀ {k : Nat} {e : Bool} {t : Ty} {v p : Val},
      tys[k]? = some (.ref e t) →
        vals[k]? = some v →
        en.params[k]? = some p → ∃ root, p = .ref ⟨root, []⟩ ∧ EntryTarget next en.targets v root
  /-- a slice parameter takes an aggregate argument and holds a whole-array `.slice` to its
  target cell -/
  atSlice :
    ∀ {k : Nat} {e : Bool} {elem : Ty} {v p : Val},
      tys[k]? = some (.slice e elem) →
        vals[k]? = some v → en.params[k]? = some p → ∃ root, EntrySliceAt next en.targets v p root
  /-- a by-value parameter stores its argument directly -/
  atVal :
    ∀ {k : Nat} {ty : Ty} {v p : Val},
      tys[k]? = some ty → ty.isByRef = false → vals[k]? = some v → en.params[k]? = some p → p = v

/-- Shifting a target witness by one prepended target cell preserves `EntryTarget`. -/
private theorem EntryTarget.cons {next : Nat} {t0 : Val} {targets : List Val} {v : Val} {root : Nat}
    (ht : EntryTarget (next + 1) targets v root) : EntryTarget next (t0 :: targets) v root := by
  have hge := ht.geNext
  have hlt := ht.ltEnd
  have hsub : root - next = (root - (next + 1)) + 1 := by omega
  refine ⟨by omega, ?_, ?_⟩
  · simp
    omega
  · rw [hsub]
    exact ht.atTarget

/-- Prepending a reference parameter preserves `EntryCellsSpec`. -/
private theorem EntryCellsSpec.consRef {tys : List Ty} {vals : List Val} {next : Nat}
    {rest : EntryCells} (ih : EntryCellsSpec tys vals (next + 1) rest) :
    ∀ (e : Bool) (t : Ty) (v0 : Val),
      EntryCellsSpec (.ref e t :: tys) (v0 :: vals) next
        ⟨.ref ⟨next, []⟩ :: rest.params, v0 :: rest.targets⟩ :=
  fun e t v0 =>
  { valsLen := by simp [ih.valsLen]
    paramsLen := by simp [ih.paramsLen]
    atRef := by
      intro k e' t' v p hty hv hp
      cases k with
      | zero =>
        cases hty
        cases hv
        cases hp
        exact ⟨next, rfl, ⟨Nat.le_refl _, by simp, by simp⟩⟩
      | succ k =>
        obtain ⟨root, hp', ht⟩ := ih.atRef hty hv hp
        exact ⟨root, hp', ht.cons⟩
    atSlice := by
      intro k e' elem v p hty hv hp
      cases k with
      | zero => cases hty
      | succ k =>
        obtain ⟨root, hs⟩ := ih.atSlice hty hv hp
        exact ⟨root, ⟨hs.shape, hs.target.cons⟩⟩
    atVal := by
      intro k ty v p hty hnb hv hp
      cases k with
      | zero =>
        cases hty
        cases hnb
      | succ k => exact ih.atVal hty hnb hv hp }

/-- Prepending a slice parameter preserves `EntryCellsSpec`. -/
private theorem EntryCellsSpec.consSlice {tys : List Ty} {vals : List Val} {next : Nat}
    {rest : EntryCells} (ih : EntryCellsSpec tys vals (next + 1) rest) :
    ∀ (e : Bool) (elem : Ty) (elems : List Val),
      EntryCellsSpec (.slice e elem :: tys) (.agg elems :: vals) next
        ⟨.slice ⟨next, []⟩ 0 elems.length :: rest.params, .agg elems :: rest.targets⟩ :=
  fun e elem elems =>
  { valsLen := by simp [ih.valsLen]
    paramsLen := by simp [ih.paramsLen]
    atRef := by
      intro k e' t' v p hty hv hp
      cases k with
      | zero => cases hty
      | succ k =>
        obtain ⟨root, hp', ht⟩ := ih.atRef hty hv hp
        exact ⟨root, hp', ht.cons⟩
    atSlice := by
      intro k e' elem' v p hty hv hp
      cases k with
      | zero =>
        cases hty
        cases hv
        cases hp
        exact ⟨next, ⟨⟨_, rfl, rfl⟩, ⟨Nat.le_refl _, by simp, by simp⟩⟩⟩
      | succ k =>
        obtain ⟨root, hs⟩ := ih.atSlice hty hv hp
        exact ⟨root, ⟨hs.shape, hs.target.cons⟩⟩
    atVal := by
      intro k ty v p hty hnb hv hp
      cases k with
      | zero =>
        cases hty
        cases hnb
      | succ k => exact ih.atVal hty hnb hv hp }

/-- Every successful `entryCells` call satisfies `EntryCellsSpec`. -/
public theorem entryCells_spec :
    ∀ {tys : List Ty} {vals : List Val} {next : Nat} {en : EntryCells},
      entryCells tys vals next = some en → EntryCellsSpec tys vals next en
  | [], [], _, _, h => by
    cases h
    exact
      ⟨rfl, rfl, fun hty _ _ => (by cases hty), fun hty _ _ => (by cases hty), fun hty _ _ _ =>
        (by cases hty)⟩
  | [], _ :: _, _, _, h | _ :: _, [], _, _, h => by cases h
  | ty0 :: tys, v0 :: vals, next, en, h => by
    simp only [entryCells] at h
    split at h <;> try contradiction
    · obtain ⟨_, hrest, rfl⟩ := Option.map_eq_some_iff.mp h
      exact (entryCells_spec hrest).consRef _ _ _
    · obtain ⟨_, hrest, rfl⟩ := Option.map_eq_some_iff.mp h
      exact (entryCells_spec hrest).consSlice _ _ _
    · rename_i notRef notSlice _
      obtain ⟨_, hrest, rfl⟩ := Option.map_eq_some_iff.mp h
      have ih := entryCells_spec hrest
      refine ⟨by simp [ih.valsLen], by simp [ih.paramsLen], ?_, ?_, ?_⟩
      · intro k e' t' v p hty hv hp
        cases k with
        | zero =>
          cases hty
          exact False.elim (notRef _ _ rfl)
        | succ k => exact ih.atRef hty hv hp
      · intro k e' elem v p hty hv hp
        cases k with
        | zero =>
          cases hty
          exact False.elim (notSlice _ _ rfl)
        | succ k => exact ih.atSlice hty hv hp
      · intro k ty v p hty hnb hv hp
        cases k with
        | zero =>
          cases hv
          cases hp
          rfl
        | succ k => exact ih.atVal hty hnb hv hp

/-! ## Evaluation extends to a larger environment -/

/-- The environment `larger` gives every call of the symbols `syms` that `smaller` gives, with
the same result. This is a `Prop`. -/
private def Env.Extends (syms : List String) (smaller larger : Env) : Prop :=
  ∀ sym ∈ syms, ∀ args world r, smaller sym args world = some r → larger sym args world = some r

private theorem Env.Extends.left {syms more : List String} {smaller larger : Env}
    (ext : Env.Extends (syms ++ more) smaller larger) : Env.Extends syms smaller larger :=
  fun sym member => ext sym (List.mem_append_left _ member)

private theorem Env.Extends.right {syms more : List String} {smaller larger : Env}
    (ext : Env.Extends (syms ++ more) smaller larger) : Env.Extends more smaller larger :=
  fun sym member => ext sym (List.mem_append_right _ member)

/-- A call in an environment that gives the callee's results gives the same result. -/
private theorem Ctx.call_extends (ctx : Ctx) (larger : Env) :
    ∀ {callee : Callee} {sig : Sig} {args : List Atom} {passed : List Val} {world : World}
      {r : CallResult},
      Env.Extends (Exp.call callee sig args).callees ctx.env larger →
        ctx.call callee sig passed world = some r →
        ({ ctx with env := larger } : Ctx).call callee sig passed world = some r
  | .fn sym, _, _, passed, world, r, ext, called =>
    ext sym (by simp [Exp.callees]) passed world r called
  | .externC _, _, _, _, _, _, _, called | .syscall _, _, _, _, _, _, _, called => called

/-- Evaluation needs only the callees' meanings. A term that evaluates to an outcome in one
environment evaluates to the same outcome in an environment that gives every call of its callees
at least the results the first gives, because every node except a function call reads only the
width and the oracle. -/
private theorem Exp.eval_extends (ctx : Ctx) (larger : Env) :
    ∀ (e : Exp) (st : State) (out : Outcome),
      Env.Extends e.callees ctx.env larger →
        e.eval ctx st = some out → e.eval { ctx with env := larger } st = some out := by
  intro e st out ext ran
  refine
    Exp.eval_hoare (ctx := ctx) (P := fun e st out =>
      Env.Extends e.callees ctx.env larger → e.eval { ctx with env := larger } st = some out)
      { leaf := by
          intro e st out hLeaf h _
          cases e <;>
            first
            | exact False.elim hLeaf
            | exact h
        call := fun hv hp hc hw ext => by
          have hc' := Ctx.call_extends ctx larger ext hc
          simp [Exp.eval, hv, hp, hc', hw]
        letIn := fun ihB ihBody hB hBody ext => by
          simp [Exp.eval, ihB hB ext.left, ihBody hBody ext.right]
        letInEarly := by
          intro ty bound body st out ihB hB notNorm ext
          obtain ⟨sig, st1⟩ := out
          cases sig <;>
            first
            | exact absurd rfl (notNorm _)
            | simp [Exp.eval, ihB hB ext.left]
        assign := fun ihR hR hRes hSet ext => by simp [Exp.eval, ihR hR ext, hRes, hSet]
        assignEarly := by
          intro place rhs st out ihR hR notNorm ext
          obtain ⟨sig, st1⟩ := out
          cases sig <;>
            first
            | exact absurd rfl (notNorm _)
            | simp [Exp.eval, ihR hR ext]
        seq := fun ih1 ih2 h1 h2 ext => by simp [Exp.eval, ih1 h1 ext.left, ih2 h2 ext.right]
        seqEarly := by
          intro first second st out ih1 h1 notNorm ext
          obtain ⟨sig, st1⟩ := out
          cases sig <;>
            first
            | exact absurd rfl (notNorm _)
            | simp [Exp.eval, ih1 h1 ext.left]
        iteTrue := fun ih hC hA ext => by simp [Exp.eval, hC, ih hA ext.left]
        iteFalse := fun ih hC hB ext => by simp [Exp.eval, hC, ih hB ext.right]
        matchEnum := fun ih hRes hGet hat hArm ext => by
          have extArm : Env.Extends _ ctx.env larger := fun s hs =>
            ext s (ExpList.mem_of_armAt (fs := ExpList.callees) (fun _ _ => rfl) hat hs)
          simp [Exp.eval, hRes, hGet, ExpList.evalArm_of_armAt hat, ih hArm extArm]
        switchCase := fun ih hS hC hat hArm ext => by
          have extArm : Env.Extends _ ctx.env larger := fun s hs =>
            ext.left s (ExpList.mem_of_armAt (fs := ExpList.callees) (fun _ _ => rfl) hat hs)
          simp [Exp.eval, hS, hC, ExpList.evalArm_of_armAt hat, ih hArm extArm]
        switchDefault := fun ih hS hC hD ext => by simp [Exp.eval, hS, hC, ih hD ext.right]
        loop := fun ih hLo hHi hFits hIter ext => by
          simp only [Exp.eval, hLo, hHi, hFits]
          refine
            Exp.iterate_congr (P := fun _ => True)
              (fun i s o _ ran => by
                obtain ⟨o', ran', rfl⟩ := Option.map_eq_some_iff.mp ran
                exact Option.map_eq_some_iff.mpr ⟨o', ih ran' ext, rfl⟩)
              (fun i s o _ _ => trivial) trivial hIter }
      e st out ran ext

/-- Inputs to one call of a Core function evaluated in a context. This is data. -/
public structure FnCallSite where
  /-- the evaluation context -/
  ctx : Ctx
  /-- the Core function being called -/
  fn : Fn
  /-- the argument values passed to the function -/
  args : List Val
  /-- the world before the call -/
  world : World

/-- A function's meaning needs only its callees' meanings. A call of a function that gives a
result in one environment gives the same result in an environment that gives every call of the
function's callees at least the results the first gives. -/
private theorem Fn.meaning_extends {larger : Env} (site : FnCallSite) {result : CallResult}
    (ext : Env.Extends site.fn.body.callees site.ctx.env larger)
    (called : site.fn.meaning site.ctx site.args site.world = some result) :
    site.fn.meaning { site.ctx with env := larger } site.args site.world = some result := by
  unfold Fn.meaning at called ⊢
  split at called <;> try contradiction
  simp only at called ⊢
  split at called <;> try contradiction
  rename_i ran
  rw [Exp.eval_extends site.ctx larger site.fn.body _ _ ext ran]
  exact called

/-- A function has the same meaning in two environments that agree on its callees. -/
public theorem Fn.meaning_congr {ctx : Ctx} {other : Env} {f : Fn}
    (agree : ∀ sym ∈ f.body.callees, ctx.env sym = other sym) :
    f.meaning { ctx with env := other } = f.meaning ctx := by
  funext args world
  cases mine : f.meaning ctx args world with
  | some r =>
    exact
      Fn.meaning_extends ⟨ctx, f, args, world⟩
        (fun sym member _ _ _ found => by
          rw [← agree sym member]
          exact found)
        mine
  | none =>
    cases theirs : f.meaning { ctx with env := other } args world with
    | none => rfl
    | some
      r =>
      have back :=
        Fn.meaning_extends (larger := ctx.env) ⟨{ ctx with env := other }, f, args, world⟩
          (fun sym member args world r found => by
            rw [agree sym member]
            exact found)
          theirs
      rw [show ({ ({ ctx with env := other } : Ctx) with env := ctx.env } : Ctx) = ctx from rfl,
        mine] at back
      cases back

/-! ## Evaluation keeps a relation of worlds -/

/-- A relation between the world before a run and the world after it that runs in sequence keep:
it is reflexive and transitive. This is a `Prop`. -/
public structure WorldOrder (keep : World → World → Prop) : Prop where
  /-- a run that calls nothing keeps it -/
  refl : ∀ world, keep world world
  /-- two runs in sequence keep it -/
  trans : ∀ {first second third : World}, keep first second → keep second third → keep first third

/-- The meanings `env` gives the symbols `syms` keep the relation `keep` between the world
before a call and the world after it. -/
@[expose]
public def Env.Keeps (keep : World → World → Prop) (syms : List String) (env : Env) : Prop :=
  ∀ sym ∈ syms, ∀ args world r, env sym args world = some r → keep world r.world

/-- The meanings `env` gives the symbols `syms` only append events to the world. -/
public abbrev Env.Appends (syms : List String) (env : Env) : Prop :=
  Env.Keeps (· <+: ·) syms env

/-- The calls of the externs `names` keep the relation `keep` between the world before a call
and the world after it. -/
@[expose]
public def Ctx.ExternsKeep (keep : World → World → Prop) (names : List ExternName) (ctx : Ctx) :
    Prop :=
  ∀ name ∈ names,
    ∀ sig passed world r, ctx.callExtern name sig passed world = some r → keep world r.world

mutual
/-- The externs a term calls, each once for every call. -/
@[expose]
public def Exp.externs : Exp → List ExternName
  | .call (.externC sym) _ _ => [.cfn sym]
  | .call (.syscall number) _ _ => [.syscall number]
  | .letIn _ bound body => bound.externs ++ body.externs
  | .assign _ rhs => rhs.externs
  | .seq first second => first.externs ++ second.externs
  | .ite _ thenBranch elseBranch => thenBranch.externs ++ elseBranch.externs
  | .matchEnum _ arms => arms.externs
  | .switch _ _ arms dflt => arms.externs ++ dflt.externs
  | .loop _ _ _ _ body => body.externs
  | _ => []
/-- The externs a list of arms calls. -/
@[expose]
public def ExpList.externs : ExpList → List ExternName
  | .nil => []
  | .cons arm rest => arm.externs ++ rest.externs
end

/-- Inputs to one extern call evaluated in a Core context. This is data. -/
public structure ExternCallSite where
  /-- the evaluation context -/
  ctx : Ctx
  /-- the extern being called -/
  name : ExternName
  /-- the extern's signature -/
  sig : Sig
  /-- the argument values passed to the extern -/
  passed : List Val
  /-- the world before the call -/
  world : World

/-- An extern call appends one event, a call of that extern. -/
public theorem Ctx.callExtern_event (site : ExternCallSite) {result : CallResult}
    (called : site.ctx.callExtern site.name site.sig site.passed site.world = some result) :
    ∃ event : Event, event.call.name = site.name ∧ result.world = site.world ++ [event] := by
  unfold Ctx.callExtern at called
  cases hName : site.name <;> simp only [hName, Bool.true_or, Bool.false_or] at called <;>
    (repeat' split at called) <;>
    first
    | ( obtain rfl := Option.some.inj called
        exact ⟨_, rfl, rfl⟩)
    | cases called

private theorem Env.Keeps.left {keep : World → World → Prop} {a b : List String} {env : Env}
    (h : Env.Keeps keep (a ++ b) env) : Env.Keeps keep a env := fun s hs =>
  h s (List.mem_append_left _ hs)

private theorem Env.Keeps.right {keep : World → World → Prop} {a b : List String} {env : Env}
    (h : Env.Keeps keep (a ++ b) env) : Env.Keeps keep b env := fun s hs =>
  h s (List.mem_append_right _ hs)

private theorem Ctx.ExternsKeep.left {keep : World → World → Prop} {a b : List ExternName}
    {ctx : Ctx} (h : ctx.ExternsKeep keep (a ++ b)) : ctx.ExternsKeep keep a := fun s hs =>
  h s (List.mem_append_left _ hs)

private theorem Ctx.ExternsKeep.right {keep : World → World → Prop} {a b : List ExternName}
    {ctx : Ctx} (h : ctx.ExternsKeep keep (a ++ b)) : ctx.ExternsKeep keep b := fun s hs =>
  h s (List.mem_append_right _ hs)

/-- Evaluation keeps a relation of worlds that every call keeps. A term that evaluates in a
context whose callees and externs keep a reflexive and transitive relation ends in a world
related to the one it started in, because only a call changes the world. -/
private theorem Exp.eval_keeps {keep : World → World → Prop} (order : WorldOrder keep) (ctx : Ctx) :
    ∀ (e : Exp) (st : State) (out : Outcome),
      Env.Keeps keep e.callees ctx.env →
        ctx.ExternsKeep keep e.externs →
        e.eval ctx st = some out → keep st.world out.state.world := by
  intro e st out fns externs ran
  refine
    Exp.eval_hoare (ctx := ctx) (P := fun e st out =>
      Env.Keeps keep e.callees ctx.env →
        ctx.ExternsKeep keep e.externs → keep st.world out.state.world)
      { leaf := fun hLeaf h _ _ => by
          rw [(Exp.eval_leaf hLeaf h).2.1]
          exact order.refl _
        call := by
          intro callee sig args st vals passed r st' hv hp hc hw fns exts
          cases callee with
          | fn sym => exact fns sym (by simp [Exp.callees]) passed st.world r hc
          | externC sym => exact exts (.cfn sym) (by simp [Exp.externs]) sig passed st.world r hc
          | syscall num =>
            exact exts (.syscall num) (by simp [Exp.externs]) sig passed st.world r hc
        letIn := fun ihB ihBody hB hBody fns exts =>
          (order.trans (ihB hB fns.left exts.left :) (ihBody hBody fns.right exts.right :) :)
        letInEarly := fun ihB hB _ fns exts => (ihB hB fns.left exts.left :)
        assign := fun ihR hR _ hSet fns exts => by
          simpa [Outcome.value, State.tick, State.set_world hSet] using ihR hR fns exts
        assignEarly := fun ihR hR _ fns exts => (ihR hR fns exts :)
        seq := fun ih1 ih2 h1 h2 fns exts =>
          (order.trans (ih1 h1 fns.left exts.left) (ih2 h2 fns.right exts.right) :)
        seqEarly := fun ih1 h1 _ fns exts => (ih1 h1 fns.left exts.left :)
        iteTrue := fun ih _ hA fns exts => (ih hA fns.left exts.left :)
        iteFalse := fun ih _ hB fns exts => (ih hB fns.right exts.right :)
        matchEnum := fun ih _ _ hat hArm fns exts =>
          (ih hArm
              (fun s hs =>
                fns s (ExpList.mem_of_armAt (fs := ExpList.callees) (fun _ _ => rfl) hat hs))
              (fun s hs =>
                exts s (ExpList.mem_of_armAt (fs := ExpList.externs) (fun _ _ => rfl) hat hs)) :)
        switchCase := fun ih _ _ hat hArm fns exts =>
          (ih hArm
              (fun s hs =>
                fns.left s (ExpList.mem_of_armAt (fs := ExpList.callees) (fun _ _ => rfl) hat hs))
              (fun s hs =>
                exts.left s
                  (ExpList.mem_of_armAt (fs := ExpList.externs) (fun _ _ => rfl) hat hs)) :)
        switchDefault := fun ih _ _ hD fns exts => (ih hD fns.right exts.right :)
        loop := by
          intro ty lo hi limit body st loVal hiVal out ih hLo hHi hFits hIter fns exts
          refine
            Exp.iterate_inv (IterateSpec.ofState (P := fun s => keep st.world s.world) ?_) (st :=
              st.tick) (order.refl st.world) hIter
          intro i s o hkeep ran
          obtain ⟨o', ran', rfl⟩ := Option.map_eq_some_iff.mp ran
          have hstep := ih ran' fns exts
          exact (order.trans hkeep hstep :) }
      e st out ran fns externs

/-- Evidence that a world relation is a preorder preserved by every callee and extern of a
function in a context. This is proof-only evidence. -/
public structure FnKeeps (keep : World → World → Prop) (ctx : Ctx) (fn : Fn) : Prop where
  /-- the world relation is reflexive and transitive -/
  order : WorldOrder keep
  /-- every Millipede callee in the function body preserves the relation -/
  fns : Env.Keeps keep fn.body.callees ctx.env
  /-- every extern called in the function body preserves the relation -/
  externs : ctx.ExternsKeep keep fn.body.externs

/-- A function's meaning keeps a relation of worlds that its callees and externs keep. -/
public theorem Fn.meaning_keeps {keep : World → World → Prop} (site : FnCallSite)
    {result : CallResult} (keeps : FnKeeps keep site.ctx site.fn)
    (called : site.fn.meaning site.ctx site.args site.world = some result) :
    keep site.world result.world := by
  unfold Fn.meaning at called
  split at called <;> try contradiction
  simp only at called
  split at called <;> try contradiction
  rename_i ran
  split at called <;> cases called
  exact (Exp.eval_keeps keeps.order site.ctx site.fn.body _ _ keeps.fns keeps.externs ran :)

/-- A function's meaning only appends events when its callees' meanings do. -/
public theorem Fn.meaning_world (site : FnCallSite) {result : CallResult}
    (appends : Env.Appends site.fn.body.callees site.ctx.env)
    (called : site.fn.meaning site.ctx site.args site.world = some result) :
    site.world <+: result.world :=
  Fn.meaning_keeps site
    ⟨⟨List.prefix_refl, List.IsPrefix.trans⟩, appends, fun name _ sig passed w res h => by
      obtain ⟨_, _, eq⟩ := Ctx.callExtern_event ⟨site.ctx, name, sig, passed, w⟩ h
      rw [eq]
      exact List.prefix_append _ _⟩
    called

/-- The world `after` is the world `before` followed by events, each of which calls an extern
that `allowed` admits. -/
@[expose]
public def World.AppendsOnly (allowed : ExternName → Prop) (before after : World) : Prop :=
  ∃ events : List Event, after = before ++ events ∧ ∀ event ∈ events, allowed event.call.name

/-- Appending only admitted events is reflexive and transitive. -/
private theorem World.appendsOnly_order (allowed : ExternName → Prop) :
    WorldOrder (World.AppendsOnly allowed)
    where
  refl _ := ⟨[], by simp, by simp⟩
  trans := by
    rintro _ _ _ ⟨first, rfl, ok⟩ ⟨second, rfl, ok'⟩
    exact ⟨first ++ second, by simp, by grind⟩

/-- A function adds no event outside its effects. A function whose term calls only externs that
`allowed` admits, and whose callees append only events that it admits, appends only such events. -/
public theorem Fn.meaning_appendsOnly {allowed : ExternName → Prop} (site : FnCallSite)
    {result : CallResult}
    (fns : Env.Keeps (World.AppendsOnly allowed) site.fn.body.callees site.ctx.env)
    (externs : ∀ name ∈ site.fn.body.externs, allowed name)
    (called : site.fn.meaning site.ctx site.args site.world = some result) :
    World.AppendsOnly allowed site.world result.world :=
  Fn.meaning_keeps site
    ⟨World.appendsOnly_order allowed, fns, fun name member sig passed w res h => by
      obtain ⟨event, named, eq⟩ := Ctx.callExtern_event ⟨site.ctx, name, sig, passed, w⟩ h
      exact ⟨[event], eq, by simp [named, externs name member]⟩⟩
    called

/-! ## Extern calls of scalars -/

/-- The bytes of a number depend only on the number modulo the bytes' range. -/
public theorem _root_.Millipede.Memory.natBytes_mod (value count : Nat) :
    Memory.natBytes (value % 256 ^ count) count = Memory.natBytes value count := by
  induction count generalizing value with
  | zero => rfl
  | succ count
    ih =>
    rw [Memory.natBytes_succ, Memory.natBytes_succ, Nat.pow_succ', Nat.mod_mul_right_div_self, ih]
    congr 1
    apply UInt8.toNat_inj.mp
    simp [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right 256 (256 ^ count))]

/-- A scalar passed by value to an extern crosses in the words `scalarWords` gives and passes no
memory, when it fits its type. -/
public theorem externParam_scalar (width : Width) (s : Scalar) (n : Nat) :
    externParam width (.scalar s) (.scalar s n) =
      if n < s.size width then
        some ⟨scalarWords width (Memory.natBytes n (s.bytes width)), none, [], false⟩
      else none := by
  by_cases fits : n < s.size width <;> simp [externParam, Ty.encode, fits]

/-- An extern's result of a scalar type other than `Bool` is the answer's word modulo the type's
size, whatever the answer. -/
public theorem externResult_scalar {width : Width} {s : Scalar} (notBool : s ≠ .bool)
    (answer : ExternAnswer) (rest : List UInt8) :
    externResult width (.scalar s) answer rest =
      some (.scalar s (answer.result % s.size width)) := by
  have range : s.size width = 256 ^ s.bytes width := by
    cases s <;> simp_all [Scalar.size, Scalar.bytes, Width.pow_bytes]
  have small : s.bytes width ≤ 2 * width.bytes := by
    rcases width with ⟨bits, rfl | rfl⟩ <;> cases s <;> simp [Scalar.bytes, Width.bytes]
  have lt : answer.result % 256 ^ s.bytes width < 256 ^ s.bytes width :=
    Nat.mod_lt _ (Nat.pow_pos (by decide))
  simp only [externResult, Ty.size, Ty.shape, small, ↓reduceIte, Ty.ofBytes?, Ty.decode,
    List.take_of_length_le (Nat.le_of_eq (Memory.natBytes_length _ _)), Layout.bytesToNat_natBytes,
    range, lt, Ty.encode, and_self, Memory.natBytes_mod]

/-- A value admitted by a scalar type is a scalar of that type below its size. -/
public theorem Ty.admits_scalar_iff {width : Width} {s : Scalar} {v : Val} :
    (Ty.scalar s).admits width v = true ↔ ∃ n, v = .scalar s n ∧ n < s.size width := by
  cases v <;> simp [Ty.admits]
  grind

/-- The only value admitted by `Unit` is `()`. -/
public theorem Ty.admits_unit_iff {width : Width} {v : Val} :
    Ty.unit.admits width v = true ↔ v = .unit := by cases v <;> simp [Ty.admits]

end Millipede.Core

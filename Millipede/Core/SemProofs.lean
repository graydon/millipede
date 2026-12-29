module

public import Millipede.Core.Sem
public import Millipede.Core.Cost
public import Millipede.Core.LayoutProofs

/-!
# Facts about Core evaluation

`Exp.eval_extends` says that a term evaluates the same way in an environment that gives every call
of the functions the term calls at least the results another gives, so evaluation only needs the
meanings of a term's own callees. `Fn.meaning_extends` lifts it to a function's meaning, and
`Fn.meaning_congr` gives equal meanings in two environments that agree on the callees.

`Exp.eval_keeps` says that evaluation keeps any reflexive and transitive relation between the
world before a run and after it that each of the term's calls keeps, and `Fn.meaning_keeps` lifts
it to a function's meaning. A call of an extern appends one event, by `World.callExtern`, so
`Fn.meaning_world` says that a function's meaning only appends events when its callees' do, and
`Fn.meaning_appendsOnly` that a function whose own externs and whose callees stay within a set of
externs appends only events of that set, which is the meaning of an effect set.

The proofs that a function with extern calls is safe evaluate its term step by step.
`externParam_scalar` and `externResult_scalar` say what an extern call that passes and returns
scalars records and gives back at every width.
-/

namespace Millipede.Core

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

/-- Iterating a loop body that gives at least the outcomes of another gives at least theirs. -/
private theorem Exp.iterate_extends {small large : Nat → State → Option Outcome}
    (sub : ∀ i st out, small i st = some out → large i st = some out) :
    ∀ (count counter : Nat) (st : State) (out : Outcome),
      Exp.iterate small count counter st = some out → Exp.iterate large count counter st = some out
  | 0, _, _, _, h => h
  | count + 1, counter, st, out, h => by
    simp only [Exp.iterate] at h ⊢
    cases hs : small counter st with
    | none => simp [hs] at h
    | some o =>
      rw [sub _ _ _ hs]
      rw [hs] at h
      obtain ⟨signal, st'⟩ := o
      cases signal <;> simp only at h ⊢ <;>
        first
        | exact h
        | exact Exp.iterate_extends sub count (counter + 1) st' out h

/-- Inputs to one `Ctx.call` invocation. This is data. -/
private structure CallInput where
  /-- the callee invoked by the call -/
  callee : Callee
  /-- the callee signature -/
  sig : Sig
  /-- the argument values passed to the callee -/
  passed : List Val
  /-- the world before the call -/
  world : World

/-- A call in an environment that gives the callee's results gives the same result. -/
private theorem Ctx.call_extends {ctx : Ctx} {larger : Env} {call : CallInput} {r : CallResult}
    (ext :
      ∀ sym,
        call.callee = .fn sym →
          ∀ args world r, ctx.env sym args world = some r → larger sym args world = some r)
    (called : ctx.call call.callee call.sig call.passed call.world = some r) :
    ({ ctx with env := larger } : Ctx).call call.callee call.sig call.passed call.world =
      some r := by
  cases h : call.callee
  · rw [h] at called
    exact ext _ h _ _ _ called
  · rw [h] at called
    exact called
  · rw [h] at called
    exact called

/-- A context together with a larger environment that extends it. This is data. -/
private structure EnvPair where
  /-- the original evaluation context -/
  ctx : Ctx
  /-- the extended callee environment -/
  larger : Env

/-- The fields of an `Exp.loop` node grouped for evaluation helper lemmas. This is data. -/
private structure EvalLoopNode where
  /-- the loop counter scalar type -/
  ty : Scalar
  /-- the lower-bound atom -/
  lo : Atom
  /-- the upper-bound atom -/
  hi : Atom
  /-- the static iteration limit -/
  limit : Nat
  /-- the loop body expression -/
  body : Exp

/-- The fields of an `Exp.letIn` node grouped for evaluation helper lemmas. This is data. -/
private structure EvalLetNode where
  /-- the bound variable's type -/
  ty : Ty
  /-- the bound expression -/
  bound : Exp
  /-- the body expression -/
  body : Exp

/-- A start state paired with a resulting outcome. This is data. -/
private structure EvalPair where
  /-- the state before evaluation -/
  st : State
  /-- the outcome produced by evaluation -/
  out : Outcome

/-- Evaluating a `letIn` extends to a larger environment when its bound and body expressions do. -/
private theorem Exp.eval_extends_letIn {pair : EnvPair} {node : EvalLetNode} {ev : EvalPair}
    (ihBound :
      ∀ o,
        node.bound.eval pair.ctx ev.st.tick = some o →
          node.bound.eval { pair.ctx with env := pair.larger } ev.st.tick = some o)
    (ihBody :
      ∀ s o,
        node.body.eval pair.ctx s = some o →
          node.body.eval { pair.ctx with env := pair.larger } s = some o)
    (h : (Exp.letIn node.ty node.bound node.body).eval pair.ctx ev.st = some ev.out) :
    (Exp.letIn node.ty node.bound node.body).eval { pair.ctx with env := pair.larger } ev.st =
      some ev.out := by
  obtain ⟨st, out⟩ := ev
  simp only [Exp.eval] at h ⊢
  cases hb : node.bound.eval pair.ctx st.tick with
  | none => simp [hb] at h
  | some o =>
    rw [ihBound o hb]
    rw [hb] at h
    obtain ⟨signal, st'⟩ := o
    cases signal <;> try exact h
    obtain ⟨o', ran, rfl⟩ := Option.map_eq_some_iff.mp h
    exact Option.map_eq_some_iff.mpr ⟨o', ihBody _ _ ran, rfl⟩

/-- The fields of an `Exp.seq` node grouped for evaluation helper lemmas. This is data. -/
private structure EvalSeqNode where
  /-- the first expression -/
  first : Exp
  /-- the second expression -/
  second : Exp

/-- Evaluating a sequence extends to a larger environment when both parts extend. -/
private theorem Exp.eval_extends_seq {pair : EnvPair} {node : EvalSeqNode} {ev : EvalPair}
    (ihFirst :
      ∀ o,
        node.first.eval pair.ctx ev.st.tick = some o →
          node.first.eval { pair.ctx with env := pair.larger } ev.st.tick = some o)
    (ihSecond :
      ∀ s o,
        node.second.eval pair.ctx s = some o →
          node.second.eval { pair.ctx with env := pair.larger } s = some o)
    (h : (Exp.seq node.first node.second).eval pair.ctx ev.st = some ev.out) :
    (Exp.seq node.first node.second).eval { pair.ctx with env := pair.larger } ev.st =
      some ev.out := by
  simp only [Exp.eval] at h ⊢
  cases hb : node.first.eval pair.ctx ev.st.tick with
  | none => simp [hb] at h
  | some o =>
    rw [ihFirst o hb]
    rw [hb] at h
    obtain ⟨signal, st'⟩ := o
    cases signal <;>
      first
      | exact h
      | exact ihSecond st' ev.out h

/-- Evaluating a loop extends to a larger environment when its body extends. -/
private theorem Exp.eval_extends_loop {pair : EnvPair} {lp : EvalLoopNode} {st : State}
    {out : Outcome}
    (ih :
      ∀ s o,
        lp.body.eval pair.ctx s = some o →
          lp.body.eval { pair.ctx with env := pair.larger } s = some o)
    (h : (Exp.loop lp.ty lp.lo lp.hi lp.limit lp.body).eval pair.ctx st = some out) :
    (Exp.loop lp.ty lp.lo lp.hi lp.limit lp.body).eval { pair.ctx with env := pair.larger } st =
      some out := by
  simp only [Exp.eval] at h ⊢
  (repeat' split at h) <;> try contradiction
  rename_i loVal hiVal _ _ fits
  simp only [fits, ↓reduceIte]
  refine Exp.iterate_extends (fun i s o ran => ?_) (hiVal - loVal) loVal st.tick out h
  simp only [Option.map_eq_some_iff] at ran ⊢
  obtain ⟨o', ran, rfl⟩ := ran
  exact ⟨o', ih _ _ ran, rfl⟩

/-- A call evaluates to the same outcome in any environment extending its callee. -/
private theorem Exp.eval_extends_call {pair : EnvPair} {callee : Callee} {sig : Sig}
    {args : List Atom} {ev : EvalPair}
    (h :
      Env.Extends (Exp.call callee sig args).callees pair.ctx.env pair.larger ∧
        (Exp.call callee sig args).eval pair.ctx ev.st = some ev.out) :
    (Exp.call callee sig args).eval { pair.ctx with env := pair.larger } ev.st = some ev.out := by
  obtain ⟨st, out⟩ := ev
  have ext := h.1
  have ran := h.2
  simp only [Exp.eval] at ran ⊢
  (repeat' split at ran) <;> try contradiction
  rename_i called
  have extCall :=
    Ctx.call_extends (call := ⟨callee, sig, _, st.world⟩)
      (fun sym isFn =>
        ext sym
          (by
            dsimp only at isFn
            simp [isFn, Exp.callees]))
      called
  rw [extCall]
  exact ran

mutual
/-- Evaluation needs only the callees' meanings. A term that evaluates to an outcome in one
environment evaluates to the same outcome in an environment that gives every call of its callees
at least the results the first gives, because every node except a function call reads only the
width and the oracle. -/
private theorem Exp.eval_extends (ctx : Ctx) (larger : Env) :
    ∀ (e : Exp) (st : State) (out : Outcome),
      Env.Extends e.callees ctx.env larger →
        e.eval ctx st = some out → e.eval { ctx with env := larger } st = some out
  | .atom _, st, out, _, h | .bin .., st, out, _, h | .checked .., st, out, _, h | .un .., st, out,
    _, h | .read _, st, out, _, h | .borrow .., st, out, _, h | .borrow2 .., st, out, _, h |
    .slice .., st, out, _, h | .len _, st, out, _, h | .mk .., st, out, _, h | .ctor .., st, out, _,
    h | .brk, st, out, _, h | .cont, st, out, _, h | .ret _, st, out, _, h => h
  | .call _ _ _, st, out, ext, h =>
    Exp.eval_extends_call (pair := ⟨ctx, larger⟩) (ev := ⟨st, out⟩) ⟨ext, h⟩
  | .letIn ty bound body, st, out, ext, h => by
    simp only [Exp.callees] at ext
    exact
      Exp.eval_extends_letIn (pair := ⟨ctx, larger⟩) (node := ⟨ty, bound, body⟩) (ev := ⟨st, out⟩)
        (fun o ho => Exp.eval_extends ctx larger bound st.tick o ext.left ho)
        (fun s o ho => Exp.eval_extends ctx larger body s o ext.right ho) h
  | .assign p rhs, st, out, ext, h => by
    simp only [Exp.callees] at ext
    simp only [Exp.eval] at h ⊢
    cases hb : rhs.eval ctx st.tick with
    | none => simp [hb] at h
    | some o =>
      rw [Exp.eval_extends ctx larger rhs _ _ ext hb]
      rw [hb] at h
      exact h
  | .seq first second, st, out, ext, h => by
    simp only [Exp.callees] at ext
    exact
      Exp.eval_extends_seq (pair := ⟨ctx, larger⟩) (node := ⟨first, second⟩) (ev := ⟨st, out⟩)
        (fun o ho => Exp.eval_extends ctx larger first st.tick o ext.left ho)
        (fun s o ho => Exp.eval_extends ctx larger second s o ext.right ho) h
  | .ite cond a b, st, out, ext, h => by
    simp only [Exp.callees] at ext
    simp only [Exp.eval] at h ⊢
    split at h <;> try contradiction
    · exact Exp.eval_extends ctx larger a _ _ ext.left h
    · exact Exp.eval_extends ctx larger b _ _ ext.right h
  | .matchEnum scrut arms, st, out, ext, h => by
    simp only [Exp.callees] at ext
    simp only [Exp.eval] at h ⊢
    (repeat' split at h) <;> try contradiction
    obtain ⟨o', ran, rfl⟩ := Option.map_eq_some_iff.mp h
    exact
      Option.map_eq_some_iff.mpr ⟨o', ExpList.evalArm_extends ctx larger arms _ _ _ ext ran, rfl⟩
  | .switch scrut cases arms dflt, st, out, ext, h => by
    simp only [Exp.callees] at ext
    simp only [Exp.eval] at h ⊢
    (repeat' split at h) <;> try contradiction
    · exact ExpList.evalArm_extends ctx larger arms _ _ _ ext.left h
    · exact Exp.eval_extends ctx larger dflt _ _ ext.right h
  | .loop ty lo hi limit body, st, out, ext, h =>
    Exp.eval_extends_loop (pair := ⟨ctx, larger⟩) (lp := ⟨ty, lo, hi, limit, body⟩)
      (fun s o ran => Exp.eval_extends ctx larger body s o ext ran) h
/-- Evaluating an arm needs only the callees' meanings, as `Exp.eval_extends` says of a term. -/
private theorem ExpList.evalArm_extends (ctx : Ctx) (larger : Env) :
    ∀ (arms : ExpList) (k : Nat) (st : State) (out : Outcome),
      Env.Extends arms.callees ctx.env larger →
        arms.evalArm ctx k st = some out → arms.evalArm { ctx with env := larger } k st = some out
  | .nil, _, _, _, _, h => by simp [ExpList.evalArm] at h
  | .cons arm rest, 0, st, out, ext, h => Exp.eval_extends ctx larger arm _ _ ext.left h
  | .cons arm rest, k + 1, st, out, ext, h =>
    ExpList.evalArm_extends ctx larger rest k _ _ ext.right h
end

/-- Inputs to one `Fn.meaning` call. This is data. -/
private structure FnCall where
  /-- the function being called -/
  fn : Fn
  /-- the argument values passed to the function -/
  args : List Val
  /-- the world before the call -/
  world : World

/-- A function's meaning needs only its callees' meanings. A call of a function that gives a
result in one environment gives the same result in an environment that gives every call of the
function's callees at least the results the first gives. -/
private theorem Fn.meaning_extends {ctx : Ctx} {larger : Env} {call : FnCall} {r : CallResult}
    (ext : Env.Extends call.fn.body.callees ctx.env larger)
    (called : call.fn.meaning ctx call.args call.world = some r) :
    call.fn.meaning { ctx with env := larger } call.args call.world = some r := by
  unfold Fn.meaning at called ⊢
  split at called <;> try contradiction
  simp only at called ⊢
  split at called <;> try contradiction
  rename_i ran
  rw [Exp.eval_extends ctx larger call.fn.body _ _ ext ran]
  exact called

/-- A function has the same meaning in two environments that agree on its callees. -/
public theorem Fn.meaning_congr {ctx : Ctx} {other : Env} {f : Fn}
    (agree : ∀ sym ∈ f.body.callees, ctx.env sym = other sym) :
    f.meaning { ctx with env := other } = f.meaning ctx := by
  funext args world
  cases mine : f.meaning ctx args world with
  | some r =>
    exact
      Fn.meaning_extends (call := ⟨f, args, world⟩)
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
        Fn.meaning_extends (ctx := { ctx with env := other }) (larger := ctx.env) (call :=
          ⟨f, args, world⟩)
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

/-- An extern call appends one event, a call of that extern. -/
-- readability-allow: binders (public API matching Ctx.callExtern's 5-argument signature)
public theorem Ctx.callExtern_event {ctx : Ctx} {name : ExternName} {sig : Sig} {passed : List Val}
    {world : World} {r : CallResult} (h : ctx.callExtern name sig passed world = some r) :
    ∃ event : Event, event.call.name = name ∧ r.world = world ++ [event] := by
  unfold Ctx.callExtern at h
  cases name <;> simp only [Bool.true_or, Bool.false_or] at h <;> (repeat' split at h) <;>
    first
    | ( obtain rfl := Option.some.inj h
        exact ⟨_, rfl, rfl⟩)
    | cases h

/-- Iterating a loop body that keeps a relation of worlds keeps it. -/
private theorem Exp.iterate_keeps {keep : World → World → Prop} (order : WorldOrder keep)
    {body : Nat → State → Option Outcome}
    (keeps : ∀ i st out, body i st = some out → keep st.world out.state.world) :
    ∀ (count counter : Nat) (st : State) (out : Outcome),
      Exp.iterate body count counter st = some out → keep st.world out.state.world
  | 0, _, st, out, h => by
    cases h
    exact order.refl _
  | count + 1, counter, st, out, h => by
    simp only [Exp.iterate] at h
    split at h <;> try contradiction
    all_goals
      rename_i hs
      have first := keeps _ _ _ hs
    all_goals
      first
      | ( cases h
          exact first)
      | exact order.trans first (Exp.iterate_keeps order keeps count (counter + 1) _ out h)

/-- Writing a place leaves the world unchanged. -/
private theorem State.set_world {st st' : State} {path : Path} {v : Val}
    (h : st.set path v = some st') : st'.world = st.world := by
  unfold State.set at h
  (repeat' split at h) <;> cases h
  rfl

/-- The fields of an `Exp.call` node grouped for world-preservation helper lemmas. This is data. -/
private structure EvalCallNode where
  /-- the callee invoked by the call -/
  callee : Callee
  /-- the callee signature -/
  sig : Sig
  /-- the call arguments -/
  args : List Atom

/-- A world relation together with its order evidence and evaluation context. This is a mix:
`keep` and `ctx` are data, and `order` is proof. -/
private structure WorldKeepCtx where
  /-- the world relation preserved by evaluation -/
  keep : World → World → Prop
  /-- reflexivity and transitivity of `keep` -/
  order : WorldOrder keep
  /-- the evaluation context -/
  ctx : Ctx

/-- Evaluating a call keeps a world relation that its callee or extern keeps. -/
private theorem Exp.eval_keeps_call (wk : WorldKeepCtx) {call : EvalCallNode} {ev : EvalPair}
    (fns : Env.Keeps wk.keep (Exp.call call.callee call.sig call.args).callees wk.ctx.env)
    (externs : wk.ctx.ExternsKeep wk.keep (Exp.call call.callee call.sig call.args).externs)
    (h : (Exp.call call.callee call.sig call.args).eval wk.ctx ev.st = some ev.out) :
    wk.keep ev.st.world ev.out.state.world := by
  obtain ⟨st, out⟩ := ev
  simp only [Exp.eval] at h
  (repeat' split at h) <;> try contradiction
  rename_i passed _ _ r called
  obtain ⟨st', written, rfl⟩ := Option.map_eq_some_iff.mp h
  show wk.keep st.world r.world
  cases hcal : call.callee with
  | fn sym =>
    rw [hcal] at called
    exact fns sym (by simp [hcal, Exp.callees]) passed st.world r called
  | externC sym =>
    rw [hcal] at called
    exact externs (.cfn sym) (by simp [hcal, Exp.externs]) call.sig passed st.world r called
  | syscall number =>
    rw [hcal] at called
    exact externs (.syscall number) (by simp [hcal, Exp.externs]) call.sig passed st.world r called

/-- Evaluating a `letIn` keeps a world relation when its bound and body expressions do. -/
private theorem Exp.eval_keeps_letIn (wk : WorldKeepCtx) {node : EvalLetNode} {ev : EvalPair}
    (ihBound :
      ∀ o, node.bound.eval wk.ctx ev.st.tick = some o → wk.keep ev.st.tick.world o.state.world)
    (ihBody : ∀ s o, node.body.eval wk.ctx s = some o → wk.keep s.world o.state.world)
    (h : (Exp.letIn node.ty node.bound node.body).eval wk.ctx ev.st = some ev.out) :
    wk.keep ev.st.world ev.out.state.world := by
  obtain ⟨st, out⟩ := ev
  simp only [Exp.eval] at h
  split at h <;> try contradiction
  · rename_i v st' hb
    have first := ihBound _ hb
    obtain ⟨o', ran, rfl⟩ := Option.map_eq_some_iff.mp h
    exact (wk.order.trans first (ihBody (st'.push v) o' ran) :)
  · rename_i hb
    cases h
    exact (ihBound _ hb :)

/-- The fields of an `Exp.assign` node grouped for world-preservation helper lemmas. This is data. -/
private structure EvalAssignNode where
  /-- the target place being written -/
  place : Place
  /-- the right-hand side expression -/
  rhs : Exp

/-- Evaluating an assignment keeps a world relation when its right-hand side does. -/
private theorem Exp.eval_keeps_assign (wk : WorldKeepCtx) {node : EvalAssignNode} {ev : EvalPair}
    (ih : ∀ o, node.rhs.eval wk.ctx ev.st.tick = some o → wk.keep ev.st.tick.world o.state.world)
    (h : (Exp.assign node.place node.rhs).eval wk.ctx ev.st = some ev.out) :
    wk.keep ev.st.world ev.out.state.world := by
  obtain ⟨st, out⟩ := ev
  simp only [Exp.eval] at h
  split at h <;> try contradiction
  · rename_i hb
    have first := ih _ hb
    split at h <;> try contradiction
    obtain ⟨st'', set, rfl⟩ := Option.map_eq_some_iff.mp h
    simpa [Outcome.value, State.tick, State.set_world set] using first
  · rename_i hb
    cases h
    exact (ih _ hb :)

/-- Evaluating a loop keeps a world relation that every body run keeps. -/
private theorem Exp.eval_keeps_loop (wk : WorldKeepCtx) {lp : EvalLoopNode} {st : State}
    {out : Outcome} (ih : ∀ s o, lp.body.eval wk.ctx s = some o → wk.keep s.world o.state.world)
    (h : (Exp.loop lp.ty lp.lo lp.hi lp.limit lp.body).eval wk.ctx st = some out) :
    wk.keep st.world out.state.world := by
  simp only [Exp.eval] at h
  (repeat' split at h) <;> try contradiction
  rename_i loVal hiVal _ _ _
  refine (Exp.iterate_keeps wk.order (fun i s o ran => ?_) (hiVal - loVal) loVal st.tick out h :)
  simp only [Option.map_eq_some_iff] at ran
  obtain ⟨o', ran, rfl⟩ := ran
  exact (ih _ _ ran :)

mutual
/-- Evaluation keeps a relation of worlds that every call keeps. A term that evaluates in a
context whose callees and externs keep a reflexive and transitive relation ends in a world
related to the one it started in, because only a call changes the world. -/
private theorem Exp.eval_keeps {keep : World → World → Prop} (order : WorldOrder keep) (ctx : Ctx) :
    ∀ (e : Exp) (st : State) (out : Outcome),
      Env.Keeps keep e.callees ctx.env →
        ctx.ExternsKeep keep e.externs → e.eval ctx st = some out → keep st.world out.state.world
  | .atom _, st, out, _, _, h | .bin .., st, out, _, _, h | .checked .., st, out, _, _, h | .un ..,
    st, out, _, _, h | .read _, st, out, _, _, h | .borrow .., st, out, _, _, h | .borrow2 .., st,
    out, _, _, h | .slice .., st, out, _, _, h | .len _, st, out, _, _, h | .mk .., st, out, _, _,
    h | .ctor .., st, out, _, _, h | .brk, st, out, _, _, h | .cont, st, out, _, _, h | .ret _, st,
    out, _, _, h => by
    rw [(Exp.eval_leaf (by trivial) h).2.1]
    exact order.refl _
  | .call callee sig args, st, out, fns, externs, h =>
    Exp.eval_keeps_call ⟨keep, order, ctx⟩ (call := ⟨callee, sig, args⟩) (ev := ⟨st, out⟩) fns
      externs h
  | .letIn ty bound body, st, out, fns, externs, h => by
    simp only [Exp.callees, Exp.externs, Env.Keeps, Ctx.ExternsKeep,
      List.forall_mem_append] at fns externs
    exact
      Exp.eval_keeps_letIn ⟨keep, order, ctx⟩ (node := ⟨ty, bound, body⟩) (ev := ⟨st, out⟩)
        (fun o hb => Exp.eval_keeps order ctx bound st.tick o fns.1 externs.1 hb)
        (fun s o hb => Exp.eval_keeps order ctx body s o fns.2 externs.2 hb) h
  | .assign p rhs, st, out, fns, externs, h => by
    simp only [Exp.callees, Exp.externs] at fns externs
    exact
      Exp.eval_keeps_assign ⟨keep, order, ctx⟩ (node := ⟨p, rhs⟩) (ev := ⟨st, out⟩)
        (fun o hb => Exp.eval_keeps order ctx rhs st.tick o fns externs hb) h
  | .seq a b, st, out, fns, externs, h => by
    simp only [Exp.callees, Exp.externs, Env.Keeps, Ctx.ExternsKeep,
      List.forall_mem_append] at fns externs
    simp only [Exp.eval] at h
    split at h <;> try contradiction
    · rename_i hb
      have first := Exp.eval_keeps order ctx a _ _ fns.1 externs.1 hb
      exact order.trans first (Exp.eval_keeps order ctx b _ _ fns.2 externs.2 h)
    · rename_i hb
      cases h
      exact Exp.eval_keeps order ctx a st.tick _ fns.1 externs.1 hb
  | .ite cond a b, st, out, fns, externs, h => by
    simp only [Exp.callees, Exp.externs, Env.Keeps, Ctx.ExternsKeep,
      List.forall_mem_append] at fns externs
    simp only [Exp.eval] at h
    split at h <;> try contradiction
    · exact (Exp.eval_keeps order ctx a _ _ fns.1 externs.1 h :)
    · exact (Exp.eval_keeps order ctx b _ _ fns.2 externs.2 h :)
  | .matchEnum scrut arms, st, out, fns, externs, h => by
    simp only [Exp.callees, Exp.externs] at fns externs
    simp only [Exp.eval] at h
    (repeat' split at h) <;> try contradiction
    obtain ⟨o', ran, rfl⟩ := Option.map_eq_some_iff.mp h
    exact (ExpList.evalArm_keeps order ctx arms _ _ _ fns externs ran :)
  | .switch scrut cases arms dflt, st, out, fns, externs, h => by
    simp only [Exp.callees, Exp.externs, Env.Keeps, Ctx.ExternsKeep,
      List.forall_mem_append] at fns externs
    simp only [Exp.eval] at h
    (repeat' split at h) <;> try contradiction
    · exact (ExpList.evalArm_keeps order ctx arms _ _ _ fns.1 externs.1 h :)
    · exact (Exp.eval_keeps order ctx dflt _ _ fns.2 externs.2 h :)
  | .loop ty lo hi limit body, st, out, fns, externs, h =>
    Exp.eval_keeps_loop ⟨keep, order, ctx⟩ (lp := ⟨ty, lo, hi, limit, body⟩)
      (fun s o ran => Exp.eval_keeps order ctx body s o fns externs ran) h
/-- Evaluating an arm keeps a relation of worlds, as `Exp.eval_keeps` says of a term. -/
private theorem ExpList.evalArm_keeps {keep : World → World → Prop} (order : WorldOrder keep)
    (ctx : Ctx) :
    ∀ (arms : ExpList) (k : Nat) (st : State) (out : Outcome),
      Env.Keeps keep arms.callees ctx.env →
        ctx.ExternsKeep keep arms.externs →
        arms.evalArm ctx k st = some out → keep st.world out.state.world
  | .nil, _, _, _, _, _, h => by simp [ExpList.evalArm] at h
  | .cons arm rest, k, st, out, fns, externs, h => by
    simp only [ExpList.callees, ExpList.externs, Env.Keeps, Ctx.ExternsKeep,
      List.forall_mem_append] at fns externs
    cases k with
    | zero => exact Exp.eval_keeps order ctx arm _ _ fns.1 externs.1 h
    | succ k => exact ExpList.evalArm_keeps order ctx rest k _ _ fns.2 externs.2 h
end

/-- A function's meaning keeps a relation of worlds that its callees and externs keep. -/
-- readability-allow: binders (public API called from Millipede/Link/Traces.lean)
public theorem Fn.meaning_keeps {keep : World → World → Prop} (order : WorldOrder keep) {ctx : Ctx}
    {f : Fn} {args : List Val} {world : World} {r : CallResult}
    (fns : Env.Keeps keep f.body.callees ctx.env) (externs : ctx.ExternsKeep keep f.body.externs)
    (called : f.meaning ctx args world = some r) : keep world r.world := by
  unfold Fn.meaning at called
  split at called <;> try contradiction
  simp only at called
  split at called <;> try contradiction
  rename_i ran
  split at called <;> cases called
  exact (Exp.eval_keeps order ctx f.body _ _ fns externs ran :)

/-- A function's meaning only appends events when its callees' meanings do. -/
-- readability-allow: binders (public API called from Millipede/Link/Realise.lean and target proofs)
public theorem Fn.meaning_world {ctx : Ctx} {f : Fn} {args : List Val} {world : World}
    {r : CallResult} (appends : Env.Appends f.body.callees ctx.env)
    (called : f.meaning ctx args world = some r) : world <+: r.world :=
  Fn.meaning_keeps ⟨List.prefix_refl, List.IsPrefix.trans⟩ appends
    (fun name _ sig passed w res h => by
      obtain ⟨_, _, eq⟩ := Ctx.callExtern_event h
      rw [eq]
      exact List.prefix_append _ _)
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
-- readability-allow: binders (public API called from Millipede/Tests/MetaEffect.lean)
public theorem Fn.meaning_appendsOnly {allowed : ExternName → Prop} {ctx : Ctx} {f : Fn}
    {args : List Val} {world : World} {r : CallResult}
    (fns : Env.Keeps (World.AppendsOnly allowed) f.body.callees ctx.env)
    (externs : ∀ name ∈ f.body.externs, allowed name) (called : f.meaning ctx args world = some r) :
    World.AppendsOnly allowed world r.world :=
  Fn.meaning_keeps (World.appendsOnly_order allowed) fns
    (fun name member sig passed w res h => by
      obtain ⟨event, named, eq⟩ := Ctx.callExtern_event h
      exact ⟨[event], eq, by simp [named, externs name member]⟩)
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

module

public import Millipede.Core.Sem
public import Millipede.Core.Cost

/-!
# Two facts about Core evaluation

`Exp.eval_extends` says that a term evaluates the same way in an environment that gives every call
of the functions the term calls at least the results another gives, so evaluation only needs the
meanings of a term's own callees. `Fn.meaning_extends` lifts it to a function's meaning, and
`Fn.meaning_congr` gives equal meanings in two environments that agree on the callees.

`Exp.eval_world` says that evaluation only appends events to the world, when the callees do, and
`Fn.meaning_world` lifts it to a function's meaning. A call of an extern appends one event, by
`World.callExtern`.
-/

@[expose] public section

namespace Millipede.Core

/-- The environment `larger` gives every call of the symbols `syms` that `smaller` gives, with
the same result. This is a `Prop`. -/
def Env.Extends (syms : List String) (smaller larger : Env) : Prop :=
  ∀ sym ∈ syms, ∀ args world r, smaller sym args world = some r → larger sym args world = some r

theorem Env.Extends.left {syms more : List String} {smaller larger : Env}
    (ext : Env.Extends (syms ++ more) smaller larger) : Env.Extends syms smaller larger :=
  fun sym member => ext sym (List.mem_append_left _ member)

theorem Env.Extends.right {syms more : List String} {smaller larger : Env}
    (ext : Env.Extends (syms ++ more) smaller larger) : Env.Extends more smaller larger :=
  fun sym member => ext sym (List.mem_append_right _ member)

/-- Iterating a loop body that gives at least the outcomes of another gives at least theirs. -/
theorem Exp.iterate_extends {small large : Nat → State → Option Outcome}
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
        first | exact h | exact Exp.iterate_extends sub count (counter + 1) st' out h

/-- A call in an environment that gives the callee's results gives the same result. -/
theorem Ctx.call_extends {ctx : Ctx} {larger : Env} {callee : Callee} {sig : Sig}
    {passed : List Val} {world : World} {r : CallResult}
    (ext : ∀ sym, callee = .fn sym → ∀ args world r, ctx.env sym args world = some r →
      larger sym args world = some r)
    (called : ctx.call callee sig passed world = some r) :
    ({ ctx with env := larger } : Ctx).call callee sig passed world = some r := by
  cases callee with
  | fn sym => exact ext sym rfl _ _ _ called
  | externC sym => exact called
  | syscall number => exact called

mutual
/-- **Evaluation needs only the callees' meanings.** A term that evaluates to an outcome in one
environment evaluates to the same outcome in an environment that gives every call of its callees
at least the results the first gives. The proof follows the term: every node but a call of a
function reads only the width and the oracle, and a call reads its callee's meaning. -/
theorem Exp.eval_extends (ctx : Ctx) (larger : Env) :
    ∀ (e : Exp) (st : State) (out : Outcome), Env.Extends e.callees ctx.env larger →
      e.eval ctx st = some out → e.eval { ctx with env := larger } st = some out
  | .atom _, _, _, _, h | .bin .., _, _, _, h | .checked .., _, _, _, h | .un .., _, _, _, h
  | .read _, _, _, _, h | .borrow .., _, _, _, h | .borrow2 .., _, _, _, h
  | .slice .., _, _, _, h | .len _, _, _, _, h | .mk .., _, _, _, h | .ctor .., _, _, _, h
  | .brk, _, _, _, h | .cont, _, _, _, h | .ret _, _, _, _, h => h
  | .call callee sig args, st, out, ext, h => by
    simp only [Exp.eval] at h ⊢
    split at h
    · rename_i vals valsOk
      split at h
      · rename_i passed passedOk
        split at h
        · rename_i r called
          rw [Ctx.call_extends (fun sym isFn => ext sym (by simp [isFn, Exp.callees])) called]
          exact h
        · cases h
      · cases h
    · cases h
  | .letIn ty bound body, st, out, ext, h => by
    simp only [Exp.callees] at ext
    simp only [Exp.eval] at h ⊢
    cases hb : bound.eval ctx st.tick with
    | none => simp [hb] at h
    | some o =>
      rw [Exp.eval_extends ctx larger bound _ _ ext.left hb]
      rw [hb] at h
      obtain ⟨signal, st'⟩ := o
      cases signal
      case normal v =>
        simp only [Option.map_eq_some_iff] at h ⊢
        obtain ⟨o', ran, rfl⟩ := h
        exact ⟨o', Exp.eval_extends ctx larger body _ _ ext.right ran, rfl⟩
      all_goals exact h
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
    simp only [Exp.eval] at h ⊢
    cases hb : first.eval ctx st.tick with
    | none => simp [hb] at h
    | some o =>
      rw [Exp.eval_extends ctx larger first _ _ ext.left hb]
      rw [hb] at h
      obtain ⟨signal, st'⟩ := o
      cases signal
      case normal v => exact Exp.eval_extends ctx larger second _ _ ext.right h
      all_goals exact h
  | .ite cond a b, st, out, ext, h => by
    simp only [Exp.callees] at ext
    simp only [Exp.eval] at h ⊢
    split at h
    · rename_i isTrue
      exact Exp.eval_extends ctx larger a _ _ ext.left h
    · rename_i isFalse
      exact Exp.eval_extends ctx larger b _ _ ext.right h
    · cases h
  | .matchEnum scrut arms, st, out, ext, h => by
    simp only [Exp.callees] at ext
    simp only [Exp.eval] at h ⊢
    split at h
    · rename_i path resolved
      split at h
      · rename_i tag payload found
        simp only [Option.map_eq_some_iff] at h ⊢
        obtain ⟨o', ran, rfl⟩ := h
        exact ⟨o', ExpList.evalArm_extends ctx larger arms _ _ _ ext ran, rfl⟩
      · cases h
    · cases h
  | .switch scrut cases arms dflt, st, out, ext, h => by
    simp only [Exp.callees] at ext
    simp only [Exp.eval] at h ⊢
    split at h
    · rename_i n found
      split at h
      · rename_i k picked
        exact ExpList.evalArm_extends ctx larger arms _ _ _ ext.left h
      · rename_i none'
        exact Exp.eval_extends ctx larger dflt _ _ ext.right h
    · cases h
  | .loop ty lo hi limit body, st, out, ext, h => by
    simp only [Exp.callees] at ext
    simp only [Exp.eval] at h ⊢
    split at h
    · rename_i l u lOk uOk
      split at h
      · rename_i fits
        simp only [fits, ↓reduceIte]
        refine Exp.iterate_extends (fun i s o ran => ?_) _ _ _ _ h
        simp only [Option.map_eq_some_iff] at ran ⊢
        obtain ⟨o', ran, rfl⟩ := ran
        exact ⟨o', Exp.eval_extends ctx larger body _ _ ext ran, rfl⟩
      · cases h
    · cases h

/-- Evaluating an arm needs only the callees' meanings, as `Exp.eval_extends` says of a term. -/
theorem ExpList.evalArm_extends (ctx : Ctx) (larger : Env) :
    ∀ (arms : ExpList) (k : Nat) (st : State) (out : Outcome),
      Env.Extends arms.callees ctx.env larger →
      arms.evalArm ctx k st = some out → arms.evalArm { ctx with env := larger } k st = some out
  | .nil, _, _, _, _, h => by simp [ExpList.evalArm] at h
  | .cons arm rest, k, st, out, ext, h => by
    simp only [ExpList.callees] at ext
    cases k with
    | zero => exact Exp.eval_extends ctx larger arm _ _ ext.left h
    | succ k => exact ExpList.evalArm_extends ctx larger rest k _ _ ext.right h
end

/-- **A function's meaning needs only its callees' meanings.** A call of a function that gives a
result in one environment gives the same result in an environment that gives every call of the
function's callees at least the results the first gives. -/
theorem Fn.meaning_extends {ctx : Ctx} {larger : Env} {f : Fn} {args : List Val} {world : World}
    {r : CallResult} (ext : Env.Extends f.body.callees ctx.env larger)
    (called : f.meaning ctx args world = some r) :
    f.meaning { ctx with env := larger } args world = some r := by
  unfold Fn.meaning at called ⊢
  split at called
  · rename_i entry entryOk
    simp only at called ⊢
    split at called
    · rename_i out ran
      rw [Exp.eval_extends ctx larger f.body _ _ ext ran]
      exact called
    · cases called
  · cases called

/-- A function has the same meaning in two environments that agree on its callees. -/
theorem Fn.meaning_congr {ctx : Ctx} {other : Env} {f : Fn}
    (agree : ∀ sym ∈ f.body.callees, ctx.env sym = other sym) :
    f.meaning { ctx with env := other } = f.meaning ctx := by
  funext args world
  have forward : Env.Extends f.body.callees ctx.env other :=
    fun sym member args world r found => by rw [← agree sym member]; exact found
  have backward : Env.Extends f.body.callees other ({ ctx with env := other } : Ctx).env :=
    fun sym member args world r found => found
  cases mine : f.meaning ctx args world with
  | some r => exact Fn.meaning_extends forward mine
  | none =>
    cases theirs : f.meaning { ctx with env := other } args world with
    | none => rfl
    | some r =>
      have back := Fn.meaning_extends (ctx := { ctx with env := other }) (larger := ctx.env)
        (fun sym member args world r found => by rw [agree sym member]; exact found) theirs
      rw [show ({ ({ ctx with env := other } : Ctx) with env := ctx.env } : Ctx) = ctx from rfl,
        mine] at back
      cases back

/-! ## Evaluation appends events -/

/-- The meanings `env` gives the symbols `syms` only append events to the world. -/
def Env.Appends (syms : List String) (env : Env) : Prop :=
  ∀ sym ∈ syms, ∀ args world r, env sym args world = some r → world <+: r.world

theorem Env.Appends.left {syms more : List String} {env : Env}
    (appends : Env.Appends (syms ++ more) env) : Env.Appends syms env :=
  fun sym member => appends sym (List.mem_append_left _ member)

theorem Env.Appends.right {syms more : List String} {env : Env}
    (appends : Env.Appends (syms ++ more) env) : Env.Appends more env :=
  fun sym member => appends sym (List.mem_append_right _ member)

/-- Setting a place keeps the world. -/
theorem State.set_world {st st' : State} {path : Path} {v : Val} (h : st.set path v = some st') :
    st'.world = st.world := by
  unfold State.set at h
  split at h
  · split at h
    · cases h; rfl
    · cases h
  · cases h

/-- Writing back a call's final values keeps the world. -/
theorem State.writeBack_world :
    ∀ {st st' : State} {tys : List Ty} {vals finals : List Val},
      st.writeBack tys vals finals = some st' → st'.world = st.world
  | st, st', [], [], [], h => by simp only [State.writeBack, Option.some.injEq] at h; rw [h]
  | _, _, [], [], _ :: _, h => by simp [State.writeBack] at h
  | _, _, [], _ :: _, _, h => by simp [State.writeBack] at h
  | _, _, _ :: _, [], _, h => by simp [State.writeBack] at h
  | st, st', ty :: tys, v :: vals, finals, h => by
    simp only [State.writeBack] at h
    split at h
    · split at h
      · split at h
        · rename_i st'' written
          refine (State.writeBack_world h).trans ?_
          unfold State.writeArg at written
          split at written
          · exact State.set_world written
          · split at written
            · split at written
              · exact State.set_world written
              · cases written
            · cases written
          · cases written
        · cases h
      · cases h
    · exact State.writeBack_world h

/-- An extern call appends one event to the world. -/
theorem Ctx.callExtern_world {ctx : Ctx} {name : ExternName} {sig : Sig} {passed : List Val}
    {world : World} {r : CallResult} (h : ctx.callExtern name sig passed world = some r) :
    world <+: r.world := by
  unfold Ctx.callExtern at h
  cases name <;> simp only [Bool.true_or, Bool.false_or] at h <;> (repeat' split at h) <;>
    first | (obtain rfl := Option.some.inj h; simp [World.callExtern]) | cases h

/-- Iterating a loop body that appends events appends events. -/
theorem Exp.iterate_world {body : Nat → State → Option Outcome}
    (appends : ∀ i st out, body i st = some out → st.world <+: out.state.world) :
    ∀ (count counter : Nat) (st : State) (out : Outcome),
      Exp.iterate body count counter st = some out → st.world <+: out.state.world
  | 0, _, st, out, h => by simp only [Exp.iterate, Option.some.injEq] at h; subst h; exact List.prefix_refl _
  | count + 1, counter, st, out, h => by
    simp only [Exp.iterate] at h
    cases hs : body counter st with
    | none => simp [hs] at h
    | some o =>
      rw [hs] at h
      have first := appends _ _ _ hs
      obtain ⟨signal, st'⟩ := o
      cases signal <;> simp only [Option.some.injEq] at h
      all_goals first
        | (subst h; exact first)
        | exact first.trans (Exp.iterate_world appends count (counter + 1) st' out h)

mutual
/-- **Evaluation only appends events.** A term that evaluates in an environment whose callees
only append events to the world ends in a world that extends the one it started in. Only a call
changes the world, and a call of a function or an extern appends. -/
theorem Exp.eval_world (ctx : Ctx) :
    ∀ (e : Exp) (st : State) (out : Outcome), Env.Appends e.callees ctx.env →
      e.eval ctx st = some out → st.world <+: out.state.world
  | .atom _, st, out, _, h | .bin .., st, out, _, h | .checked .., st, out, _, h
  | .un .., st, out, _, h | .read _, st, out, _, h | .borrow .., st, out, _, h
  | .borrow2 .., st, out, _, h | .slice .., st, out, _, h | .len _, st, out, _, h
  | .mk .., st, out, _, h | .ctor .., st, out, _, h | .brk, st, out, _, h
  | .cont, st, out, _, h | .ret _, st, out, _, h => by
    simp only [Exp.eval] at h
    repeat' split at h
    all_goals first
      | (simp only [Option.map_eq_some_iff] at h; obtain ⟨_, _, rfl⟩ := h; exact List.prefix_refl _)
      | (cases h; exact List.prefix_refl _)
      | cases h
      | skip
  | .call callee sig args, st, out, appends, h => by
    simp only [Exp.eval] at h
    split at h
    · split at h
      · split at h
        · rename_i r called
          simp only [Option.map_eq_some_iff] at h
          obtain ⟨st', written, rfl⟩ := h
          show st.world <+: r.world
          cases callee with
          | fn sym => exact appends sym (by simp [Exp.callees]) _ _ _ called
          | externC sym => exact Ctx.callExtern_world (show ctx.callExtern (.cfn sym) sig _ _ = some r from called)
          | syscall number => exact Ctx.callExtern_world (show ctx.callExtern (.syscall number) sig _ _ = some r from called)
        · cases h
      · cases h
    · cases h
  | .letIn ty bound body, st, out, appends, h => by
    simp only [Exp.callees] at appends
    simp only [Exp.eval] at h
    cases hb : bound.eval ctx st.tick with
    | none => simp [hb] at h
    | some o =>
      rw [hb] at h
      have first := Exp.eval_world ctx bound _ _ appends.left hb
      obtain ⟨signal, st'⟩ := o
      cases signal
      case normal v =>
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨o', ran, rfl⟩ := h
        have rest := Exp.eval_world ctx body _ _ appends.right ran
        exact first.trans rest
      all_goals (simp only [Option.some.injEq] at h; subst h; exact first)
  | .assign p rhs, st, out, appends, h => by
    simp only [Exp.callees] at appends
    simp only [Exp.eval] at h
    cases hb : rhs.eval ctx st.tick with
    | none => simp [hb] at h
    | some o =>
      rw [hb] at h
      have first := Exp.eval_world ctx rhs _ _ appends hb
      obtain ⟨signal, st'⟩ := o
      cases signal
      case normal v =>
        simp only at h
        split at h
        · simp only [Option.map_eq_some_iff] at h
          obtain ⟨st'', set, rfl⟩ := h
          have same := State.set_world set
          exact first.trans (by simp only [Outcome.value, same]; exact List.prefix_refl _)
        · cases h
      all_goals (simp only [Option.some.injEq] at h; subst h; exact first)
  | .seq a b, st, out, appends, h => by
    simp only [Exp.callees] at appends
    simp only [Exp.eval] at h
    cases hb : a.eval ctx st.tick with
    | none => simp [hb] at h
    | some o =>
      rw [hb] at h
      have first := Exp.eval_world ctx a _ _ appends.left hb
      obtain ⟨signal, st'⟩ := o
      cases signal
      case normal v => exact first.trans (Exp.eval_world ctx b _ _ appends.right h)
      all_goals (simp only [Option.some.injEq] at h; subst h; exact first)
  | .ite cond a b, st, out, appends, h => by
    simp only [Exp.callees] at appends
    simp only [Exp.eval] at h
    split at h
    · have grows := Exp.eval_world ctx a _ _ appends.left h; exact grows
    · have grows := Exp.eval_world ctx b _ _ appends.right h; exact grows
    · cases h
  | .matchEnum scrut arms, st, out, appends, h => by
    simp only [Exp.callees] at appends
    simp only [Exp.eval] at h
    split at h
    · split at h
      · simp only [Option.map_eq_some_iff] at h
        obtain ⟨o', ran, rfl⟩ := h
        have grows := ExpList.evalArm_world ctx arms _ _ _ appends ran
        exact grows
      · cases h
    · cases h
  | .switch scrut cases arms dflt, st, out, appends, h => by
    simp only [Exp.callees] at appends
    simp only [Exp.eval] at h
    split at h
    · split at h
      · have grows := ExpList.evalArm_world ctx arms _ _ _ appends.left h; exact grows
      · have grows := Exp.eval_world ctx dflt _ _ appends.right h; exact grows
    · cases h
  | .loop ty lo hi limit body, st, out, appends, h => by
    simp only [Exp.callees] at appends
    simp only [Exp.eval] at h
    split at h
    · split at h
      · have grows := Exp.iterate_world (fun i s o ran => ?_) _ _ _ _ h
        · exact grows
        simp only [Option.map_eq_some_iff] at ran
        obtain ⟨o', ran, rfl⟩ := ran
        have inner := Exp.eval_world ctx body _ _ appends ran
        exact inner
      · cases h
    · cases h

/-- Evaluating an arm only appends events, as `Exp.eval_world` says of a term. -/
theorem ExpList.evalArm_world (ctx : Ctx) :
    ∀ (arms : ExpList) (k : Nat) (st : State) (out : Outcome), Env.Appends arms.callees ctx.env →
      arms.evalArm ctx k st = some out → st.world <+: out.state.world
  | .nil, _, _, _, _, h => by simp [ExpList.evalArm] at h
  | .cons arm rest, k, st, out, appends, h => by
    simp only [ExpList.callees] at appends
    cases k with
    | zero => exact Exp.eval_world ctx arm _ _ appends.left h
    | succ k => exact ExpList.evalArm_world ctx rest k _ _ appends.right h
end

/-- **A function's meaning only appends events**, when its callees' meanings do. -/
theorem Fn.meaning_world {ctx : Ctx} {f : Fn} {args : List Val} {world : World} {r : CallResult}
    (appends : Env.Appends f.body.callees ctx.env) (called : f.meaning ctx args world = some r) :
    world <+: r.world := by
  unfold Fn.meaning at called
  split at called
  · simp only at called
    split at called
    · rename_i out ran
      have grows := Exp.eval_world ctx f.body _ _ appends ran
      split at called
      · cases called; exact grows
      · cases called
    · cases called
  · cases called

end Millipede.Core

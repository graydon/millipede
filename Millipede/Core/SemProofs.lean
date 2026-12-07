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
scalars records and gives back at every width, and `Exp.iterate_keeps_cells` says that a loop is
not stuck when no iteration of its body is.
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
      rw [sub _ _ _ hs]; rw [hs] at h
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
  cases callee <;> first | exact ext _ rfl _ _ _ called | exact called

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
    (repeat' split at h) <;> try contradiction
    rename_i called
    rw [Ctx.call_extends (fun sym isFn => ext sym (by simp [isFn, Exp.callees])) called]; exact h
  | .letIn ty bound body, st, out, ext, h => by
    simp only [Exp.callees] at ext
    simp only [Exp.eval] at h ⊢
    cases hb : bound.eval ctx st.tick with
    | none => simp [hb] at h
    | some o =>
      rw [Exp.eval_extends ctx larger bound _ _ ext.left hb]; rw [hb] at h
      obtain ⟨signal, st'⟩ := o
      cases signal <;> try exact h
      obtain ⟨o', ran, rfl⟩ := Option.map_eq_some_iff.mp h
      exact Option.map_eq_some_iff.mpr ⟨o', Exp.eval_extends ctx larger body _ _ ext.right ran, rfl⟩
  | .assign p rhs, st, out, ext, h => by
    simp only [Exp.callees] at ext
    simp only [Exp.eval] at h ⊢
    cases hb : rhs.eval ctx st.tick with
    | none => simp [hb] at h
    | some o => rw [Exp.eval_extends ctx larger rhs _ _ ext hb]; rw [hb] at h; exact h
  | .seq first second, st, out, ext, h => by
    simp only [Exp.callees] at ext
    simp only [Exp.eval] at h ⊢
    cases hb : first.eval ctx st.tick with
    | none => simp [hb] at h
    | some o =>
      rw [Exp.eval_extends ctx larger first _ _ ext.left hb]; rw [hb] at h
      obtain ⟨signal, st'⟩ := o
      cases signal <;> first | exact h | exact Exp.eval_extends ctx larger second _ _ ext.right h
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
    exact Option.map_eq_some_iff.mpr
      ⟨o', ExpList.evalArm_extends ctx larger arms _ _ _ ext ran, rfl⟩
  | .switch scrut cases arms dflt, st, out, ext, h => by
    simp only [Exp.callees] at ext
    simp only [Exp.eval] at h ⊢
    (repeat' split at h) <;> try contradiction
    · exact ExpList.evalArm_extends ctx larger arms _ _ _ ext.left h
    · exact Exp.eval_extends ctx larger dflt _ _ ext.right h
  | .loop ty lo hi limit body, st, out, ext, h => by
    simp only [Exp.callees] at ext
    simp only [Exp.eval] at h ⊢
    (repeat' split at h) <;> try contradiction
    rename_i fits
    simp only [fits, ↓reduceIte]
    refine Exp.iterate_extends (fun i s o ran => ?_) _ _ _ _ h
    simp only [Option.map_eq_some_iff] at ran ⊢
    obtain ⟨o', ran, rfl⟩ := ran
    exact ⟨o', Exp.eval_extends ctx larger body _ _ ext ran, rfl⟩

/-- Evaluating an arm needs only the callees' meanings, as `Exp.eval_extends` says of a term. -/
theorem ExpList.evalArm_extends (ctx : Ctx) (larger : Env) :
    ∀ (arms : ExpList) (k : Nat) (st : State) (out : Outcome),
      Env.Extends arms.callees ctx.env larger →
      arms.evalArm ctx k st = some out → arms.evalArm { ctx with env := larger } k st = some out
  | .nil, _, _, _, _, h => by simp [ExpList.evalArm] at h
  | .cons arm rest, 0, st, out, ext, h => Exp.eval_extends ctx larger arm _ _ ext.left h
  | .cons arm rest, k + 1, st, out, ext, h =>
    ExpList.evalArm_extends ctx larger rest k _ _ ext.right h
end

/-- **A function's meaning needs only its callees' meanings.** A call of a function that gives a
result in one environment gives the same result in an environment that gives every call of the
function's callees at least the results the first gives. -/
theorem Fn.meaning_extends {ctx : Ctx} {larger : Env} {f : Fn} {args : List Val} {world : World}
    {r : CallResult} (ext : Env.Extends f.body.callees ctx.env larger)
    (called : f.meaning ctx args world = some r) :
    f.meaning { ctx with env := larger } args world = some r := by
  unfold Fn.meaning at called ⊢
  split at called <;> try contradiction
  simp only at called ⊢
  split at called <;> try contradiction
  rename_i ran
  rw [Exp.eval_extends ctx larger f.body _ _ ext ran]; exact called

/-- A function has the same meaning in two environments that agree on its callees. -/
theorem Fn.meaning_congr {ctx : Ctx} {other : Env} {f : Fn}
    (agree : ∀ sym ∈ f.body.callees, ctx.env sym = other sym) :
    f.meaning { ctx with env := other } = f.meaning ctx := by
  funext args world
  cases mine : f.meaning ctx args world with
  | some r =>
    exact Fn.meaning_extends
      (fun sym member _ _ _ found => by rw [← agree sym member]; exact found) mine
  | none =>
    cases theirs : f.meaning { ctx with env := other } args world with
    | none => rfl
    | some r =>
      have back := Fn.meaning_extends (ctx := { ctx with env := other }) (larger := ctx.env)
        (fun sym member args world r found => by rw [agree sym member]; exact found) theirs
      rw [show ({ ({ ctx with env := other } : Ctx) with env := ctx.env } : Ctx) = ctx from rfl,
        mine] at back
      cases back

/-! ## Evaluation keeps a relation of worlds -/

/-- A relation between the world before a run and the world after it that runs in sequence keep:
it is reflexive and transitive. This is a `Prop`. -/
structure WorldOrder (keep : World → World → Prop) : Prop where
  /-- a run that calls nothing keeps it -/
  refl : ∀ world, keep world world
  /-- two runs in sequence keep it -/
  trans : ∀ {first second third : World}, keep first second → keep second third → keep first third

/-- The meanings `env` gives the symbols `syms` keep the relation `keep` between the world
before a call and the world after it. -/
def Env.Keeps (keep : World → World → Prop) (syms : List String) (env : Env) : Prop :=
  ∀ sym ∈ syms, ∀ args world r, env sym args world = some r → keep world r.world

/-- The meanings `env` gives the symbols `syms` only append events to the world. -/
abbrev Env.Appends (syms : List String) (env : Env) : Prop := Env.Keeps (· <+: ·) syms env

/-- The calls of the externs `names` keep the relation `keep` between the world before a call
and the world after it. -/
def Ctx.ExternsKeep (keep : World → World → Prop) (names : List ExternName) (ctx : Ctx) : Prop :=
  ∀ name ∈ names, ∀ sig passed world r, ctx.callExtern name sig passed world = some r →
    keep world r.world

mutual
/-- The externs a term calls, each once for every call. -/
def Exp.externs : Exp → List ExternName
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
def ExpList.externs : ExpList → List ExternName
  | .nil => []
  | .cons arm rest => arm.externs ++ rest.externs
end

/-- An extern call appends one event, a call of that extern. -/
theorem Ctx.callExtern_event {ctx : Ctx} {name : ExternName} {sig : Sig} {passed : List Val}
    {world : World} {r : CallResult} (h : ctx.callExtern name sig passed world = some r) :
    ∃ event : Event, event.call.name = name ∧ r.world = world ++ [event] := by
  unfold Ctx.callExtern at h
  cases name <;> simp only [Bool.true_or, Bool.false_or] at h <;> (repeat' split at h) <;>
    first | (obtain rfl := Option.some.inj h; exact ⟨_, rfl, rfl⟩) | cases h

/-- An extern call appends one event to the world. -/
theorem Ctx.callExtern_world {ctx : Ctx} {name : ExternName} {sig : Sig} {passed : List Val}
    {world : World} {r : CallResult} (h : ctx.callExtern name sig passed world = some r) :
    world <+: r.world := by
  obtain ⟨_, _, eq⟩ := Ctx.callExtern_event h
  exact eq ▸ List.prefix_append _ _

/-- Iterating a loop body that keeps a relation of worlds keeps it. -/
theorem Exp.iterate_keeps {keep : World → World → Prop} (order : WorldOrder keep)
    {body : Nat → State → Option Outcome}
    (keeps : ∀ i st out, body i st = some out → keep st.world out.state.world) :
    ∀ (count counter : Nat) (st : State) (out : Outcome),
      Exp.iterate body count counter st = some out → keep st.world out.state.world
  | 0, _, st, out, h => by cases h; exact order.refl _
  | count + 1, counter, st, out, h => by
    simp only [Exp.iterate] at h
    split at h <;> try contradiction
    all_goals rename_i hs; have first := keeps _ _ _ hs
    all_goals first
      | (cases h; exact first)
      | exact order.trans first (Exp.iterate_keeps order keeps count (counter + 1) _ out h)

mutual
/-- **Evaluation keeps a relation of worlds that every call keeps.** A term that evaluates, in a
context whose callees and externs keep a reflexive and transitive relation between the world
before a call and after it, ends in a world related to the one it started in. Only a call
changes the world, and the relation holds across each call and composes along the run. -/
theorem Exp.eval_keeps {keep : World → World → Prop} (order : WorldOrder keep) (ctx : Ctx) :
    ∀ (e : Exp) (st : State) (out : Outcome), Env.Keeps keep e.callees ctx.env →
      ctx.ExternsKeep keep e.externs → e.eval ctx st = some out → keep st.world out.state.world
  | .atom _, st, out, _, _, h | .bin .., st, out, _, _, h | .checked .., st, out, _, _, h
  | .un .., st, out, _, _, h | .read _, st, out, _, _, h | .borrow .., st, out, _, _, h
  | .borrow2 .., st, out, _, _, h | .slice .., st, out, _, _, h | .len _, st, out, _, _, h
  | .mk .., st, out, _, _, h | .ctor .., st, out, _, _, h | .brk, st, out, _, _, h
  | .cont, st, out, _, _, h | .ret _, st, out, _, _, h => by
    simp only [Exp.eval] at h
    repeat' split at h
    all_goals first
      | (obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h; exact order.refl _)
      | (cases h; exact order.refl _)
      | cases h
      | skip
  | .call callee sig args, st, out, fns, externs, h => by
    simp only [Exp.eval] at h
    (repeat' split at h) <;> try contradiction
    rename_i r called
    obtain ⟨st', written, rfl⟩ := Option.map_eq_some_iff.mp h
    show keep st.world r.world
    cases callee with
    | fn sym => exact fns sym (by simp [Exp.callees]) _ _ _ called
    | externC sym => exact externs (.cfn sym) (by simp [Exp.externs]) _ _ _ _ called
    | syscall number => exact externs (.syscall number) (by simp [Exp.externs]) _ _ _ _ called
  | .letIn ty bound body, st, out, fns, externs, h => by
    simp only [Exp.callees, Exp.externs, Env.Keeps, Ctx.ExternsKeep, List.forall_mem_append]
      at fns externs
    simp only [Exp.eval] at h
    split at h <;> try contradiction
    all_goals rename_i hb; have first := Exp.eval_keeps order ctx bound _ _ fns.1 externs.1 hb
    · obtain ⟨o', ran, rfl⟩ := Option.map_eq_some_iff.mp h
      exact order.trans first (Exp.eval_keeps order ctx body _ _ fns.2 externs.2 ran :)
    · cases h; exact first
  | .assign p rhs, st, out, fns, externs, h => by
    simp only [Exp.callees, Exp.externs] at fns externs
    simp only [Exp.eval] at h
    split at h <;> try contradiction
    all_goals rename_i hb; have first := Exp.eval_keeps order ctx rhs _ _ fns externs hb
    · split at h <;> try contradiction
      obtain ⟨st'', set, rfl⟩ := Option.map_eq_some_iff.mp h
      -- writing a place keeps the world
      unfold State.set at set; (repeat' split at set) <;> cases set <;> exact first
    · cases h; exact first
  | .seq a b, st, out, fns, externs, h => by
    simp only [Exp.callees, Exp.externs, Env.Keeps, Ctx.ExternsKeep, List.forall_mem_append]
      at fns externs
    simp only [Exp.eval] at h
    split at h <;> try contradiction
    all_goals rename_i hb; have first := Exp.eval_keeps order ctx a _ _ fns.1 externs.1 hb
    · exact order.trans first (Exp.eval_keeps order ctx b _ _ fns.2 externs.2 h)
    · cases h; exact first
  | .ite cond a b, st, out, fns, externs, h => by
    simp only [Exp.callees, Exp.externs, Env.Keeps, Ctx.ExternsKeep, List.forall_mem_append]
      at fns externs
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
    simp only [Exp.callees, Exp.externs, Env.Keeps, Ctx.ExternsKeep, List.forall_mem_append]
      at fns externs
    simp only [Exp.eval] at h
    (repeat' split at h) <;> try contradiction
    · exact (ExpList.evalArm_keeps order ctx arms _ _ _ fns.1 externs.1 h :)
    · exact (Exp.eval_keeps order ctx dflt _ _ fns.2 externs.2 h :)
  | .loop ty lo hi limit body, st, out, fns, externs, h => by
    simp only [Exp.callees, Exp.externs] at fns externs
    simp only [Exp.eval] at h
    (repeat' split at h) <;> try contradiction
    refine (Exp.iterate_keeps order (fun i s o ran => ?_) _ _ _ _ h :)
    simp only [Option.map_eq_some_iff] at ran
    obtain ⟨o', ran, rfl⟩ := ran
    exact (Exp.eval_keeps order ctx body _ _ fns externs ran :)

/-- Evaluating an arm keeps a relation of worlds, as `Exp.eval_keeps` says of a term. -/
theorem ExpList.evalArm_keeps {keep : World → World → Prop} (order : WorldOrder keep)
    (ctx : Ctx) :
    ∀ (arms : ExpList) (k : Nat) (st : State) (out : Outcome), Env.Keeps keep arms.callees ctx.env →
      ctx.ExternsKeep keep arms.externs → arms.evalArm ctx k st = some out →
      keep st.world out.state.world
  | .nil, _, _, _, _, _, h => by simp [ExpList.evalArm] at h
  | .cons arm rest, k, st, out, fns, externs, h => by
    simp only [ExpList.callees, ExpList.externs, Env.Keeps, Ctx.ExternsKeep,
      List.forall_mem_append] at fns externs
    cases k with
    | zero => exact Exp.eval_keeps order ctx arm _ _ fns.1 externs.1 h
    | succ k => exact ExpList.evalArm_keeps order ctx rest k _ _ fns.2 externs.2 h
end

/-- **A function's meaning keeps a relation of worlds** that its callees and externs keep. -/
theorem Fn.meaning_keeps {keep : World → World → Prop} (order : WorldOrder keep) {ctx : Ctx}
    {f : Fn} {args : List Val} {world : World} {r : CallResult}
    (fns : Env.Keeps keep f.body.callees ctx.env) (externs : ctx.ExternsKeep keep f.body.externs)
    (called : f.meaning ctx args world = some r) : keep world r.world := by
  unfold Fn.meaning at called
  split at called <;> try contradiction
  simp only at called
  split at called <;> try contradiction
  rename_i ran
  split at called <;> cases called; exact (Exp.eval_keeps order ctx f.body _ _ fns externs ran :)

/-- **A function's meaning only appends events**, when its callees' meanings do. -/
theorem Fn.meaning_world {ctx : Ctx} {f : Fn} {args : List Val} {world : World} {r : CallResult}
    (appends : Env.Appends f.body.callees ctx.env) (called : f.meaning ctx args world = some r) :
    world <+: r.world :=
  Fn.meaning_keeps ⟨List.prefix_refl, List.IsPrefix.trans⟩ appends
    (fun _ _ _ _ _ _ h => Ctx.callExtern_world h) called

/-- The world `after` is the world `before` followed by events, each of which calls an extern
that `allowed` admits. -/
def World.AppendsOnly (allowed : ExternName → Prop) (before after : World) : Prop :=
  ∃ events : List Event, after = before ++ events ∧ ∀ event ∈ events, allowed event.call.name

/-- Appending only admitted events is reflexive and transitive. -/
theorem World.appendsOnly_order (allowed : ExternName → Prop) :
    WorldOrder (World.AppendsOnly allowed) where
  refl _ := ⟨[], by simp, by simp⟩
  trans := by
    rintro _ _ _ ⟨first, rfl, ok⟩ ⟨second, rfl, ok'⟩
    exact ⟨first ++ second, by simp, by grind⟩

/-- **A function adds no event outside its effects.** A function whose term calls only externs
that `allowed` admits, and whose callees' meanings append only events that it admits, appends
only such events: a function whose effect set excludes a class adds no event of that class, when
`allowed` admits exactly the externs outside it. -/
theorem Fn.meaning_appendsOnly {allowed : ExternName → Prop} {ctx : Ctx} {f : Fn}
    {args : List Val} {world : World} {r : CallResult}
    (fns : Env.Keeps (World.AppendsOnly allowed) f.body.callees ctx.env)
    (externs : ∀ name ∈ f.body.externs, allowed name)
    (called : f.meaning ctx args world = some r) : World.AppendsOnly allowed world r.world :=
  Fn.meaning_keeps (World.appendsOnly_order allowed) fns (fun name member _ _ _ _ h => by
    obtain ⟨event, named, eq⟩ := Ctx.callExtern_event h
    exact ⟨[event], eq, by simp [named, externs name member]⟩) called

/-! ## Extern calls of scalars -/

/-- The bytes of a number depend only on the number modulo the bytes' range. -/
theorem _root_.Millipede.Memory.natBytes_mod (value count : Nat) :
    Memory.natBytes (value % 256 ^ count) count = Memory.natBytes value count := by
  induction count generalizing value with
  | zero => rfl
  | succ count ih =>
    rw [Memory.natBytes_succ, Memory.natBytes_succ, Nat.pow_succ', Nat.mod_mul_right_div_self,
      ih]
    congr 1
    apply UInt8.toNat_inj.mp
    simp [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right 256 (256 ^ count))]

/-- A scalar passed by value to an extern crosses in the words `scalarWords` gives and passes no
memory, when it fits its type. -/
theorem externParam_scalar (width : Width) (s : Scalar) (n : Nat) :
    externParam width (.scalar s) (.scalar s n) =
      if n < s.size width then
        some ⟨scalarWords width (Memory.natBytes n (s.bytes width)), none, [], false⟩
      else none := by
  by_cases fits : n < s.size width <;> simp [externParam, Ty.encode, fits]

/-- An extern's result of a scalar type other than `Bool` is the answer's word modulo the type's
size, whatever the answer. -/
theorem externResult_scalar {width : Width} {s : Scalar} (notBool : s ≠ .bool)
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
    List.take_of_length_le (Nat.le_of_eq (Memory.natBytes_length _ _)),
    Layout.bytesToNat_natBytes, range, lt, Ty.encode, and_self, Memory.natBytes_mod]

/-- A value admitted by a scalar type is a scalar of that type below its size. -/
theorem Ty.admits_scalar_iff {width : Width} {s : Scalar} {v : Val} :
    (Ty.scalar s).admits width v = true ↔ ∃ n, v = .scalar s n ∧ n < s.size width := by
  cases v <;> simp [Ty.admits]
  grind

/-- The only value admitted by `Unit` is `()`. -/
theorem Ty.admits_unit_iff {width : Width} {v : Val} :
    Ty.unit.admits width v = true ↔ v = .unit := by
  cases v <;> simp [Ty.admits]

/-- A loop whose body, at every counter value the loop reaches and from every state with the cells
the loop starts with, finishes without `return` and keeps those cells, finishes normally and keeps
them, whatever the body does to the world. -/
theorem Exp.iterate_keeps_cells {body : Nat → State → Option Outcome} {count counter : Nat}
    {st : State}
    (step : ∀ k s, counter ≤ k → k < counter + count → s.cells = st.cells →
      ∃ o, body k s = some o ∧ o.state.cells = st.cells ∧ ∀ v, o.signal ≠ .ret v) :
    ∃ s', Exp.iterate body count counter st = some ⟨.normal .unit, s'⟩ ∧ s'.cells = st.cells := by
  -- induction on the count, from any state with the loop's cells
  suffices h : ∀ count counter (s : State), s.cells = st.cells →
      (∀ k s', counter ≤ k → k < counter + count → s'.cells = st.cells →
        ∃ o, body k s' = some o ∧ o.state.cells = st.cells ∧ ∀ v, o.signal ≠ .ret v) →
      ∃ s', Exp.iterate body count counter s = some ⟨.normal .unit, s'⟩ ∧ s'.cells = st.cells from
    h count counter st rfl step
  intro count
  induction count with
  | zero => intro _ s same _; exact ⟨s, rfl, same⟩
  | succ count ih =>
    intro counter s same steps
    obtain ⟨⟨signal, s'⟩, ran, kept, notRet⟩ := steps counter s (by omega) (by omega) same
    obtain ⟨s'', rest, kept'⟩ :=
      ih (counter + 1) s' kept fun k s₁ lo hi => steps k s₁ (by omega) (by omega)
    cases signal with
    | normal v => exact ⟨s'', by simp [Exp.iterate, ran, rest], kept'⟩
    | cont => exact ⟨s'', by simp [Exp.iterate, ran, rest], kept'⟩
    | brk => exact ⟨s', by simp [Exp.iterate, ran], kept⟩
    | ret v => exact absurd rfl (notRet v)

end Millipede.Core

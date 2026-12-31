module

public import Millipede.Compile.Inline
public import Millipede.Core.SemSteps
public import Millipede.Compile.BorrowSoundParts
import Millipede.Core.PathLens

/-!
# The inliner keeps the meaning of a function

This module proves `statement_of_call`, which derives `Inline.Statement` from `Call.Statement`,
and exports the reusable structural simulation combinator `FrameMorph` shared by `inlineExpStep_eval`
and `InlineFrame.eval_embed`.

- Tail-return rewriting: `noRet_eval` and `tailValue_eval` show that converting tail `return`s to
  values preserves evaluation up to `unretOutcome`.
- Structural simulation: `FrameMorph`, `FrameMorph.Laws`, `FrameMorph.SimOut`, and
  `FrameMorph.eval` lift a partial frame/lens homomorphism over `Core.Exp.eval` via
  `Exp.eval_hoare` and `FrameMorph.iterate_sim`.
- Function-level soundness: `inlineExpStep_eval`, `eval_fuel`, `fnVisits_pass`, and
  `statement_of_call` compose bounded transitive inlining up to `inlineDepth`.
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

private theorem unret_pop {o : Core.Outcome} (h : unretOutcome o = o) :
    unretOutcome o.pop = o.pop := by
  obtain ⟨sig, _⟩ := o
  cases sig with
  | ret _ => simp [unretOutcome, unretSignal] at h
  | _ => rfl

/-- A term without `return` never produces a `.ret` outcome, proved by `Exp.eval_hoare` and
`Exp.iterate_inv`. -/
private theorem noRet_eval_some {ctx : Ctx} {e : Exp} {st : State} {out : Core.Outcome}
    (ran : e.eval ctx st = some out) (plain : noRet e = true) : unretOutcome out = out := by
  refine
    Exp.eval_hoare (ctx := ctx) (P := fun e _ out => noRet e = true → unretOutcome out = out)
      ⟨fun {e' st' out'} isLeaf ran plain =>
        match e', isLeaf, plain, ran with
        | .ret _, _, plain, _ => by cases plain
        | .brk, _, _, ran | .cont, _, _, ran => by
          cases ran
          rfl
        | .borrow2 .., _, _, ran | .slice .., _, _, ran | .len _, _, _, ran => by
          simp only [Exp.eval] at ran
          (repeat' split at ran) <;> cases ran <;> rfl
        | .atom _, _, _, ran | .bin .., _, _, ran | .checked .., _, _, ran | .un .., _, _, ran |
          .read _, _, _, ran | .borrow .., _, _, ran | .mk .., _, _, ran | .ctor .., _, _, ran => by
          simp only [Exp.eval] at ran
          (repeat' split at ran) <;> try contradiction
          all_goals
            obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp ran
            rfl
        | .call .., h, _, _ | .letIn .., h, _, _ | .assign .., h, _, _ | .seq .., h, _, _ | .ite ..,
          h, _, _ | .matchEnum .., h, _, _ | .switch .., h, _, _ | .loop .., h, _, _ =>
          False.elim h,
        fun _ h1 _ h2 _ => rfl, fun _ ih _ ev p => unret_pop (ih ev (Bool.and_eq_true_iff.mp p).2),
        fun ih ev _ p => ih ev (Bool.and_eq_true_iff.mp p).1, fun _ h1 _ h2 _ => rfl,
        fun ih ev _ p => ih ev p, fun _ ih _ ev p => ih ev (Bool.and_eq_true_iff.mp p).2,
        fun ih ev _ p => ih ev (Bool.and_eq_true_iff.mp p).1, fun ih _ ev p =>
        ih ev (Bool.and_eq_true_iff.mp p).1, fun ih _ ev p => ih ev (Bool.and_eq_true_iff.mp p).2,
        fun ih _ _ hat ev p =>
        unret_pop (ih ev (ExpList.all_of_armAt (fs := armsNoRet) (fun _ _ => rfl) hat p)),
        fun ih _ _ hat ev p =>
        ih ev
          (ExpList.all_of_armAt (fs := armsNoRet) (fun _ _ => rfl) hat
            (Bool.and_eq_true_iff.mp p).1),
        fun ih _ _ ev p => ih ev (Bool.and_eq_true_iff.mp p).2, fun ih _ _ _ iter p =>
        Exp.iterate_inv (inv := fun _ _ _ => True) (post := fun o => unretOutcome o = o)
          ⟨fun _ => rfl, fun _ _ _ => trivial, fun _ _ => rfl, fun _ ranB => by
            obtain ⟨o, evalB, hPop⟩ := Option.map_eq_some_iff.mp ranB
            have hNo := unret_pop (ih evalB p)
            rw [hPop] at hNo
            cases hNo⟩
          trivial iter⟩
      e st out ran plain

/-- A term without `return` never returns. -/
public theorem noRet_eval (ctx : Ctx) :
    ∀ (e : Exp) (st : State), noRet e = true → (e.eval ctx st).map unretOutcome = e.eval ctx st :=
  fun e st plain => by
  cases ran : e.eval ctx st with
  | none => rfl
  | some out => simp only [Option.map_some, noRet_eval_some ran plain]

/-- A `guard` that passes holds. -/
public theorem guard_some {p : Prop} [Decidable p] {u : Unit}
    (h : (guard p : Option Unit) = some u) : p := by
  unfold guard at h
  split at h
  · assumption
  · cases h

private theorem tail_guard_bind {p : Prop} [Decidable p] {α : Type} {f : Unit → Option α} {y : α}
    (h : ((guard p : Option Unit) >>= f) = some y) : p ∧ f () = some y :=
  let ⟨_, hp, hy⟩ := Option.bind_eq_some_iff.mp (by simpa only [Option.bind_eq_bind] using h)
  ⟨guard_some hp, hy⟩

private theorem tail_step {x : Option Core.Outcome} {k k' : Val → State → Option Core.Outcome}
    (hx : x.map unretOutcome = x) (hk : ∀ v s, k' v s = (k v s).map unretOutcome) :
    (match x with
      | some ⟨.normal v, s⟩ => k' v s
      | some ⟨sig, s⟩ => some ⟨sig, s⟩
      | none => none) =
      (match x with
          | some ⟨.normal v, s⟩ => k v s
          | some ⟨sig, s⟩ => some ⟨sig, s⟩
          | none => none).map
        unretOutcome := by
  cases x with
  | none => rfl
  | some o =>
    rcases o with ⟨sig, _⟩
    cases sig with
    | normal _ => exact hk _ _
    | ret _ => exact hx.symm
    | brk
    | cont => rfl

private theorem tail_bind {α β : Type} {x : Option α} {f : α → Option β} {y : β}
    (h : (x >>= f) = some y) : ∃ a, x = some a ∧ f a = some y :=
  Option.bind_eq_some_iff.mp (by simpa only [Option.bind_eq_bind] using h)

mutual
/-- A term with its tail `return`s made values runs as the term, ending normally where the
term returned. The parts of the term that are not in tail position have no `return`, so they
run as before by `noRet_eval`. -/
public theorem tailValue_eval (ctx : Ctx) :
    ∀ (e e' : Exp) (st : State),
      tailValue e = some e' → e'.eval ctx st = (e.eval ctx st).map unretOutcome
  | .ret a, e', st, h => by
    obtain rfl := Option.some.inj (by simpa only [tailValue] using h)
    simp only [Exp.eval, Option.map_map]
    rfl
  | .letIn ty bound body, e', st, h => by
    obtain ⟨plain, tail⟩ := tail_guard_bind (by simpa only [tailValue] using h)
    obtain ⟨body', tail', eq⟩ := tail_bind tail
    obtain rfl := Option.some.inj eq
    exact
      tail_step (noRet_eval ctx bound st.tick plain) fun _ _ => by
        rw [tailValue_eval ctx body body' _ tail', Option.map_map, Option.map_map]
        rfl
  | .seq a b, e', st, h => by
    obtain ⟨plain, tail⟩ := tail_guard_bind (by simpa only [tailValue] using h)
    obtain ⟨b', tail', eq⟩ := tail_bind tail
    obtain rfl := Option.some.inj eq
    exact tail_step (noRet_eval ctx a st.tick plain) fun _ _ => tailValue_eval ctx b b' _ tail'
  | .ite c a b, e', st, h => by
    obtain ⟨a', ha, h2⟩ := tail_bind (by simpa only [tailValue] using h)
    obtain ⟨b', hb, eq⟩ := tail_bind h2
    obtain rfl := Option.some.inj eq
    simp only [Exp.eval]
    split
    · exact tailValue_eval ctx a a' _ ha
    · exact tailValue_eval ctx b b' _ hb
    · rfl
  | .matchEnum p arms, e', st, h => by
    obtain ⟨arms', tail, eq⟩ := tail_bind (by simpa only [tailValue] using h)
    obtain rfl := Option.some.inj eq
    simp only [Exp.eval]
    split
    · split
      · simp only [tailArms_eval ctx arms arms' _ _ tail, Option.map_map]
        rfl
      · rfl
    · rfl
  | .switch a cases arms dflt, e', st, h => by
    obtain ⟨arms', ha, h2⟩ := tail_bind (by simpa only [tailValue] using h)
    obtain ⟨dflt', hd, eq⟩ := tail_bind h2
    obtain rfl := Option.some.inj eq
    simp only [Exp.eval]
    split
    · split
      · exact tailArms_eval ctx arms arms' _ _ ha
      · exact tailValue_eval ctx dflt dflt' _ hd
    · rfl
  | .assign p rhs, e', st, h | .loop p _ _ _ rhs, e', st, h => by
    obtain ⟨plain, eq⟩ := tail_guard_bind (by simpa only [tailValue] using h)
    obtain rfl := Option.some.inj eq
    exact (noRet_eval ctx _ st (by simpa only [noRet] using plain)).symm
  | .atom _, e', st, h | .bin .., e', st, h | .checked .., e', st, h | .un .., e', st, h | .read _,
    e', st, h | .borrow .., e', st, h | .borrow2 .., e', st, h | .slice .., e', st, h | .len _, e',
    st, h | .mk .., e', st, h | .ctor .., e', st, h | .call .., e', st, h | .brk, e', st, h | .cont,
    e', st, h => by
    obtain rfl := Option.some.inj (by simpa only [tailValue] using h)
    exact (noRet_eval ctx _ st rfl).symm
/-- Arms with their tail `return`s made values run as the arms, as `tailValue_eval` says. -/
private theorem tailArms_eval (ctx : Ctx) :
    ∀ (arms arms' : ExpList) (k : Nat) (st : State),
      tailArms arms = some arms' → arms'.evalArm ctx k st = (arms.evalArm ctx k st).map unretOutcome
  | .nil, _, _, _, h => by
    obtain rfl := Option.some.inj (by simpa only [tailArms] using h)
    rfl
  | .cons arm rest, _, k, st, h => by
    obtain ⟨arm', ha, h2⟩ := tail_bind (by simpa only [tailArms] using h)
    obtain ⟨rest', hr, eq⟩ := tail_bind h2
    obtain rfl := Option.some.inj eq
    cases k with
    | zero => exact tailValue_eval ctx arm arm' st ha
    | succ k => exact tailArms_eval ctx rest rest' k st hr
end

/-! ## Generic frame-embedding simulation combinator -/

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

/-- Pushing the same value preserves `State.Same`. -/
public theorem samePush {a b : State} (same : a.Same b) (v : Val) : (a.push v).Same (b.push v) :=
  ⟨by simp [State.push, same.1], same.2⟩

/-- Popping the top cell preserves `Core.Outcome.Same`. -/
public theorem samePop {a b : Core.Outcome} (same : a.Same b) : a.pop.Same b.pop :=
  ⟨same.1, by simp [Outcome.pop, State.pop, same.2.1], same.2.2⟩

/-- `visitArm` at a valid `ExpList.armAt` index equals the visits of that arm. -/
public theorem visitArm_of_armAt {ctx : Ctx} :
    ∀ {arms : ExpList} {k : Nat} {arm : Exp} {st : State},
      arms.armAt k = some arm → visitArm ctx arms k st = visits ctx arm st
  | .nil, _, _, _, h => by cases h
  | .cons _ _, 0, _, _, h => by
    cases h
    rfl
  | .cons _ rest, k + 1, _, _, h => visitArm_of_armAt (arms := rest) h

/-- Applying a value map `f` to a signal's payload while leaving `break` and `continue` alone. -/
@[expose]
public def mapSignal (f : Val → Val) : Signal → Signal
  | .normal v => .normal (f v)
  | .ret v => .ret (f v)
  | signal => signal

/-- Optional visit-validity obligation enabled when `trackVisits = true`. This is a `Prop`. -/
@[expose]
public def VisitsReq (trackVisits : Bool) (ctx : Ctx) (run : List Visit) : Prop :=
  trackVisits = true → ∀ visit ∈ run, passesArgs ctx.width visit

/-- Every callee in `syms` satisfies `onCallee`, and every visit in `run` passes valid call
arguments. This is proof-only evidence. -/
public structure RunPrem (ctx : Ctx) (onCallee : String → Prop) (syms : List String)
    (run : List Visit) : Prop where
  /-- each callee symbol satisfies `onCallee` -/
  callee : ∀ sym ∈ syms, onCallee sym
  /-- each visited call passes valid arguments -/
  args : ∀ visit ∈ run, passesArgs ctx.width visit

private theorem RunPrem.sub {ctx : Ctx} {onCallee : String → Prop} {syms : List String}
    {run : List Visit} (prem : RunPrem ctx onCallee syms run) :
    ∀ {syms' : List String} {run' : List Visit},
      (∀ sym ∈ syms', sym ∈ syms) → (∀ v ∈ run', v ∈ run) → RunPrem ctx onCallee syms' run' :=
  fun hSyms hRun => ⟨fun sym m => prem.callee sym (hSyms sym m), fun v m => prem.args v (hRun v m)⟩

/-- Specification of a relational simulation between source and target Core runs, parameterising
the expression map, value/path maps, state/outcome relations, optional scope guard, and optional
visit tracking. This is a mix of data and propositions. -/
public structure FrameMorph where
  /-- the Core evaluation context -/
  ctx : Ctx
  /-- the expression transformation applied to simulated terms -/
  mapExp : Exp → Exp
  /-- the arm-list transformation matching `mapExp` -/
  mapArms : ExpList → ExpList
  /-- the value embedding applied to signals and pushed values -/
  mapVal : Val → Val
  /-- the path embedding applied to resolved places -/
  mapPath : Path → Path
  /-- whether expressions are required to satisfy `inScope` -/
  useScope : Bool
  /-- whether target visits must satisfy `passesArgs` -/
  trackVisits : Bool
  /-- the scope-indexed state relation -/
  Rel : Nat → State → State → Prop
  /-- the outcome relation -/
  OutRel : Core.Outcome → Core.Outcome → Prop
  /-- value side invariant preserved across pushes and assignments -/
  okVal : Val → Prop
  /-- path side invariant established by resolution and required for read/write -/
  okPath : Path → Prop
  /-- per-callee hypothesis carried in `RunPrem` -/
  onCallee : String → Prop

/-- Outcome of simulating `e` under `morph`: the mapped expression evaluates to `out'` related
to `out`, and when visit tracking is enabled every visited call passes valid arguments. This is
proof-only evidence. -/
public structure FrameMorph.SimOut (morph : FrameMorph) (e : Exp) (big : State)
    (out out' : Core.Outcome) : Prop where
  /-- the mapped expression evaluates to `out'` -/
  eval : (morph.mapExp e).eval morph.ctx big = some out'
  /-- `out'` relates to `out` -/
  rel : morph.OutRel out out'
  /-- when tracking visits, every visited call passes valid arguments -/
  visits : VisitsReq morph.trackVisits morph.ctx (visits morph.ctx (morph.mapExp e) big)

/-- Partial homomorphism laws driving `FrameMorph.eval`: structural commutation of `mapExp`,
read/write/resolve/push/pop laws, and base cases for leaves and calls. This is proof-only
evidence. -/
public structure FrameMorph.Laws (morph : FrameMorph) : Prop where
  /-- `mapExp` commutes with `letIn` -/
  map_letIn : ∀ ty a b, morph.mapExp (.letIn ty a b) = .letIn ty (morph.mapExp a) (morph.mapExp b)
  /-- `mapExp` commutes with `assign` -/
  map_assign : ∀ p rhs, morph.mapExp (.assign p rhs) = .assign p (morph.mapExp rhs)
  /-- `mapExp` commutes with `seq` -/
  map_seq : ∀ a b, morph.mapExp (.seq a b) = .seq (morph.mapExp a) (morph.mapExp b)
  /-- `mapExp` commutes with `ite` -/
  map_ite : ∀ c a b, morph.mapExp (.ite c a b) = .ite c (morph.mapExp a) (morph.mapExp b)
  /-- `mapExp` commutes with `matchEnum` -/
  map_matchEnum : ∀ p arms, morph.mapExp (.matchEnum p arms) = .matchEnum p (morph.mapArms arms)
  /-- `mapExp` commutes with `switch` -/
  map_switch :
    ∀ a cs arms dflt,
      morph.mapExp (.switch a cs arms dflt) = .switch a cs (morph.mapArms arms) (morph.mapExp dflt)
  /-- `mapExp` commutes with `loop` -/
  map_loop :
    ∀ ty lo hi lim body,
      morph.mapExp (.loop ty lo hi lim body) = .loop ty lo hi lim (morph.mapExp body)
  /-- `mapArms` maps each indexed arm in place -/
  map_armAt :
    ∀ {arms k arm}, arms.armAt k = some arm → (morph.mapArms arms).armAt k = some (morph.mapExp arm)
  /-- `Rel` commutes with `State.tick` -/
  tick : ∀ {k s b}, morph.Rel k s b → morph.Rel k s.tick b.tick
  /-- `Rel` commutes with `State.push` on `okVal` values -/
  push :
    ∀ {k s b v},
      morph.Rel k s b → morph.okVal v → morph.Rel (k + 1) (s.push v) (b.push (morph.mapVal v))
  /-- scalar values are fixed by `mapVal` and satisfy `okVal` -/
  scalarVal : ∀ ty n, morph.mapVal (.scalar ty n) = .scalar ty n ∧ morph.okVal (.scalar ty n)
  /-- atom evaluation commutes with `mapVal` -/
  evalAtom :
    ∀ {k s b a v},
      morph.Rel k s b →
        (morph.useScope = true → inScopeAtom k a = true) →
        a.eval morph.ctx.width s.cells = some v →
        a.eval morph.ctx.width b.cells = some (morph.mapVal v)
  /-- place resolution commutes with `mapPath` and yields `okPath` -/
  resolve :
    ∀ {k s b p path},
      morph.Rel k s b →
        (morph.useScope = true → inScopePlace k p = true) →
        p.resolve morph.ctx.width s = some path →
        p.resolve morph.ctx.width b = some (morph.mapPath path) ∧ morph.okPath path
  /-- reading an enum at an `okPath` commutes with `mapVal` and yields an `okVal` payload -/
  getEnum :
    ∀ {k s b path tag payload},
      morph.Rel k s b →
        morph.okPath path →
        s.get path = some (.enum tag payload) →
        b.get (morph.mapPath path) = some (.enum tag (morph.mapVal payload)) ∧ morph.okVal payload
  /-- writing an `okVal` at an `okPath` commutes with `mapPath`/`mapVal` -/
  set :
    ∀ {k s b path v s'},
      morph.Rel k s b →
        morph.okPath path →
        morph.okVal v →
        s.set path v = some s' →
        ∃ b',
          b.set (morph.mapPath path) (morph.mapVal v) = some b' ∧
            morph.OutRel (.value .unit s') (.value .unit b')
  /-- related outcomes have `mapSignal`-related signals -/
  sig : ∀ {o o'}, morph.OutRel o o' → o'.signal = mapSignal morph.mapVal o.signal
  /-- a normal outcome carries an `okVal` value -/
  okNormal : ∀ {v s o'}, morph.OutRel ⟨.normal v, s⟩ o' → morph.okVal v
  /-- a cell-length-preserving outcome re-establishes `Rel` -/
  afterEval :
    ∀ {k s0 b0 o o'},
      morph.Rel k s0 b0 →
        morph.OutRel o o' → o.state.cells.length = s0.cells.length → morph.Rel k o.state o'.state
  /-- popping a pushed-depth outcome preserves `OutRel` -/
  popOut :
    ∀ {k s0 b0 v o o'},
      morph.Rel k s0 b0 →
        morph.OutRel o o' →
        o.state.cells.length = (s0.push v).cells.length → morph.OutRel o.pop o'.pop
  /-- related states form related unit outcomes -/
  unitOut : ∀ {k s b}, morph.Rel k s b → morph.OutRel ⟨.normal .unit, s⟩ ⟨.normal .unit, b⟩
  /-- leaf expressions simulate -/
  leaf :
    ∀ {e k s b out},
      (match e with
        | .call .. | .letIn .. | .assign .. | .seq .. | .ite .. | .matchEnum .. | .switch .. |
          .loop .. => False
        | _ => True) →
        (morph.useScope = true → inScope k e = true) →
        morph.Rel k s b → e.eval morph.ctx s = some out → ∃ out', morph.SimOut e b out out'
  /-- call expressions simulate -/
  call :
    ∀ {callee sig args k s b out},
      RunPrem morph.ctx morph.onCallee (Exp.call callee sig args).callees
          (visits morph.ctx (.call callee sig args) s) →
        (morph.useScope = true → inScope k (.call callee sig args) = true) →
        morph.Rel k s b →
        (Exp.call callee sig args).eval morph.ctx s = some out →
        ∃ out', morph.SimOut (.call callee sig args) b out out'

private theorem FrameMorph.Laws.evalScalar {morph : FrameMorph} (laws : morph.Laws) :
    ∀ {k s b a ty n},
      morph.Rel k s b →
        (morph.useScope = true → inScopeAtom k a = true) →
        a.evalScalar morph.ctx.width s.cells ty = some n →
        a.evalScalar morph.ctx.width b.cells ty = some n := by
  intro k s b a ty n rel sc h
  simp only [Atom.evalScalar] at h ⊢
  split at h <;> try cases h
  rw [laws.evalAtom rel sc ‹_›, (laws.scalarVal _ _).1]
  exact h

private theorem FrameMorph.Laws.evalNat {morph : FrameMorph} (laws : morph.Laws) :
    ∀ {k s b a n},
      morph.Rel k s b →
        (morph.useScope = true → inScopeAtom k a = true) →
        a.evalNat morph.ctx.width s.cells = some n →
        a.evalNat morph.ctx.width b.cells = some n := by
  intro k s b a n rel sc h
  simp only [Atom.evalNat] at h ⊢
  split at h <;> cases h
  rw [laws.evalAtom rel sc ‹_›, (laws.scalarVal _ _).1]

private theorem scL {b p q : Bool} (h : b = true → (p && q) = true) : b = true → p = true :=
  fun hb => (Bool.and_eq_true_iff.mp (h hb)).1

private theorem scR {b p q : Bool} (h : b = true → (p && q) = true) : b = true → q = true :=
  fun hb => (Bool.and_eq_true_iff.mp (h hb)).2

private theorem visitsReq_cons {tv : Bool} {ctx : Ctx} {e : Exp} {b : State} :
    ∀ {rest : List Visit},
      passesArgs ctx.width ⟨e, b⟩ → VisitsReq tv ctx rest → VisitsReq tv ctx (⟨e, b⟩ :: rest) :=
  fun hOk hRest htv vis m =>
  (List.mem_cons.mp m).elim (fun h => by simpa only [h] using hOk) (hRest htv vis)

private theorem visitsReq_append {tv : Bool} {ctx : Ctx} {l₁ l₂ : List Visit}
    (h₁ : VisitsReq tv ctx l₁) (h₂ : VisitsReq tv ctx l₂) : VisitsReq tv ctx (l₁ ++ l₂) :=
  fun htv vis m => (List.mem_append.mp m).elim (h₁ htv vis) (h₂ htv vis)

/-- Outcome of one loop-body step or full loop iteration in `sim_loop`. This is proof-only
evidence. -/
private structure IterOut (morph : FrameMorph) (res : Option Core.Outcome) (vis : List Visit)
    (out out' : Core.Outcome) : Prop where
  /-- the target step or iteration evaluates to `out'` -/
  eval : res = some out'
  /-- `out'` relates to `out` -/
  rel : morph.OutRel out out'
  /-- target visits satisfy `VisitsReq` -/
  visits : VisitsReq morph.trackVisits morph.ctx vis

/-- Induction hypothesis shape carried through `Exp.eval_hoare` in `FrameMorph.eval`. -/
private abbrev MorphIH (morph : FrameMorph) (e : Exp) (s : State) (o : Core.Outcome) : Prop :=
  ∀ (k : Nat) (b : State),
    RunPrem morph.ctx morph.onCallee e.callees (visits morph.ctx e s) →
      (morph.useScope = true → inScope k e = true) → morph.Rel k s b → ∃ o', morph.SimOut e b o o'

/-- Packaging of a subexpression's early non-normal exit and how its enclosing term `e` wraps the
exit on both evaluation and visits. This is proof-only evidence. -/
private structure EarlyStep (morph : FrameMorph) (e sub : Exp) (st : State) (out : Core.Outcome) :
    Prop where
  /-- evaluating `sub` in `st.tick` produces `out` -/
  evalSub : sub.eval morph.ctx st.tick = some out
  /-- `out` does not end normally -/
  nonNormal : ∀ v, out.signal ≠ .normal v
  /-- scope of `e` entails scope of `sub` -/
  scope :
    ∀ {k},
      (morph.useScope = true → inScope k e = true) → morph.useScope = true → inScope k sub = true
  /-- callees of `sub` are callees of `e` -/
  callees : ∀ sym ∈ sub.callees, sym ∈ e.callees
  /-- visits of `sub` are visits of `e` -/
  subVisits : ∀ v ∈ visits morph.ctx sub st.tick, v ∈ visits morph.ctx e st
  /-- any non-normal target outcome of `sub` propagates out of `e` -/
  wrap :
    ∀ {b sig' b'},
      (morph.mapExp sub).eval morph.ctx b.tick = some ⟨sig', b'⟩ →
        (sig' = .brk ∨ sig' = .cont ∨ ∃ v, sig' = .ret v) →
        (morph.mapExp e).eval morph.ctx b = some ⟨sig', b'⟩ ∧
          visits morph.ctx (morph.mapExp e) b =
            ⟨morph.mapExp e, b⟩ :: visits morph.ctx (morph.mapExp sub) b.tick ∧
          passesArgs morph.ctx.width ⟨morph.mapExp e, b⟩

/-- Simulate an early non-normal exit from a subexpression evaluated in `st.tick`. -/
private theorem FrameMorph.sim_early {morph : FrameMorph} (laws : morph.Laws) {e sub : Exp}
    {st : State} {out : Core.Outcome} :
    (∀ {s o}, sub.eval morph.ctx s = some o → MorphIH morph sub s o) →
      EarlyStep morph e sub st out → MorphIH morph e st out := by
  intro ih step k big prem scope rel
  obtain ⟨⟨sig', b'⟩, sim⟩ :=
    ih step.evalSub k big.tick (prem.sub step.callees step.subVisits) (step.scope scope)
      (laws.tick rel)
  have hNon : sig' = .brk ∨ sig' = .cont ∨ ∃ v, sig' = .ret v := by
    have hSig := laws.sig sim.rel
    rcases out with ⟨sig, _⟩
    cases sig with
    | normal v => exact absurd rfl (step.nonNormal v)
    | brk => exact .inl hSig
    | cont => exact .inr (.inl hSig)
    | ret v => exact .inr (.inr ⟨morph.mapVal v, hSig⟩)
  have ⟨hEv, hV, hOk⟩ := step.wrap sim.eval hNon
  exact ⟨⟨sig', b'⟩, hEv, sim.rel, by simpa only [hV] using visitsReq_cons hOk sim.visits⟩

/-- Simulate a `letIn` expression when the bound subexpression ends normally. -/
private theorem FrameMorph.sim_letIn {morph : FrameMorph} (laws : morph.Laws) {ty : Ty}
    {bound body : Exp} {st st1 : State} {v : Val} :
    ∀ {o : Core.Outcome},
      (∀ {s out}, bound.eval morph.ctx s = some out → MorphIH morph bound s out) →
        (∀ {s out}, body.eval morph.ctx s = some out → MorphIH morph body s out) →
        bound.eval morph.ctx st.tick = some ⟨.normal v, st1⟩ →
        body.eval morph.ctx (st1.push v) = some o →
        MorphIH morph (.letIn ty bound body) st o.pop := by
  intro o ihB ihBody evalB evalBody k big prem scope rel
  obtain ⟨⟨sigB, b1⟩, simB⟩ :=
    ihB evalB k big.tick
      (prem.sub (fun _ m => by simp [Exp.callees, m]) (fun _ m => by simp [visits, m])) (scL scope)
      (laws.tick rel)
  have hSig : sigB = .normal (morph.mapVal v) := laws.sig simB.rel
  subst hSig
  have rel1 := laws.afterEval (laws.tick rel) simB.rel (Exp.eval_length morph.ctx bound _ _ evalB)
  obtain ⟨o2, sim2⟩ :=
    ihBody evalBody (k + 1) (b1.push (morph.mapVal v))
      (prem.sub (fun _ m => by simp [Exp.callees, m]) (fun _ m => by simp [visits, evalB, m]))
      (scR scope) (laws.push rel1 (laws.okNormal simB.rel))
  refine
    ⟨o2.pop, by simp [laws.map_letIn, Exp.eval, simB.eval, sim2.eval],
      laws.popOut rel1 sim2.rel (Exp.eval_length morph.ctx body _ _ evalBody), by
      rw [laws.map_letIn]
      simpa only [visits, simB.eval, List.cons_append] using
        visitsReq_cons (e := .letIn ty (morph.mapExp bound) (morph.mapExp body)) trivial
          (visitsReq_append simB.visits sim2.visits)⟩

/-- Simulate an `assign` expression when the right-hand side ends normally. -/
private theorem FrameMorph.sim_assign {morph : FrameMorph} (laws : morph.Laws) {p : Place}
    {rhs : Exp} {st st1 st2 : State} {v : Val} :
    ∀ {path : Path},
      (∀ {s out}, rhs.eval morph.ctx s = some out → MorphIH morph rhs s out) →
        rhs.eval morph.ctx st.tick = some ⟨.normal v, st1⟩ →
        p.resolve morph.ctx.width st1 = some path →
        st1.set path v = some st2 → MorphIH morph (.assign p rhs) st (.value .unit st2) := by
  intro path ihR evalR resolved written k big prem scope rel
  obtain ⟨⟨sigR, b1⟩, simR⟩ :=
    ihR evalR k big.tick (prem.sub (fun _ m => m) (fun _ m => by simp [visits, m])) (scR scope)
      (laws.tick rel)
  have hSig : sigR = .normal (morph.mapVal v) := laws.sig simR.rel
  subst hSig
  have rel1 := laws.afterEval (laws.tick rel) simR.rel (Exp.eval_length morph.ctx rhs _ _ evalR)
  obtain ⟨res', okP⟩ := laws.resolve rel1 (scL scope) resolved
  obtain ⟨b2, set', rel2⟩ := laws.set rel1 okP (laws.okNormal simR.rel) written
  refine
    ⟨.value .unit b2, by simp [laws.map_assign, Exp.eval, simR.eval, res', set'], rel2, by
      rw [laws.map_assign]
      simpa only [visits] using
        visitsReq_cons (e := .assign p (morph.mapExp rhs)) trivial simR.visits⟩

/-- Simulate a `seq` expression when the first subexpression ends normally. -/
private theorem FrameMorph.sim_seq {morph : FrameMorph} (laws : morph.Laws) {first second : Exp}
    {st st1 : State} {v : Val} {out : Core.Outcome} :
    (∀ {s o}, first.eval morph.ctx s = some o → MorphIH morph first s o) →
      (∀ {s o}, second.eval morph.ctx s = some o → MorphIH morph second s o) →
      first.eval morph.ctx st.tick = some ⟨.normal v, st1⟩ →
      second.eval morph.ctx st1 = some out → MorphIH morph (.seq first second) st out := by
  intro ihF ihS evalF evalS k big prem scope rel
  obtain ⟨⟨sigF, b1⟩, simF⟩ :=
    ihF evalF k big.tick
      (prem.sub (fun _ m => by simp [Exp.callees, m]) (fun _ m => by simp [visits, m])) (scL scope)
      (laws.tick rel)
  have hSig : sigF = .normal (morph.mapVal v) := laws.sig simF.rel
  subst hSig
  have rel1 := laws.afterEval (laws.tick rel) simF.rel (Exp.eval_length morph.ctx first _ _ evalF)
  obtain ⟨out', simS⟩ :=
    ihS evalS k b1
      (prem.sub (fun _ m => by simp [Exp.callees, m]) (fun _ m => by simp [visits, evalF, m]))
      (scR scope) rel1
  refine
    ⟨out', by simp [laws.map_seq, Exp.eval, simF.eval, simS.eval], simS.rel, by
      rw [laws.map_seq]
      simpa only [visits, simF.eval, List.cons_append] using
        visitsReq_cons (e := .seq (morph.mapExp first) (morph.mapExp second)) trivial
          (visitsReq_append simF.visits simS.visits)⟩

/-- Source-side evaluation evidence for a `matchEnum` dispatch. This is a mix of data and proof. -/
private structure MatchStep (morph : FrameMorph) (scrut : Place) (arms : ExpList) (st : State)
    (arm : Exp) (o : Core.Outcome) where
  /-- resolved path of the scrutinee -/
  path : Path
  /-- enum discriminant tag -/
  tag : Nat
  /-- enum payload pushed onto the arm's frame -/
  payload : Val
  /-- scrutinee resolves to `path` -/
  resolved : scrut.resolve morph.ctx.width st = some path
  /-- reading `path` yields `.enum tag payload` -/
  got : st.get path = some (.enum tag payload)
  /-- `arms` selects `arm` at `tag` -/
  hat : arms.armAt tag = some arm
  /-- running `arm` with `payload` pushed produces `o` -/
  evalArm : arm.eval morph.ctx (st.tick.push payload) = some o

/-- Simulate a `matchEnum` expression. -/
private theorem FrameMorph.sim_matchEnum {morph : FrameMorph} (laws : morph.Laws) {scrut : Place}
    {arms : ExpList} {st : State} {arm : Exp} :
    ∀ {o : Core.Outcome},
      (∀ {s out}, arm.eval morph.ctx s = some out → MorphIH morph arm s out) →
        MatchStep morph scrut arms st arm o → MorphIH morph (.matchEnum scrut arms) st o.pop := by
  intro o ihA step k big prem scope rel
  obtain ⟨res', okP⟩ := laws.resolve rel (scL scope) step.resolved
  obtain ⟨got', okPay⟩ := laws.getEnum rel okP step.got
  obtain ⟨o', simA⟩ :=
    ihA step.evalArm (k + 1) (big.tick.push (morph.mapVal step.payload))
      (prem.sub
        (fun _ m => ExpList.mem_of_armAt (fs := ExpList.callees) (fun _ _ => rfl) step.hat m)
        (fun _ m => by simp [visits, step.resolved, step.got, visitArm_of_armAt step.hat, m]))
      (fun h =>
        ExpList.all_of_armAt (fs := inScopeArms (k + 1)) (fun _ _ => rfl) step.hat (scR scope h))
      (laws.push (laws.tick rel) okPay)
  have hat' := laws.map_armAt step.hat
  refine
    ⟨o'.pop, by
      simp [laws.map_matchEnum, Exp.eval, res', got', ExpList.evalArm_of_armAt hat', simA.eval],
      laws.popOut (laws.tick rel) simA.rel (Exp.eval_length morph.ctx arm _ _ step.evalArm), by
      rw [laws.map_matchEnum]
      simpa only [visits, res', got', visitArm_of_armAt hat'] using
        visitsReq_cons (e := .matchEnum scrut (morph.mapArms arms)) trivial simA.visits⟩

/-- One popped loop-body evaluation step at loop counter `i`. -/
private abbrev iterStep (ctx : Ctx) (ty : Scalar) (body : Exp) (i : Nat) (s : State) :
    Option Core.Outcome :=
  (body.eval ctx (s.push (.scalar ty i))).map Outcome.pop

/-- Invariants of a loop body fixed across all iterations of `FrameMorph.iterate_sim`. This is
proof-only evidence. -/
private structure LoopBodyInv (morph : FrameMorph) (k : Nat) (ty : Scalar) (body : Exp) : Prop where
  /-- induction hypothesis for the loop body -/
  ih : ∀ {s o}, body.eval morph.ctx s = some o → MorphIH morph body s o
  /-- every callee of `body` satisfies `morph.onCallee` -/
  callees : ∀ sym ∈ body.callees, morph.onCallee sym
  /-- `body` is in scope at depth `k + 1` when scope checking is enabled -/
  scope : morph.useScope = true → inScope (k + 1) body = true

/-- Generic loop-iteration simulation for `FrameMorph` by direct induction on the iteration count. -/
private theorem FrameMorph.iterate_sim {morph : FrameMorph} {k : Nat} {ty : Scalar} {body : Exp}
    (laws : morph.Laws) (inv : LoopBodyInv morph k ty body) :
    ∀ (count ctr : Nat) (s b : State) (out : Core.Outcome),
      (∀
          v ∈
            visitIterate (fun i s => visits morph.ctx body (s.push (.scalar ty i)))
              (iterStep morph.ctx ty body) count ctr s,
          passesArgs morph.ctx.width v) →
        morph.Rel k s b →
        Exp.iterate (iterStep morph.ctx ty body) count ctr s = some out →
        ∃ out',
          IterOut morph (Exp.iterate (iterStep morph.ctx ty (morph.mapExp body)) count ctr b)
            (visitIterate (fun i s => visits morph.ctx (morph.mapExp body) (s.push (.scalar ty i)))
              (iterStep morph.ctx ty (morph.mapExp body)) count ctr b)
            out out'
  | 0, _, _s, _b, _out, _, rel, iter => by
    cases iter
    exact ⟨_, rfl, laws.unitOut rel, fun _ _ m => by cases m⟩
  | n + 1, ctr, s, b, out, gAll, rel, iter => by
    simp only [Exp.iterate] at iter
    simp only [visitIterate, List.mem_append] at gAll
    cases ran : iterStep morph.ctx ty body ctr s <;> simp only [ran, reduceCtorEq] at iter
    obtain ⟨o2, ran2, rfl⟩ := Option.map_eq_some_iff.mp ran
    obtain ⟨sig, s1⟩ := o2
    have ⟨hScal, okScal⟩ := laws.scalarVal ty ctr
    obtain ⟨⟨sig', b1⟩, simB⟩ :=
      inv.ih ran2 (k + 1) (b.push (.scalar ty ctr)) ⟨inv.callees, fun _ m => gAll _ (.inl m)⟩
        inv.scope (by simpa only [hScal] using laws.push rel okScal)
    have hLen := Exp.eval_length morph.ctx body _ _ ran2
    have popRel := laws.popOut rel simB.rel hLen
    have hSig : sig' = mapSignal morph.mapVal sig := laws.sig popRel
    subst hSig
    have evB :
      iterStep morph.ctx ty (morph.mapExp body) ctr b =
        some ⟨mapSignal morph.mapVal sig, b1.pop⟩ := by
      simp [iterStep, simB.eval, Outcome.pop]
    cases sig with
    | normal _
    | cont =>
      obtain ⟨out', io⟩ :=
        FrameMorph.iterate_sim laws inv n (ctr + 1) s1.pop b1.pop out
          (fun _ m => gAll _ (.inr (by simpa [ran, Outcome.pop] using m)))
          (laws.afterEval rel popRel (by simp [Outcome.pop, State.pop, hLen, State.push])) iter
      exact
        ⟨out', by simp only [Exp.iterate, evB, mapSignal, io.eval], io.rel, by
          simpa only [visitIterate, evB, mapSignal] using visitsReq_append simB.visits io.visits⟩
    | brk =>
      cases iter
      exact
        ⟨⟨.normal .unit, b1.pop⟩, by simp [Exp.iterate, evB, mapSignal],
          laws.unitOut
            (laws.afterEval rel popRel (by simp [Outcome.pop, State.pop, hLen, State.push])),
          by simpa only [visitIterate, evB, mapSignal, List.append_nil] using simB.visits⟩
    | ret _ =>
      cases iter
      exact
        ⟨⟨.ret _, b1.pop⟩, by simp [Exp.iterate, evB, mapSignal], popRel, by
          simpa only [visitIterate, evB, mapSignal, List.append_nil] using simB.visits⟩

/-- Source-side evaluation evidence for a bounded `loop`. This is a mix of data and proof. -/
private structure LoopStep (morph : FrameMorph) (ty : Scalar) (lo hi : Atom) (limit : Nat)
    (body : Exp) (st : State) (out : Core.Outcome) where
  /-- evaluated lower bound -/
  l : Nat
  /-- evaluated upper bound -/
  u : Nat
  /-- lower bound evaluates to `l` -/
  lOk : lo.evalScalar morph.ctx.width st.cells ty = some l
  /-- upper bound evaluates to `u` -/
  uOk : hi.evalScalar morph.ctx.width st.cells ty = some u
  /-- trip count lies within `limit` -/
  bounded : u - l ≤ limit
  /-- iterating the body `u - l` times from `l` produces `out` -/
  iter : Exp.iterate (iterStep morph.ctx ty body) (u - l) l st.tick = some out

/-- Simulate a bounded `loop` expression via `FrameMorph.iterate_sim`. -/
private theorem FrameMorph.sim_loop {morph : FrameMorph} (laws : morph.Laws) {ty : Scalar}
    {lo hi : Atom} {limit : Nat} {body : Exp} :
    ∀ {st : State} {out : Core.Outcome},
      (∀ {s o}, body.eval morph.ctx s = some o → MorphIH morph body s o) →
        LoopStep morph ty lo hi limit body st out →
        MorphIH morph (.loop ty lo hi limit body) st out := by
  intro st out ihB step k big prem scope rel
  have lB := laws.evalScalar rel (scL (scL scope)) step.lOk
  have uB := laws.evalScalar rel (scR (scL scope)) step.uOk
  obtain ⟨out', io⟩ :=
    FrameMorph.iterate_sim laws
      ⟨ihB, fun _ m => prem.callee _ (by simp [Exp.callees, m]), scR scope⟩ (step.u - step.l) step.l
      st.tick big.tick out
      (fun _ m => prem.args _ (by simp [visits, step.lOk, step.uOk, step.bounded, m]))
      (laws.tick rel) step.iter
  refine
    ⟨out', by simp [laws.map_loop, Exp.eval, lB, uB, step.bounded, io.eval], io.rel, by
      rw [laws.map_loop]
      simpa only [visits, lB, uB, step.bounded, ↓reduceIte] using
        visitsReq_cons (e := .loop ty lo hi limit (morph.mapExp body)) trivial io.visits⟩

/-- Packaging of a single-branch dispatch (`ite` or `switch`) on both source and target sides.
This is proof-only evidence. -/
private structure BranchStep (morph : FrameMorph) (e branch : Exp) (st big : State) (k : Nat)
    (out : Core.Outcome) : Prop where
  /-- evaluating `branch` in `st.tick` produces `out` -/
  evalBr : branch.eval morph.ctx st.tick = some out
  /-- callees of `branch` are callees of `e` -/
  callees : ∀ sym ∈ branch.callees, sym ∈ e.callees
  /-- visits of `branch` are visits of `e` -/
  subVisits : ∀ v ∈ visits morph.ctx branch st.tick, v ∈ visits morph.ctx e st
  /-- `branch` is in scope at depth `k` when scope checking is enabled -/
  scope : morph.useScope = true → inScope k branch = true
  /-- target evaluation of `e` reduces to target evaluation of `branch` in `big.tick` -/
  evalMap : (morph.mapExp e).eval morph.ctx big = (morph.mapExp branch).eval morph.ctx big.tick
  /-- target visits of `e` prepend `⟨morph.mapExp e, big⟩` onto target visits of `branch` -/
  visitsMap :
    visits morph.ctx (morph.mapExp e) big =
      ⟨morph.mapExp e, big⟩ :: visits morph.ctx (morph.mapExp branch) big.tick
  /-- the root visit of `morph.mapExp e` satisfies `passesArgs` -/
  noCall : passesArgs morph.ctx.width ⟨morph.mapExp e, big⟩

/-- Simulate a single-branch dispatch (`ite` or `switch` arm/default) evaluated in `st.tick`. -/
private theorem FrameMorph.sim_branch {morph : FrameMorph} (laws : morph.Laws) {e branch : Exp}
    {st big : State} {k : Nat} {out : Core.Outcome} :
    (∀ {s o}, branch.eval morph.ctx s = some o → MorphIH morph branch s o) →
      RunPrem morph.ctx morph.onCallee e.callees (visits morph.ctx e st) →
      morph.Rel k st big →
      BranchStep morph e branch st big k out → ∃ o', morph.SimOut e big out o' := by
  intro ih prem rel step
  obtain ⟨o', sim⟩ :=
    ih step.evalBr k big.tick (prem.sub step.callees step.subVisits) step.scope (laws.tick rel)
  exact
    ⟨o', step.evalMap.trans sim.eval, sim.rel, by
      simpa only [step.visitsMap] using visitsReq_cons step.noCall sim.visits⟩

/-- Generic relational simulation over `Core.Exp.eval`: any `FrameMorph` satisfying `Laws`
simulates every evaluating expression `e`, proved once via `Exp.eval_hoare` and `iterate_sim`. -/
public theorem FrameMorph.eval {morph : FrameMorph} (laws : morph.Laws) {e : Exp} {k : Nat}
    {small big : State} :
    ∀ {out : Core.Outcome},
      RunPrem morph.ctx morph.onCallee e.callees (visits morph.ctx e small) →
        (morph.useScope = true → inScope k e = true) →
        morph.Rel k small big →
        e.eval morph.ctx small = some out → ∃ out', morph.SimOut e big out out' := by
  intro out prem scope rel ran
  refine
    Exp.eval_hoare (ctx := morph.ctx) (P := MorphIH morph)
      ⟨fun isLeaf ran _ _ _ sc rel => laws.leaf isLeaf sc rel ran,
        fun got passedIs called written _ _ prem sc rel =>
        laws.call prem sc rel (by simp [Exp.eval, got, passedIs, called, written]),
        fun ihB ihBody evalB evalBody => FrameMorph.sim_letIn laws ihB ihBody evalB evalBody,
        fun ihB evalB hsig =>
        FrameMorph.sim_early laws ihB
          ⟨evalB, hsig, scL, fun _ m => by simp [Exp.callees, m], fun _ m => by simp [visits, m],
            fun hEv hNon => by
            rcases hNon with rfl | rfl | ⟨_, rfl⟩ <;>
              simp [laws.map_letIn, Exp.eval, visits, hEv, passesArgs]⟩,
        fun ihR evalR resolved written => FrameMorph.sim_assign laws ihR evalR resolved written,
        fun ihR evalR hsig =>
        FrameMorph.sim_early laws ihR
          ⟨evalR, hsig, scR, fun _ m => m, fun _ m => by simp [visits, m], fun hEv hNon => by
            rcases hNon with rfl | rfl | ⟨_, rfl⟩ <;>
              simp [laws.map_assign, Exp.eval, visits, hEv, passesArgs]⟩,
        fun ihF ihS evalF evalS => FrameMorph.sim_seq laws ihF ihS evalF evalS,
        fun ihF evalF hsig =>
        FrameMorph.sim_early laws ihF
          ⟨evalF, hsig, scL, fun _ m => by simp [Exp.callees, m], fun _ m => by simp [visits, m],
            fun hEv hNon => by
            rcases hNon with rfl | rfl | ⟨_, rfl⟩ <;>
              simp [laws.map_seq, Exp.eval, visits, hEv, passesArgs]⟩,
        fun ihT isTrue evalA _ _ prem sc rel =>
        have hB := laws.evalScalar rel (scL (scL sc)) isTrue
        FrameMorph.sim_branch laws ihT prem rel
          ⟨evalA, fun _ m => by simp [Exp.callees, m], fun _ m => by simp [visits, isTrue, m],
            scR (scL sc), by simp [laws.map_ite, Exp.eval, hB], by simp [laws.map_ite, visits, hB],
            by simp [laws.map_ite, passesArgs]⟩,
        fun ihE isFalse evalB _ _ prem sc rel =>
        have hB := laws.evalScalar rel (scL (scL sc)) isFalse
        FrameMorph.sim_branch laws ihE prem rel
          ⟨evalB, fun _ m => by simp [Exp.callees, m], fun _ m => by simp [visits, isFalse, m],
            scR sc, by simp [laws.map_ite, Exp.eval, hB], by simp [laws.map_ite, visits, hB], by
            simp [laws.map_ite, passesArgs]⟩,
        fun ihA resolved got hat evalA =>
        FrameMorph.sim_matchEnum laws ihA ⟨_, _, _, resolved, got, hat, evalA⟩,
        fun ihA found picked hat evalA _ _ prem sc rel =>
        have hN := laws.evalNat rel (scL (scL sc)) found
        have hat' := laws.map_armAt hat
        FrameMorph.sim_branch laws ihA prem rel
          ⟨evalA, fun _ m => by
            simp [Exp.callees, ExpList.mem_of_armAt (fs := ExpList.callees) (fun _ _ => rfl) hat m],
            fun _ m => by simp [visits, found, picked, visitArm_of_armAt hat, m], fun h =>
            ExpList.all_of_armAt (fs := inScopeArms _) (fun _ _ => rfl) hat (scR (scL sc) h), by
            simp [laws.map_switch, Exp.eval, hN, picked, ExpList.evalArm_of_armAt hat'], by
            simp [laws.map_switch, visits, hN, picked, visitArm_of_armAt hat'], by
            simp [laws.map_switch, passesArgs]⟩,
        fun ihD found none' evalD _ _ prem sc rel =>
        have hN := laws.evalNat rel (scL (scL sc)) found
        FrameMorph.sim_branch laws ihD prem rel
          ⟨evalD, fun _ m => by simp [Exp.callees, m], fun _ m => by simp [visits, found, none', m],
            scR sc, by simp [laws.map_switch, Exp.eval, hN, none'], by
            simp [laws.map_switch, visits, hN, none'], by simp [laws.map_switch, passesArgs]⟩,
        fun ihB lOk uOk bounded iter =>
        FrameMorph.sim_loop laws ihB ⟨_, _, lOk, uOk, bounded, iter⟩⟩
      e small out ran k big prem scope rel

/-! ## Runs of one inlining pass -/

/-- Each substituted call to `sym` under `substituteWith step inlinable` evaluates to the same
outcome as the original call. This is a `Prop`. -/
private def CallSim (ctx : Ctx) (step : Exp → Exp) (inlinable : List Fn) (sym : String) : Prop :=
  ∀ (sig : Sig) (args : List Atom) (e : Exp),
    substituteWith step inlinable sym sig args = some e →
      ∀ (st : State) (out : Core.Outcome),
        ArgsPassed ctx.width st sig args →
          (Exp.call (.fn sym) sig args).eval ctx st = some out →
          ∃ out', e.eval ctx st = some out' ∧ out.Same out'

/-- `inlineArmsStep` transforms each arm in place under `ExpList.armAt`. -/
private theorem inlineArmsStep_armAt (step : Exp → Exp) (inlinable : List Fn) :
    ∀ {arms : ExpList} {k : Nat} {arm : Exp},
      arms.armAt k = some arm →
        (inlineArmsStep step inlinable arms).armAt k = some (inlineExpStep step inlinable arm)
  | .nil, _, _, h => by cases h
  | .cons _ _, 0, _, h => by
    cases h
    rfl
  | .cons _ rest, k + 1, _, h => inlineArmsStep_armAt step inlinable (arms := rest) h

/-- The `FrameMorph` instance for one inlining pass `inlineExpStep step inlinable`. -/
private abbrev stepMorph (ctx : Ctx) (step : Exp → Exp) (inlinable : List Fn) : FrameMorph :=
  { ctx, mapExp := inlineExpStep step inlinable, mapArms := inlineArmsStep step inlinable,
    mapVal := id, mapPath := id, useScope := false, trackVisits := false,
    Rel := fun _ a b => a.Same b, OutRel := Core.Outcome.Same, okVal := fun _ => True,
    okPath := fun _ => True, onCallee := CallSim ctx step inlinable }

/-- One inlining pass preserves term meaning, by instantiating `FrameMorph.eval`. -/
private theorem inlineExpStep_eval (ctx : Ctx) (step : Exp → Exp) (inlinable : List Fn) :
    ∀ {e : Exp} {st st' : State} {out : Core.Outcome},
      RunPrem ctx (CallSim ctx step inlinable) e.callees (visits ctx e st) →
        e.eval ctx st = some out →
        st.Same st' →
        ∃ out', (inlineExpStep step inlinable e).eval ctx st' = some out' ∧ out.Same out' := by
  intro e st st' out prem eval same
  have laws : (stepMorph ctx step inlinable).Laws :=
    { map_letIn := fun _ _ _ => rfl, map_assign := fun _ _ => rfl, map_seq := fun _ _ => rfl,
      map_ite := fun _ _ _ => rfl, map_matchEnum := fun _ _ => rfl,
      map_switch := fun a cs arms dflt => rfl, map_loop := fun ty lo hi lim body => rfl,
      map_armAt := fun hat => inlineArmsStep_armAt step inlinable hat, tick := fun s => s,
      push := fun s _ => samePush s _, scalarVal := fun _ _ => ⟨rfl, trivial⟩,
      evalAtom := fun s _ h => by simpa only [← s.1, id] using h,
      resolve := fun s _ h => ⟨(Place.resolve_same s _).trans h, trivial⟩,
      getEnum := fun s _ h => ⟨by simpa only [State.get, State.cellAt, s.1, id] using h, trivial⟩,
      set := fun s _ _ h =>
        let ⟨b', wb, sb⟩ := State.set_same s h
        ⟨b', wb, rfl, sb⟩,
      sig := fun {o _} s => by
        rw [← s.1]
        cases o.signal <;> rfl,
      okNormal := fun _ => trivial, afterEval := fun _ s _ => s.2, popOut := fun _ s _ => samePop s,
      unitOut := fun s => ⟨rfl, s⟩,
      leaf := fun {e' k s b out} isLeaf _ same ran => by
        obtain ⟨out', ran', same'⟩ := Exp.eval_same same ran
        have hEq : inlineExpStep step inlinable e' = e' :=
          match e', isLeaf with
          | .call .., h | .letIn .., h | .assign .., h | .seq .., h | .ite .., h | .matchEnum ..,
            h | .switch .., h | .loop .., h => False.elim h
          | .atom _, _ | .bin .., _ | .checked .., _ | .un .., _ | .read _, _ | .borrow .., _ |
            .borrow2 .., _ | .slice .., _ | .len _, _ | .mk .., _ | .ctor .., _ | .brk, _ | .cont,
            _ | .ret _, _ => rfl
        exact ⟨out', by simpa only [stepMorph, hEq] using ran', same', fun h => nomatch h⟩,
      call := fun {callee sig args _ s b out} prem _ same ran => by
        cases callee with
        | fn sym =>
          cases found : substituteWith step inlinable sym sig args with
          | some
            eSub =>
            obtain ⟨out', ranS, sameO⟩ :=
              prem.callee sym (by simp [Exp.callees]) sig args eSub found s out
                (prem.args ⟨.call (.fn sym) sig args, s⟩ (by simp [visits])) ran
            obtain ⟨out'', ran', sameO'⟩ := Exp.eval_same same ranS
            exact
              ⟨out'', by simpa [stepMorph, inlineExpStep, found] using ran', sameO.trans sameO',
                fun h => nomatch h⟩
          | none =>
            obtain ⟨out', ran', same'⟩ := Exp.eval_same same ran
            exact
              ⟨out', by simpa [stepMorph, inlineExpStep, found] using ran', same', fun h =>
                nomatch h⟩
        | externC _
        | syscall _ =>
          obtain ⟨out', ran', same'⟩ := Exp.eval_same same ran
          exact ⟨out', ran', same', fun h => nomatch h⟩ }
  obtain ⟨out', sim⟩ := FrameMorph.eval laws (k := 0) prem (fun h => by cases h) same eval
  exact ⟨out', sim.eval, sim.rel⟩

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
  | _ :: tys, _ => by simp only [finalValues, State.cellAt, cells, finalValues_cells cells tys]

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

/-- Soundness premises for transitive inlining up to fuel `depth` from starting callees `syms`.
This is a `Prop`. -/
private def FuelPremises (ctx : Ctx) (inlinable : List Fn) (depth : Nat) (syms : List String) :
    Prop :=
  let reach := reachableSyms inlinable (depth - 1) syms
  (∀ g ∈ inlinable,
      canInline g = true →
        g.name ∈ reach → ctx.env g.name = g.meaning ctx ∧ ∃ calls, checked ctx.width calls g) ∧
    ∀
      sym ∈
        syms ++
          (inlinable.filter fun g => canInline g && reach.contains g.name).flatMap (·.body.callees),
      RefFree (ctx.env sym)

/-- Stepping from a caller at depth `d + 2` into a direct inlinable callee `callee` gives
`FuelPremises` at depth `d + 1` for `callee.body.callees`. -/
private theorem fuelPremises_step {ctx : Ctx} {inlinable : List Fn} {d : Nat} {syms : List String}
    {callee : Fn} (prem : FuelPremises ctx inlinable (d + 2) syms) :
    callee ∈ inlinable →
      canInline callee = true →
      callee.name ∈ syms → FuelPremises ctx inlinable (d + 1) callee.body.callees := by
  intro mem can called
  have step :
    ∀ {s},
      s ∈ reachableSyms inlinable d callee.body.callees →
        s ∈ reachableSyms inlinable (d + 1) syms :=
    fun {s} m => by
    simp only [reachableSyms]
    exact
      reachableSyms_mono d
        (fun _ ms =>
          List.mem_append_right _
            (List.mem_flatMap.mpr ⟨callee, List.mem_filter.mpr ⟨mem, by simp [can, called]⟩, ms⟩))
        s m
  refine ⟨fun f fm fc fs => prem.1 f fm fc (step fs), fun sym ms => prem.2 sym ?_⟩
  simp only [List.mem_append, List.mem_flatMap, List.mem_filter, Bool.and_eq_true,
    List.contains_iff_mem] at ms ⊢
  exact
    ms.elim (fun gs => .inr ⟨callee, ⟨⟨mem, can, mem_reachableSyms_self (d + 1) called⟩, gs⟩⟩)
      fun ⟨f, ⟨⟨fm, fc, fs⟩, fcall⟩⟩ => .inr ⟨f, ⟨⟨fm, fc, step fs⟩, fcall⟩⟩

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
private theorem eval_fuel (call : Call.Statement) (ctx : Ctx) (inlinable : List Fn) :
    ∀ (depth : Nat) (e : Exp) (st : State) (out : Core.Outcome),
      FuelPremises ctx inlinable depth e.callees →
        (∀ visit ∈ visits ctx e st, passesArgs ctx.width visit) →
        e.eval ctx st = some out →
        ∀ st',
          st.Same st' →
            ∃ out', (inlineExpFuel inlinable depth e).eval ctx st' = some out' ∧ out.Same out'
  | 0, _, _, _, _, _, ran, _, same => Exp.eval_same same ran
  | d + 1, e, st, out, prem, good, ran, st', same => by
    refine inlineExpStep_eval ctx (inlineExpFuel inlinable d) inlinable ⟨?_, good⟩ ran same
    intro sym called sig args' subExp found stC outC refs ranCall
    simp only [substituteWith] at found
    cases picked : inlinable.find? (fun g => canInline g && g.name == sym) <;>
      simp only [picked, Option.bind_eq_bind, Option.bind_none, Option.bind_some,
        reduceCtorEq] at found
    rename_i callee
    obtain ⟨sameSig, sub⟩ := tail_guard_bind found
    have chosen := List.find?_some picked
    simp only [Bool.and_eq_true, beq_iff_eq] at chosen sameSig
    have hMem := List.mem_of_find?_eq_some picked
    have calleeCalled : callee.name ∈ e.callees := by rwa [chosen.2]
    have gReach := mem_reachableSyms_self (inlinable := inlinable) d calleeCalled
    obtain ⟨gMeans, calls, gChecked⟩ := prem.1 callee hMem chosen.1 gReach
    rw [← sameSig] at refs ranCall
    rw [← chosen.2] at ranCall
    exact
      call ctx calls (inlineExpFuel inlinable d) callee gChecked gMeans
        (fun s ms =>
          (List.mem_cons.mp ms).elim
            (fun h => by simpa only [h, chosen.2] using prem.2 sym (List.mem_append_left _ called))
            (fun ms =>
              prem.2 s
                (List.mem_append_right _
                  (List.mem_flatMap.mpr
                    ⟨callee, List.mem_filter.mpr ⟨hMem, by simp [chosen.1, gReach]⟩, ms⟩))))
        (fun stB outB visB ranB =>
          match d with
          | 0 => Exp.eval_same (State.Same.refl stB) ranB
          | d' + 1 =>
            eval_fuel call ctx inlinable (d' + 1) callee.body stB outB
              (fuelPremises_step prem hMem chosen.1 calleeCalled) visB ranB stB (State.Same.refl _))
        args' subExp sub stC outC refs ranCall

/-- The inliner keeps the meaning of a function, when every transformed substitute runs as the
call it replaces. The run of the inlined body follows the run of the body by `eval_fuel` at
`inlineDepth`. -/
public theorem statement_of_call (call : Call.Statement) : Statement := by
  intro ctx callable inlinable f args world r premises free called
  simp only [Fn.meaning] at called ⊢
  cases entryFound : entryCells f.sig.params args 0 <;>
    simp only [entryFound, reduceCtorEq] at called ⊢
  rename_i entry
  cases ran : f.body.eval ctx ⟨entry.params.reverse ++ entry.targets.reverse, world, 0⟩ <;>
    simp only [ran, reduceCtorEq] at called ⊢
  obtain ⟨out', ranInlined, same⟩ :=
    eval_fuel call ctx inlinable inlineDepth f.body _ _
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

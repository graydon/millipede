module

public import Millipede.Compile.LabelSoundRun
public import Millipede.Core.Leakage
import Millipede.Core.SemProofs

/-!
# Relational lockstep and constant-time soundness of Core's label check

`Exp.eval_relHoare` lifts `Core.Exp.eval_hoare` to two executions of a Core expression, inverting
calls and arm lookups once across a single parametric relational Hoare induction.

`locks` instantiates `Exp.eval_relHoare` with the `LockMode × LeakEq` product functor: with
`lopt = none` it proves relational noninterference for both plain `check` (`lock`) and fixed-length
`checkLens` (`lockLens`); with `lopt = some fnLeak` it simultaneously proves constant-time leakage
trace equality (`lockCt`) in the same single traversal.
-/

namespace Millipede.LabelSound

open Millipede.Core
open Millipede.Core.Noninterference
open Millipede.Core.Leakage
open Millipede.LabelCheck
open Millipede.Borrow.NoAlias (bind_eq_ok refFree pointsBelow mapM_getElem? Visit visits visitArm
  visitIterate callExtern_refFree)
open Millipede.TypeSound (Each PassedFits Typed)

/-! ## Signals that agree -/

/-- Two signals agree at `value` in `scope` when both finished normally with values agreeing at
`value`, both broke, both continued, or both returned values agreeing at `scope.result`. This is a
`Prop`. -/
@[expose]
public def Agree (scope : Scope) (value : LabelTree) : Signal → Signal → Prop
  | .normal v₁, .normal v₂ => ValAgree value v₁ v₂
  | .brk, .brk | .cont, .cont => True
  | .ret v₁, .ret v₂ => ValAgree scope.result v₁ v₂
  | _, _ => False

/-- Signal agreement is monotone in the normal-value label tree. -/
private theorem Agree.mono {scope : Scope} {v v' : LabelTree} {s₁ s₂ : Signal}
    (h : Agree scope v s₁ s₂) (mono : ∀ a b, ValAgree v a b → ValAgree v' a b) :
    Agree scope v' s₁ s₂ := by
  cases s₁ <;> cases s₂ <;> simp only [Agree] at h ⊢
  · exact mono _ _ h
  all_goals exact h

/-- Signals that agree are either both early exits or both normal. -/
private theorem Agree.early {scope : Scope} {v : LabelTree} {s₁ s₂ : Signal}
    (h : Agree scope v s₁ s₂) : s₁.early = s₂.early := by
  cases s₁ <;> cases s₂ <;> simp_all [Agree, Signal.early]

/-- Agreement on an early signal does not depend on the normal-value label tree. -/
private theorem Agree.of_early {scope : Scope} {v v' : LabelTree} {s₁ s₂ : Signal}
    (h : Agree scope v s₁ s₂) (e : s₁.early = true) : Agree scope v' s₁ s₂ := by
  cases s₁ <;> cases s₂ <;> simp_all [Agree, Signal.early]

/-- A reference-free normal signal carries a reference-free value. -/
private theorem Signal.free_normal {s : Signal} {v : Val} (h : s.free = true) (hs : s = .normal v) :
    refFree v = true := by simpa [hs, Signal.free] using h

/-! ## Typed visits and aggregate lengths -/

/-- A list of values fitting `fields` has length equal to `fields.length`. -/
private theorem fieldsFit_length {width : Width} :
    ∀ {fields : TyList} {es : List Val},
      TypeSound.FieldsFit fields es width → es.length = fields.length
  | .nil, [], _ => rfl
  | .cons _ _, _ :: _, ⟨_, rest⟩ => by
    simp only [List.length_cons, TyList.length, fieldsFit_length rest]

/-- Two values of the same type where the second is an aggregate are both aggregates of equal
length. -/
private theorem valOk_agg_len {frame : TypeSound.TyFrame} {t : Ty} {v₁ : Val} {es₂ : List Val}
    (ok₁ : TypeSound.ValOk frame t v₁) (ok₂ : TypeSound.ValOk frame t (.agg es₂)) :
    ∃ es₁, v₁ = .agg es₁ ∧ es₂.length = es₁.length := by
  by_cases hr : Lower.Ty.holdsRef t = true
  · rw [TypeSound.valOk_ref hr] at ok₁ ok₂
    rcases ok₁ with r₁ | ⟨p₁, pOk₁⟩ <;> rcases ok₂ with r₂ | ⟨_, pOk₂⟩
    · cases t <;> cases r₂
    · rw [pOk₂.tyEq] at r₁
      cases r₁
    · rw [pOk₁.tyEq] at r₂
      cases r₂
    · cases pOk₂.valEq
      exact ⟨[p₁.valA, p₁.valB], pOk₁.valEq, rfl⟩
  · have hnr : Lower.Ty.holdsRef t = false := Bool.eq_false_iff.mpr hr
    have f₁ := ok₁.fits hnr
    have f₂ := ok₂.fits hnr
    cases t with
    | arr _ _ =>
      obtain ⟨es₁, a₁⟩ := TypeSound.fits_arr.mp f₁
      obtain ⟨_, a₂⟩ := TypeSound.fits_arr.mp f₂
      cases a₂.valEq
      exact ⟨es₁, a₁.valEq, a₂.lengthEq.trans a₁.lengthEq.symm⟩
    | struct _ _ =>
      obtain ⟨es₁, rfl, hf₁⟩ := TypeSound.fits_struct.mp f₁
      obtain ⟨_, h₂, hf₂⟩ := TypeSound.fits_struct.mp f₂
      cases h₂
      exact ⟨es₁, rfl, (fieldsFit_length hf₂).trans (fieldsFit_length hf₁).symm⟩
    | slots _
      len =>
      cases v₁ <;> simp only [TypeSound.Fits, Ty.encode] at f₁ f₂ <;> try simp at f₁
      rename_i es₁
      by_cases h₁ : es₁.length = len <;> by_cases h₂ : es₂.length = len <;> simp_all
    | _ => simp [TypeSound.Fits, Ty.encode] at f₂

/-- Two stores well-typed in the same `TyEnv` have identical lengths for every aggregate cell. -/
private theorem storeOk_aggLenKept {env : TypeSound.TyEnv} {st₁ st₂ : State}
    (ok₁ : TypeSound.StoreOk env st₁) (ok₂ : TypeSound.StoreOk env st₂) : AggLenKept st₁ st₂ := by
  intro idx es' h2
  have hlt : idx < env.tys.length :=
    Nat.lt_of_lt_of_eq (List.getElem?_eq_some_iff.mp h2).1 ok₂.length
  let level := env.tys.length - 1 - idx
  have hlevel : level < env.tys.length := by omega
  have cellAt_of {s : State} (hl : s.cells.length = env.tys.length) {v : Val}
    (hv : s.cells[idx]? = some v) : s.cellAt level = some v := by
    simpa only [State.cellAt, hl, hlevel, ↓reduceIte,
      show env.tys.length - 1 - level = idx by omega] using hv
  have hv₁ := List.getElem?_eq_getElem (Nat.lt_of_lt_of_eq hlt ok₁.length.symm)
  obtain ⟨es, heq, hlen⟩ :=
    valOk_agg_len (ok₁.cells level _ _ (List.getElem?_eq_getElem hlevel) (cellAt_of ok₁.length hv₁))
      (ok₂.cells level _ _ (List.getElem?_eq_getElem hlevel) (cellAt_of ok₂.length h2))
  exact ⟨es, by rwa [← heq], hlen⟩

/-- Evaluating a typed visit preserves aggregate cell lengths. -/
private theorem _root_.Millipede.TypeSound.Typed.aggLenKept {ctx : Ctx} {e : Exp} {st : State}
    {r : Outcome} (typed : Typed ctx ⟨e, st⟩) (ev : e.eval ctx st = some r) :
    AggLenKept st r.state := by
  obtain ⟨scope, ty, at_⟩ := typed
  exact
    storeOk_aggLenKept at_.run.ok.store
      (TypeSound.exp_ok ctx e scope st ty r at_.run at_.typeOf ev).1

/-- A checked `.assign` expression yields a checked type for its right-hand side. -/
private theorem typeOf_assign_rhs {ctx : Check.Ctx} {p : Place} {rhs : Exp} {ty : Option Ty}
    (h : Check.typeOf ctx (.assign p rhs) = .ok ty) : ∃ tyR, Check.typeOf ctx rhs = .ok tyR := by
  simp only [Check.typeOf] at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  split at h
  · exact absurd h Borrow.NoAlias.throw_ne_ok
  split at h
  · exact absurd h Borrow.NoAlias.throw_ne_ok
  obtain ⟨tyR, hRhs, -⟩ := bind_eq_ok h
  exact ⟨tyR, hRhs⟩

/-- Every visit in `vs` satisfies `TypeSound.Typed`. -/
private abbrev VisitsTyped (ctx : Ctx) (vs : List Visit) : Prop :=
  ∀ x ∈ vs, Typed ctx x

/-- A `VisitsTyped` witness for `visits ctx e st` yields typing for the root visit. -/
private theorem visits_root {ctx : Ctx} {e : Exp} {st : State}
    (ok : VisitsTyped ctx (visits ctx e st)) : Typed ctx ⟨e, st⟩ :=
  ok _ (by cases e <;> exact .head _)

/-- Evaluating a visit whose visit list satisfies `VisitsTyped` preserves aggregate lengths. -/
private theorem visits_agg {ctx : Ctx} {e : Exp} {st : State} {r : Outcome}
    (ok : VisitsTyped ctx (visits ctx e st)) (ev : e.eval ctx st = some r) :
    AggLenKept st r.state :=
  (visits_root ok).aggLenKept ev

/-- Two-stage visit restriction site for `visits_seqSnd` and `visits_letBody`. This is data. -/
private structure StepVisitSite where
  /-- execution context -/
  ctx : Ctx
  /-- first subexpression -/
  first : Exp
  /-- second subexpression -/
  rest : Exp
  /-- starting store -/
  st : State
  /-- outcome of evaluating `first` -/
  mid : Outcome
  /-- normal value carried by `mid` -/
  val : Val

/-- Two pairs are equal when their left and right projections match. -/
private theorem Pair.ext_eq {α : Type} {p : Pair α} {a b : α} (hl : p.left = a) (hr : p.right = b) :
    p = ⟨a, b⟩ := by
  cases p
  dsimp only at hl hr
  rw [hl, hr]

/-- A `VisitsTyped` witness for `.seq` restricts to its second subexpression after a normal step. -/
private theorem visits_seqSnd {s : StepVisitSite}
    (ok : VisitsTyped s.ctx (visits s.ctx (.seq s.first s.rest) s.st))
    (ev : s.first.eval s.ctx s.st.tick = some s.mid) (sx : s.mid.signal = .normal s.val) :
    VisitsTyped s.ctx (visits s.ctx s.rest s.mid.state) := by
  intro _ m
  have hm : s.mid = ⟨.normal s.val, s.mid.state⟩ := by
    cases h : s.mid with
    | mk sig st' =>
      rw [h] at sx
      dsimp only at sx
      rw [sx]
  rw [hm] at ev
  exact ok _ (by simpa [visits, ev] using Or.inr (Or.inr m))

/-- A `VisitsTyped` witness for `.letIn` restricts to its body after a normal initializer step. -/
private theorem visits_letBody {s : StepVisitSite} {ty : Ty}
    (ok : VisitsTyped s.ctx (visits s.ctx (.letIn ty s.first s.rest) s.st))
    (ev : s.first.eval s.ctx s.st.tick = some s.mid) (sx : s.mid.signal = .normal s.val) :
    VisitsTyped s.ctx (visits s.ctx s.rest (s.mid.state.push s.val)) := by
  intro _ m
  have hm : s.mid = ⟨.normal s.val, s.mid.state⟩ := by
    cases h : s.mid with
    | mk sig st' =>
      rw [h] at sx
      dsimp only at sx
      rw [sx]
  rw [hm] at ev
  exact ok _ (by simpa [visits, ev] using Or.inr (Or.inr m))

/-! ## Parametric relational Hoare induction -/

/-- Whether an expression is a leaf form evaluated without recursive sub-evaluations. -/
private def IsLeaf (e : Exp) : Prop :=
  match e with
  | .call .. | .letIn .. | .assign .. | .seq .. | .ite .. | .matchEnum .. | .switch .. | .loop .. =>
    False
  | _ => True

/-- Relational Hoare induction hypothesis for two runs of a subexpression `e`. -/
private abbrev RelIH (ctx₁ ctx₂ : Ctx) (P : Exp → Pair State → Pair Outcome → Prop) (e : Exp) :
    Prop :=
  ∀ {st₁ st₂ : State} {r₁ r₂ : Outcome},
    e.eval ctx₁ st₁ = some r₁ → e.eval ctx₂ st₂ = some r₂ → P e ⟨st₁, st₂⟩ ⟨r₁, r₂⟩

/-- Relational Hoare induction hypothesis for every arm reachable by `arms.armAt`. -/
private abbrev ArmsRelIH (ctx₁ ctx₂ : Ctx) (P : Exp → Pair State → Pair Outcome → Prop)
    (arms : ExpList) : Prop :=
  ∀ {k : Nat} {arm : Exp}, arms.armAt k = some arm → RelIH ctx₁ ctx₂ P arm

/-- One loop iteration evaluates `body` with counter `i` pushed and pops the counter cell. -/
private abbrev loopBody (ctx : Ctx) (ty : Scalar) (body : Exp) (i : Nat) (s : State) :
    Option Outcome :=
  (body.eval ctx (s.push (.scalar ty i))).map Outcome.pop

/-- A succeeding `ExpList.evalArm` selects an arm via `ExpList.armAt` and evaluates it. -/
private theorem evalArm_some {ctx : Ctx} :
    ∀ {arms : ExpList} {k : Nat} {st : State} {r : Outcome},
      arms.evalArm ctx k st = some r → ∃ arm, arms.armAt k = some arm ∧ arm.eval ctx st = some r
  | .nil, _, _, _, h => by cases h
  | .cons a _, 0, _, _, h => ⟨a, rfl, h⟩
  | .cons _ as, k + 1, _, _, h => evalArm_some (arms := as) (k := k) h

/-- Per-constructor obligations for `Exp.eval_relHoare`, lifting structural induction over
`Core.Exp` to two evaluations `(ctx₁, ctx₂)` with both call runs inverted via `evalCall_some` and
arm lists indexed via `arms.armAt`. This is proof-only evidence. -/
private structure RelEvalRules (ctx₁ ctx₂ : Ctx) (P : Exp → Pair State → Pair Outcome → Prop) :
    Prop where
  /-- leaf expressions satisfy `P` -/
  leaf : ∀ {e : Exp}, IsLeaf e → RelIH ctx₁ ctx₂ P e
  /-- call expressions satisfy `P` given both inverted `EvalCallOk` witnesses -/
  call :
    ∀ {hd : CallHead} {sp : Pair State} {op : Pair Outcome} {d₁ d₂ : EvalCallResult},
      EvalCallOk ctx₁ hd sp.left op.left d₁ →
        EvalCallOk ctx₂ hd sp.right op.right d₂ → P (.call hd.callee hd.sig hd.args) sp op
  /-- `letIn` satisfies `P` given IHs for `bound` and `body` -/
  letIn :
    ∀ {ty : Ty} {bound body : Exp},
      RelIH ctx₁ ctx₂ P bound → RelIH ctx₁ ctx₂ P body → RelIH ctx₁ ctx₂ P (.letIn ty bound body)
  /-- `assign` satisfies `P` given IH for `rhs` -/
  assign : ∀ {p : Place} {rhs : Exp}, RelIH ctx₁ ctx₂ P rhs → RelIH ctx₁ ctx₂ P (.assign p rhs)
  /-- `seq` satisfies `P` given IHs for `first` and `second` -/
  seq :
    ∀ {first second : Exp},
      RelIH ctx₁ ctx₂ P first → RelIH ctx₁ ctx₂ P second → RelIH ctx₁ ctx₂ P (.seq first second)
  /-- `ite` satisfies `P` given IHs for both branches -/
  ite :
    ∀ {c : Atom} {t f : Exp},
      RelIH ctx₁ ctx₂ P t → RelIH ctx₁ ctx₂ P f → RelIH ctx₁ ctx₂ P (.ite c t f)
  /-- `matchEnum` satisfies `P` given arm IHs indexed by `arms.armAt` -/
  matchEnum :
    ∀ {p : Place} {arms : ExpList},
      ArmsRelIH ctx₁ ctx₂ P arms → RelIH ctx₁ ctx₂ P (.matchEnum p arms)
  /-- `switch` satisfies `P` given arm IHs and default IH -/
  switch :
    ∀ {hd : TypeSound.SwitchHead} {arms : ExpList} {dflt : Exp},
      ArmsRelIH ctx₁ ctx₂ P arms →
        RelIH ctx₁ ctx₂ P dflt → RelIH ctx₁ ctx₂ P (.switch hd.scrut hd.cases arms dflt)
  /-- `loop` satisfies `P` given body IH -/
  loop :
    ∀ {hd : LoopHead} {body : Exp},
      RelIH ctx₁ ctx₂ P body → RelIH ctx₁ ctx₂ P (.loop hd.ty hd.lo hd.hi hd.limit body)

mutual
/-- Parametric relational Hoare induction over `Core.Exp` instantiating the `Lock × Leakage`
product in one structural pass. -/
private theorem Exp.eval_relHoare {ctx₁ ctx₂ : Ctx} {P : Exp → Pair State → Pair Outcome → Prop}
    (rules : RelEvalRules ctx₁ ctx₂ P) : (e : Exp) → RelIH ctx₁ ctx₂ P e
  | .call callee sig args => fun ev₁ ev₂ => by
    obtain ⟨d₁, ok₁⟩ := evalCall_some (hd := ⟨callee, sig, args⟩) ev₁
    obtain ⟨d₂, ok₂⟩ := evalCall_some (hd := ⟨callee, sig, args⟩) ev₂
    exact rules.call (sp := ⟨_, _⟩) (op := ⟨_, _⟩) ok₁ ok₂
  | .letIn _ bound body =>
    rules.letIn (Exp.eval_relHoare rules bound) (Exp.eval_relHoare rules body)
  | .assign _ rhs => rules.assign (Exp.eval_relHoare rules rhs)
  | .seq first second => rules.seq (Exp.eval_relHoare rules first) (Exp.eval_relHoare rules second)
  | .ite _ t f => rules.ite (Exp.eval_relHoare rules t) (Exp.eval_relHoare rules f)
  | .matchEnum _ arms => rules.matchEnum (ExpList.eval_relHoare rules arms)
  | .switch scrut cases arms dflt =>
    rules.switch (hd := ⟨scrut, cases⟩) (ExpList.eval_relHoare rules arms)
      (Exp.eval_relHoare rules dflt)
  | .loop ty lo hi limit body =>
    rules.loop (hd := ⟨ty, lo, hi, limit⟩) (Exp.eval_relHoare rules body)
  | .atom _ | .bin .. | .checked .. | .un .. | .read _ | .borrow .. | .borrow2 .. | .slice .. |
    .len _ | .mk .. | .ctor .. | .brk | .cont | .ret _ => fun ev₁ ev₂ =>
    rules.leaf (by simp [IsLeaf]) ev₁ ev₂
/-- Arm-list companion to `Exp.eval_relHoare` resolving each arm via `ExpList.armAt`. -/
private theorem ExpList.eval_relHoare {ctx₁ ctx₂ : Ctx} {P : Exp → Pair State → Pair Outcome → Prop}
    (rules : RelEvalRules ctx₁ ctx₂ P) : (arms : ExpList) → ArmsRelIH ctx₁ ctx₂ P arms
  | .nil, _, _, h => by cases h
  | .cons a _, 0, _, h => by
    cases h
    exact Exp.eval_relHoare rules a
  | .cons _ as, k + 1, _, h => ExpList.eval_relHoare rules as h
end

/-! ## Lock environments and contexts -/

/-- The cell labels, checking mode, and checked outcome for `LockMode`. This is data. -/
private structure LockEnv where
  /-- the active cell labels, innermost first -/
  cells : List Cell
  /-- the optional fixed-length flags, innermost first -/
  mode : Option (List Bool)
  /-- the checked expression outcome -/
  out : Out

/-- Projects the `ModeEnv` from a `LockEnv` and scope. -/
private abbrev LockEnv.modeEnv (scope : Scope) (le : LockEnv) : ModeEnv :=
  ⟨scope.labels, le.cells, le.mode⟩

/-- Builds a `CheckEnv` from a `LockEnv`, scope, and program counter flag `pc`. -/
private abbrev LockEnv.checkEnv (scope : Scope) (le : LockEnv) (pc : Bool) : CheckEnv :=
  ⟨scope, le.cells, le.mode, pc⟩

/-- Replaces the outcome field of `le` with `o`. -/
private abbrev LockEnv.withOut (le : LockEnv) (o : Out) : LockEnv :=
  { le with out := o }

/-- Replacing `le.out` with an equal `Out` leaves `le` unchanged. -/
private theorem LockEnv.eq_withOut {le : LockEnv} {out : Out} (h : le.out = out) :
    le = le.withOut out := by
  cases le
  cases h
  rfl

/-- Adds a new cell and fixed-length flag onto `le`. -/
private abbrev LockEnv.push (le : LockEnv) (c : Cell) (b : Bool) : LockEnv :=
  { le with
    cells := c :: le.cells, mode := pushMode le.mode b }

/-- What two runs of a term the check accepts under a public program counter, with outcome
`le.out`, give: related stores, and signals that agree unless the term may leave early under a
secret program counter. This is proof-only evidence. -/
private structure LockMode (scope : Scope) (le : LockEnv) (op : Pair Outcome) : Prop where
  /-- the stores after the runs are related -/
  rel : RelMode (le.modeEnv scope) op.left.state op.right.state
  /-- the signals agree when the term does not leave early under a secret program counter -/
  agree : le.out.exit = false → Agree scope le.out.tree op.left.signal op.right.signal

/-- What two runs of a term the check accepts under a public program counter, with outcome
`out`, give: related stores, and signals that agree unless the term may leave early under a
secret program counter. This is proof-only evidence. -/
public structure Lock (scope : Scope) (cells : List Cell) (out : Out) (r₁ r₂ : Outcome) : Prop where
  /-- the stores after the runs are related -/
  rel : Rel ⟨scope.labels, cells⟩ r₁.state r₂.state
  /-- the signals agree when the term does not leave early under a secret program counter -/
  agree : out.exit = false → Agree scope out.tree r₁.signal r₂.signal

/-- Weakens the outcome in `LockMode` when early exits and value labels are monotone. -/
private theorem LockMode.mono {scope : Scope} {le : LockEnv} {out : Out} {op : Pair Outcome}
    (l : LockMode scope le op) :
    (out.exit = false → le.out.exit = false) →
      (out.exit = false → ∀ v₁ v₂, ValAgree le.out.tree v₁ v₂ → ValAgree out.tree v₁ v₂) →
      LockMode scope (le.withOut out) op :=
  fun exit value => ⟨l.rel, fun e => (l.agree (exit e)).mono (value e)⟩

/-- Specialises `LockMode.mono` to an outcome constructed with `Out.at false val exit`. -/
private theorem LockMode.mono_at {scope : Scope} {le : LockEnv} {op : Pair Outcome}
    (l : LockMode scope le op) :
    ∀ {val : LabelTree} {exit : Bool},
      (exit = false → le.out.exit = false) →
        (exit = false → ∀ v₁ v₂, ValAgree le.out.tree v₁ v₂ → ValAgree val v₁ v₂) →
        LockMode scope (le.withOut (.at false val exit)) op :=
  fun {val} {exit} hex hval =>
  l.mono (by simpa [Out.at] using hex) fun e v₁ v₂ h => by
    have h' : exit = false := by simpa [Out.at] using e
    simpa [Out.at, h', LabelTree.raise_false] using hval h' v₁ v₂ h

/-- Popping the top cell and fixed-length flag preserves `LockMode`. -/
private theorem LockMode.pop {scope : Scope} {le : LockEnv} {c : Cell} {b : Bool}
    {op : Pair Outcome} (l : LockMode scope (le.push c b) op) : LockMode scope le op.popOut :=
  ⟨l.rel.pop, l.agree⟩

/-- Call-site noninterference witnesses for a list of call sites. -/
private abbrev CallsOk (scope : Scope) (env : Oracle → Env) (width : Width)
    (sites : List (String × Sig)) : Prop :=
  ∀ sym sig,
    (sym, sig) ∈ sites →
      ∀ own inst,
        scope.labels (.fn sym) = some own →
          Noninterferes scope.labels sig.params (own.at inst) (fun o => env o sym) width

/-- Shared two-run execution context for lock proofs. This is data. -/
public structure LockCtx where
  /-- the function scope of labels and result tree -/
  scope : Scope
  /-- the oracle-indexed function environment -/
  env : Oracle → Env
  /-- the target word width -/
  width : Width
  /-- the first run's oracle -/
  oracle₁ : Oracle
  /-- the second run's oracle -/
  oracle₂ : Oracle

/-- The Core execution context for the first run of `lc`. -/
public abbrev LockCtx.ctx₁ (lc : LockCtx) : Ctx :=
  ⟨lc.width, lc.env lc.oracle₁, lc.oracle₁⟩

/-- The Core execution context for the second run of `lc`. -/
public abbrev LockCtx.ctx₂ (lc : LockCtx) : Ctx :=
  ⟨lc.width, lc.env lc.oracle₂, lc.oracle₂⟩

/-- Paired visit-typing predicate across the two runs of `lc`. -/
private abbrev VisitsPair (lc : LockCtx) (e : Exp) (sp : Pair State) : Prop :=
  VisitsTyped lc.ctx₁ (visits lc.ctx₁ e sp.left) ∧ VisitsTyped lc.ctx₂ (visits lc.ctx₂ e sp.right)

/-- Refinement laws linking `ctCheck` to `LabelCheck.check`, passed by `CtSound` into the
`Lock × Leakage` product. This is proof-only evidence. -/
public structure CtRefines (scope : Scope) : Prop where
  /-- `ctCheck` refines `LabelCheck.check` with the same outcome -/
  impliesCheck :
    ∀ {cells pc e out}, ctCheck scope cells pc e = .ok out → check scope cells pc e = .ok out
  /-- `ctCheck` under a public program counter forbids early exits -/
  exitFalse : ∀ {cells e out}, ctCheck scope cells false e = .ok out → out.exit = false

/-- Oracle-indexed callee leakage map selecting the `Lock × Leakage` product when present. -/
private abbrev LeakFn :=
  Oracle → String → List Val → World → Option LeakTrace

/-- Constant-time callee leakage assumptions threaded alongside `CallsOk` when `lopt = some`. -/
private abbrev LeakAssm (lc : LockCtx) (lopt : Option LeakFn) (sites : List (String × Sig)) :
    Prop :=
  match lopt with
  | none => True
  | some fnLeak =>
    CtRefines lc.scope ∧
      ∀ sym sig,
        (sym, sig) ∈ sites →
          ∀ own inst,
            lc.scope.labels (.fn sym) = some own →
              ∀ (o₁ o₂ : Oracle) (args₁ args₂ : List Val) (w₁ w₂ : World) (r₁ r₂ : CallResult)
                (tr₁ tr₂ : LeakTrace),
                OraclesAgree lc.scope.labels o₁ o₂ →
                  publicTrace lc.scope.labels w₁ = publicTrace lc.scope.labels w₂ →
                  PublicAgree (own.at inst).params args₁ args₂ →
                  ShapeAgree (own.at inst).slices args₁ args₂ →
                  Each (PassedFits · · lc.width) sig.params args₁ →
                  Each (PassedFits · · lc.width) sig.params args₂ →
                  lc.env o₁ sym args₁ w₁ = some r₁ →
                  lc.env o₂ sym args₂ w₂ = some r₂ →
                  fnLeak o₁ sym args₁ w₁ = some tr₁ → fnLeak o₂ sym args₂ w₂ = some tr₂ → tr₁ = tr₂

/-- Restricts `LeakAssm` along any subset of call sites. -/
private theorem LeakAssm.sub {lc : LockCtx} {lopt : Option LeakFn} {a b : List (String × Sig)}
    (sub : ∀ x ∈ a, x ∈ b) (h : LeakAssm lc lopt b) : LeakAssm lc lopt a := by
  cases lopt with
  | none => trivial
  | some _ => exact ⟨h.1, fun s g m => h.2 s g (sub _ m)⟩

/-- Effective fixed-length mode, discarding `le.mode` in constant-time mode and keeping it
otherwise. -/
private abbrev LockEnv.forOpt (le : LockEnv) (lopt : Option LeakFn) : LockEnv :=
  { cells := le.cells, mode := if lopt.isSome then none else le.mode, out := le.out }

/-- Runs `ctCheck` when `lopt = some _` and `checkMode` when `lopt = none`. -/
private abbrev LockEnv.check (scope : Scope) (le : LockEnv) (lopt : Option LeakFn) (e : Exp) :
    Result Out :=
  match lopt with
  | none => (le.checkEnv scope false).check e
  | some _ => ctCheck scope le.cells false e

/-- Runs `ctCheckArms` when `lopt = some _` and `checkArmsMode` when `lopt = none`. -/
private abbrev LockEnv.checkArms (scope : Scope) (le : LockEnv) (lopt : Option LeakFn)
    (arms : ExpList) : Result Out :=
  match lopt with
  | none => (le.checkEnv scope false).checkArms arms
  | some _ => ctCheckArms scope le.cells false arms

/-- `forOpt` commutes with `LockEnv.push`. -/
private theorem LockEnv.forOpt_push (le : LockEnv) (lopt : Option LeakFn) (c : Cell) (b : Bool) :
    (le.push c b).forOpt lopt = (le.forOpt lopt).push c b := by cases lopt <;> rfl

/-- Popping the top cell commutes with `LockEnv.forOpt`. -/
private theorem LockMode.popOpt {scope : Scope} {lopt : Option LeakFn} {le : LockEnv} {c : Cell}
    {b : Bool} :
    ∀ {op : Pair Outcome},
      LockMode scope ((le.push c b).forOpt lopt) op →
        LockMode scope (le.forOpt lopt) op.popOut := by
  intro _ l
  rw [LockEnv.forOpt_push] at l
  exact l.pop

/-- A succeeding `le.check lc.scope lopt e` always implies `checkMode` on `le.forOpt lopt`. -/
private theorem LockEnv.toCheckMode {lc : LockCtx} {lopt : Option LeakFn} {le : LockEnv} {e : Exp}
    (leakAssm : LeakAssm lc lopt (Lower.callSites e)) (h : le.check lc.scope lopt e = .ok le.out) :
    ((le.forOpt lopt).checkEnv lc.scope false).check e = .ok le.out := by
  cases lopt with
  | none => exact h
  | some _ => exact leakAssm.1.impliesCheck h

/-- Optional leakage-equality conclusion paired with `LockMode` in the `Lock × Leakage` product. -/
private abbrev LeakEq (lc : LockCtx) (lopt : Option LeakFn) (e : Exp) (sp : Pair State) : Prop :=
  match lopt with
  | none => True
  | some fnLeak =>
    ∀ {tr₁ tr₂ : LeakTrace},
      e.leak ⟨lc.ctx₁, lc.scope.labels, fnLeak lc.oracle₁⟩ sp.left = some tr₁ →
        e.leak ⟨lc.ctx₂, lc.scope.labels, fnLeak lc.oracle₂⟩ sp.right = some tr₂ → tr₁ = tr₂

/-- Combined `LockMode × LeakEq` postcondition passed to `Exp.eval_relHoare`. -/
private abbrev LockPost (lc : LockCtx) (lopt : Option LeakFn) (e : Exp) (sp : Pair State)
    (op : Pair Outcome) : Prop :=
  ∀ le : LockEnv,
    le.check lc.scope lopt e = .ok le.out →
      RelMode ((le.forOpt lopt).modeEnv lc.scope) sp.left sp.right →
      VisitsPair lc e sp →
      CallsOk lc.scope lc.env lc.width (Lower.callSites e) →
      LeakAssm lc lopt (Lower.callSites e) →
      LockMode lc.scope (le.forOpt lopt) op ∧ LeakEq lc lopt e sp

/-- Plain `LockMode` postcondition without leakage obligations. -/
private abbrev LockOnlyPost (lc : LockCtx) (e : Exp) (sp : Pair State) (op : Pair Outcome) : Prop :=
  ∀ le : LockEnv,
    (le.checkEnv lc.scope false).check e = .ok le.out →
      RelMode (le.modeEnv lc.scope) sp.left sp.right →
      VisitsPair lc e sp →
      CallsOk lc.scope lc.env lc.width (Lower.callSites e) → LockMode lc.scope le op

/-- A guarded refusal succeeds only when the guard is false and the inner result succeeds. -/
private theorem guard_ok {α : Type} {cond : Bool} {msg : String} {x : Result α} {a : α}
    (h : (if cond then refuse msg else x) = .ok a) : cond = false ∧ x = .ok a := by
  cases hc : cond <;> simp [hc, refuse] at h
  exact ⟨rfl, h⟩

/-- Lifts equality across `Option.map` on leakage traces. -/
private theorem map_leak_eq {f : LeakTrace → LeakTrace} {o₁ o₂ : Option LeakTrace}
    {tr₁ tr₂ : LeakTrace} (h₁ : o₁.map f = some tr₁) (h₂ : o₂.map f = some tr₂)
    (heq : ∀ a₁ a₂, o₁ = some a₁ → o₂ = some a₂ → a₁ = a₂) : tr₁ = tr₂ := by
  obtain ⟨a₁, ha₁, rfl⟩ := Option.map_eq_some_iff.mp h₁
  obtain ⟨a₂, ha₂, rfl⟩ := Option.map_eq_some_iff.mp h₂
  exact congrArg f (heq a₁ a₂ ha₁ ha₂)

/-- Shared relational context, optional constant-time leakage model, and lock environment. This is
data. -/
private structure LockCfg where
  /-- two-run execution context -/
  lc : LockCtx
  /-- optional constant-time callee leakage model -/
  lopt : Option LeakFn
  /-- active lock environment -/
  le : LockEnv

/-- Two-run evaluation site pairing starting stores and resulting outcomes. This is data. -/
private structure EvalPair where
  /-- starting stores -/
  sp : Pair State
  /-- resulting outcomes -/
  op : Pair Outcome

/-- Core relational evaluation hypotheses shared across expression locking helpers. This is
proof-only evidence. -/
private structure LockHyp (cfg : LockCfg) (e : Exp) (ep : EvalPair) : Prop where
  /-- starting stores satisfy the relational mode invariant -/
  rel : RelMode ((cfg.le.forOpt cfg.lopt).modeEnv cfg.lc.scope) ep.sp.left ep.sp.right
  /-- both runs visit only well-typed subterms -/
  vis : VisitsPair cfg.lc e ep.sp
  /-- every call site inside `e` satisfies `CallsOk` -/
  calls : CallsOk cfg.lc.scope cfg.lc.env cfg.lc.width (Lower.callSites e)
  /-- every call site inside `e` satisfies `LeakAssm` -/
  leak : LeakAssm cfg.lc cfg.lopt (Lower.callSites e)
  /-- first run evaluates `e` to `ep.op.left` -/
  ev₁ : e.eval cfg.lc.ctx₁ ep.sp.left = some ep.op.left
  /-- second run evaluates `e` to `ep.op.right` -/
  ev₂ : e.eval cfg.lc.ctx₂ ep.sp.right = some ep.op.right

/-- Extracts a checked arm from `cfg.le.checkArms cfg.lc.scope cfg.lopt s.arms = .ok out`. -/
private theorem checkArms_armAt {cfg : LockCfg} {s : ArmSite} {out : Out}
    (h : cfg.le.checkArms cfg.lc.scope cfg.lopt s.arms = .ok out)
    (hat : s.arms.armAt s.idx = some s.arm)
    (hct : cfg.lopt.isSome = true → CtRefines cfg.lc.scope) :
    ∃ oarm,
      ArmCheckedAt ((cfg.le.forOpt cfg.lopt).checkEnv cfg.lc.scope false) s.arm out oarm ∧
        (cfg.le.withOut oarm).check cfg.lc.scope cfg.lopt s.arm = .ok oarm := by
  rcases cfg with ⟨lc, lopt, le⟩
  rcases s with ⟨arms, k, arm⟩
  induction k generalizing arms out with
  | zero =>
    cases arms with
    | nil => cases hat
    | cons a as =>
      obtain rfl : a = arm := Option.some.inj hat
      cases lopt with
      | none =>
        obtain ⟨o, aok⟩ := checkArmsMode_armAt (s := ⟨.cons a as, 0, a⟩) h rfl
        exact ⟨o, aok, aok.armOk⟩
      | some
        _ =>
        obtain ⟨o, ho, hrest⟩ := bind_eq_ok (by simpa only [LockEnv.checkArms, ctCheckArms] using h)
        obtain ⟨os, _, hout⟩ := bind_eq_ok hrest
        cases hout
        exact
          ⟨o,
            ⟨(hct rfl).impliesCheck ho, fun _ _ hv =>
              ValAgree.mono (LabelTree.le_join_left o.tree os.tree) hv, fun e => by simp [e]⟩,
            ho⟩
  | succ k ih =>
    cases arms with
    | nil => cases hat
    | cons a as =>
      cases lopt with
      | none =>
        obtain ⟨o, aok⟩ := checkArmsMode_armAt (s := ⟨.cons a as, k + 1, arm⟩) h hat
        exact ⟨o, aok, aok.armOk⟩
      | some
        fnLeak =>
        obtain ⟨o, ho, hrest⟩ := bind_eq_ok (by simpa only [LockEnv.checkArms, ctCheckArms] using h)
        obtain ⟨os, hos, hout⟩ := bind_eq_ok hrest
        obtain ⟨oarm, aok, hctArm⟩ := ih as hat hos
        exact
          ⟨oarm,
            ⟨aok.armOk, fun v₁ v₂ hv => by
              cases hout
              exact ValAgree.mono (LabelTree.le_join_right o.tree os.tree) (aok.agree v₁ v₂ hv),
              fun e => by
              cases hout
              simp [aok.exitImp e]⟩,
            hctArm⟩

/-- `ExpList.leakArm` on an arm selected by `arms.armAt k = some arm` equals `arm.leak`. -/
private theorem armAt_leakArm {lctx : LeakCtx} :
    ∀ {arms : ExpList} {k : Nat} {arm : Exp} {st : State},
      arms.armAt k = some arm → arms.leakArm lctx k st = arm.leak lctx st
  | .nil, _, _, _, h => by cases h
  | .cons _ _, 0, _, _, h => by
    cases h
    rfl
  | .cons _ as, k + 1, _, _, h => armAt_leakArm (arms := as) (k := k) h

/-- When `placeLabel` accepts `pc.place` with public index bit, `Place.leak` emits identical index
observations in two related stores. -/
private theorem Place.leak_eq {env : RelEnv} {sp : Pair State} {pc : PlaceCheck}
    (rel : Rel env sp.left sp.right) (hl : placeLabel env.cells pc.place = .ok pc.label)
    (hidx : pc.label.index = false) :
    pc.place.leak pc.width sp.left = pc.place.leak pc.width sp.right := by
  match hp : pc.place with
  | .var _ | .deref (.var _) => simp [Place.leak, rel.length]
  | .field base _ =>
    rw [hp] at hl
    obtain ⟨lb, hlb, hl⟩ := bind_eq_ok (by simpa only [placeLabel] using hl)
    have hle : lb.index = false := by
      rw [← Except.ok.inj hl] at hidx
      exact hidx
    exact Place.leak_eq (pc := ⟨pc.width, base, lb⟩) rel hlb hle
  | .deref (.field _ _) | .deref (.index _ _) |
    .deref (.deref _) =>
    rw [hp] at hl
    simp [placeLabel, refuse] at hl
  | .index base a =>
    rw [hp] at hl
    obtain ⟨info, ok⟩ := placeLabel_index hl
    have hidx' := ok.indexEq
    rw [hidx] at hidx'
    obtain ⟨hvi, hli⟩ := Bool.or_eq_false_iff.mp hidx'.symm
    have hbase : base.leak pc.width sp.left = base.leak pc.width sp.right := by
      cases base with
      | var _ => simp [Place.leak, rel.length]
      | _ => exact Place.leak_eq (pc := ⟨pc.width, _, info.view⟩) rel ok.viewOk hvi
    simp only [Place.leak, hbase,
      rel.atom_scalar (q := ⟨pc.width, a, info.idxLabel⟩) (ty := .usize) ⟨ok.idxOk, hli⟩]
termination_by sizeOf pc.place
decreasing_by
  all_goals
    simp [hp]
    omega

/-- A run under a secret program counter whose outcome allows no early exit finishes normally. -/
private theorem Ran.normal {re : RanEnv} {st : State} {r : Outcome} (ran : Ran re st r)
    (pc : re.pc = true) (exit : re.out.exit = false) : ∃ v, r.signal = .normal v := by
  cases h : r.signal with
  | normal v => exact ⟨v, rfl⟩
  | _ =>
    have := ran.exit pc (by simp [h, Signal.early])
    simp_all

/-- Two confined runs stay related under `RelMode` when early exit is permitted. -/
private theorem lock_keeps {scope : Scope} {le : LockEnv} {sp : Pair State} {op : Pair Outcome}
    (rel : RelMode (le.modeEnv scope) sp.left sp.right) :
    ConfStep le.cells sp.left op.left.state →
      ConfStep le.cells sp.right op.right.state → le.out.exit = true → LockMode scope le op :=
  fun c₁ c₂ exit => ⟨rel.confined (sp := sp) (sp' := op.states) c₁ c₂, fun e => by simp_all⟩

/-- A `true` lookup via `List.getD` implies the underlying `getElem?` is `some true`. -/
private theorem getElem?_eq_some_true_of_getD {xs : List Bool} {idx : Nat}
    (h : xs.getD idx false = true) : xs[idx]? = some true := by
  simp only [List.getD_eq_getElem?_getD] at h
  cases hx : xs[idx]? <;> simp_all

/-- Two runs of a term that finishes at once lock when their values agree at `l`. -/
private theorem lock_value {scope : Scope} {le : LockEnv} {l : LabelTree} {sp : Pair State}
    (rel : RelMode (le.modeEnv scope) sp.left sp.right) :
    ∀ {vp : Pair Val},
      ValAgree l vp.left vp.right →
        LockMode scope (le.withOut (.at false l false))
          ⟨.value vp.left sp.left.tick, .value vp.right sp.right.tick⟩ :=
  fun same =>
  ⟨rel.tick, fun _ => by simpa [Out.at, LabelTree.raise_false, Agree, Outcome.value] using same⟩

/-! ## Leaf terms -/

/-- Binary, checked, and unary arithmetic expressions lock. -/
private theorem arith_lock {lc : LockCtx} {e : Exp} (arith : ArithExp e) :
    RelIH lc.ctx₁ lc.ctx₂ (LockOnlyPost lc) e := by
  intro st₁ st₂ r₁ r₂ ev₁ ev₂ le h rel _ _
  cases arith with
  | bin op ty a b
  | checked op ty a b =>
    simp only [Exp.eval] at ev₁ ev₂
    obtain ⟨la, ha, h'⟩ := bind_eq_ok (by simpa only [CheckEnv.check, checkMode] using h)
    obtain ⟨lb, hb, h'⟩ := bind_eq_ok h'
    rw [le.eq_withOut (Except.ok.inj h').symm]
    split at ev₁ <;> try cases ev₁
    split at ev₂ <;> try cases ev₂
    obtain ⟨v₁, _, rfl⟩ := Option.map_eq_some_iff.mp ev₁
    obtain ⟨v₂, _, rfl⟩ := Option.map_eq_some_iff.mp ev₂
    refine lock_value (sp := ⟨st₁, st₂⟩) (vp := ⟨v₁, v₂⟩) rel fun e => ?_
    obtain ⟨h1, h2⟩ := Bool.or_eq_false_iff.mp e
    have sa := rel.rel.atom_scalar (q := ⟨lc.width, a, la⟩) (ty := ty) ⟨ha, h1⟩
    have sb := rel.rel.atom_scalar (q := ⟨lc.width, b, lb⟩) (ty := ty) ⟨hb, h2⟩
    simp_all
  | un op ty a =>
    simp only [Exp.eval] at ev₁ ev₂
    obtain ⟨la, ha, h'⟩ := bind_eq_ok (by simpa only [CheckEnv.check, checkMode] using h)
    rw [le.eq_withOut (Except.ok.inj h').symm]
    split at ev₁ <;> try cases ev₁
    split at ev₂ <;> try cases ev₂
    obtain ⟨v₁, _, rfl⟩ := Option.map_eq_some_iff.mp ev₁
    obtain ⟨v₂, _, rfl⟩ := Option.map_eq_some_iff.mp ev₂
    refine lock_value (sp := ⟨st₁, st₂⟩) (vp := ⟨v₁, v₂⟩) rel fun e => ?_
    have sa := rel.rel.atom_scalar (q := ⟨lc.width, a, la⟩) (ty := ty) ⟨ha, e⟩
    simp_all

/-- Reading a checked place locks. -/
private theorem read_lock {lc : LockCtx} {p : Place} :
    RelIH lc.ctx₁ lc.ctx₂ (LockOnlyPost lc) (.read p) := by
  intro st₁ st₂ r₁ r₂ ev₁ ev₂ le h rel _ _
  obtain ⟨l, hl, h⟩ := bind_eq_ok (by simpa only [CheckEnv.check, checkMode] using h)
  rw [le.eq_withOut (Except.ok.inj h).symm]
  dsimp only [Exp.eval] at ev₁ ev₂
  split at ev₁ <;> try cases ev₁
  rename_i path₁ hp₁
  split at ev₂ <;> try cases ev₂
  rename_i path₂ hp₂
  obtain ⟨v₁, hv₁, rfl⟩ := Option.map_eq_some_iff.mp ev₁
  obtain ⟨v₂, hv₂, rfl⟩ := Option.map_eq_some_iff.mp ev₂
  refine lock_value (sp := ⟨st₁, st₂⟩) (vp := ⟨v₁, v₂⟩) rel ?_
  cases hi : l.index
  · cases nas : l.tree.allSecret
    · rw [LabelTree.raise_false]
      obtain rfl : path₁ = path₂ :=
        Option.some.inj
          (hp₁.symm.trans ((rel.rel.resolve_eq (pc := ⟨lc.width, p, l⟩) ⟨hl, nas, hi⟩).trans hp₂))
      exact
        rel.rel.get_agree (sp := ⟨st₁, st₂⟩) (pt := ⟨path₁, l.tree⟩) (vp := ⟨v₁, v₂⟩)
          (rel.rel.holds₂.resolve (q := ⟨lc.width, p, l, path₁⟩) ⟨hl, hp₂⟩) ⟨hv₁, hv₂⟩
    · exact ValAgree.of_allSecret (LabelTree.allSecret_raise_tree _ _ nas)
  · exact ValAgree.of_allSecret (LabelTree.allSecret_raise _ rfl)

/-- Length outcome produced by `.len` on a looked-up value `v` in store `st`. -/
private abbrev lenOfVal (st : State) : Option Val → Option Outcome
  | some (.slice _ _ len) => some (Outcome.value (.usize len) st.tick)
  | some (.agg elems) => some (Outcome.value (.usize elems.length) st.tick)
  | _ => none

/-- Unpacks evaluating `.len` on a variable place `idx` to its cell lookup. -/
private theorem eval_len_var {ctx : Ctx} {st : State} {idx : Nat} {r : Outcome}
    (lt : idx < st.cells.length) (ev : (Exp.len (.var idx)).eval ctx st = some r) :
    ∃ v, st.cells[idx]? = some v ∧ lenOfVal st (some v) = some r := by
  simp only [Exp.eval, Place.resolve, lt, ite_true, get_var lt] at ev
  cases hw : st.cells[idx]? with
  | none => simp [hw] at ev
  | some v => exact ⟨v, rfl, by rwa [hw] at ev⟩

/-- Site data shared by length-query locking helpers. This is data. -/
private structure LenSite where
  /-- two-run execution context -/
  lc : LockCtx
  /-- active lock environment -/
  le : LockEnv
  /-- starting stores and resulting outcomes -/
  ep : EvalPair
  /-- queried place -/
  place : Place
  /-- output secrecy bit -/
  secret : Bool

/-- Reading the length of a reference or slice variable always gives equal lengths. -/
private theorem len_ref_var_lock {s : LenSite}
    (rel : RelMode (s.le.modeEnv s.lc.scope) s.ep.sp.left s.ep.sp.right)
    (ev₁ : (Exp.len s.place).eval s.lc.ctx₁ s.ep.sp.left = some s.ep.op.left)
    (ev₂ : (Exp.len s.place).eval s.lc.ctx₂ s.ep.sp.right = some s.ep.op.right)
    (refVar : isRefVar s.le.cells s.place = true) :
    LockMode s.lc.scope (s.le.withOut (Out.at false (.leaf s.secret) false)) s.ep.op := by
  cases hp : s.place <;> rw [hp] at refVar ev₁ ev₂ <;> try simp [isRefVar] at refVar
  rename_i idx
  rcases hc : s.le.cells[idx]? with _ | cell <;> rw [hc] at refVar <;> try cases refVar
  have lt := (List.getElem?_eq_some_iff.mp hc).1
  obtain ⟨w₁, hw₁, e₁⟩ := eval_len_var (Nat.lt_of_lt_of_eq lt rel.rel.holds₁.length.symm) ev₁
  obtain ⟨w₂, hw₂, e₂⟩ := eval_len_var (Nat.lt_of_lt_of_eq lt rel.rel.holds₂.length.symm) ev₂
  obtain ⟨t₁, rt₁⟩ := (rel.rel.holds₁.cell idx cell w₁ hc hw₁).2 refVar
  obtain ⟨t₂, rt₂⟩ := (rel.rel.holds₂.cell idx cell w₂ hc hw₂).2 refVar
  cases w₁ <;> try simp only [lenOfVal, reduceCtorEq] at e₁ <;> try cases rt₁.points
  rename_i s₁ n₁
  cases w₂ <;> try simp only [lenOfVal, reduceCtorEq] at e₂ <;> try cases rt₂.points
  rename_i s₂ n₂
  rw [Pair.ext_eq (Option.some.inj e₁).symm (Option.some.inj e₂).symm,
    rel.rel.sliceLen idx t₁.path t₂.path s₁ s₂ n₁ n₂ hw₁ hw₂]
  exact lock_value (vp := ⟨_, _⟩) rel (fun _ => rfl)

/-- Premises for `len_view_lock`. This is proof-only evidence. -/
private structure LenViewOk (s : LenSite) (l : PlaceLabel) : Prop where
  /-- first run evaluates `.len s.place` -/
  ev₁ : (Exp.len s.place).eval s.lc.ctx₁ s.ep.sp.left = some s.ep.op.left
  /-- second run evaluates `.len s.place` -/
  ev₂ : (Exp.len s.place).eval s.lc.ctx₂ s.ep.sp.right = some s.ep.op.right
  /-- `viewPlace` checks `s.place` to `l` -/
  viewOk : viewPlace s.le.cells s.place = .ok l
  /-- a public output bit implies public label and index -/
  pub : s.secret = false → (l.tree.isSecret || l.index) = false

/-- Reading the length of a place accepted by `viewPlace` locks at any secrecy bit at least as
secret as the place's label and index. -/
private theorem len_view_lock {s : LenSite} {l : PlaceLabel}
    (rel : RelMode (s.le.modeEnv s.lc.scope) s.ep.sp.left s.ep.sp.right) (ok : LenViewOk s l) :
    LockMode s.lc.scope (s.le.withOut (Out.at false (.leaf s.secret) false)) s.ep.op := by
  have ev₁ := ok.ev₁
  have ev₂ := ok.ev₂
  dsimp only [Exp.eval] at ev₁ ev₂
  split at ev₁ <;> try simp only [reduceCtorEq] at ev₁
  rename_i path₁ hp₁
  split at ev₂ <;> try simp only [reduceCtorEq] at ev₂
  rename_i path₂ hp₂
  by_cases e : (l.tree.isSecret || l.index) = false
  · obtain ⟨e1, e2⟩ := Bool.or_eq_false_iff.mp e
    have view :=
      rel.rel.view_eq (width := s.lc.width) ok.viewOk (LabelTree.not_allSecret_of_not_isSecret e1)
        e2
    have same := view.2 e1 _ hp₁
    obtain rfl : path₁ = path₂ := Option.some.inj (hp₁.symm.trans (view.1.trans hp₂))
    rw [same] at ev₁
    split at ev₂ <;> simp only [*, reduceCtorEq, Option.some.injEq] at ev₁ ev₂
    all_goals
      rw [Pair.ext_eq ev₁.symm ev₂.symm]
      exact lock_value (le := s.le.withOut _) (vp := ⟨_, _⟩) rel (fun _ => rfl)
  · repeat' split at ev₁ <;> try simp only [reduceCtorEq] at ev₁
    all_goals repeat' split at ev₂ <;> try simp only [reduceCtorEq] at ev₂
    all_goals
      rw [Pair.ext_eq (Option.some.inj ev₁).symm (Option.some.inj ev₂).symm]
      exact lock_value (le := s.le.withOut _) (vp := ⟨_, _⟩) rel (fun e' => absurd (ok.pub e') e)

/-- Premises for `len_agg_lock`. This is proof-only evidence. -/
private structure LenAggOk (s : LenSite) (lens : List Bool) (idx : Nat) (cell : Cell)
    (vp : Pair Val) : Prop where
  /-- cell lookup in `s.le.cells` -/
  cellAt : s.le.cells[idx]? = some cell
  /-- fixed-length tracking bit is `true` -/
  fixed : lens[idx]? = some true
  /-- cell is not a reference cell -/
  noRef : cell.ref = false
  /-- first store cell lookup -/
  val₁ : s.ep.sp.left.cells[idx]? = some vp.left
  /-- second store cell lookup -/
  val₂ : s.ep.sp.right.cells[idx]? = some vp.right
  /-- first run's length outcome from `vp.left` -/
  ev₁ : lenOfVal s.ep.sp.left (some vp.left) = some s.ep.op.left
  /-- second run's length outcome from `vp.right` -/
  ev₂ : lenOfVal s.ep.sp.right (some vp.right) = some s.ep.op.right

/-- Reading the length of a fixed-length non-reference aggregate cell locks publicly. -/
private theorem len_agg_lock {s : LenSite} {lens : List Bool} {idx : Nat} {cell : Cell}
    (rel : RelMode (s.le.modeEnv s.lc.scope) s.ep.sp.left s.ep.sp.right)
    (ok : s.le.mode = some lens ∧ ∃ vp, LenAggOk s lens idx cell vp) :
    LockMode s.lc.scope (s.le.withOut (Out.at false (.leaf s.secret) false)) s.ep.op := by
  obtain ⟨hm, vp, aok⟩ := ok
  have relL := rel.toLens hm
  have wf₁ := (relL.1.holds₁.cell idx cell vp.left aok.cellAt aok.val₁).1 aok.noRef
  have wf₂ := (relL.1.holds₂.cell idx cell vp.right aok.cellAt aok.val₂).1 aok.noRef
  have ev₁ := aok.ev₁
  have ev₂ := aok.ev₂
  have v₁ := aok.val₁
  have v₂ := aok.val₂
  cases h1 : vp.left <;> rw [h1] at ev₁ wf₁ v₁ <;> try simp only [lenOfVal, reduceCtorEq] at ev₁
  · cases h2 : vp.right <;> rw [h2] at ev₂ wf₂ v₂ <;> try simp only [lenOfVal, reduceCtorEq] at ev₂
    · simp only [Option.some.injEq] at ev₁ ev₂
      rw [Pair.ext_eq ev₁.symm ev₂.symm,
        relL.2.arrLen idx cell _ _ aok.cellAt aok.fixed aok.noRef v₁ v₂]
      exact lock_value (vp := ⟨_, _⟩) rel (fun _ => rfl)
    · cases wf₂
  · cases wf₁

/-- Premises for `len_fixed_lock`. This is proof-only evidence. -/
private structure LenFixedOk (s : LenSite) (lens : List Bool) (l : PlaceLabel) : Prop where
  /-- fixed-length mode is active with `lens` -/
  modeEq : s.le.mode = some lens
  /-- first run evaluates `.len s.place` -/
  ev₁ : (Exp.len s.place).eval s.lc.ctx₁ s.ep.sp.left = some s.ep.op.left
  /-- second run evaluates `.len s.place` -/
  ev₂ : (Exp.len s.place).eval s.lc.ctx₂ s.ep.sp.right = some s.ep.op.right
  /-- `viewPlace` accepts `s.place` -/
  viewOk : viewPlace s.le.cells s.place = .ok l
  /-- `s.place` has a tracked fixed length -/
  fixed : placeFixedLen s.le.cells lens s.place = true
  /-- `s.place` is not a reference variable -/
  notRef : isRefVar s.le.cells s.place ≠ true

/-- Reading the length of a place tracked by `placeFixedLen` under fixed-length mode locks
publicly. -/
private theorem len_fixed_lock {s : LenSite} {lens : List Bool} {l : PlaceLabel}
    (rel : RelMode (s.le.modeEnv s.lc.scope) s.ep.sp.left s.ep.sp.right)
    (ok : LenFixedOk s lens l) :
    LockMode s.lc.scope (s.le.withOut (Out.at false (.leaf s.secret) false)) s.ep.op := by
  have relL := rel.toLens ok.modeEq
  have ev₁ := ok.ev₁
  have ev₂ := ok.ev₂
  have fixed := ok.fixed
  have hl := ok.viewOk
  have notRef := ok.notRef
  cases hp : s.place with
  | var idx =>
    rw [hp] at ev₁ ev₂ fixed hl notRef
    rcases hc : s.le.cells[idx]? with _ | cell
    · simp [viewPlace, viewLabel, hc, refuse] at hl
    have lt := (List.getElem?_eq_some_iff.mp hc).1
    obtain ⟨w₁, hw₁, e₁⟩ := eval_len_var (Nat.lt_of_lt_of_eq lt relL.1.holds₁.length.symm) ev₁
    obtain ⟨w₂, hw₂, e₂⟩ := eval_len_var (Nat.lt_of_lt_of_eq lt relL.1.holds₂.length.symm) ev₂
    exact
      len_agg_lock (s := s) rel
        ⟨ok.modeEq, ⟨w₁, w₂⟩,
          ⟨hc, getElem?_eq_some_true_of_getD (by simpa [placeFixedLen] using fixed), by
            cases hr : cell.ref <;> simp_all [isRefVar], hw₁, hw₂, e₁, e₂⟩⟩
  | deref inner =>
    cases inner with
    | var idx =>
      rw [hp] at ev₁ ev₂ fixed
      dsimp only [Exp.eval] at ev₁ ev₂
      simp only [placeFixedLen] at fixed
      rcases hc : s.le.cells[idx]? with _ | cell <;> rw [hc] at fixed <;> try cases fixed
      obtain ⟨hcr, hfl⟩ := Bool.and_eq_true _ _ |>.mp fixed
      have hlen := getElem?_eq_some_true_of_getD hfl
      have lt := (List.getElem?_eq_some_iff.mp hc).1
      have lt₁ := Nat.lt_of_lt_of_eq lt relL.1.holds₁.length.symm
      have lt₂ := Nat.lt_of_lt_of_eq lt relL.1.holds₂.length.symm
      simp only [Place.resolve, lt₁, lt₂, ite_true, get_var lt₁, get_var lt₂] at ev₁ ev₂
      rcases hw₁ : s.ep.sp.left.cells[idx]? with _ | v₁ <;> rw [hw₁] at ev₁ <;> try cases ev₁
      cases v₁ <;> try cases ev₁
      rename_i p₁
      rcases hw₂ : s.ep.sp.right.cells[idx]? with _ | v₂ <;> rw [hw₂] at ev₂ <;> try cases ev₂
      cases v₂ <;> try cases ev₂
      rename_i p₂
      obtain rfl : p₁ = p₂ := relL.2.refLen idx cell p₁ p₂ hc hlen hcr hw₁ hw₂
      obtain ⟨plt, psel, ptgt⟩ := relL.2.refTarget idx cell p₁ hc hlen hcr (.inl hw₁)
      obtain ⟨_, rt⟩ := (relL.1.holds₁.cell idx cell _ hc hw₁).2 hcr
      have tcell := rt.cell
      rw [← Option.some.inj rt.points] at tcell
      dsimp only at ev₁ ev₂
      rw [get_eq (Nat.lt_of_lt_of_eq plt relL.1.holds₁.length.symm), relL.1.holds₁.length,
        psel] at ev₁
      rw [get_eq (Nat.lt_of_lt_of_eq plt relL.1.holds₂.length.symm), relL.1.holds₂.length,
        psel] at ev₂
      dsimp only [Option.bind, Val.get] at ev₁ ev₂
      rcases hg₁ : s.ep.sp.left.cells[s.le.cells.length - 1 - p₁.root]? with _ | g₁ <;>
        simp only [hg₁] at ev₁ <;>
        try cases ev₁
      rcases hg₂ : s.ep.sp.right.cells[s.le.cells.length - 1 - p₁.root]? with _ | g₂ <;>
        simp only [hg₂] at ev₂ <;>
        try cases ev₂
      exact
        len_agg_lock (s := s) rel ⟨ok.modeEq, ⟨g₁, g₂⟩, ⟨tcell, ptgt, rt.noRef, hg₁, hg₂, ev₁, ev₂⟩⟩
    | _ => simp [hp, placeFixedLen] at fixed
  | _ => simp [hp, placeFixedLen] at fixed

/-- Length queries `.len p` lock in both plain and fixed-length modes. -/
private theorem len_lock {lc : LockCtx} {p : Place} :
    RelIH lc.ctx₁ lc.ctx₂ (LockOnlyPost lc) (.len p) := by
  intro st₁ st₂ r₁ r₂ ev₁ ev₂ le h rel _ _
  obtain ⟨b, hb, h⟩ := bind_eq_ok (by simpa only [CheckEnv.check, checkMode] using h)
  rw [le.eq_withOut (Except.ok.inj h).symm]
  by_cases refVar : isRefVar le.cells p = true
  · exact len_ref_var_lock (s := ⟨lc, le, ⟨⟨st₁, st₂⟩, ⟨r₁, r₂⟩⟩, p, b⟩) rel ev₁ ev₂ refVar
  cases hmode : le.mode with
  | none =>
    obtain ⟨l, hl, hb⟩ := bind_eq_ok (by simpa only [hmode, lenLabelMode, lenLabel] using hb)
    cases hb
    exact
      len_view_lock (s := ⟨lc, le, ⟨⟨st₁, st₂⟩, ⟨r₁, r₂⟩⟩, p, _⟩) rel
        ⟨ev₁, ev₂, hl, fun e' => by cases h1 : l.tree.isSecret <;> cases h2 : l.index <;> simp_all⟩
  | some
    lens =>
    obtain ⟨l, hl, hb⟩ := bind_eq_ok (by simpa only [hmode, lenLabelMode, lenLabelLens] using hb)
    cases hb
    by_cases fixed : placeFixedLen le.cells lens p = true
    · exact
        len_fixed_lock (s := ⟨lc, le, ⟨⟨st₁, st₂⟩, ⟨r₁, r₂⟩⟩, p, _⟩) rel
          ⟨hmode, ev₁, ev₂, hl, fixed, refVar⟩
    · exact
        len_view_lock (s := ⟨lc, le, ⟨⟨st₁, st₂⟩, ⟨r₁, r₂⟩⟩, p, _⟩) rel
          ⟨ev₁, ev₂, hl, fun e' => by
            cases h1 : l.tree.isSecret <;> cases h2 : l.index <;> simp_all⟩

/-- `List.mapM` over `Option` depends only on the values of the mapped function on list
elements. -/
private theorem mapM_congr {α β : Type} {f g : α → Option β} :
    ∀ {xs : List α}, (∀ x ∈ xs, f x = g x) → xs.mapM f = xs.mapM g
  | [], _ => rfl
  | x :: _, h => by
    simp only [List.mapM_cons, h x (by simp),
      mapM_congr fun y hy => h y (List.mem_cons_of_mem _ hy)]

/-- Pointwise evaluation of a checked atom list in two related stores satisfies `ValAgreeList`. -/
private theorem mapM_atom_agree {env : RelEnv} {width : Width} {sp : Pair State}
    (rel : Rel env sp.left sp.right) :
    ∀ {xs : List Atom} {ts : List LabelTree} {ep : Pair (List Val)},
      xs.mapM (atomLabel env.cells) = .ok ts →
        xs.mapM (Atom.eval width sp.left.cells) = some ep.left →
        xs.mapM (Atom.eval width sp.right.cells) = some ep.right → ValAgreeList ts ep.left ep.right
  | [], ts, ⟨es₁, es₂⟩, hts, he₁, he₂ => by
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hts he₁ he₂
    subst hts he₁ he₂
    rfl
  | a :: _, _, ⟨_, _⟩, hts, he₁, he₂ => by
    simp only [List.mapM_cons] at hts he₁ he₂
    obtain ⟨t, ht, hts⟩ := bind_eq_ok hts
    obtain ⟨ts', hts', hdone⟩ := bind_eq_ok hts
    cases hdone
    obtain ⟨e₁, ha₁, he₁⟩ := Option.bind_eq_some_iff.mp he₁
    obtain ⟨es₁', hes₁, he₁⟩ := Option.bind_eq_some_iff.mp he₁
    obtain ⟨e₂, ha₂, he₂⟩ := Option.bind_eq_some_iff.mp he₂
    obtain ⟨es₂', hes₂, he₂⟩ := Option.bind_eq_some_iff.mp he₂
    cases he₁
    cases he₂
    exact
      ⟨rel.atom_agree (q := ⟨width, a, t⟩) ht ha₁ ha₂,
        mapM_atom_agree rel (ep := ⟨es₁', es₂'⟩) hts' hes₁ hes₂⟩

/-- Aggregate constructors `.mk ty args` lock. -/
private theorem mk_lock {lc : LockCtx} {ty : Ty} {args : List Atom} :
    RelIH lc.ctx₁ lc.ctx₂ (LockOnlyPost lc) (.mk ty args) := by
  intro st₁ st₂ r₁ r₂ ev₁ ev₂ le h rel _ _
  obtain ⟨ls, hls, h⟩ := bind_eq_ok (by simpa only [CheckEnv.check, checkMode] using h)
  rw [le.eq_withOut (Except.ok.inj h).symm]
  obtain ⟨vs₁, hv₁, rfl⟩ := Option.map_eq_some_iff.mp ev₁
  obtain ⟨vs₂, hv₂, rfl⟩ := Option.map_eq_some_iff.mp ev₂
  cases ty with
  | struct _ _ =>
    exact
      lock_value (sp := ⟨st₁, st₂⟩) (vp := ⟨.agg vs₁, .agg vs₂⟩) rel
        (fun _ => mapM_atom_agree rel.rel (sp := ⟨st₁, st₂⟩) (ep := ⟨vs₁, vs₂⟩) hls hv₁ hv₂)
  | _ =>
    refine lock_value (sp := ⟨st₁, st₂⟩) (vp := ⟨.agg vs₁, .agg vs₂⟩) rel fun e => ?_
    have hcongr :
      args.mapM (Atom.eval lc.width st₁.cells) = args.mapM (Atom.eval lc.width st₂.cells) :=
      mapM_congr fun a ha => by
        obtain ⟨l, hl, ha⟩ := mapM_mem hls a ha
        exact rel.rel.atom_eq (q := ⟨lc.width, a, l⟩) ⟨ha, by cases hsec : l.isSecret <;> simp_all⟩
    rw [Option.some.inj (hv₁.symm.trans (hcongr.trans hv₂))]

/-- Constant-leakage leaf expressions emit `[]` when `Exp.leak` succeeds. -/
private theorem const_leaf_leak_nil {lctx : LeakCtx} {e : Exp} {st : State} {tr : LeakTrace}
    (he :
      match e with
      | .atom _ | .checked .. | .un .. | .mk .. | .ctor .. | .brk | .cont | .ret _ => True
      | _ => False)
    (lk : e.leak lctx st = some tr) : tr = [] := by
  cases e <;> try exact he.elim
  all_goals simp only [Exp.leak] at lk
  all_goals repeat' split at lk
  all_goals try cases lk
  all_goals try exact (Option.map_eq_some_iff.mp lk).choose_spec.2.symm
  all_goals rfl

/-- Operands of a binary expression checked by `bin_leak_eq`. This is data. -/
private structure BinSite where
  /-- binary operator -/
  op : BinOp
  /-- operand scalar type -/
  ty : Scalar
  /-- left operand atom -/
  lhs : Atom
  /-- right operand atom -/
  rhs : Atom

/-- Binary expressions accepted by `ctCheck` emit identical leakage traces. -/
private theorem bin_leak_eq {cfg : LockCfg} {sp : Pair State} {s : BinSite}
    (rel : Rel ⟨cfg.lc.scope.labels, cfg.le.cells⟩ sp.left sp.right)
    (hc : ctCheck cfg.lc.scope cfg.le.cells false (.bin s.op s.ty s.lhs s.rhs) = .ok cfg.le.out) :
    LeakEq cfg.lc cfg.lopt (.bin s.op s.ty s.lhs s.rhs) sp := by
  cases hopt : cfg.lopt with
  | none => simp [LeakEq]
  | some fnLeak =>
    intro tr₁ tr₂ lk₁ lk₂
    simp only [Exp.leak] at lk₁ lk₂
    cases hvar : isVarLatencyOp s.op
    · split at lk₁ <;> try cases lk₁
      split at lk₂ <;> try cases lk₂
      obtain ⟨_, _, htr₁⟩ := Option.map_eq_some_iff.mp lk₁
      obtain ⟨_, _, htr₂⟩ := Option.map_eq_some_iff.mp lk₂
      rw [← htr₁, ← htr₂]
      cases hop : s.op <;> rw [hop] at hvar htr₁ htr₂ <;> simp_all [isVarLatencyOp]
    · obtain ⟨la, lb, opPub⟩ :=
        ctCheck_bin_sound ⟨cfg.lc.scope, cfg.le.cells, false, s.op, s.ty, s.lhs, s.rhs⟩ hc hvar
      rw [rel.atom_scalar (q := ⟨cfg.lc.width, s.lhs, la⟩) (ty := s.ty)
          ⟨opPub.lhsOk, opPub.lhsPublic⟩,
        rel.atom_scalar (q := ⟨cfg.lc.width, s.rhs, lb⟩) (ty := s.ty)
          ⟨opPub.rhsOk, opPub.rhsPublic⟩] at lk₁
      cases h1 : s.lhs.evalScalar cfg.lc.width sp.right.cells s.ty <;>
        cases h2 : s.rhs.evalScalar cfg.lc.width sp.right.cells s.ty <;>
        simp only [h1, h2] at lk₁ lk₂ <;>
        try cases lk₁
      obtain ⟨_, _, htr₁⟩ := Option.map_eq_some_iff.mp lk₁
      obtain ⟨_, _, htr₂⟩ := Option.map_eq_some_iff.mp lk₂
      rw [← htr₁, ← htr₂]

/-- Place reads and length queries accepted by `ctCheck` emit identical leakage traces. -/
private theorem place_query_leak_eq {cfg : LockCfg} {sp : Pair State} (p : Place) (isLen : Bool)
    (rel : Rel ⟨cfg.lc.scope.labels, cfg.le.cells⟩ sp.left sp.right)
    (hc :
      ctCheck cfg.lc.scope cfg.le.cells false (if isLen then .len p else .read p) =
        .ok cfg.le.out) :
    LeakEq cfg.lc cfg.lopt (if isLen then .len p else .read p) sp := by
  cases hopt : cfg.lopt with
  | none => simp [LeakEq]
  | some fnLeak =>
    intro tr₁ tr₂ lk₁ lk₂
    have hpeq : p.leak cfg.lc.width sp.left = p.leak cfg.lc.width sp.right := by
      cases isLen <;> simp only [Bool.false_eq_true, ite_false, ite_true, ctCheck] at hc <;>
        · obtain ⟨l, hl, hc⟩ := bind_eq_ok hc
          exact Place.leak_eq (pc := ⟨cfg.lc.width, p, l⟩) rel hl (guard_ok hc).1
    cases isLen <;> simp only [Bool.false_eq_true, ite_false, ite_true, Exp.leak] at lk₁ lk₂ <;>
      · rw [hpeq] at lk₁
        cases hp₁ : p.resolve cfg.lc.width sp.left <;> rw [hp₁] at lk₁ <;> try cases lk₁
        cases hp₂ : p.resolve cfg.lc.width sp.right <;> rw [hp₂] at lk₂ <;> try cases lk₂
        cases hpl : p.leak cfg.lc.width sp.right <;> rw [hpl] at lk₁ lk₂ <;> try cases lk₁
        dsimp only at lk₁ lk₂
        try
          obtain ⟨_, _, htr₁⟩ := Option.map_eq_some_iff.mp lk₁
          obtain ⟨_, _, htr₂⟩ := Option.map_eq_some_iff.mp lk₂
          rw [← htr₁, ← htr₂]
        try
          split at lk₁ <;> simp only [reduceCtorEq, Option.some.injEq] at lk₁
          all_goals split at lk₂ <;> simp only [reduceCtorEq, Option.some.injEq] at lk₂
          all_goals rw [← lk₁, ← lk₂]

/-- Leakage component of `leaf_lock` for all leaf expressions. -/
private theorem leaf_leak_eq {cfg : LockCfg} {sp : Pair State} {e : Exp}
    (rel : Rel ⟨cfg.lc.scope.labels, cfg.le.cells⟩ sp.left sp.right) (hl : IsLeaf e)
    (hc : cfg.le.check cfg.lc.scope cfg.lopt e = .ok cfg.le.out) : LeakEq cfg.lc cfg.lopt e sp := by
  rcases cfg with ⟨lc, lopt, le⟩
  cases lopt with
  | none => trivial
  | some fnLeak =>
    dsimp only [LockEnv.check] at hc
    match e with
    | .atom _ | .checked .. | .un .. | .mk .. | .ctor .. | .brk | .cont |
      .ret _ =>
      intro _ _ lk₁ lk₂
      rw [const_leaf_leak_nil trivial lk₁, const_leaf_leak_nil trivial lk₂]
    | .bin op ty lhs rhs =>
      intro _ _ lk₁ lk₂
      exact bin_leak_eq (cfg := ⟨lc, some fnLeak, le⟩) (s := ⟨op, ty, lhs, rhs⟩) rel hc lk₁ lk₂
    | .read p =>
      intro _ _ lk₁ lk₂
      exact place_query_leak_eq (cfg := ⟨lc, some fnLeak, le⟩) p false rel hc lk₁ lk₂
    | .len p =>
      intro _ _ lk₁ lk₂
      exact place_query_leak_eq (cfg := ⟨lc, some fnLeak, le⟩) p true rel hc lk₁ lk₂
    | .borrow .. | .borrow2 .. | .slice .. => simp [ctCheck, refuse] at hc
    | .call .. | .letIn .. | .assign .. | .seq .. | .ite .. | .matchEnum .. | .switch .. |
      .loop .. => exact hl.elim

/-- `LockMode` component of `leaf_lock`. -/
private theorem leaf_lock_mode {lc : LockCtx} {e : Exp} (hl : IsLeaf e) :
    RelIH lc.ctx₁ lc.ctx₂ (LockOnlyPost lc) e := by
  intro st₁ st₂ r₁ r₂ ev₁ ev₂
  match e with
  | .atom a =>
    intro le h rel _ _
    obtain ⟨l, hl', h⟩ := bind_eq_ok (by simpa only [CheckEnv.check, checkMode] using h)
    rw [le.eq_withOut (Except.ok.inj h).symm]
    obtain ⟨v₁, hv₁, rfl⟩ := Option.map_eq_some_iff.mp ev₁
    obtain ⟨v₂, hv₂, rfl⟩ := Option.map_eq_some_iff.mp ev₂
    exact
      lock_value (sp := ⟨st₁, st₂⟩) (vp := ⟨v₁, v₂⟩) rel
        (rel.rel.atom_agree (q := ⟨lc.width, a, l⟩) hl' hv₁ hv₂)
  | .bin op ty a b => exact arith_lock (.bin op ty a b) ev₁ ev₂
  | .checked op ty a b => exact arith_lock (.checked op ty a b) ev₁ ev₂
  | .un op ty a => exact arith_lock (.un op ty a) ev₁ ev₂
  | .read _ => exact read_lock ev₁ ev₂
  | .len _ => exact len_lock ev₁ ev₂
  | .mk .. => exact mk_lock ev₁ ev₂
  | .ctor _ tag a =>
    intro le h rel _ _
    obtain ⟨l, hl', h⟩ := bind_eq_ok (by simpa only [CheckEnv.check, checkMode] using h)
    rw [le.eq_withOut (Except.ok.inj h).symm]
    obtain ⟨v₁, hv₁, rfl⟩ := Option.map_eq_some_iff.mp ev₁
    obtain ⟨v₂, hv₂, rfl⟩ := Option.map_eq_some_iff.mp ev₂
    refine lock_value (sp := ⟨st₁, st₂⟩) (vp := ⟨.enum tag v₁, .enum tag v₂⟩) rel fun e => ?_
    rw [rel.rel.atom_eq (q := ⟨lc.width, a, l⟩) ⟨hl', e⟩] at hv₁
    simp_all
  | .borrow .. | .borrow2 .. | .slice .. =>
    intro _ h _ _ _
    simp [CheckEnv.check, checkMode, refuse] at h
  | .brk | .cont =>
    intro le h rel _ _
    obtain ⟨-, hout⟩ := checkMode_exit (by simp) h
    rw [le.eq_withOut hout]
    cases ev₁
    cases ev₂
    exact ⟨rel.tick, fun _ => trivial⟩
  | .ret a =>
    intro le h rel _ _
    obtain ⟨l, rok⟩ := checkMode_ret h
    rw [le.eq_withOut rok.outEq]
    obtain ⟨v₁, hv₁, rfl⟩ := Option.map_eq_some_iff.mp ev₁
    obtain ⟨v₂, hv₂, rfl⟩ := Option.map_eq_some_iff.mp ev₂
    exact
      ⟨rel.tick, fun _ =>
        ValAgree.mono (by simpa [LabelTree.raise_false] using rok.flows)
          (rel.rel.atom_agree (q := ⟨lc.width, a, l⟩) rok.atomOk hv₁ hv₂)⟩
  | .call .. | .letIn .. | .assign .. | .seq .. | .ite .. | .matchEnum .. | .switch .. | .loop .. =>
    exact hl.elim

/-- Leaf expression case of `locks` proving both `LockMode` and `LeakEq`. -/
private theorem leaf_lock {lc : LockCtx} {lopt : Option LeakFn} {e : Exp} (hl : IsLeaf e) :
    RelIH lc.ctx₁ lc.ctx₂ (LockPost lc lopt) e := fun ev₁ ev₂ le h rel vis calls leakAssm =>
  ⟨leaf_lock_mode hl ev₁ ev₂ (le.forOpt lopt) (le.toCheckMode leakAssm h) rel vis calls,
    leaf_leak_eq (cfg := ⟨lc, lopt, le⟩) rel.rel hl h⟩

/-! ## Sequential and assignment steps -/

/-- The continuation outcome of a two-step evaluation whose first step yielded `r'`. -/
private abbrev ThenStep (k : Val → State → Option Outcome) (r' r : Outcome) : Prop :=
  (∃ v, r'.signal = .normal v ∧ k v r'.state = some r) ∨ (r'.signal.early = true ∧ r = r')

/-- Unpacks a two-stage evaluation into its first-stage outcome and `ThenStep`. -/
private theorem eval_then {x : Option Outcome} {k : Val → State → Option Outcome} {r : Outcome}
    (ev :
      (match x with
        | some ⟨.normal v, st'⟩ => k v st'
        | some ⟨signal, st'⟩ => some ⟨signal, st'⟩
        | none => none) =
        some r) :
    ∃ r', x = some r' ∧ ThenStep k r' r := by
  split at ev
  · exact ⟨_, rfl, .inl ⟨_, rfl, ev⟩⟩
  · rename_i signal _ _
    cases ev
    exact ⟨_, rfl, .inr ⟨by cases signal <;> simp_all [Signal.early], rfl⟩⟩
  · cases ev

/-- Extracts the continuation call from a `ThenStep` whose first stage ended normally. -/
private theorem ThenStep.normal {k : Val → State → Option Outcome} {x r : Outcome} {v : Val}
    (step : ThenStep k x r) (hs : x.signal = .normal v) : k v x.state = some r := by
  rcases step with ⟨_, hs', hk⟩ | ⟨he, _⟩
  · rw [hs, Signal.normal.injEq] at hs'
    rwa [hs']
  · simp [hs, Signal.early] at he

/-- Two-stage continuation site for `lock_twoStage`. This is data. -/
private structure TwoStageSite where
  /-- label checking scope -/
  scope : Scope
  /-- active lock environment -/
  le : LockEnv
  /-- checked outcome of the first stage -/
  firstOut : Out
  /-- first-stage outcomes -/
  xp : Pair Outcome
  /-- overall outcomes -/
  op : Pair Outcome
  /-- second-stage continuation evaluators -/
  kp : Pair (Val → State → Option Outcome)

/-- Premises for `lock_twoStage`. This is proof-only evidence. -/
private structure TwoStageLockOk (s : TwoStageSite) : Prop where
  /-- first stage locks at `s.firstOut` -/
  first : LockMode s.scope (s.le.withOut s.firstOut) s.xp
  /-- quiet overall outcome forces quiet first stage -/
  hex : s.le.out.exit = false → s.firstOut.exit = false
  /-- first run's second-stage transition -/
  step₁ : ThenStep s.kp.left s.xp.left s.op.left
  /-- second run's second-stage transition -/
  step₂ : ThenStep s.kp.right s.xp.right s.op.right
  /-- first run's second stage is confined when `s.firstOut.exit = true` -/
  conf₁ :
    s.firstOut.exit = true →
      ∀ v,
        s.xp.left.signal = .normal v →
          s.kp.left v s.xp.left.state = some s.op.left →
          ConfStep s.le.cells s.xp.left.state s.op.left.state
  /-- second run's second stage is confined when `s.firstOut.exit = true` -/
  conf₂ :
    s.firstOut.exit = true →
      ∀ v,
        s.xp.right.signal = .normal v →
          s.kp.right v s.xp.right.state = some s.op.right →
          ConfStep s.le.cells s.xp.right.state s.op.right.state
  /-- both-normal continuation locks -/
  onBoth :
    ∀ vp : Pair Val,
      s.xp.left.signal = .normal vp.left →
        s.xp.right.signal = .normal vp.right →
        s.kp.left vp.left s.xp.left.state = some s.op.left →
        s.kp.right vp.right s.xp.right.state = some s.op.right → LockMode s.scope s.le s.op

/-- When either run exits early from the first stage of a two-stage expression, `LockMode`
follows from confinement of any normal counterpart; when both finish normally, `ok.onBoth` runs. -/
private theorem lock_twoStage {s : TwoStageSite} (ok : TwoStageLockOk s) :
    LockMode s.scope s.le s.op := by
  have mustExit {s₁ s₂ : Signal} {v : Val} (he : s₁.early = true) (hn : s₂ = .normal v)
    (hag : s.firstOut.exit = false → s₁.early = s₂.early) : s.firstOut.exit = true := by
    cases h : s.firstOut.exit
    · have h' := hag h
      rw [he, hn] at h'
      cases h'
    · rfl
  rcases ok.step₁ with ⟨v₁, s₁, k₁⟩ | ⟨e₁, hr₁⟩ <;> rcases ok.step₂ with ⟨v₂, s₂, k₂⟩ | ⟨e₂, hr₂⟩
  · exact ok.onBoth ⟨v₁, v₂⟩ s₁ s₂ k₁ k₂
  · have ae := mustExit e₂ s₁ fun h => (ok.first.agree h).early.symm
    exact
      ⟨by
        rw [hr₂]
        exact ok.first.rel.keep₁ (ok.conf₁ ae v₁ s₁ k₁), fun e => by simp [ok.hex e] at ae⟩
  · have ae := mustExit e₁ s₂ fun h => (ok.first.agree h).early
    exact
      ⟨by
        rw [hr₁]
        exact ok.first.rel.keep₂ (ok.conf₂ ae v₂ s₂ k₂), fun e => by simp [ok.hex e] at ae⟩
  · exact
      ⟨by
        rw [hr₁, hr₂]
        exact ok.first.rel, fun e => by
        rw [hr₁, hr₂]
        exact (ok.first.agree (ok.hex e)).of_early e₁⟩

/-- Single-run confinement site for `conf_sub`. This is data. -/
private structure ConfSubSite where
  /-- two-run context supplying scope, width, and environment -/
  lc : LockCtx
  /-- active lock environment -/
  le : LockEnv
  /-- expression being evaluated -/
  exp : Exp
  /-- oracle for the run -/
  oracle : Oracle
  /-- starting store -/
  st : State
  /-- resulting outcome -/
  res : Outcome

/-- Confined run helper for a single subexpression under `pc = true`. -/
private theorem conf_sub {s : ConfSubSite} (envOk : EnvLabelled s.lc.scope.labels s.lc.env)
    (h : (s.le.checkEnv s.lc.scope true).check s.exp = .ok s.le.out) (hh : Holds s.le.cells s.st)
    (ok :
      VisitsTyped ⟨s.lc.width, s.lc.env s.oracle, s.oracle⟩
          (visits ⟨s.lc.width, s.lc.env s.oracle, s.oracle⟩ s.exp s.st) ∧
        s.exp.eval ⟨s.lc.width, s.lc.env s.oracle, s.oracle⟩ s.st = some s.res) :
    ConfStep s.le.cells s.st s.res.state := by
  have ran :=
    runMode (env := s.lc.env) (s :=
      ⟨s.lc.width, s.oracle, s.le.checkEnv s.lc.scope true, s.exp, s.le.out, s.st, s.res⟩) envOk h
      hh ok.2
  exact ⟨ran.keeps rfl, ran.holds, visits_agg ok.1 ok.2⟩

/-- Two-stage leakage site for `twoStage_leak`. This is data. -/
private structure TwoStageLeakSite where
  /-- two-run context -/
  lc : LockCtx
  /-- constant-time callee leakage model -/
  fnLeak : LeakFn
  /-- active lock environment -/
  le : LockEnv
  /-- first-stage expression -/
  first : Exp
  /-- checked outcome of `first` -/
  firstOut : Out
  /-- starting stores -/
  sp : Pair State
  /-- first-stage outcomes -/
  xp : Pair Outcome
  /-- overall leakage traces -/
  tr₁ : LeakTrace
  /-- second run's overall leakage trace -/
  tr₂ : LeakTrace
  /-- second-stage leakage continuations -/
  kp : Pair (Val → State → LeakTrace → Option LeakTrace)

/-- Premises for `twoStage_leak`. This is proof-only evidence. -/
private structure TwoStageLeakOk (s : TwoStageLeakSite) : Prop where
  /-- first stage locks at `s.firstOut` -/
  firstLk : LockMode s.lc.scope (s.le.withOut s.firstOut) s.xp
  /-- first stage emits identical leakage traces -/
  firstLeak : LeakEq s.lc (some s.fnLeak) s.first s.sp.tick
  /-- first stage cannot exit early -/
  hex : s.firstOut.exit = false
  /-- first run evaluates `s.first` -/
  ev₁ : s.first.eval s.lc.ctx₁ s.sp.left.tick = some s.xp.left
  /-- second run evaluates `s.first` -/
  ev₂ : s.first.eval s.lc.ctx₂ s.sp.right.tick = some s.xp.right
  /-- first run's combined leakage trace equals `s.tr₁` -/
  lk₁ :
    (match s.first.eval s.lc.ctx₁ s.sp.left.tick,
        s.first.leak ⟨s.lc.ctx₁, s.lc.scope.labels, s.fnLeak s.lc.oracle₁⟩ s.sp.left.tick with
      | some ⟨.normal v, st'⟩, some l => s.kp.left v st' l
      | some _, some l => some l
      | _, _ => none) =
      some s.tr₁
  /-- second run's combined leakage trace equals `s.tr₂` -/
  lk₂ :
    (match s.first.eval s.lc.ctx₂ s.sp.right.tick,
        s.first.leak ⟨s.lc.ctx₂, s.lc.scope.labels, s.fnLeak s.lc.oracle₂⟩ s.sp.right.tick with
      | some ⟨.normal v, st'⟩, some l => s.kp.right v st' l
      | some _, some l => some l
      | _, _ => none) =
      some s.tr₂
  /-- normal continuation preserves leakage equality -/
  onNormal :
    ∀ (vp : Pair Val) (l : LeakTrace),
      s.xp.left.signal = .normal vp.left →
        s.xp.right.signal = .normal vp.right →
        s.kp.left vp.left s.xp.left.state l = some s.tr₁ →
        s.kp.right vp.right s.xp.right.state l = some s.tr₂ → s.tr₁ = s.tr₂

/-- Shared two-stage leakage-equality helper for `seq`, `assign`, and value-binding `letIn`,
reusing the already-computed first-stage `LockMode` and `LeakEq`. -/
private theorem twoStage_leak {s : TwoStageLeakSite} (ok : TwoStageLeakOk s) : s.tr₁ = s.tr₂ := by
  have lk₁ := ok.lk₁
  have lk₂ := ok.lk₂
  simp only [ok.ev₁, ok.ev₂] at lk₁ lk₂
  have hag := ok.firstLk.agree ok.hex
  cases h₁ : s.xp.left with
  | mk sig₁ st₁' =>
    cases h₂ : s.xp.right with
    | mk sig₂ st₂' =>
      rw [h₁] at hag lk₁
      rw [h₂] at hag lk₂
      rcases hl₁ :
          s.first.leak ⟨s.lc.ctx₁, s.lc.scope.labels, s.fnLeak s.lc.oracle₁⟩ s.sp.left.tick with _ |
          l₁ <;>
        rcases hl₂ :
          s.first.leak ⟨s.lc.ctx₂, s.lc.scope.labels, s.fnLeak s.lc.oracle₂⟩ s.sp.right.tick with
          _ | l₂ <;>
        simp only [hl₁, hl₂] at lk₁ lk₂ <;>
        try cases lk₁
      all_goals try cases lk₂
      obtain rfl : l₁ = l₂ := ok.firstLeak hl₁ hl₂
      cases sig₁ <;> cases sig₂ <;> simp only [Agree] at hag
      · rename_i v₁ v₂
        exact
          ok.onNormal ⟨v₁, v₂⟩ l₁ (by simp [h₁]) (by simp [h₂]) (by simpa [h₁] using lk₁)
            (by simpa [h₂] using lk₂)
      all_goals
        simp only [Option.some.injEq] at lk₁ lk₂
        rw [← lk₁, ← lk₂]

/-- Unpacked `checkMode` inversion paired with subexpression check and constant-time witnesses,
reused across all six `checkOpt_*` inversions. This is proof-only evidence. -/
private structure OptUnpack (Base Sub Ct : Prop) : Prop where
  /-- underlying `checkMode` inversion witness -/
  base : Base
  /-- subexpression `LockEnv.check` witnesses -/
  sub : Sub
  /-- constant-time guard or non-exit witness when `lopt = some _` -/
  ct : Ct

/-- Unified inversion for `le.check lc.scope lopt (.seq first second) = .ok le.out`. -/
private theorem checkOpt_seq {lc : LockCtx} {lopt : Option LeakFn} {le : LockEnv}
    {first second : Exp} (leakAssm : LeakAssm lc lopt (Lower.callSites (.seq first second)))
    (h : le.check lc.scope lopt (.seq first second) = .ok le.out) :
    ∃ a b,
      OptUnpack (SeqOk ((le.forOpt lopt).checkEnv lc.scope false) first second le.out a b)
        ((le.withOut a).check lc.scope lopt first = .ok a ∧
          (a.exit = false → (le.withOut b).check lc.scope lopt second = .ok b))
        (lopt.isSome = true → a.exit = false) := by
  cases lopt with
  | none =>
    obtain ⟨a, b, sqOk⟩ := checkMode_seq h
    exact
      ⟨a, b,
        ⟨sqOk, ⟨sqOk.firstOk, fun ae => by simpa [CheckEnv.raise, ae] using sqOk.secondOk⟩, nofun⟩⟩
  | some _ =>
    obtain ⟨a, ha, h'⟩ := bind_eq_ok (by simpa only [LockEnv.check, ctCheck] using h)
    have haEx := leakAssm.1.exitFalse ha
    obtain ⟨b, hb, hout⟩ := bind_eq_ok (by simpa only [haEx, Bool.false_or] using h')
    exact
      ⟨a, b,
        ⟨⟨leakAssm.1.impliesCheck ha, by
            simpa [CheckEnv.raise, haEx] using leakAssm.1.impliesCheck hb, by
            simpa [haEx] using (Except.ok.inj hout).symm⟩,
          ⟨ha, fun _ => hb⟩, fun _ => haEx⟩⟩

/-- Sequential expressions `.seq first second` lock and preserve leakage traces. -/
private theorem seq_lock {lc : LockCtx} {lopt : Option LeakFn}
    (envOk : EnvLabelled lc.scope.labels lc.env) {first second : Exp}
    (ihFirst : RelIH lc.ctx₁ lc.ctx₂ (LockPost lc lopt) first)
    (ihSecond : RelIH lc.ctx₁ lc.ctx₂ (LockPost lc lopt) second) :
    RelIH lc.ctx₁ lc.ctx₂ (LockPost lc lopt) (.seq first second) := by
  intro st₁ st₂ r₁ r₂ ev₁ ev₂ le h rel vis calls leakAssm
  obtain ⟨a, b, ok⟩ := checkOpt_seq leakAssm h
  obtain ⟨x₁, hx₁, step₁⟩ := eval_then ev₁
  obtain ⟨x₂, hx₂, step₂⟩ := eval_then ev₂
  have hfirstRes :=
    ihFirst hx₁ hx₂ (le.withOut a) ok.sub.1 rel.tick
      ⟨fun _ m => vis.1 _ (.tail _ (List.mem_append_left _ m)), fun _ m =>
        vis.2 _ (.tail _ (List.mem_append_left _ m))⟩
      (fun s g m => calls s g (List.mem_append_left _ m))
      (leakAssm.sub fun _ m => List.mem_append_left _ m)
  have hfirst := hfirstRes.1
  have conf₁ (ae : a.exit = true) v s₁ k₁ :=
    conf_sub (s := ⟨lc, (le.forOpt lopt).withOut b, second, lc.oracle₁, x₁.state, r₁⟩) envOk
      (by simpa [CheckEnv.raise, ae] using ok.base.secondOk) hfirst.rel.rel.holds₁
      ⟨visits_seqSnd (s := ⟨lc.ctx₁, first, second, st₁, x₁, v⟩) vis.1 hx₁ s₁, k₁⟩
  have conf₂ (ae : a.exit = true) v s₂ k₂ :=
    conf_sub (s := ⟨lc, (le.forOpt lopt).withOut b, second, lc.oracle₂, x₂.state, r₂⟩) envOk
      (by simpa [CheckEnv.raise, ae] using ok.base.secondOk) hfirst.rel.rel.holds₂
      ⟨visits_seqSnd (s := ⟨lc.ctx₂, first, second, st₂, x₂, v⟩) vis.2 hx₂ s₂, k₂⟩
  have runSec {s₁ s₂ v₁ v₂} (ae : a.exit = false) (hs₁ : x₁.signal = .normal v₁)
    (hs₂ : x₂.signal = .normal v₂) (k₁ : second.eval lc.ctx₁ x₁.state = some s₁)
    (k₂ : second.eval lc.ctx₂ x₂.state = some s₂) :=
    ihSecond k₁ k₂ (le.withOut b) (ok.sub.2 ae) hfirst.rel
      ⟨visits_seqSnd (s := ⟨lc.ctx₁, first, second, st₁, x₁, v₁⟩) vis.1 hx₁ hs₁,
        visits_seqSnd (s := ⟨lc.ctx₂, first, second, st₂, x₂, v₂⟩) vis.2 hx₂ hs₂⟩
      (fun s g m => calls s g (List.mem_append_right _ m))
      (leakAssm.sub fun _ m => List.mem_append_right _ m)
  refine ⟨?_, ?_⟩
  · refine
      lock_twoStage (s :=
        ⟨lc.scope, le.forOpt lopt, a, ⟨x₁, x₂⟩, ⟨r₁, r₂⟩,
          ⟨fun _ s => second.eval lc.ctx₁ s, fun _ s => second.eval lc.ctx₂ s⟩⟩)
        ⟨hfirst, fun e =>
          (Bool.or_eq_false_iff.mp (by simpa [LockEnv.forOpt, ok.base.outEq, Out.at] using e)).1,
          step₁, step₂, conf₁, conf₂, fun vp s₁ s₂ k₁ k₂ => ?_⟩
    rw [(le.forOpt lopt).eq_withOut ok.base.outEq]
    cases ae : a.exit
    · exact
        (runSec ae s₁ s₂ k₁ k₂).1.mono_at (fun e => (Bool.or_eq_false_iff.mp e).2) fun _ _ _ hv =>
          hv
    · exact
        lock_keeps (le := (le.forOpt lopt).withOut (.at false b.tree (true || b.exit))) (sp :=
          ⟨x₁.state, x₂.state⟩) hfirst.rel (conf₁ ae vp.left s₁ k₁) (conf₂ ae vp.right s₂ k₂)
          (by simp [Out.at])
  · cases lopt with
    | none => trivial
    | some fnLeak =>
      intro tr₁ tr₂ lk₁ lk₂
      exact
        twoStage_leak (s :=
          ⟨lc, fnLeak, le.forOpt (some fnLeak), first, a, ⟨st₁, st₂⟩, ⟨x₁, x₂⟩, tr₁, tr₂,
            ⟨fun _ s l =>
              (second.leak ⟨lc.ctx₁, lc.scope.labels, fnLeak lc.oracle₁⟩ s).map (l ++ ·),
              fun _ s l =>
              (second.leak ⟨lc.ctx₂, lc.scope.labels, fnLeak lc.oracle₂⟩ s).map (l ++ ·)⟩⟩)
          ⟨hfirst, hfirstRes.2, ok.ct rfl, hx₁, hx₂, lk₁, lk₂, fun _ _ s₁ s₂ lk₁' lk₂' =>
            map_leak_eq lk₁' lk₂' fun _ _ =>
              (runSec (ok.ct rfl) s₁ s₂ (step₁.normal s₁) (step₂.normal s₂)).2⟩

/-- The store update an assignment performs once its right-hand side finishes with value `v`. -/
private abbrev assignRest (width : Width) (p : Place) (v : Val) (st : State) : Option Outcome :=
  match p.resolve width st with
  | some path => (st.set path v).map fun st'' => Outcome.value .unit st''
  | none => none

/-- Evaluating the write step of a typed assignment preserves aggregate cell lengths. -/
private theorem assign_agg_len {ctx : Ctx} {p : Place} {rhs : Exp} {st : State}
    (typ : Typed ctx ⟨.assign p rhs, st⟩) :
    ∀ {x r : Outcome} {v : Val},
      rhs.eval ctx st.tick = some x →
        x.signal = .normal v →
        assignRest ctx.width p v x.state = some r → AggLenKept x.state r.state := by
  intro x r v hx sx kr
  have ev_full : (Exp.assign p rhs).eval ctx st = some r := by
    cases x
    dsimp only at sx kr
    subst sx
    dsimp only [Exp.eval]
    rw [hx]
    exact kr
  obtain ⟨scopeR, tyR, at_⟩ := typ
  have runRhs : TypeSound.Run ctx scopeR rhs st.tick :=
    at_.run.tickSub ⟨fun _ m => by simp [visits, m], fun _ m => by simpa [Lower.callSites] using m⟩
  obtain ⟨tyRhs, htyRhs⟩ := typeOf_assign_rhs at_.typeOf
  exact
    storeOk_aggLenKept (TypeSound.exp_ok ctx rhs scopeR st.tick tyRhs x runRhs htyRhs hx).1
      (TypeSound.exp_ok ctx (.assign p rhs) scopeR st tyR r at_.run at_.typeOf ev_full).1

/-- Single-run confinement site for `assign_conf_step`. This is data. -/
private structure AssignConfSite where
  /-- checking environment at the assignment -/
  ce : CheckEnv
  /-- target place -/
  place : Place
  /-- right-hand side expression -/
  rhs : Exp
  /-- checked outcome of `rhs` -/
  rhsOut : Out
  /-- checked label of `place` -/
  label : PlaceLabel
  /-- execution context -/
  ctx : Ctx
  /-- starting store -/
  st : State
  /-- right-hand side outcome -/
  mid : Outcome
  /-- overall assignment outcome -/
  res : Outcome
  /-- normal value returned by `rhs` -/
  val : Val

/-- Premises for `assign_conf_step`. This is proof-only evidence. -/
private structure AssignConfOk (s : AssignConfSite) : Prop where
  /-- assignment checks with `s.rhsOut` and `s.label` -/
  asgOk : AssignOk s.ce s.place s.rhs (.at s.ce.pc (.leaf false) s.rhsOut.exit) s.rhsOut s.label
  /-- right-hand side may exit early -/
  exitTrue : s.rhsOut.exit = true
  /-- store after `rhs` holds `s.ce.cells` -/
  holds : Holds s.ce.cells s.mid.state
  /-- signal returned by `rhs` holds no reference -/
  free : s.mid.signal.free = true
  /-- assignment visit is typed -/
  typed : Typed s.ctx ⟨.assign s.place s.rhs, s.st⟩
  /-- `rhs` evaluates to `s.mid` -/
  evRhs : s.rhs.eval s.ctx s.st.tick = some s.mid
  /-- `s.mid` carries normal value `s.val` -/
  sigEq : s.mid.signal = .normal s.val
  /-- write step produces `s.res` -/
  restEq : assignRest s.ctx.width s.place s.val s.mid.state = some s.res

/-- Confines one assignment write step when the right-hand side may exit early. -/
private theorem assign_conf_step {s : AssignConfSite} (ok : AssignConfOk s) :
    ConfStep s.ce.cells s.mid.state s.res.state := by
  have hagg := assign_agg_len ok.typed ok.evRhs ok.sigEq ok.restEq
  have kr := ok.restEq
  dsimp only [assignRest] at kr
  split at kr <;> try cases kr
  obtain ⟨_, hs, hres⟩ := Option.map_eq_some_iff.mp kr
  have w :=
    ok.holds.set
      (ok.holds.resolve (q := ⟨s.ctx.width, s.place, s.label, _⟩) ⟨ok.asgOk.placeOk, ‹_›⟩)
      (Signal.free_normal ok.free ok.sigEq) hs
  have hsec :=
    LabelTree.allSecret_of_le
      (LabelTree.allSecret_raise_tree _ _
        ((checkMode_bounded s.rhs s.ce s.rhsOut ok.asgOk.rhsOk).exitValue ok.exitTrue))
      ok.asgOk.flows
  rw [← hres]
  exact ⟨w.2 hsec, w.1, by simpa [hres] using hagg⟩

/-- Two-run write site for `assign_write_lock`. This is data. -/
private structure AssignWriteSite where
  /-- two-run context -/
  lc : LockCtx
  /-- active lock environment -/
  le : LockEnv
  /-- target place -/
  place : Place
  /-- right-hand side expression -/
  rhs : Exp
  /-- checked outcome of `rhs` -/
  rhsOut : Out
  /-- checked label of `place` -/
  label : PlaceLabel
  /-- right-hand side outcomes -/
  xp : Pair Outcome
  /-- overall outcomes -/
  op : Pair Outcome
  /-- normal values returned by `rhs` -/
  vp : Pair Val

/-- Premises for `assign_write_lock`. This is proof-only evidence. -/
private structure AssignWriteOk (s : AssignWriteSite) : Prop where
  /-- assignment checks with `s.rhsOut` and `s.label` -/
  asgOk : AssignOk (s.le.checkEnv s.lc.scope false) s.place s.rhs s.le.out s.rhsOut s.label
  /-- right-hand side locks at `s.rhsOut` -/
  first : LockMode s.lc.scope (s.le.withOut s.rhsOut) s.xp
  /-- first run's `rhs` signal is normal with `s.vp.left` -/
  sig₁ : s.xp.left.signal = .normal s.vp.left
  /-- second run's `rhs` signal is normal with `s.vp.right` -/
  sig₂ : s.xp.right.signal = .normal s.vp.right
  /-- first normal value holds no reference -/
  free₁ : refFree s.vp.left = true
  /-- second normal value holds no reference -/
  free₂ : refFree s.vp.right = true
  /-- first write step produces `s.op.left` -/
  rest₁ : assignRest s.lc.width s.place s.vp.left s.xp.left.state = some s.op.left
  /-- second write step produces `s.op.right` -/
  rest₂ : assignRest s.lc.width s.place s.vp.right s.xp.right.state = some s.op.right
  /-- first write step preserves aggregate lengths -/
  agg₁ : AggLenKept s.xp.left.state s.op.left.state
  /-- second write step preserves aggregate lengths -/
  agg₂ : AggLenKept s.xp.right.state s.op.right.state

/-- Both-normal write step of `.assign p rhs`. -/
private theorem assign_write_lock {s : AssignWriteSite} (ok : AssignWriteOk s) :
    LockMode s.lc.scope s.le s.op := by
  rw [s.le.eq_withOut ok.asgOk.outEq]
  have k₁ := ok.rest₁
  have k₂ := ok.rest₂
  dsimp only [assignRest] at k₁ k₂
  split at k₁ <;> try cases k₁
  rename_i path₁ hp₁
  split at k₂ <;> try cases k₂
  rename_i path₂ hp₂
  obtain ⟨st2₁, hs₁, hr₁⟩ := Option.map_eq_some_iff.mp k₁
  obtain ⟨st2₂, hs₂, hr₂⟩ := Option.map_eq_some_iff.mp k₂
  have lies₁ :=
    ok.first.rel.rel.holds₁.resolve (q := ⟨s.lc.width, s.place, s.label, path₁⟩)
      ⟨ok.asgOk.placeOk, hp₁⟩
  have lies₂ :=
    ok.first.rel.rel.holds₂.resolve (q := ⟨s.lc.width, s.place, s.label, path₂⟩)
      ⟨ok.asgOk.placeOk, hp₂⟩
  have w₁ := ok.first.rel.rel.holds₁.set lies₁ ok.free₁ hs₁
  have w₂ := ok.first.rel.rel.holds₂.set lies₂ ok.free₂ hs₂
  rw [Pair.ext_eq hr₁.symm hr₂.symm]
  have agg₁ : AggLenKept s.xp.left.state st2₁ := by simpa [← hr₁, Outcome.value] using ok.agg₁
  have agg₂ : AggLenKept s.xp.right.state st2₂ := by simpa [← hr₂, Outcome.value] using ok.agg₂
  refine ⟨?_, fun _ _ => rfl⟩
  cases nas : s.label.tree.allSecret
  · have hidx : s.label.index = false := by
      cases hi : s.label.index
      · rfl
      · exact
          absurd (LabelTree.allSecret_of_le (LabelTree.allSecret_raise _ hi) ok.asgOk.flows)
            (by simp [nas])
    have hle : s.rhsOut.tree.le s.label.tree = true := by
      simpa [hidx, LabelTree.raise_false] using ok.asgOk.flows
    have ox : s.rhsOut.exit = false := by
      cases hx : s.rhsOut.exit
      · rfl
      · exact
          absurd
            (LabelTree.allSecret_of_le
              ((checkMode_bounded s.rhs _ s.rhsOut ok.asgOk.rhsOk).exitValue hx) hle)
            (by simp [nas])
    have hag := ok.first.agree ox
    rw [ok.sig₁, ok.sig₂] at hag
    obtain rfl : path₁ = path₂ :=
      Option.some.inj
        (hp₁.symm.trans
          ((ok.first.rel.rel.resolve_eq (pc := ⟨s.lc.width, s.place, s.label⟩)
                ⟨ok.asgOk.placeOk, nas, hidx⟩).trans
            hp₂))
    exact
      ok.first.rel.lift (sp := ⟨s.xp.left.state, s.xp.right.state⟩) (sp' := ⟨st2₁, st2₂⟩)
        (ok.first.rel.rel.set_agree (sp := ⟨s.xp.left.state, s.xp.right.state⟩) (sp' :=
          ⟨st2₁, st2₂⟩) (pt := ⟨path₁, s.label.tree⟩) (vp := s.vp)
          ⟨lies₂, ValAgree.mono hle hag, w₁.1, w₂.1, hs₁, hs₂⟩)
        ⟨RefsKept.of_set ok.first.rel.rel.holds₁ lies₁ hs₁, agg₁⟩
        ⟨RefsKept.of_set ok.first.rel.rel.holds₂ lies₂ hs₂, agg₂⟩
  · exact
      ok.first.rel.confined (sp := ⟨s.xp.left.state, s.xp.right.state⟩) (sp' := ⟨st2₁, st2₂⟩)
        ⟨w₁.2 nas, w₁.1, agg₁⟩ ⟨w₂.2 nas, w₂.1, agg₂⟩

/-- Unified inversion for `le.check lc.scope lopt (.assign p rhs) = .ok le.out`. -/
private theorem checkOpt_assign {lc : LockCtx} {lopt : Option LeakFn} {le : LockEnv} {p : Place}
    {rhs : Exp} :
    LeakAssm lc lopt (Lower.callSites rhs) →
      le.check lc.scope lopt (.assign p rhs) = .ok le.out →
      ∃ r' l,
        OptUnpack (AssignOk ((le.forOpt lopt).checkEnv lc.scope false) p rhs le.out r' l)
          ((le.withOut r').check lc.scope lopt rhs = .ok r')
          (lopt.isSome = true → l.index = false ∧ r'.exit = false) := by
  intro leakAssm h
  cases lopt with
  | none =>
    obtain ⟨r', l, asgOk⟩ := checkMode_assign h
    exact ⟨r', l, ⟨asgOk, asgOk.rhsOk, nofun⟩⟩
  | some _ =>
    obtain ⟨r', hr, h'⟩ := bind_eq_ok (by simpa only [LockEnv.check, ctCheck] using h)
    obtain ⟨l, hl, h'⟩ := bind_eq_ok h'
    obtain ⟨hidx, h'⟩ := guard_ok h'
    split at h'
    · split at h' <;> cases h'
    · rename_i hle
      exact
        ⟨r', l,
          ⟨⟨leakAssm.1.impliesCheck hr, hl, by simpa [hidx, LabelTree.raise_false] using hle,
              (Except.ok.inj h').symm⟩,
            hr, fun _ => ⟨hidx, leakAssm.1.exitFalse hr⟩⟩⟩

/-- Assignment expressions `.assign p rhs` lock and preserve leakage traces. -/
private theorem assign_lock {lc : LockCtx} {lopt : Option LeakFn}
    (envOk : EnvLabelled lc.scope.labels lc.env) {p : Place} {rhs : Exp}
    (ihRhs : RelIH lc.ctx₁ lc.ctx₂ (LockPost lc lopt) rhs) :
    RelIH lc.ctx₁ lc.ctx₂ (LockPost lc lopt) (.assign p rhs) := by
  intro st₁ st₂ r₁ r₂ ev₁ ev₂ le h rel vis calls leakAssm
  obtain ⟨r', l, ok⟩ := checkOpt_assign (p := p) (rhs := rhs) leakAssm h
  obtain ⟨x₁, hx₁, step₁⟩ := eval_then ev₁
  obtain ⟨x₂, hx₂, step₂⟩ := eval_then ev₂
  have firstRes :=
    ihRhs hx₁ hx₂ (le.withOut r') ok.sub rel.tick
      ⟨fun _ m => vis.1 _ (.tail _ m), fun _ m => vis.2 _ (.tail _ m)⟩ calls leakAssm
  have first := firstRes.1
  let ce := (le.forOpt lopt).checkEnv lc.scope false
  have free₁ :=
    (runMode (env := lc.env) (s := ⟨lc.width, lc.oracle₁, ce, rhs, r', st₁.tick, x₁⟩) envOk
        ok.base.rhsOk rel.rel.holds₁.tick hx₁).free
  have free₂ :=
    (runMode (env := lc.env) (s := ⟨lc.width, lc.oracle₂, ce, rhs, r', st₂.tick, x₂⟩) envOk
        ok.base.rhsOk rel.rel.holds₂.tick hx₂).free
  have confStep : AssignOk ce p rhs (.at false (.leaf false) r'.exit) r' l :=
    ⟨ok.base.rhsOk, ok.base.placeOk, ok.base.flows, rfl⟩
  refine ⟨?_, ?_⟩
  · exact
      lock_twoStage (s :=
        ⟨lc.scope, le.forOpt lopt, r', ⟨x₁, x₂⟩, ⟨r₁, r₂⟩,
          ⟨assignRest lc.width p, assignRest lc.width p⟩⟩)
        ⟨first, fun e => by simpa [ok.base.outEq, Out.at] using e, step₁, step₂, fun ae v s₁ k₁ =>
          assign_conf_step (s := ⟨ce, p, rhs, r', l, lc.ctx₁, st₁, x₁, r₁, v⟩)
            ⟨confStep, ae, first.rel.rel.holds₁, free₁, visits_root vis.1, hx₁, s₁, k₁⟩,
          fun ae v s₂ k₂ =>
          assign_conf_step (s := ⟨ce, p, rhs, r', l, lc.ctx₂, st₂, x₂, r₂, v⟩)
            ⟨confStep, ae, first.rel.rel.holds₂, free₂, visits_root vis.2, hx₂, s₂, k₂⟩,
          fun vp s₁ s₂ k₁ k₂ =>
          assign_write_lock (s := ⟨lc, le.forOpt lopt, p, rhs, r', l, ⟨x₁, x₂⟩, ⟨r₁, r₂⟩, vp⟩)
            ⟨ok.base, first, s₁, s₂, Signal.free_normal free₁ s₁, Signal.free_normal free₂ s₂, k₁,
              k₂, assign_agg_len (visits_root vis.1) hx₁ s₁ k₁,
              assign_agg_len (visits_root vis.2) hx₂ s₂ k₂⟩⟩
  · cases lopt with
    | none => trivial
    | some fnLeak =>
      intro tr₁ tr₂ lk₁ lk₂
      let cont := fun v (st : State) (tr : LeakTrace) =>
        match p.resolve lc.width st, p.leak lc.width st with
        | some path, some pl => (st.set path v).map fun _ => tr ++ pl
        | _, _ => none
      refine
        twoStage_leak (s :=
          ⟨lc, fnLeak, le.forOpt (some fnLeak), rhs, r', ⟨st₁, st₂⟩, ⟨x₁, x₂⟩, tr₁, tr₂,
            ⟨cont, cont⟩⟩)
          ⟨first, firstRes.2, (ok.ct rfl).2, hx₁, hx₂, lk₁, lk₂, fun _ _ s₁ _ lk₁' lk₂' => ?_⟩
      dsimp only [cont] at lk₁' lk₂'
      rw [Place.leak_eq (sp := ⟨x₁.state, x₂.state⟩) (pc := ⟨lc.width, p, l⟩) first.rel.rel
          ok.base.placeOk (ok.ct rfl).1] at lk₁'
      cases hp₁ : p.resolve lc.width x₁.state <;> rw [hp₁] at lk₁' <;> try cases lk₁'
      cases hp₂ : p.resolve lc.width x₂.state <;> rw [hp₂] at lk₂' <;> try cases lk₂'
      cases hpl : p.leak lc.width x₂.state <;> rw [hpl] at lk₁' lk₂' <;> try cases lk₁'
      obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp lk₁'
      obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp lk₂'
      rfl

/-! ## Reference bindings and `let` -/

/-- The signal of a slice computed from its resolved path, its bounds, and the store reader. -/
private def sliceSignal (path : Option Path) (lo hi : Option Nat) (get : Path → Option Val) :
    Option Signal :=
  match path, lo, hi with
  | some path, some l, some h =>
    match get path with
    | some (.agg elems) =>
      if l ≤ h ∧ h ≤ elems.length then some (.normal (.slice path l (h - l))) else none
    | some (.slice array start len) =>
      if l ≤ h ∧ h ≤ len then some (.normal (.slice array (start + l) (h - l))) else none
    | _ => none
  | _, _, _ => none

/-- The signal of a slice is `sliceSignal` of what it reads. -/
private theorem slice_signal (ctx : Ctx) (st : State) {x : Bool} (p : Place) (lo hi : Atom) :
    ((Exp.slice x p lo hi).eval ctx st).map (·.signal) =
      sliceSignal (p.resolve ctx.width st) (lo.evalScalar ctx.width st.cells .usize)
        (hi.evalScalar ctx.width st.cells .usize) st.get := by
  simp only [Exp.eval, sliceSignal]
  rcases p.resolve ctx.width st with _ | path <;>
    rcases lo.evalScalar ctx.width st.cells .usize with _ | l <;>
    rcases hi.evalScalar ctx.width st.cells .usize with _ | h <;>
    dsimp only <;>
    try rfl
  rcases st.get path with _ | (_ | _ | _ | _ | _ | _) <;>
    simp only [apply_ite (Option.map (fun o : Outcome => o.signal)), Option.map_some,
      Option.map_none, Outcome.value]

/-- `sliceSignal` depends on the store reader only at the resolved path. -/
private theorem sliceSignal_congr {path : Path} {lo hi : Option Nat} {g₁ g₂ : Path → Option Val}
    (same : g₁ path = g₂ path) :
    sliceSignal (some path) lo hi g₁ = sliceSignal (some path) lo hi g₂ := by
  cases lo <;> cases hi <;> simp only [sliceSignal, same]

/-- Reading a local variable evaluates to its cell value ticked once. -/
private theorem eval_read_var {ctx : Ctx} {st : State} {idx : Nat} (lt : idx < st.cells.length) :
    (Exp.read (.var idx)).eval ctx st = st.cells[idx]?.map (Outcome.value · st.tick) := by
  simp only [Exp.eval, Place.resolve, lt, ite_true, get_var lt]

/-- Two related stores give a reference or slice whose label is not all-secret the same value. -/
public theorem Rel.refBound_eq_view {env : RelEnv} {sp : Pair State} {ctxs : Pair Ctx}
    (rel : Rel env sp.left sp.right) :
    ∀ {width : Width} {bound : Exp} {cell : Cell} {direct : Option (Nat × List Nat)},
      ctxs.left.width = width →
        ctxs.right.width = width →
        refBound env.cells bound = some (.ok (cell, direct)) →
        cell.label.allSecret = false →
        (bound.eval ctxs.left sp.left).map (·.signal) =
          (bound.eval ctxs.right sp.right).map (·.signal) := by
  intro width bound cell direct hw₁ hw₂ h nas
  cases refBound_cases h with
  | borrow ex p l eq hl hidx hcell =>
    subst eq hcell
    simp only [Exp.eval, Option.map_map, hw₁, hw₂,
      rel.resolve_eq (pc := ⟨width, p, l⟩) ⟨hl, nas, hidx nas⟩]
    rfl
  | slice x p lo hi pl sec eq hview hlo hhi hidx htree
    hcell =>
    subst eq hcell
    obtain ⟨llo, hlo, hloP⟩ := hlo
    obtain ⟨lhi, hhi, hhiP⟩ := hhi
    have hs : sec = false := by cases sec <;> simp_all [LabelTree.allSecret]
    have hnas : pl.tree.allSecret = false := by simpa [htree] using nas
    have view := rel.view_eq (width := width) hview hnas (hidx hnas)
    rw [slice_signal, slice_signal, hw₁, hw₂, view.1,
      rel.atom_scalar (q := ⟨width, lo, llo⟩) ⟨hlo, hloP⟩,
      rel.atom_scalar (q := ⟨width, hi, lhi⟩) ⟨hhi, hhiP⟩]
    cases hr : p.resolve width sp.right with
    | none => rfl
    | some path =>
      exact
        sliceSignal_congr (view.2 (by simp [htree, hs, LabelTree.isSecret]) path (view.1.trans hr))
  | atomVar idx eq hc hr =>
    subst eq
    simp only [Exp.eval, Atom.eval, Option.map_map, (rel.same idx _ hc).1 hr nas]
    rfl
  | readVar idx eq hc hr =>
    subst eq
    have lt := (List.getElem?_eq_some_iff.mp hc).1
    rw [eval_read_var (Nat.lt_of_lt_of_eq lt rel.holds₁.length.symm),
      eval_read_var (Nat.lt_of_lt_of_eq lt rel.holds₂.length.symm), (rel.same idx _ hc).1 hr nas]
    simp only [Option.map_map]
    rfl

/-- A slice signal produced by `sliceSignal` with bounds `l` and `h` has length `h - l`. -/
private theorem sliceSignal_len {path a : Path} {l h s n : Nat} {g : Path → Option Val}
    (hsig : sliceSignal (some path) (some l) (some h) g = some (.normal (.slice a s n))) :
    n = h - l := by
  dsimp only [sliceSignal] at hsig
  rcases hg : g path with _ | v <;> rw [hg] at hsig <;> try simp only [reduceCtorEq] at hsig
  cases v <;> simp only [reduceCtorEq] at hsig
  all_goals
    split at hsig <;> try simp only [reduceCtorEq] at hsig
    simp only [Option.some.injEq, Signal.normal.injEq, Val.slice.injEq] at hsig
    exact hsig.2.2.symm

/-- Shared two-run evaluation premises for a `refBound`-accepted expression. This is proof-only
evidence. -/
public structure RefBoundEval (env : RelEnv) (sp sp' : Pair State) (ctxs : Pair Ctx) (vp : Pair Val)
    (width : Width) (bound : Exp) (cell : Cell) (direct : Option (Nat × List Nat)) : Prop where
  /-- first context width equals `width` -/
  width₁ : ctxs.left.width = width
  /-- second context width equals `width` -/
  width₂ : ctxs.right.width = width
  /-- `refBound` accepts `bound` with `(cell, direct)` -/
  refOk : refBound env.cells bound = some (.ok (cell, direct))
  /-- first run evaluates `bound` to `.value vp.left sp'.left` -/
  ev₁ : bound.eval ctxs.left sp.left = some (.value vp.left sp'.left)
  /-- second run evaluates `bound` to `.value vp.right sp'.right` -/
  ev₂ : bound.eval ctxs.right sp.right = some (.value vp.right sp'.right)

/-- When `refBound` gives a slice, both runs produce slices of the same length even for a secret
target because a cut slice uses public bounds and a copy reads the variable's cell. -/
public theorem Rel.refBound_sliceLen {env : RelEnv} {sp sp' : Pair State} {ctxs : Pair Ctx}
    {vp : Pair Val} (rel : Rel env sp.left sp.right) :
    ∀ {width : Width} {bound : Exp} {cell : Cell} {direct : Option (Nat × List Nat)},
      RefBoundEval env sp sp' ctxs vp width bound cell direct →
        ∀ a₁ a₂ s₁ s₂ n₁ n₂, vp.left = .slice a₁ s₁ n₁ → vp.right = .slice a₂ s₂ n₂ → n₁ = n₂ := by
  intro width bound cell direct ev a₁ a₂ s₁ s₂ n₁ n₂ heq₁ heq₂
  have ev₁ := ev.ev₁
  have ev₂ := ev.ev₂
  rcases sp' with ⟨st₁', st₂'⟩
  dsimp only at ev₁ ev₂
  rw [heq₁] at ev₁
  rw [heq₂] at ev₂
  cases refBound_cases ev.refOk with
  | borrow _ _ _ eq _ _ _ =>
    subst eq
    obtain ⟨_, _, e⟩ := Option.map_eq_some_iff.mp ev₁
    cases e
  | slice x p lo hi _ _ eq _ hlo hhi _ _ _ =>
    subst eq
    obtain ⟨llo, hlo, hloP⟩ := hlo
    obtain ⟨lhi, hhi, hhiP⟩ := hhi
    have hsig := congrArg (Option.map (·.signal)) ev₁
    have hsig' := congrArg (Option.map (·.signal)) ev₂
    rw [slice_signal, ev.width₁, rel.atom_scalar (q := ⟨width, lo, llo⟩) ⟨hlo, hloP⟩,
      rel.atom_scalar (q := ⟨width, hi, lhi⟩) ⟨hhi, hhiP⟩] at hsig
    rw [slice_signal, ev.width₂] at hsig'
    simp only [Option.map_some, Outcome.value] at hsig hsig'
    cases hr₁ : p.resolve width sp.left <;> cases hr₂ : p.resolve width sp.right <;>
      cases ha : lo.evalScalar width sp.right.cells .usize <;>
      cases hb' : hi.evalScalar width sp.right.cells .usize <;>
      simp only [hr₁, hr₂, ha, hb', sliceSignal, reduceCtorEq] at hsig hsig'
    exact (sliceSignal_len hsig).trans (sliceSignal_len hsig').symm
  | atomVar idx eq _ _ =>
    subst eq
    obtain ⟨_, hv₁, e₁⟩ := Option.map_eq_some_iff.mp ev₁
    obtain ⟨_, hv₂, e₂⟩ := Option.map_eq_some_iff.mp ev₂
    cases e₁
    cases e₂
    exact rel.sliceLen idx a₁ a₂ s₁ s₂ n₁ n₂ hv₁ hv₂
  | readVar idx eq hc _ =>
    subst eq
    have lt := (List.getElem?_eq_some_iff.mp hc).1
    rw [eval_read_var (Nat.lt_of_lt_of_eq lt rel.holds₁.length.symm)] at ev₁
    rw [eval_read_var (Nat.lt_of_lt_of_eq lt rel.holds₂.length.symm)] at ev₂
    obtain ⟨_, hv₁, e₁⟩ := Option.map_eq_some_iff.mp ev₁
    obtain ⟨_, hv₂, e₂⟩ := Option.map_eq_some_iff.mp ev₂
    cases e₁
    cases e₂
    exact rel.sliceLen idx a₁ a₂ s₁ s₂ n₁ n₂ hv₁ hv₂

/-- Any cell returned by `refBound` has `ref = true`. -/
private theorem refBound_ref {cells : List Cell} {bound : Exp} {cell : Cell}
    {direct : Option (Nat × List Nat)} (h : refBound cells bound = some (.ok (cell, direct))) :
    cell.ref = true := by
  match refBound_cases h with
  | .borrow (cellEq := hc) .. | .slice (cellEq := hc) .. => rw [hc]
  | .atomVar (isRef := hr) .. | .readVar (isRef := hr) .. => exact hr

/-- The local variable index referenced by a forwarding form accepted by `refBound`. -/
private def refBoundVarIdx : Exp → Option Nat
  | .borrow _ (.deref (.var idx)) | .atom (.var idx) | .read (.var idx) => some idx
  | _ => none

/-- Source classification for a `.ref` value produced by a fixed-length `refBound` expression. This
is proof-only evidence. -/
private inductive RefSource (cells : List Cell) (lens : List Bool) (bound : Exp) (st : State)
    (p : Path) : Prop where
  /-- direct borrow of a whole tracked local cell -/
  |
  direct (ex : Bool) (boundEq : bound = .borrow ex (.var (cells.length - 1 - p.root)))
    (rootLt : p.root < cells.length) (selNil : p.sel = [])
    (fixedLen : lens[cells.length - 1 - p.root]? = some true)
  /-- copy or reborrow of a tracked reference variable -/
  |
  var (idx : Nat) (c : Cell) (varEq : refBoundVarIdx bound = some idx)
    (cellEq : cells[idx]? = some c) (fixedLen : lens[idx]? = some true) (isRef : c.ref = true)
    (valEq : st.cells[idx]? = some (.ref p))

/-- Borrow case of `refBound_ref_source`. -/
private theorem refBound_ref_source_borrow {ctx : Ctx} {cells : List Cell} {lens : List Bool}
    {st st' : State} {p : Path} :
    ∀ {ex : Bool} {pl : Place} {cd : Cell × Option (Nat × List Nat)},
      st.cells.length = cells.length →
        refBound cells (.borrow ex pl) = some (.ok cd) →
        refBoundFixedLen cells lens (.borrow ex pl) = true →
        (Exp.borrow ex pl).eval ctx st.tick = some (.value (.ref p) st') →
        RefSource cells lens (.borrow ex pl) st p := by
  intro ex pl cd hlen_st hl hfb hx
  simp only [refBoundFixedLen] at hfb
  match pl with
  |
  .var idx =>
    have hlen := getElem?_eq_some_true_of_getD (by simpa [placeFixedLen] using hfb)
    have lt : idx < cells.length := by
      rcases hc : cells[idx]? with _ | _
      · simp [refBound, placeLabel, hc, refuse, bind, Except.bind] at hl
      · exact (List.getElem?_eq_some_iff.mp hc).1
    have lt_st : idx < st.tick.cells.length := by simp [State.tick, hlen_st, lt]
    simp only [Exp.eval, Place.resolve, lt_st, ite_true, Option.map_eq_some_iff] at hx
    obtain ⟨_, hx', he⟩ := hx
    cases hx'
    obtain rfl : ⟨st.tick.cells.length - 1 - idx, []⟩ = p :=
      (by simpa [Outcome.value] using he : _ ∧ _).1
    have hidx : cells.length - 1 - (st.tick.cells.length - 1 - idx) = idx := by
      simp only [State.tick, hlen_st]
      omega
    exact
      .direct ex (by rw [hidx])
        (by
          simp only [State.tick, hlen_st]
          omega)
        rfl (by rwa [hidx])
  | .deref (.var idx) =>
    simp only [placeFixedLen] at hfb
    rcases hc : cells[idx]? with _ | c <;> rw [hc] at hfb <;> try cases hfb
    obtain ⟨hcr, hfl⟩ := Bool.and_eq_true _ _ |>.mp hfb
    have lt_st : idx < st.tick.cells.length := by
      simp [State.tick, hlen_st, (List.getElem?_eq_some_iff.mp hc).1]
    simp only [Exp.eval, Place.resolve, lt_st, ite_true, get_var lt_st] at hx
    rcases hp' : st.tick.cells[idx]? with _ | v' <;> rw [hp'] at hx <;>
      try simp only [Option.map_none, reduceCtorEq] at hx
    cases v' <;> try simp only [Option.map_none, reduceCtorEq] at hx
    obtain ⟨_, hx', he⟩ := Option.map_eq_some_iff.mp hx
    cases hx'
    obtain rfl : _ = p := (by simpa [Outcome.value] using he : _ ∧ _).1
    exact
      .var idx c rfl hc (getElem?_eq_some_true_of_getD hfl) hcr (by simpa [State.tick] using hp')
  | .field .. | .index .. | .deref (.field ..) | .deref (.index ..) | .deref (.deref ..) =>
    simp [placeFixedLen] at hfb

/-- A `.ref` value evaluated from a fixed-length `refBound` expression comes either from a direct
borrow or from a tracked reference variable. -/
private theorem refBound_ref_source {ctx : Ctx} {cells : List Cell} {lens : List Bool} {bound : Exp}
    {st : State} :
    ∀ {st' : State} {p : Path} {cd : Cell × Option (Nat × List Nat)},
      st.cells.length = cells.length →
        refBound cells bound = some (.ok cd) →
        refBoundFixedLen cells lens bound = true →
        bound.eval ctx st.tick = some (.value (.ref p) st') → RefSource cells lens bound st p := by
  intro st' p ⟨cell, direct⟩ hlen_st hl hfb hx
  match refBound_cases hl with
  |
  .borrow (ex := ex) (p := pl) (eq := eq) .. =>
    subst eq
    exact refBound_ref_source_borrow hlen_st hl hfb hx
  | .slice (eq := eq) .. =>
    subst eq
    have hsig := congrArg (Option.map (·.signal)) hx
    rw [slice_signal] at hsig
    simp only [sliceSignal, Option.map_some] at hsig
    repeat' (split at hsig <;> try cases hsig)
  | .atomVar idx eq hc hr =>
    subst eq
    obtain ⟨v, hv, he⟩ := Option.map_eq_some_iff.mp (by simpa only [Exp.eval, Atom.eval] using hx)
    obtain rfl : v = .ref p := (by simpa [Outcome.value] using he : _ ∧ _).1
    exact
      .var idx cell rfl hc (getElem?_eq_some_true_of_getD (by simpa [refBoundFixedLen] using hfb))
        hr (by simpa [State.tick] using hv)
  | .readVar idx eq hc hr =>
    subst eq
    rw [eval_read_var (by simp [State.tick, hlen_st, (List.getElem?_eq_some_iff.mp hc).1])] at hx
    obtain ⟨v, hv, he⟩ := Option.map_eq_some_iff.mp hx
    obtain rfl : v = .ref p := (by simpa [Outcome.value] using he : _ ∧ _).1
    exact
      .var idx cell rfl hc (getElem?_eq_some_true_of_getD (by simpa [refBoundFixedLen] using hfb))
        hr (by simpa [State.tick] using hv)

/-- Two runs of a fixed-length `refBound` expression satisfy `LensPushOk`. -/
private theorem refBound_lensPushOk {env : LensEnv} {ctxs : Pair Ctx} {sp sp' : Pair State}
    {vp : Pair Val} (rel : RelLens env sp.left sp.right) :
    ∀ {bound : Exp} {cell : Cell} {direct : Option (Nat × List Nat)},
      refBound env.cells bound = some (.ok (cell, direct)) →
        bound.eval ctxs.left sp.left.tick = some (.value vp.left sp'.left) →
        bound.eval ctxs.right sp.right.tick = some (.value vp.right sp'.right) →
        LensPushOk env.cells env.lens ⟨cell, vp.left, vp.right⟩
          (refBoundFixedLen env.cells env.lens bound) := by
  intro bound cell direct href ev₁ ev₂
  refine ⟨fun _ nr => absurd (refBound_ref href) (by simpa using nr), ?_, ?_⟩
  · intro hfb _ p₁ p₂ hw₁ hw₂
    dsimp only at hw₁ hw₂
    rw [hw₁] at ev₁
    rw [hw₂] at ev₂
    match refBound_ref_source rel.1.holds₁.length href hfb ev₁ with
    | .direct _ hb₁ hlt₁ hsel₁ _ =>
      match refBound_ref_source rel.1.holds₂.length href hfb ev₂ with
      |
      .direct _ hb₂ hlt₂ hsel₂
          _ =>
        have hroot := Place.var.inj (Exp.borrow.inj (hb₁.symm.trans hb₂)).2
        cases p₁
        cases p₂
        dsimp only at hlt₁ hlt₂ hsel₁ hsel₂ hroot
        subst hsel₁ hsel₂
        congr 1
        omega
      | .var (varEq := hv₂) .. => simp [hb₁, refBoundVarIdx] at hv₂
    | .var idx₁ c₁ hv₁ hc₁ hfl₁ hr₁ hw₁' =>
      match refBound_ref_source rel.1.holds₂.length href hfb ev₂ with
      | .direct (boundEq := hb₂) .. => simp [hb₂, refBoundVarIdx] at hv₁
      |
      .var idx₂ c₂ hv₂ hc₂ _ _
          hw₂' =>
        obtain rfl : idx₁ = idx₂ := Option.some.inj (hv₁.symm.trans hv₂)
        obtain rfl : c₁ = c₂ := Option.some.inj (hc₁.symm.trans hc₂)
        exact rel.2.refLen idx₁ c₁ p₁ p₂ hc₁ hfl₁ hr₁ hw₁' hw₂'
  · intro hfb _ p gor
    rcases gor with hw | hw <;> dsimp only at hw
    · rw [hw] at ev₁
      cases refBound_ref_source rel.1.holds₁.length href hfb ev₁ with
      | direct _ _ hlt hsel hfl => exact ⟨hlt, hsel, hfl⟩
      | var idx c _ hc hfl hr hv => exact rel.2.refTarget idx c p hc hfl hr (.inl hv)
    · rw [hw] at ev₂
      cases refBound_ref_source rel.1.holds₂.length href hfb ev₂ with
      | direct _ _ hlt hsel hfl => exact ⟨hlt, hsel, hfl⟩
      | var idx c _ hc hfl hr hv => exact rel.2.refTarget idx c p hc hfl hr (.inr hv)

/-- Evaluating a `let` body and popping its cell preserves aggregate lengths. -/
private theorem letIn_agg_body {ctx : Ctx} {ty : Ty} {bound body : Exp} {st : State} :
    ∀ {x r : Outcome} {v : Val},
      VisitsTyped ctx (visits ctx (.letIn ty bound body) st) →
        bound.eval ctx st.tick = some x →
        x.signal = .normal v →
        (body.eval ctx (x.state.push v)).map Outcome.pop = some r → AggLenKept x.state r.state := by
  intro x r v vis hx sx kr
  obtain ⟨r', ev, rfl⟩ := Option.map_eq_some_iff.mp kr
  exact (visits_agg (visits_letBody (s := ⟨ctx, bound, body, st, x, v⟩) vis hx sx) ev).of_pop

/-- An array-typed `let` initializer evaluated from a typed visit produces an aggregate of the
declared array length. -/
private theorem letIn_arr_len {ctx : Ctx} {elem : Ty} {len : Nat} {bound body : Exp} {st : State} :
    ∀ {x : Outcome} {es : List Val},
      Typed ctx ⟨.letIn (.arr elem len) bound body, st⟩ →
        bound.eval ctx st.tick = some x → x.signal = .normal (.agg es) → es.length = len := by
  intro x es typed hx sx
  obtain ⟨scope, _, at_⟩ := typed
  obtain ⟨tb, hLet⟩ := Lower.Sim.typed_let at_.typeOf
  have runB : TypeSound.Run ctx scope bound st.tick :=
    at_.run.tickSub ⟨fun _ m => by simp [visits, m], fun _ m => by simp [Lower.callSites, m]⟩
  have pv := (TypeSound.exp_ok ctx bound scope st.tick tb x runB hLet.bound hx).2
  rw [sx] at pv
  obtain ⟨t, ht, hok⟩ := pv
  obtain rfl : t = .arr elem len := (hLet.someImp t ht).1
  have locOk : Check.localTyOk (elem.arr len) = true := by
    cases hloc : Check.localTyOk (elem.arr len)
    · have hty := at_.typeOf
      simp [Check.typeOf, hloc, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hty
    · rfl
  obtain ⟨_, arr⟩ :=
    TypeSound.fits_arr.mp ((hok locOk).fits (by simpa [Check.localTyOk] using locOk))
  cases arr.valEq
  exact arr.lengthEq

/-- Two-run evaluation site for `Rel.refBound_pushOk`. This is data. -/
private structure RefBoundPushSite where
  /-- relational environment -/
  env : RelEnv
  /-- starting stores -/
  sp : Pair State
  /-- two-run contexts -/
  ctxs : Pair Ctx
  /-- evaluated reference or slice values -/
  vp : Pair Val
  /-- target word width -/
  width : Width
  /-- bound initializer expression -/
  bound : Exp
  /-- bound cell label -/
  cell : Cell
  /-- optional direct borrow target -/
  direct : Option (Nat × List Nat)

/-- Two related evaluations of a `refBound`-accepted expression satisfy `RelPushOk`. -/
private theorem Rel.refBound_pushOk {s : RefBoundPushSite} (rel : Rel s.env s.sp.left s.sp.right)
    (ev : RefBoundEval s.env s.sp s.sp.tick s.ctxs s.vp s.width s.bound s.cell s.direct) :
    RelPushOk s.env.cells ⟨s.cell, s.vp.left, s.vp.right⟩ := by
  obtain ⟨_, hw₁', top₁⟩ :=
    refBound_run (s := ⟨s.env.cells, s.bound, s.cell, s.direct, s.ctxs.left, s.sp.left, _⟩) ev.refOk
      rel.holds₁ ev.ev₁
  obtain ⟨_, hw₂', top₂⟩ :=
    refBound_run (s := ⟨s.env.cells, s.bound, s.cell, s.direct, s.ctxs.right, s.sp.right, _⟩)
      ev.refOk rel.holds₂ ev.ev₂
  simp only [Outcome.value, Outcome.mk.injEq, Signal.normal.injEq] at hw₁' hw₂'
  rw [← hw₁'.1] at top₁
  rw [← hw₂'.1] at top₂
  exact
    ⟨top₁, top₂, fun _ nas => by
      have h' := rel.refBound_eq_view (sp := s.sp) (ctxs := s.ctxs) ev.width₁ ev.width₂ ev.refOk nas
      rw [ev.ev₁, ev.ev₂] at h'
      simpa [Outcome.value] using h', fun nr => absurd (refBound_ref ev.refOk) (by simpa using nr),
      rel.refBound_sliceLen ev⟩

/-- Single-run confinement site for `letIn_val_conf`. This is data. -/
private structure LetValConfSite where
  /-- two-run context -/
  lc : LockCtx
  /-- active lock environment -/
  le : LockEnv
  /-- declared binding type -/
  ty : Ty
  /-- bound initializer expression -/
  bound : Exp
  /-- body expression -/
  body : Exp
  /-- checked outcome of `bound` -/
  boundOut : Out
  /-- checked outcome of `body` -/
  bodyOut : Out
  /-- label tree assigned to the bound cell -/
  tree : LabelTree
  /-- oracle for the run -/
  oracle : Oracle
  /-- starting store -/
  st : State
  /-- initializer outcome -/
  mid : Outcome
  /-- overall outcome -/
  res : Outcome
  /-- normal value returned by `bound` -/
  val : Val

/-- Premises for `letIn_val_conf`. This is proof-only evidence. -/
private structure LetValConfOk (s : LetValConfSite) : Prop where
  /-- value-binding `let` check witness -/
  valOk :
    LetInValOk (s.le.checkEnv s.lc.scope false) s.ty s.bound s.body s.le.out s.boundOut s.bodyOut
      s.tree
  /-- initializer may exit early -/
  exitTrue : s.boundOut.exit = true
  /-- store after `bound` holds `s.le.cells` -/
  holds : Holds s.le.cells s.mid.state
  /-- signal returned by `bound` holds no reference -/
  free : s.mid.signal.free = true
  /-- enclosing `letIn` visits are typed -/
  vis :
    VisitsTyped ⟨s.lc.width, s.lc.env s.oracle, s.oracle⟩
      (visits ⟨s.lc.width, s.lc.env s.oracle, s.oracle⟩ (.letIn s.ty s.bound s.body) s.st)
  /-- initializer evaluates to `s.mid` -/
  evB : s.bound.eval ⟨s.lc.width, s.lc.env s.oracle, s.oracle⟩ s.st.tick = some s.mid
  /-- `s.mid` carries normal value `s.val` -/
  sigEq : s.mid.signal = .normal s.val
  /-- body evaluates and pops to `s.res` -/
  evBody :
    (s.body.eval ⟨s.lc.width, s.lc.env s.oracle, s.oracle⟩ (s.mid.state.push s.val)).map
        Outcome.pop =
      some s.res

/-- Confined continuation step of a value-binding `let` when the initializer may exit early. -/
private theorem letIn_val_conf {s : LetValConfSite} (envOk : EnvLabelled s.lc.scope.labels s.lc.env)
    (ok : LetValConfOk s) : ConfStep s.le.cells s.mid.state s.res.state := by
  obtain ⟨r', ev, hr⟩ := Option.map_eq_some_iff.mp ok.evBody
  have hb := ok.valOk.bodyOk
  simp only [CheckEnv.raise, ok.exitTrue, Bool.false_or] at hb
  have ran :=
    runMode (env := s.lc.env) (s :=
      ⟨s.lc.width, s.oracle, (s.le.checkEnv s.lc.scope true).push ⟨s.tree, false⟩ s.ty.isArr,
        s.body, s.bodyOut, s.mid.state.push s.val, r'⟩)
      envOk hb
      (ok.holds.push (c := ⟨s.tree, false⟩) ⟨fun _ => Signal.free_normal ok.free ok.sigEq, nofun⟩)
      ev
  have popped := ran.pop (re := ⟨s.le.cells, true, s.bodyOut⟩)
  have agg := letIn_agg_body ok.vis ok.evB ok.sigEq ok.evBody
  rw [← hr]
  exact ⟨popped.keeps rfl, popped.holds, by simpa [hr] using agg⟩

/-- Leakage evaluation site for `refBound_leak_nil`. This is data. -/
private structure LeakTraceSite where
  /-- leakage evaluation context -/
  lctx : LeakCtx
  /-- starting store -/
  st : State
  /-- emitted leakage trace -/
  trace : LeakTrace

/-- Evaluation of `bound` when `refBound` succeeds emits an empty leakage trace. -/
private theorem refBound_leak_nil {s : LeakTraceSite} {cells : List Cell} {bound : Exp}
    (h : ∃ cd, refBound cells bound = some (.ok cd)) (lk : bound.leak s.lctx s.st = some s.trace) :
    s.trace = [] := by
  obtain ⟨⟨cell, direct⟩, hl⟩ := h
  match refBound_cases hl with
  | .borrow (eq := eq) .. | .atomVar (eq := eq)
      .. =>
    subst eq
    simp only [Exp.leak] at lk
    exact (Option.map_eq_some_iff.mp lk).choose_spec.2.symm
  | .slice (eq := eq) .. =>
    subst eq
    simp only [Exp.leak] at lk
    repeat' split at lk
    all_goals try simp only [reduceCtorEq] at lk
    all_goals exact (Option.some.inj lk).symm
  | .readVar (eq := eq) .. =>
    subst eq
    simp only [Exp.leak, Place.leak] at lk
    split at lk <;> try simp only [reduceCtorEq] at lk
    rename_i _ heq2
    split at heq2 <;> try simp only [reduceCtorEq] at heq2
    obtain ⟨_, _, htr⟩ := Option.map_eq_some_iff.mp lk
    rw [← Option.some.inj heq2] at htr
    exact htr.symm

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

/-- Components of a `.letIn` expression shared across reference- and value-binding helpers. This
is data. -/
private structure LetHead where
  /-- declared binding type -/
  ty : Ty
  /-- bound initializer expression -/
  bound : Exp
  /-- body expression -/
  body : Exp

/-- Premises for `letIn_ref_lock`. This is data. -/
private structure LetRefOk (cfg : LockCfg) (ep : EvalPair) (hd : LetHead) where
  /-- bound cell label -/
  cell : Cell
  /-- optional direct borrow target -/
  direct : Option (Nat × List Nat)
  /-- `refBound` accepts `hd.bound` with `(cell, direct)` -/
  refOk : refBound cfg.le.cells hd.bound = some (.ok (cell, direct))
  /-- body checks with `cell` pushed -/
  bodyOk :
    (cfg.le.push cell (refBoundMode cfg.le.cells cfg.le.mode hd.bound)).check cfg.lc.scope cfg.lopt
        hd.body =
      .ok cfg.le.out
  /-- shared relational evaluation hypotheses -/
  hyp : LockHyp cfg (.letIn hd.ty hd.bound hd.body) ep

/-- Pushing the reference cell produced by `refBound` preserves `RelMode`. -/
private theorem letIn_ref_pushRel {cfg : LockCfg} {ep : EvalPair} {hd : LetHead} {vp : Pair Val}
    (ok : LetRefOk cfg ep hd)
    (hx :
      hd.bound.eval cfg.lc.ctx₁ ep.sp.left.tick =
          some (Outcome.value vp.left ep.sp.left.tick.tick) ∧
        hd.bound.eval cfg.lc.ctx₂ ep.sp.right.tick =
          some (Outcome.value vp.right ep.sp.right.tick.tick)) :
    RelMode
      (((cfg.le.push ok.cell (refBoundMode cfg.le.cells cfg.le.mode hd.bound)).forOpt
            cfg.lopt).modeEnv
        cfg.lc.scope)
      (ep.sp.left.tick.tick.push vp.left) (ep.sp.right.tick.tick.push vp.right) := by
  rw [LockEnv.forOpt_push]
  exact
    ok.hyp.rel.tick.tick.push (sp := ep.sp.tick.tick)
      (ok.hyp.rel.rel.tick.refBound_pushOk (s :=
        ⟨_, ep.sp.tick, ⟨cfg.lc.ctx₁, cfg.lc.ctx₂⟩, vp, cfg.lc.width, hd.bound, ok.cell, ok.direct⟩)
        ⟨rfl, rfl, ok.refOk, hx.1, hx.2⟩)
      (b := refBoundMode cfg.le.cells cfg.le.mode hd.bound) fun lens hm => by
      cases hopt : cfg.lopt with
      | some _ => simp [hopt] at hm
      | none =>
        have hmode : cfg.le.mode = some lens := by simpa [hopt, LockEnv.forOpt] using hm
        dsimp only [refBoundMode]
        rw [hmode]
        exact
          refBound_lensPushOk (ctxs := ⟨cfg.lc.ctx₁, cfg.lc.ctx₂⟩) (sp := ep.sp) (sp' :=
            ep.sp.tick.tick) (vp := vp) (ok.hyp.rel.toLens hm) ok.refOk hx.1 hx.2

/-- Reference-binding case of `.letIn ty bound body`. -/
private theorem letIn_ref_lock {cfg : LockCfg} {ep : EvalPair} {hd : LetHead}
    (ihBody : RelIH cfg.lc.ctx₁ cfg.lc.ctx₂ (LockPost cfg.lc cfg.lopt) hd.body)
    (ok : LetRefOk cfg ep hd) :
    LockMode cfg.lc.scope (cfg.le.forOpt cfg.lopt) ep.op ∧
      LeakEq cfg.lc cfg.lopt (.letIn hd.ty hd.bound hd.body) ep.sp := by
  obtain ⟨x₁, hx₁, step₁⟩ := eval_then ok.hyp.ev₁
  obtain ⟨x₂, hx₂, step₂⟩ := eval_then ok.hyp.ev₂
  obtain ⟨w₁, hw₁, -⟩ :=
    refBound_run (s :=
      ⟨cfg.le.cells, hd.bound, ok.cell, ok.direct, cfg.lc.ctx₁, ep.sp.left.tick, x₁⟩) ok.refOk
      ok.hyp.rel.rel.holds₁.tick hx₁
  obtain ⟨w₂, hw₂, -⟩ :=
    refBound_run (s :=
      ⟨cfg.le.cells, hd.bound, ok.cell, ok.direct, cfg.lc.ctx₂, ep.sp.right.tick, x₂⟩) ok.refOk
      ok.hyp.rel.rel.holds₂.tick hx₂
  dsimp only at hw₁ hw₂
  subst hw₁ hw₂
  obtain ⟨r₁', ey₁, hr₁⟩ := Option.map_eq_some_iff.mp (step₁.normal rfl)
  obtain ⟨r₂', ey₂, hr₂⟩ := Option.map_eq_some_iff.mp (step₂.normal rfl)
  have bodyRes :=
    ihBody ey₁ ey₂ (cfg.le.push ok.cell (refBoundMode cfg.le.cells cfg.le.mode hd.bound)) ok.bodyOk
      (letIn_ref_pushRel (vp := ⟨w₁, w₂⟩) ok ⟨hx₁, hx₂⟩)
      ⟨visits_letBody (s := ⟨cfg.lc.ctx₁, hd.bound, hd.body, ep.sp.left, _, w₁⟩) ok.hyp.vis.1 hx₁
          rfl,
        visits_letBody (s := ⟨cfg.lc.ctx₂, hd.bound, hd.body, ep.sp.right, _, w₂⟩) ok.hyp.vis.2 hx₂
          rfl⟩
      (fun s g m => ok.hyp.calls s g (List.mem_append_right _ m))
      (ok.hyp.leak.sub fun _ m => List.mem_append_right _ m)
  refine ⟨?_, ?_⟩
  · rw [Pair.ext_eq hr₁.symm hr₂.symm]
    exact bodyRes.1.popOpt
  · cases hopt : cfg.lopt with
    | none => simp [LeakEq]
    | some fnLeak =>
      intro tr₁ tr₂ lk₁ lk₂
      simp only [Exp.leak, hx₁, hx₂] at lk₁ lk₂
      rcases hlb₁ :
          hd.bound.leak ⟨cfg.lc.ctx₁, cfg.lc.scope.labels, fnLeak cfg.lc.oracle₁⟩
            ep.sp.left.tick with
          _ | lb₁ <;>
        simp only [hlb₁] at lk₁ <;>
        try cases lk₁
      rcases hlb₂ :
          hd.bound.leak ⟨cfg.lc.ctx₂, cfg.lc.scope.labels, fnLeak cfg.lc.oracle₂⟩
            ep.sp.right.tick with
          _ | lb₂ <;>
        simp only [hlb₂] at lk₂ <;>
        try cases lk₂
      have hnil₁ : lb₁ = [] := refBound_leak_nil (s := ⟨_, _, lb₁⟩) ⟨_, ok.refOk⟩ hlb₁
      have hnil₂ : lb₂ = [] := refBound_leak_nil (s := ⟨_, _, lb₂⟩) ⟨_, ok.refOk⟩ hlb₂
      rw [hnil₁] at lk₁
      rw [hnil₂] at lk₂
      exact map_leak_eq lk₁ lk₂ fun _ _ => by simpa [hopt, Outcome.value] using bodyRes.2

/-- Two-run evaluation premises for `letIn_arr_len_eq`. This is data. -/
private structure LetArrOk (lc : LockCtx) (hd : LetHead) (sp : Pair State)
    (es₁ es₂ : List Val) where
  /-- binding type is an array type -/
  isArr : hd.ty.isArr = true
  /-- both runs visit well-typed terms -/
  vis : VisitsPair lc (.letIn hd.ty hd.bound hd.body) sp
  /-- first run's initializer outcome -/
  x₁ : Outcome
  /-- second run's initializer outcome -/
  x₂ : Outcome
  /-- first run evaluates `hd.bound` to `x₁` -/
  hx₁ : hd.bound.eval lc.ctx₁ sp.left.tick = some x₁
  /-- second run evaluates `hd.bound` to `x₂` -/
  hx₂ : hd.bound.eval lc.ctx₂ sp.right.tick = some x₂
  /-- `x₁` finishes normally with `.agg es₁` -/
  s₁ : x₁.signal = .normal (.agg es₁)
  /-- `x₂` finishes normally with `.agg es₂` -/
  s₂ : x₂.signal = .normal (.agg es₂)

/-- Array-typed `let` initializers produce aggregates of matching length across two typed runs. -/
private theorem letIn_arr_len_eq {lc : LockCtx} {hd : LetHead} {sp : Pair State}
    {es₁ es₂ : List Val} (ok : LetArrOk lc hd sp es₁ es₂) : es₁.length = es₂.length := by
  have his := ok.isArr
  have hv₁ := ok.vis.1
  have hv₂ := ok.vis.2
  cases ht : hd.ty <;> rw [ht] at his hv₁ hv₂ <;> simp [Ty.isArr] at his
  exact
    (letIn_arr_len (visits_root hv₁) ok.hx₁ ok.s₁).trans
      (letIn_arr_len (visits_root hv₂) ok.hx₂ ok.s₂).symm

/-- Premises for `letIn_val_leak`. This is data. -/
private structure LetValLeakOk (cfg : LockCfg) (ep : EvalPair) (hd : LetHead) where
  /-- checked outcome of `hd.bound` -/
  b : Out
  /-- first-stage outcomes of `hd.bound` -/
  xp : Pair Outcome
  /-- first stage locks at `b` -/
  first : LockMode cfg.lc.scope ((cfg.le.forOpt cfg.lopt).withOut b) xp
  /-- first stage emits identical leakage traces -/
  firstLeak : LeakEq cfg.lc cfg.lopt hd.bound ep.sp.tick
  /-- constant-time mode ensures `b.exit = false` -/
  hctEx : cfg.lopt.isSome = true → b.exit = false
  /-- first run evaluates `hd.bound` -/
  hx₁ : hd.bound.eval cfg.lc.ctx₁ ep.sp.left.tick = some xp.left
  /-- second run evaluates `hd.bound` -/
  hx₂ : hd.bound.eval cfg.lc.ctx₂ ep.sp.right.tick = some xp.right
  /-- first run's body transition -/
  step₁ :
    ThenStep (fun v s => (hd.body.eval cfg.lc.ctx₁ (s.push v)).map Outcome.pop) xp.left ep.op.left
  /-- second run's body transition -/
  step₂ :
    ThenStep (fun v s => (hd.body.eval cfg.lc.ctx₂ (s.push v)).map Outcome.pop) xp.right ep.op.right
  /-- normal body evaluation emits identical leakage traces -/
  onBody :
    ∀ (vp : Pair Val) (r₁' r₂' : Outcome),
      b.exit = false →
        xp.left.signal = .normal vp.left →
        xp.right.signal = .normal vp.right →
        hd.body.eval cfg.lc.ctx₁ (xp.left.state.push vp.left) = some r₁' →
        hd.body.eval cfg.lc.ctx₂ (xp.right.state.push vp.right) = some r₂' →
        LeakEq cfg.lc cfg.lopt hd.body ⟨xp.left.state.push vp.left, xp.right.state.push vp.right⟩

/-- Leakage tail for value-binding `.letIn ty bound body`. -/
private theorem letIn_val_leak {cfg : LockCfg} {ep : EvalPair} {hd : LetHead}
    (ok : LetValLeakOk cfg ep hd) :
    LeakEq cfg.lc cfg.lopt (.letIn hd.ty hd.bound hd.body) ep.sp := by
  cases hopt : cfg.lopt with
  | none => simp [LeakEq]
  | some fnLeak =>
    intro tr₁ tr₂ lk₁ lk₂
    have hct := ok.hctEx (by simp [hopt])
    refine
      twoStage_leak (s :=
        ⟨cfg.lc, fnLeak, cfg.le.forOpt (some fnLeak), hd.bound, ok.b, ep.sp, ok.xp, tr₁, tr₂,
          ⟨fun v s l =>
            (hd.body.leak ⟨cfg.lc.ctx₁, cfg.lc.scope.labels, fnLeak cfg.lc.oracle₁⟩ (s.push v)).map
              (l ++ ·),
            fun v s l =>
            (hd.body.leak ⟨cfg.lc.ctx₂, cfg.lc.scope.labels, fnLeak cfg.lc.oracle₂⟩ (s.push v)).map
              (l ++ ·)⟩⟩)
        ⟨by simpa [hopt] using ok.first, by simpa [hopt] using ok.firstLeak, hct, ok.hx₁, ok.hx₂,
          lk₁, lk₂, fun vp _ s₁ s₂ lk₁' lk₂' => ?_⟩
    obtain ⟨r₁', ey₁, _⟩ := Option.map_eq_some_iff.mp (ok.step₁.normal s₁)
    obtain ⟨r₂', ey₂, _⟩ := Option.map_eq_some_iff.mp (ok.step₂.normal s₂)
    exact
      map_leak_eq lk₁' lk₂' fun _ _ => by simpa [hopt] using ok.onBody vp r₁' r₂' hct s₁ s₂ ey₁ ey₂

/-- Premises for `letIn_val_lock`. This is data. -/
private structure LetValLockOk (cfg : LockCfg) (ep : EvalPair) (hd : LetHead) where
  /-- checked outcome of `hd.bound` -/
  b : Out
  /-- checked outcome of `hd.body` -/
  o : Out
  /-- label tree assigned to the bound cell -/
  t : LabelTree
  /-- underlying `checkMode` inversion witness -/
  valOk :
    LetInValOk ((cfg.le.forOpt cfg.lopt).checkEnv cfg.lc.scope false) hd.ty hd.bound hd.body
      cfg.le.out b o t
  /-- initializer checks under `cfg.lopt` -/
  hbChk : (cfg.le.withOut b).check cfg.lc.scope cfg.lopt hd.bound = .ok b
  /-- body checks under `cfg.lopt` when `b` does not exit -/
  hbodyChk :
    b.exit = false →
      ((cfg.le.withOut o).push ⟨t, false⟩ hd.ty.isArr).check cfg.lc.scope cfg.lopt hd.body = .ok o
  /-- constant-time mode ensures `b.exit = false` -/
  hctEx : cfg.lopt.isSome = true → b.exit = false
  /-- shared relational evaluation hypotheses -/
  hyp : LockHyp cfg (.letIn hd.ty hd.bound hd.body) ep

/-- Intermediate state after evaluating the bound initializer in `letIn_val_lock`. This is data. -/
private structure LetValBodyOk (cfg : LockCfg) (ep : EvalPair) (hd : LetHead) where
  /-- enclosing value-binding premises -/
  val : LetValLockOk cfg ep hd
  /-- initializer outcomes -/
  xp : Pair Outcome
  /-- normal initializer values -/
  vp : Pair Val
  /-- body outcomes before popping the bound cell -/
  rp : Pair Outcome
  /-- initializer does not exit early -/
  be : val.b.exit = false
  /-- initializer locks at `val.b` -/
  first : LockMode cfg.lc.scope ((cfg.le.forOpt cfg.lopt).withOut val.b) xp
  /-- first run's initializer signal is reference-free -/
  f₁ : xp.left.signal.free = true
  /-- second run's initializer signal is reference-free -/
  f₂ : xp.right.signal.free = true
  /-- first run evaluates `hd.bound` to `xp.left` -/
  hx₁ : hd.bound.eval cfg.lc.ctx₁ ep.sp.left.tick = some xp.left
  /-- second run evaluates `hd.bound` to `xp.right` -/
  hx₂ : hd.bound.eval cfg.lc.ctx₂ ep.sp.right.tick = some xp.right
  /-- first run's initializer finishes normally with `vp.left` -/
  s₁ : xp.left.signal = .normal vp.left
  /-- second run's initializer finishes normally with `vp.right` -/
  s₂ : xp.right.signal = .normal vp.right
  /-- first run evaluates `hd.body` to `rp.left` -/
  ey₁ : hd.body.eval cfg.lc.ctx₁ (xp.left.state.push vp.left) = some rp.left
  /-- second run evaluates `hd.body` to `rp.right` -/
  ey₂ : hd.body.eval cfg.lc.ctx₂ (xp.right.state.push vp.right) = some rp.right

/-- Body step of `letIn_val_lock` once the bound initializer finishes normally without early exit. -/
private theorem letIn_val_body {cfg : LockCfg} {ep : EvalPair} {hd : LetHead}
    (ihBody : RelIH cfg.lc.ctx₁ cfg.lc.ctx₂ (LockPost cfg.lc cfg.lopt) hd.body)
    (ok : LetValBodyOk cfg ep hd) :
    LockMode cfg.lc.scope
        (((cfg.le.withOut ok.val.o).push ⟨ok.val.t, false⟩ hd.ty.isArr).forOpt cfg.lopt) ok.rp ∧
      LeakEq cfg.lc cfg.lopt hd.body
        ⟨ok.xp.left.state.push ok.vp.left, ok.xp.right.state.push ok.vp.right⟩ :=
  ihBody ok.ey₁ ok.ey₂ ((cfg.le.withOut ok.val.o).push ⟨ok.val.t, false⟩ hd.ty.isArr)
    (ok.val.hbodyChk ok.be)
    (by
      rw [LockEnv.forOpt_push]
      exact
        ok.first.rel.push_free (tree := ok.val.t) (fixedLen := hd.ty.isArr) (vp := ok.vp)
          (Signal.free_normal ok.f₁ ok.s₁) (Signal.free_normal ok.f₂ ok.s₂)
          (ok.val.valOk.raised ok.vp.left ok.vp.right
            (by simpa [ok.s₁, ok.s₂, Agree] using ok.first.agree ok.be))
          fun _ ha es₁ es₂ h1 h2 =>
          letIn_arr_len_eq
            ⟨ha, ok.val.hyp.vis, ok.xp.left, ok.xp.right, ok.hx₁, ok.hx₂, by simpa [h1] using ok.s₁,
              by simpa [h2] using ok.s₂⟩)
    ⟨visits_letBody (s := ⟨cfg.lc.ctx₁, hd.bound, hd.body, ep.sp.left, ok.xp.left, ok.vp.left⟩)
        ok.val.hyp.vis.1 ok.hx₁ ok.s₁,
      visits_letBody (s := ⟨cfg.lc.ctx₂, hd.bound, hd.body, ep.sp.right, ok.xp.right, ok.vp.right⟩)
        ok.val.hyp.vis.2 ok.hx₂ ok.s₂⟩
    (fun s g m => ok.val.hyp.calls s g (List.mem_append_right _ m))
    (ok.val.hyp.leak.sub fun _ m => List.mem_append_right _ m)

/-- Value-binding case of `.letIn ty bound body`. -/
private theorem letIn_val_lock {cfg : LockCfg} {ep : EvalPair} {hd : LetHead}
    (envOk : EnvLabelled cfg.lc.scope.labels cfg.lc.env)
    (ih :
      RelIH cfg.lc.ctx₁ cfg.lc.ctx₂ (LockPost cfg.lc cfg.lopt) hd.bound ∧
        RelIH cfg.lc.ctx₁ cfg.lc.ctx₂ (LockPost cfg.lc cfg.lopt) hd.body)
    (ok : LetValLockOk cfg ep hd) :
    LockMode cfg.lc.scope (cfg.le.forOpt cfg.lopt) ep.op ∧
      LeakEq cfg.lc cfg.lopt (.letIn hd.ty hd.bound hd.body) ep.sp := by
  obtain ⟨x₁, hx₁, step₁⟩ := eval_then ok.hyp.ev₁
  obtain ⟨x₂, hx₂, step₂⟩ := eval_then ok.hyp.ev₂
  have firstRes :=
    ih.1 hx₁ hx₂ (cfg.le.withOut ok.b) ok.hbChk ok.hyp.rel.tick
      ⟨fun _ m => ok.hyp.vis.1 _ (.tail _ (List.mem_append_left _ m)), fun _ m =>
        ok.hyp.vis.2 _ (.tail _ (List.mem_append_left _ m))⟩
      (fun s g m => ok.hyp.calls s g (List.mem_append_left _ m))
      (ok.hyp.leak.sub fun _ m => List.mem_append_left _ m)
  let ce := (cfg.le.forOpt cfg.lopt).checkEnv cfg.lc.scope false
  have f₁ :=
    (runMode (env := cfg.lc.env) (s :=
        ⟨cfg.lc.width, cfg.lc.oracle₁, ce, hd.bound, ok.b, ep.sp.left.tick, x₁⟩) envOk
        ok.valOk.boundOk ok.hyp.rel.rel.holds₁.tick hx₁).free
  have f₂ :=
    (runMode (env := cfg.lc.env) (s :=
        ⟨cfg.lc.width, cfg.lc.oracle₂, ce, hd.bound, ok.b, ep.sp.right.tick, x₂⟩) envOk
        ok.valOk.boundOk ok.hyp.rel.rel.holds₂.tick hx₂).free
  have conf₁ {v} be s₁ k₁ :=
    letIn_val_conf (s :=
      ⟨cfg.lc, cfg.le.forOpt cfg.lopt, hd.ty, hd.bound, hd.body, ok.b, ok.o, ok.t, cfg.lc.oracle₁,
        ep.sp.left, x₁, ep.op.left, v⟩)
      envOk ⟨ok.valOk, be, firstRes.1.rel.rel.holds₁, f₁, ok.hyp.vis.1, hx₁, s₁, k₁⟩
  have conf₂ {v} be s₂ k₂ :=
    letIn_val_conf (s :=
      ⟨cfg.lc, cfg.le.forOpt cfg.lopt, hd.ty, hd.bound, hd.body, ok.b, ok.o, ok.t, cfg.lc.oracle₂,
        ep.sp.right, x₂, ep.op.right, v⟩)
      envOk ⟨ok.valOk, be, firstRes.1.rel.rel.holds₂, f₂, ok.hyp.vis.2, hx₂, s₂, k₂⟩
  refine
    ⟨?_,
      letIn_val_leak
        ⟨ok.b, ⟨x₁, x₂⟩, firstRes.1, firstRes.2, ok.hctEx, hx₁, hx₂, step₁, step₂,
          fun vp r₁' r₂' be s₁ s₂ ey₁ ey₂ =>
          (letIn_val_body ih.2
              ⟨ok, ⟨x₁, x₂⟩, vp, ⟨r₁', r₂'⟩, be, firstRes.1, f₁, f₂, hx₁, hx₂, s₁, s₂, ey₁,
                ey₂⟩).2⟩⟩
  refine
    lock_twoStage (s :=
      ⟨cfg.lc.scope, cfg.le.forOpt cfg.lopt, ok.b, ⟨x₁, x₂⟩, ep.op,
        ⟨fun v s => (hd.body.eval cfg.lc.ctx₁ (s.push v)).map Outcome.pop, fun v s =>
          (hd.body.eval cfg.lc.ctx₂ (s.push v)).map Outcome.pop⟩⟩)
      ⟨firstRes.1, fun e =>
        (Bool.or_eq_false_iff.mp (by simpa [LockEnv.forOpt, ok.valOk.outEq, Out.at] using e)).1,
        step₁, step₂, fun be _ => conf₁ be, fun be _ => conf₂ be, fun vp s₁ s₂ k₁ k₂ => ?_⟩
  rw [(cfg.le.forOpt cfg.lopt).eq_withOut ok.valOk.outEq]
  cases be : ok.b.exit
  · obtain ⟨r₁', ey₁, hr₁⟩ := Option.map_eq_some_iff.mp k₁
    obtain ⟨r₂', ey₂, hr₂⟩ := Option.map_eq_some_iff.mp k₂
    rw [Pair.ext_eq hr₁.symm hr₂.symm]
    exact
      (letIn_val_body ih.2
            ⟨ok, ⟨x₁, x₂⟩, vp, ⟨r₁', r₂'⟩, be, firstRes.1, f₁, f₂, hx₁, hx₂, s₁, s₂, ey₁,
              ey₂⟩).1.popOpt.mono_at
        (val := ok.o.tree) (exit := false || ok.o.exit) (fun e => (Bool.or_eq_false_iff.mp e).2)
        fun _ _ _ hv => hv
  · exact
      lock_keeps (le := (cfg.le.forOpt cfg.lopt).withOut (.at false ok.o.tree (true || ok.o.exit)))
        (sp := ⟨x₁.state, x₂.state⟩) firstRes.1.rel (conf₁ be s₁ k₁) (conf₂ be s₂ k₂)
        (by simp [Out.at])

/-- Let-binding expressions `.letIn ty bound body` lock and preserve leakage traces. -/
private theorem letIn_lock {lc : LockCtx} {lopt : Option LeakFn}
    (envOk : EnvLabelled lc.scope.labels lc.env) {ty : Ty} {bound body : Exp} :
    RelIH lc.ctx₁ lc.ctx₂ (LockPost lc lopt) bound →
      RelIH lc.ctx₁ lc.ctx₂ (LockPost lc lopt) body →
      RelIH lc.ctx₁ lc.ctx₂ (LockPost lc lopt) (.letIn ty bound body) := by
  intro ihBound ihBody st₁ st₂ r₁ r₂ ev₁ ev₂ le h rel vis calls leakAssm
  have hyp : LockHyp ⟨lc, lopt, le⟩ (.letIn ty bound body) ⟨⟨st₁, st₂⟩, ⟨r₁, r₂⟩⟩ :=
    ⟨rel, vis, calls, leakAssm, ev₁, ev₂⟩
  cases lopt with
  | none =>
    cases checkMode_letIn h with
    | byRef cell direct refOk bodyOk =>
      exact
        letIn_ref_lock (cfg := ⟨lc, none, le⟩) (hd := ⟨ty, bound, body⟩) ihBody
          ⟨cell, direct, refOk, bodyOk, hyp⟩
    | byVal b o t valOk =>
      exact
        letIn_val_lock (cfg := ⟨lc, none, le⟩) (hd := ⟨ty, bound, body⟩) envOk ⟨ihBound, ihBody⟩
          ⟨b, o, t, valOk, valOk.boundOk, fun be => by
            simpa [CheckEnv.raise, be] using valOk.bodyOk, nofun, hyp⟩
  | some fnLeak =>
    simp only [LockEnv.check, ctCheck] at h
    split at h
    · rename_i hrb
      obtain ⟨cd, hlab, hbody⟩ := bind_eq_ok h
      exact
        letIn_ref_lock (cfg := ⟨lc, some fnLeak, le⟩) (hd := ⟨ty, bound, body⟩) ihBody
          ⟨cd.1, cd.2, by rw [hrb, hlab], letIn_ref_body_ok hbody, hyp⟩
    · rename_i hnoRef
      obtain ⟨b, hb, hbody⟩ := bind_eq_ok h
      have hbEx := leakAssm.1.exitFalse hb
      simp only [hbEx, Bool.false_or] at hbody
      obtain ⟨o, ho, hout⟩ := bind_eq_ok hbody
      obtain ⟨t, mono, ho'⟩ := retryBody_mono ho
      exact
        letIn_val_lock (cfg := ⟨lc, some fnLeak, le⟩) (hd := ⟨ty, bound, body⟩) envOk
          ⟨ihBound, ihBody⟩
          ⟨b, o, t,
            ⟨hnoRef, leakAssm.1.impliesCheck hb, mono, by
              simpa [CheckEnv.check, CheckEnv.raise, CheckEnv.push, hbEx, pushMode, check] using
                leakAssm.1.impliesCheck ho',
              by simpa [hbEx] using (Except.ok.inj hout).symm⟩,
            hb, fun _ => ho', fun _ => hbEx, hyp⟩

/-! ## Branching terms -/

/-- Premises for `lock_branch`. This is data. -/
private structure BranchOk (lc : LockCtx) (le : LockEnv) (e : Exp) (ep : EvalPair) (Q : Prop) where
  /-- environment satisfies `EnvLabelled` -/
  envOk : EnvLabelled lc.scope.labels lc.env
  /-- secrecy bit of the branch discriminant -/
  secret : Bool
  /-- starting stores satisfy the relational mode invariant -/
  rel : RelMode (le.modeEnv lc.scope) ep.sp.left ep.sp.right
  /-- both runs visit only well-typed subterms -/
  vis : VisitsPair lc e ep.sp
  /-- first run evaluates `e` to `ep.op.left` -/
  ev₁ : e.eval lc.ctx₁ ep.sp.left = some ep.op.left
  /-- second run evaluates `e` to `ep.op.right` -/
  ev₂ : e.eval lc.ctx₂ ep.sp.right = some ep.op.right
  /-- public discriminant proves both `LockMode` and `Q` directly -/
  onPub : secret = false → LockMode lc.scope le ep.op ∧ Q
  /-- secret discriminant allows re-checking `e` under `pc = true` with the same exit flag -/
  onSecChk :
    secret = true → ∃ out', (le.checkEnv lc.scope true).check e = .ok out' ∧ out'.exit = le.out.exit
  /-- secret discriminant with no early exit yields agreeing normal values -/
  onSecVal :
    secret = true →
      le.out.exit = false →
      ∀ vp : Pair Val,
        ep.op.left.signal = .normal vp.left →
          ep.op.right.signal = .normal vp.right → ValAgree le.out.tree vp.left vp.right
  /-- secret discriminant discharges `Q` -/
  onSecQ : secret = true → Q

/-- A branching expression satisfies `LockMode ∧ Q` when its public case proves both directly and
its secret case re-checks under `pc = true` so both runs are confined while `Q` holds vacuously. -/
private theorem lock_branch {lc : LockCtx} {le : LockEnv} {e : Exp} {ep : EvalPair} {Q : Prop}
    (br : BranchOk lc le e ep Q) : LockMode lc.scope le ep.op ∧ Q := by
  cases hsec : br.secret with
  | false => exact br.onPub hsec
  | true =>
    obtain ⟨out', hchk, hexit⟩ := br.onSecChk hsec
    have mkRan {o st r} (hh : Holds le.cells st)
      (he : e.eval ⟨lc.width, lc.env o, o⟩ st = some r) :=
      (runMode (env := lc.env) (s := ⟨lc.width, o, le.checkEnv lc.scope true, e, out', st, r⟩)
            br.envOk hchk hh he).sub
        (outer := ⟨le.cells, true, le.out⟩) rfl (fun _ => Keeps.refl _ _) id fun _ x =>
        hexit.symm.trans x
    have ran₁ := mkRan br.rel.rel.holds₁ br.ev₁
    have ran₂ := mkRan br.rel.rel.holds₂ br.ev₂
    refine
      ⟨⟨br.rel.confined (sp := ep.sp) (sp' := ep.op.states)
            ⟨ran₁.keeps rfl, ran₁.holds, visits_agg br.vis.1 br.ev₁⟩
            ⟨ran₂.keeps rfl, ran₂.holds, visits_agg br.vis.2 br.ev₂⟩,
          fun he => ?_⟩,
        br.onSecQ hsec⟩
    obtain ⟨v₁, h₁⟩ := ran₁.normal rfl he
    obtain ⟨v₂, h₂⟩ := ran₂.normal rfl he
    rw [h₁, h₂]
    exact br.onSecVal hsec he ⟨v₁, v₂⟩ h₁ h₂

/-- Any two values agree at an outcome whose tree is raised by `secret = true`. -/
private theorem valAgree_of_raised_secret {tree : LabelTree} {secret exit : Bool}
    (hsec : secret = true) (v₁ v₂ : Val) :
    ValAgree (Out.at false (tree.raise secret) exit).tree v₁ v₂ :=
  ValAgree.of_allSecret (LabelTree.allSecret_raise_tree _ _ (LabelTree.allSecret_raise _ hsec))

/-- Unified inversion for `le.check lc.scope lopt (.ite c t f) = .ok le.out`. -/
private theorem checkOpt_ite {lc : LockCtx} {lopt : Option LeakFn} {le : LockEnv} {c : Atom}
    {t f : Exp} :
    LeakAssm lc lopt (Lower.callSites (.ite c t f)) →
      le.check lc.scope lopt (.ite c t f) = .ok le.out →
      ∃ lc' outs,
        OptUnpack (IteOk ((le.forOpt lopt).checkEnv lc.scope false) c t f le.out outs lc')
          (lc'.isSecret = false →
            (le.withOut outs.left).check lc.scope lopt t = .ok outs.left ∧
              (le.withOut outs.right).check lc.scope lopt f = .ok outs.right)
          (lopt.isSome = true → lc'.isSecret = false) := by
  intro leakAssm h
  cases lopt with
  | none =>
    obtain ⟨lc', outs, icOk⟩ := checkMode_ite h
    exact
      ⟨lc', outs,
        ⟨icOk, fun hsec =>
          ⟨by simpa [CheckEnv.raise, hsec] using icOk.thenOk, by
            simpa [CheckEnv.raise, hsec] using icOk.elseOk⟩,
          nofun⟩⟩
  | some
    _ =>
    obtain ⟨lc', hlc, h'⟩ := bind_eq_ok (by simpa only [LockEnv.check, ctCheck] using h)
    obtain ⟨hpub, h'⟩ := guard_ok h'
    obtain ⟨ot, hot, h'⟩ := bind_eq_ok h'
    obtain ⟨oe, hoe, hout⟩ := bind_eq_ok h'
    exact
      ⟨lc', ⟨ot, oe⟩,
        ⟨⟨hlc, by simpa [CheckEnv.raise, hpub] using leakAssm.1.impliesCheck hot, by
            simpa [CheckEnv.raise, hpub] using leakAssm.1.impliesCheck hoe, by
            simpa [hpub, LabelTree.raise_false] using (Except.ok.inj hout).symm⟩,
          fun _ => ⟨hot, hoe⟩, fun _ => hpub⟩⟩

/-- Lifts `LeakEq` from a selected branch expression `br` to an enclosing branching expression `e`
when both runs' `e.leak` map a shared trace prefix onto `br.leak`. -/
private theorem LeakEq.of_map {lc : LockCtx} {lopt : Option LeakFn} {e br : Exp} {sp : Pair State}
    (hlk : LeakEq lc lopt br sp.tick)
    (h :
      ∀ fnLeak : LeakFn,
        ∃ f : LeakTrace → LeakTrace,
          e.leak ⟨lc.ctx₁, lc.scope.labels, fnLeak lc.oracle₁⟩ sp.left =
              (br.leak ⟨lc.ctx₁, lc.scope.labels, fnLeak lc.oracle₁⟩ sp.left.tick).map f ∧
            e.leak ⟨lc.ctx₂, lc.scope.labels, fnLeak lc.oracle₂⟩ sp.right =
              (br.leak ⟨lc.ctx₂, lc.scope.labels, fnLeak lc.oracle₂⟩ sp.right.tick).map f) :
    LeakEq lc lopt e sp := by
  cases lopt with
  | none => trivial
  | some fnLeak =>
    intro _ _ lk₁ lk₂
    obtain ⟨_, h₁, h₂⟩ := h fnLeak
    exact map_leak_eq (by simpa only [h₁] using lk₁) (by simpa only [h₂] using lk₂) fun _ _ => hlk

/-- Conditional expressions `.ite c t f` lock and preserve leakage traces. -/
private theorem ite_lock {lc : LockCtx} {lopt : Option LeakFn}
    (envOk : EnvLabelled lc.scope.labels lc.env) {c : Atom} {t f : Exp} :
    RelIH lc.ctx₁ lc.ctx₂ (LockPost lc lopt) t →
      RelIH lc.ctx₁ lc.ctx₂ (LockPost lc lopt) f →
      RelIH lc.ctx₁ lc.ctx₂ (LockPost lc lopt) (.ite c t f) := by
  intro ihT ihF st₁ st₂ r₁ r₂ ev₁ ev₂ le h rel vis calls leakAssm
  obtain ⟨lc', outs, ok⟩ := checkOpt_ite leakAssm h
  rw [(le.forOpt lopt).eq_withOut ok.base.outEq]
  refine
    lock_branch (le := (le.forOpt lopt).withOut _) (ep := ⟨⟨st₁, st₂⟩, ⟨r₁, r₂⟩⟩)
      ⟨envOk, lc'.isSecret, rel, vis, ev₁, ev₂, fun hsec => ?_, fun hsec => ?_, fun hsec _ vp _ _ =>
        valAgree_of_raised_secret hsec vp.left vp.right, fun hsec => by
        cases lopt with
        | none => trivial
        | some _ => exact absurd (ok.ct rfl) (by simp [hsec])⟩
  · have sc := rel.rel.atom_scalar (q := ⟨lc.width, c, lc'⟩) (ty := .bool) ⟨ok.base.condOk, hsec⟩
    have ev₁' := ev₁
    have ev₂' := ev₂
    dsimp only [Exp.eval] at ev₁' ev₂'
    rcases hc₁ : c.evalScalar lc.width st₁.cells .bool with _ | b <;> rw [hc₁] at ev₁' sc <;>
      try cases ev₁'
    have hc₂ : c.evalScalar lc.width st₂.cells .bool = some b := sc.symm
    rw [hc₂] at ev₂'
    rw [hsec, LabelTree.raise_false]
    match b with
    |
    1 =>
      have res :=
        ihT ev₁' ev₂' (le.withOut outs.left) (ok.sub hsec).1 rel.tick
          ⟨fun _ m => vis.1 _ (by simpa [visits, hc₁] using Or.inr m), fun _ m =>
            vis.2 _ (by simpa [visits, hc₂] using Or.inr m)⟩
          (fun _ _ m => calls _ _ (List.mem_append_left _ m))
          (leakAssm.sub fun _ m => List.mem_append_left _ m)
      exact
        ⟨res.1.mono_at (fun e => (Bool.or_eq_false_iff.mp e).1) fun _ _ _ hv =>
            ValAgree.mono (LabelTree.le_join_left _ _) hv,
          res.2.of_map (e := .ite c t f) fun _ =>
            ⟨(.branch true :: ·), by simp [Exp.leak, hc₁], by simp [Exp.leak, hc₂]⟩⟩
    |
    0 =>
      have res :=
        ihF ev₁' ev₂' (le.withOut outs.right) (ok.sub hsec).2 rel.tick
          ⟨fun _ m => vis.1 _ (by simpa [visits, hc₁] using Or.inr m), fun _ m =>
            vis.2 _ (by simpa [visits, hc₂] using Or.inr m)⟩
          (fun _ _ m => calls _ _ (List.mem_append_right _ m))
          (leakAssm.sub fun _ m => List.mem_append_right _ m)
      exact
        ⟨res.1.mono_at (fun e => (Bool.or_eq_false_iff.mp e).2) fun _ _ _ hv =>
            ValAgree.mono (LabelTree.le_join_right _ _) hv,
          res.2.of_map (e := .ite c t f) fun _ =>
            ⟨(.branch false :: ·), by simp [Exp.leak, hc₁], by simp [Exp.leak, hc₂]⟩⟩
    | _ + 2 => cases ev₁'
  · refine
      ⟨.at true ((outs.left.tree.join outs.right.tree).raise true)
          (outs.left.exit || outs.right.exit),
        ?_, rfl⟩
    simp [CheckEnv.check, checkMode, checkIteWith, ok.base.condOk, hsec,
      show checkMode lc.scope (le.forOpt lopt).cells (le.forOpt lopt).mode true t = .ok outs.left by
          simpa [CheckEnv.check, CheckEnv.raise, hsec] using ok.base.thenOk,
      show checkMode lc.scope (le.forOpt lopt).cells (le.forOpt lopt).mode true f = .ok outs.right
          by simpa [CheckEnv.check, CheckEnv.raise, hsec] using ok.base.elseOk,
      bind, Except.bind, pure, Except.pure]

/-- `CtRefines.impliesCheck` lifts structurally to `ctCheckArms` under a public program counter. -/
private theorem ctCheckArms_implies {scope : Scope} (ct : CtRefines scope) {cells : List Cell}
    {arms : ExpList} {out : Out} (h : ctCheckArms scope cells false arms = .ok out) :
    checkArms scope cells false arms = .ok out := by
  match arms with
  | .nil => exact h
  | .cons _ tl =>
    obtain ⟨o, ho, h'⟩ := bind_eq_ok (by simpa only [ctCheckArms] using h)
    obtain ⟨os, hos, hout⟩ := bind_eq_ok h'
    simp [checkArms, checkArmsMode, checkArmsCons, ct.impliesCheck ho,
      ctCheckArms_implies ct (arms := tl) hos]
    exact hout

/-- Unified inversion for `le.check lc.scope lopt (.matchEnum p arms) = .ok le.out`. -/
private theorem checkOpt_matchEnum {lc : LockCtx} {lopt : Option LeakFn} {le : LockEnv} {p : Place}
    {arms : ExpList} :
    LeakAssm lc lopt (Lower.callSites (.matchEnum p arms)) →
      le.check lc.scope lopt (.matchEnum p arms) = .ok le.out →
      ∃ l oa,
        OptUnpack (MatchOk ((le.forOpt lopt).checkEnv lc.scope false) p arms le.out oa l)
          ((l.tree.isSecret || l.index) = false →
            (le.push ⟨.leaf false, false⟩ false).checkArms lc.scope lopt arms = .ok oa)
          (lopt.isSome = true → (l.tree.isSecret || l.index) = false) := by
  intro leakAssm h
  cases lopt with
  | none =>
    obtain ⟨l, oa, mcOk⟩ := checkMode_matchEnum h
    exact
      ⟨l, oa,
        ⟨mcOk, fun hpub => by
          obtain ⟨e1, e2⟩ := Bool.or_eq_false_iff.mp hpub
          simpa [CheckEnv.enter, Bool.false_or, e1, e2] using mcOk.armsOk, nofun⟩⟩
  | some _ =>
    obtain ⟨l, hl, h'⟩ := bind_eq_ok (by simpa only [LockEnv.check, ctCheck] using h)
    obtain ⟨hpub, h'⟩ := guard_ok h'
    obtain ⟨oa, hoa, hout⟩ := bind_eq_ok h'
    obtain ⟨e1, e2⟩ := Bool.or_eq_false_iff.mp hpub
    have hctArms := unbind_ok hoa
    exact
      ⟨l, oa,
        ⟨⟨hl, by
            simpa [CheckEnv.checkArms, CheckEnv.enter, Bool.false_or, e1, e2, pushMode,
              checkArms] using ctCheckArms_implies leakAssm.1 hctArms,
            by
            simpa [Bool.false_or, e1, e2, LabelTree.raise_false] using (Except.ok.inj hout).symm⟩,
          fun _ => hctArms, fun _ => hpub⟩⟩

/-- Contrapositive of a boolean exit implication. -/
private theorem exitFalse_of_imp {a b : Bool} (h : a = true → b = true) (hb : b = false) :
    a = false := by
  cases a
  · rfl
  · exact absurd (h rfl) (by simp [hb])

/-- Scrutinee place and arm list of a `.matchEnum` expression. This is data. -/
private structure MatchHead where
  /-- scrutinee place -/
  place : Place
  /-- match arms -/
  arms : ExpList

/-- Premises for `matchEnum_pub_lock`. This is data. -/
private structure MatchPubOk (cfg : LockCfg) (ep : EvalPair) (hd : MatchHead) (oa : Out) where
  /-- checked label of the scrutinee place -/
  l : PlaceLabel
  /-- `placeLabel` accepts `hd.place` with `l` -/
  scrutOk : placeLabel cfg.le.cells hd.place = .ok l
  /-- scrutinee label and index are public -/
  inner : (l.tree.isSecret || l.index) = false
  /-- arms check with the payload cell pushed -/
  armsChk :
    (cfg.le.push ⟨.leaf false, false⟩ false).checkArms cfg.lc.scope cfg.lopt hd.arms = .ok oa
  /-- shared relational evaluation hypotheses -/
  hyp : LockHyp cfg (.matchEnum hd.place hd.arms) ep

/-- Premises for `matchEnum_pub_leak`. This is data. -/
private structure MatchPubLeakOk (cfg : LockCfg) (ep : EvalPair) (hd : MatchHead) (oa : Out) where
  /-- enclosing public-match premises -/
  pub : MatchPubOk cfg ep hd oa
  /-- resolved scrutinee path -/
  path : Path
  /-- matched enum tag -/
  tag : Nat
  /-- matched enum payload -/
  payload : Val
  /-- selected arm expression -/
  arm : Exp
  /-- first store resolves `hd.place` to `path` -/
  hp₁ : hd.place.resolve cfg.lc.width ep.sp.left = some path
  /-- second store resolves `hd.place` to `path` -/
  hp₂ : hd.place.resolve cfg.lc.width ep.sp.right = some path
  /-- first store reads `.enum tag payload` at `path` -/
  hg₁ : ep.sp.left.get path = some (.enum tag payload)
  /-- second store reads `.enum tag payload` at `path` -/
  hg₂ : ep.sp.right.get path = some (.enum tag payload)
  /-- `tag` selects `arm` -/
  hat : ExpList.armAt hd.arms tag = some arm
  /-- selected arm emits identical leakage traces -/
  armLeak : LeakEq cfg.lc cfg.lopt arm ⟨ep.sp.left.tick.push payload, ep.sp.right.tick.push payload⟩

/-- Leakage tail for public-scrutinee `.matchEnum p arms`. -/
private theorem matchEnum_pub_leak {cfg : LockCfg} {ep : EvalPair} {hd : MatchHead} {oa : Out}
    (ok : MatchPubLeakOk cfg ep hd oa) :
    LeakEq cfg.lc cfg.lopt (.matchEnum hd.place hd.arms) ep.sp := by
  have e2 := (Bool.or_eq_false_iff.mp ok.pub.inner).2
  cases hopt : cfg.lopt with
  | none => simp [LeakEq]
  | some _ =>
    intro _ _ lk₁ lk₂
    simp only [Exp.leak, ok.hp₁, ok.hp₂] at lk₁ lk₂
    rw [Place.leak_eq (pc := ⟨cfg.lc.width, hd.place, ok.pub.l⟩) ok.pub.hyp.rel.rel ok.pub.scrutOk
        e2] at lk₁
    rcases hlp : hd.place.leak cfg.lc.width ep.sp.right with _ | lp <;>
      simp only [hlp] at lk₁ lk₂ <;>
      try cases lk₁
    simp only [ok.hg₁, ok.hg₂, armAt_leakArm ok.hat] at lk₁ lk₂
    exact map_leak_eq lk₁ lk₂ fun _ _ => by simpa [hopt] using ok.armLeak

/-- Public-scrutinee case of `.matchEnum p arms`. -/
private theorem matchEnum_pub_lock {cfg : LockCfg} {ep : EvalPair} {hd : MatchHead} {oa : Out}
    (ihArms : ArmsRelIH cfg.lc.ctx₁ cfg.lc.ctx₂ (LockPost cfg.lc cfg.lopt) hd.arms)
    (ok : MatchPubOk cfg ep hd oa) :
    LockMode cfg.lc.scope ((cfg.le.forOpt cfg.lopt).withOut (.at false oa.tree oa.exit)) ep.op ∧
      LeakEq cfg.lc cfg.lopt (.matchEnum hd.place hd.arms) ep.sp := by
  obtain ⟨e1, e2⟩ := Bool.or_eq_false_iff.mp ok.inner
  have ev₁ := ok.hyp.ev₁
  have ev₂ := ok.hyp.ev₂
  dsimp only [Exp.eval] at ev₁ ev₂
  rcases hp₁ : hd.place.resolve cfg.lc.width ep.sp.left with _ | path <;> simp only [hp₁] at ev₁ <;>
    try cases ev₁
  have hp₂ : hd.place.resolve cfg.lc.width ep.sp.right = some path :=
    (ok.hyp.rel.rel.resolve_eq (pc := ⟨cfg.lc.width, hd.place, ok.l⟩)
          ⟨ok.scrutOk, LabelTree.not_allSecret_of_not_isSecret e1, e2⟩).symm.trans
      hp₁
  have hget := ok.hyp.rel.rel.lies (q := ⟨cfg.lc.width, hd.place, ok.l, path⟩) ⟨ok.scrutOk, hp₁⟩ e1
  rcases hg₁ : ep.sp.left.get path with _ | v <;> simp only [hg₁] at ev₁ hget <;> try cases ev₁
  cases v <;> try cases ev₁
  rename_i tag payload
  have hg₂ : ep.sp.right.get path = some (.enum tag payload) := hget.symm
  simp only [hp₂, hg₂] at ev₂
  obtain ⟨o₁, ho₁, hr₁⟩ := Option.map_eq_some_iff.mp ev₁
  obtain ⟨arm, hat, evA₁⟩ := evalArm_some ho₁
  rw [armAt_evalArm hat] at ev₂
  obtain ⟨o₂, evA₂, hr₂⟩ := Option.map_eq_some_iff.mp ev₂
  obtain ⟨oarm, aok, harmChk⟩ :=
    checkArms_armAt (cfg := ⟨cfg.lc, cfg.lopt, cfg.le.push ⟨.leaf false, false⟩ false⟩) (s :=
      ⟨hd.arms, tag, arm⟩) ok.armsChk hat fun hs => by
      cases hopt : cfg.lopt with
      | none => simp [hopt] at hs
      | some _ => exact (by simpa [hopt] using ok.hyp.leak : LeakAssm cfg.lc (some _) _).1
  have free : refFree payload = true := by
    simpa [pointsBelow] using
      ok.hyp.rel.rel.holds₂.get_free (pr := ⟨path, ok.l.tree, .enum tag payload⟩)
        (ok.hyp.rel.rel.holds₂.resolve (q := ⟨cfg.lc.width, hd.place, ok.l, path⟩)
          ⟨ok.scrutOk, hp₂⟩)
        hg₂
  have res :=
    ihArms hat evA₁ evA₂ ((cfg.le.withOut oarm).push ⟨.leaf false, false⟩ false) harmChk
      (by
        rw [LockEnv.forOpt_push]
        exact
          ok.hyp.rel.tick.push_free (tree := .leaf false) (fixedLen := false) (vp :=
            ⟨payload, payload⟩) free free (ValAgree.refl _ _) fun _ _ f _ h1 h2 => by
            cases h1
            cases h2
            rfl)
      ⟨fun _ m => ok.hyp.vis.1 _ (by simpa [visits, hp₁, hg₁, armAt_visitArm hat] using Or.inr m),
        fun _ m => ok.hyp.vis.2 _ (by simpa [visits, hp₂, hg₂, armAt_visitArm hat] using Or.inr m)⟩
      (fun s g m => ok.hyp.calls s g (armAt_callSites hat _ m))
      (ok.hyp.leak.sub fun _ m => armAt_callSites hat _ m)
  refine ⟨?_, ?_⟩
  · rw [Pair.ext_eq hr₁.symm hr₂.symm]
    exact
      res.1.popOpt.mono_at (exit := oa.exit) (exitFalse_of_imp aok.exitImp) fun _ _ _ hv =>
        aok.agree _ _ hv
  · exact matchEnum_pub_leak ⟨ok, path, tag, payload, arm, hp₁, hp₂, hg₁, hg₂, hat, res.2⟩

/-- Enum pattern matches `.matchEnum p arms` lock and preserve leakage traces. -/
private theorem matchEnum_lock {lc : LockCtx} {lopt : Option LeakFn}
    (envOk : EnvLabelled lc.scope.labels lc.env) {p : Place} {arms : ExpList}
    (ihArms : ArmsRelIH lc.ctx₁ lc.ctx₂ (LockPost lc lopt) arms) :
    RelIH lc.ctx₁ lc.ctx₂ (LockPost lc lopt) (.matchEnum p arms) := by
  intro st₁ st₂ r₁ r₂ ev₁ ev₂ le h rel vis calls leakAssm
  obtain ⟨l, oa, ok⟩ := checkOpt_matchEnum leakAssm h
  rw [(le.forOpt lopt).eq_withOut ok.base.outEq]
  refine
    lock_branch (le := (le.forOpt lopt).withOut _) (ep := ⟨⟨st₁, st₂⟩, ⟨r₁, r₂⟩⟩)
      ⟨envOk, l.tree.isSecret || l.index, rel, vis, ev₁, ev₂, fun inner => ?_, fun inner => ?_,
        fun inner _ vp _ _ =>
        valAgree_of_raised_secret (by simpa [Bool.false_or] using inner) vp.left vp.right,
        fun inner => by
        cases lopt with
        | none => trivial
        | some _ => exact absurd (ok.ct rfl) (by simp [inner])⟩
  · obtain ⟨e1, e2⟩ := Bool.or_eq_false_iff.mp inner
    simpa [LockEnv.withOut, LockEnv.checkEnv, e1, e2, LabelTree.raise_false] using
      matchEnum_pub_lock (cfg := ⟨lc, lopt, le⟩) (ep := ⟨⟨st₁, st₂⟩, ⟨r₁, r₂⟩⟩) (hd := ⟨p, arms⟩)
        ihArms ⟨l, ok.base.scrutOk, inner, ok.sub inner, ⟨rel, vis, calls, leakAssm, ev₁, ev₂⟩⟩
  · refine ⟨.at true (oa.tree.raise true) oa.exit, ?_, rfl⟩
    simp [CheckEnv.check, checkMode, checkMatchEnumWith, ok.base.scrutOk, Bool.true_or, unbind,
      bind, Except.bind, pure, Except.pure,
      show
          checkArmsMode lc.scope (⟨.leaf true, false⟩ :: (le.forOpt lopt).cells)
              (pushMode (le.forOpt lopt).mode false) true arms =
            .ok oa
          by simpa [CheckEnv.checkArms, CheckEnv.enter, Bool.false_or, inner] using ok.base.armsOk]

/-- Site data for `switch_recheck_ok`. This is data. -/
private structure SwitchSite where
  /-- two-run context -/
  lc : LockCtx
  /-- active lock environment -/
  le : LockEnv
  /-- switch scrutinee and case table -/
  hd : TypeSound.SwitchHead
  /-- switch arms -/
  arms : ExpList
  /-- default branch -/
  dflt : Exp

/-- Secret-discriminant recheck helper for `switch_lock`. -/
private theorem switch_recheck_ok {s : SwitchSite} {outs : Pair Out} {la : LabelTree}
    (scOk : SwitchOk (s.le.checkEnv s.lc.scope false) s.hd s.arms s.dflt s.le.out outs la)
    (hsec : la.isSecret = true) :
    ∃ out',
      (s.le.checkEnv s.lc.scope true).check (.switch s.hd.scrut s.hd.cases s.arms s.dflt) =
          .ok out' ∧
        out'.exit = s.le.out.exit := by
  refine
    ⟨.at true ((outs.left.tree.join outs.right.tree).raise true)
        (outs.left.exit || outs.right.exit),
      ?_, by simp [scOk.outEq, Out.at]⟩
  simp [CheckEnv.check, checkMode, checkSwitchWith, scOk.scrutOk, hsec,
    show checkArmsMode s.lc.scope s.le.cells s.le.mode true s.arms = .ok outs.left by
        simpa [CheckEnv.checkArms, CheckEnv.raise, hsec] using scOk.armsOk,
    show checkMode s.lc.scope s.le.cells s.le.mode true s.dflt = .ok outs.right by
        simpa [CheckEnv.check, CheckEnv.raise, hsec] using scOk.dfltOk,
    bind, Except.bind, pure, Except.pure]

/-- Unified inversion for `le.check lc.scope lopt (.switch hd.scrut hd.cases arms dflt) = .ok le.out`. -/
private theorem checkOpt_switch {lc : LockCtx} {lopt : Option LeakFn} {le : LockEnv}
    {hd : TypeSound.SwitchHead} {arms : ExpList} {dflt : Exp} :
    LeakAssm lc lopt (Lower.callSites (.switch hd.scrut hd.cases arms dflt)) →
      le.check lc.scope lopt (.switch hd.scrut hd.cases arms dflt) = .ok le.out →
      ∃ la outs,
        OptUnpack (SwitchOk ((le.forOpt lopt).checkEnv lc.scope false) hd arms dflt le.out outs la)
          (la.isSecret = false →
            le.checkArms lc.scope lopt arms = .ok outs.left ∧
              (le.withOut outs.right).check lc.scope lopt dflt = .ok outs.right)
          (lopt.isSome = true → la.isSecret = false) := by
  intro leakAssm h
  cases lopt with
  | none =>
    obtain ⟨la, outs, scOk⟩ := checkMode_switch (hd := hd) h
    exact
      ⟨la, outs,
        ⟨scOk, fun hsec =>
          ⟨by simpa [CheckEnv.raise, hsec] using scOk.armsOk, by
            simpa [CheckEnv.raise, hsec] using scOk.dfltOk⟩,
          nofun⟩⟩
  | some _ =>
    obtain ⟨la, hla, h'⟩ := bind_eq_ok (by simpa only [LockEnv.check, ctCheck] using h)
    obtain ⟨hpub, h'⟩ := guard_ok h'
    obtain ⟨oa, hoa, h'⟩ := bind_eq_ok h'
    obtain ⟨od, hod, hout⟩ := bind_eq_ok h'
    exact
      ⟨la, ⟨oa, od⟩,
        ⟨⟨hla, by
            simpa [CheckEnv.checkArms, CheckEnv.raise, hpub, checkArms] using
              ctCheckArms_implies leakAssm.1 hoa,
            by
            simpa [CheckEnv.check, CheckEnv.raise, hpub, check] using leakAssm.1.impliesCheck hod,
            by simpa [hpub, LabelTree.raise_false] using (Except.ok.inj hout).symm⟩,
          fun _ => ⟨hoa, hod⟩, fun _ => hpub⟩⟩

/-- Switch expressions `.switch scrut cases arms dflt` lock and preserve leakage traces. -/
private theorem switch_lock {lc : LockCtx} {lopt : Option LeakFn}
    (envOk : EnvLabelled lc.scope.labels lc.env) {hd : TypeSound.SwitchHead} {arms : ExpList}
    {dflt : Exp} :
    ArmsRelIH lc.ctx₁ lc.ctx₂ (LockPost lc lopt) arms →
      RelIH lc.ctx₁ lc.ctx₂ (LockPost lc lopt) dflt →
      RelIH lc.ctx₁ lc.ctx₂ (LockPost lc lopt) (.switch hd.scrut hd.cases arms dflt) := by
  intro ihArms ihDflt st₁ st₂ r₁ r₂ ev₁ ev₂ le h rel vis calls leakAssm
  obtain ⟨la, outs, ok⟩ := checkOpt_switch (hd := hd) leakAssm h
  refine
    lock_branch (le := le.forOpt lopt) (ep := ⟨⟨st₁, st₂⟩, ⟨r₁, r₂⟩⟩)
      ⟨envOk, la.isSecret, rel, vis, ev₁, ev₂, fun hsec => ?_,
        switch_recheck_ok (s := ⟨lc, le.forOpt lopt, hd, arms, dflt⟩) ok.base, fun hsec _ vp _ _ =>
        by
        rw [show (le.forOpt lopt).out = le.out from rfl, ok.base.outEq]
        exact valAgree_of_raised_secret hsec vp.left vp.right, fun hsec => by
        cases lopt with
        | none => trivial
        | some _ => exact absurd (ok.ct rfl) (by simp [hsec])⟩
  rw [(le.forOpt lopt).eq_withOut ok.base.outEq, hsec, LabelTree.raise_false]
  have sn := rel.rel.atom_nat (q := ⟨lc.width, hd.scrut, la⟩) ⟨ok.base.scrutOk, hsec⟩
  have ev₁' := ev₁
  have ev₂' := ev₂
  dsimp only [Exp.eval] at ev₁' ev₂'
  rcases hn₁ : hd.scrut.evalNat lc.width st₁.cells with _ | n <;> simp only [hn₁] at ev₁' sn <;>
    try cases ev₁'
  have hn₂ : hd.scrut.evalNat lc.width st₂.cells = some n := sn.symm
  simp only [hn₂] at ev₂'
  rcases hfc : firstCase hd.cases n with _ | k <;> simp only [hfc] at ev₁' ev₂'
  · have res :=
      ihDflt ev₁' ev₂' (le.withOut outs.right) (ok.sub hsec).2 rel.tick
        ⟨fun _ m => vis.1 _ (by simpa [visits, hn₁, hfc] using Or.inr m), fun _ m =>
          vis.2 _ (by simpa [visits, hn₂, hfc] using Or.inr m)⟩
        (fun s g m => calls s g (List.mem_append_right _ m))
        (leakAssm.sub fun _ m => List.mem_append_right _ m)
    exact
      ⟨res.1.mono_at (fun e => (Bool.or_eq_false_iff.mp e).2) fun _ _ _ hv =>
          ValAgree.mono (LabelTree.le_join_right _ _) hv,
        res.2.of_map (e := .switch hd.scrut hd.cases arms dflt) fun _ =>
          ⟨(.switchVal n :: ·), by simp [Exp.leak, hn₁, hfc], by simp [Exp.leak, hn₂, hfc]⟩⟩
  · obtain ⟨arm, hat, evA₁⟩ := evalArm_some ev₁'
    rw [armAt_evalArm hat] at ev₂'
    obtain ⟨oarm, aok, harmChk⟩ :=
      checkArms_armAt (cfg := ⟨lc, lopt, le⟩) (s := ⟨arms, k, arm⟩) (ok.sub hsec).1 hat fun hs => by
        cases lopt with
        | none => cases hs
        | some _ => exact leakAssm.1
    have res :=
      ihArms hat evA₁ ev₂' (le.withOut oarm) harmChk rel.tick
        ⟨fun _ m => vis.1 _ (by simpa [visits, hn₁, hfc, armAt_visitArm hat] using Or.inr m),
          fun _ m => vis.2 _ (by simpa [visits, hn₂, hfc, armAt_visitArm hat] using Or.inr m)⟩
        (fun s g m => calls s g (List.mem_append_left _ (armAt_callSites hat _ m)))
        (leakAssm.sub fun _ m => List.mem_append_left _ (armAt_callSites hat _ m))
    exact
      ⟨res.1.mono_at
          (fun e =>
            exitFalse_of_imp aok.exitImp (Bool.or_eq_false_iff.mp (by simpa [Out.at] using e)).1)
          fun _ _ _ hv => ValAgree.mono (LabelTree.le_join_left _ _) (aok.agree _ _ hv),
        res.2.of_map (e := .switch hd.scrut hd.cases arms dflt) fun _ =>
          ⟨(.switchVal n :: ·), by simp [Exp.leak, hn₁, hfc, armAt_leakArm hat], by
            simp [Exp.leak, hn₂, hfc, armAt_leakArm hat]⟩⟩

/-! ## Loops and shared relational iteration -/

/-- Whether a loop continues after an iteration that ends with a normal signal or `continue`. -/
@[expose]
public def _root_.Millipede.Core.Signal.goesOn : Signal → Bool
  | .normal _ | .cont => true
  | .brk | .ret _ => false

/-- The signal a loop leaves with after an iteration that stops it with a signal. -/
@[expose]
public def _root_.Millipede.Core.Signal.leave : Signal → Signal
  | .brk => .normal .unit
  | s => s

/-- An iteration of a loop either goes on to the rest of the iterations or stops the loop. -/
private theorem iterate_succ {body : Nat → State → Option Outcome} {count counter : Nat}
    {st : State} {r : Outcome} (ev : Exp.iterate body (count + 1) counter st = some r) :
    ∃ y,
      body counter st = some y ∧
        (y.signal.goesOn = true ∧ Exp.iterate body count (counter + 1) y.state = some r ∨
          y.signal.goesOn = false ∧ r = ⟨y.signal.leave, y.state⟩) := by
  simp only [Exp.iterate] at ev
  split at ev
  case' h_1 | h_2 => exact ⟨_, ‹_›, .inl ⟨rfl, ev⟩⟩
  case' h_3 | h_4 =>
    cases ev
    exact ⟨_, ‹_›, .inr ⟨rfl, rfl⟩⟩
  cases ev

/-- A loop finishes normally only with `()`. -/
private theorem iterate_unit {body : Nat → State → Option Outcome} :
    ∀ {count counter : Nat} {st : State} {r : Outcome} {v : Val},
      Exp.iterate body count counter st = some r → r.signal = .normal v → v = .unit
  | 0, _, _, _, _, ev, sig => by
    cases ev
    cases sig
    rfl
  | _ + 1, _, _, _, _, ev, sig => by
    obtain ⟨y, -, ⟨-, it⟩ | ⟨stop, rfl⟩⟩ := iterate_succ ev
    · exact iterate_unit it sig
    · revert stop sig
      cases y.signal <;> simp [Signal.goesOn, Signal.leave, eq_comm]

/-- Signals that agree continue or stop a loop together. -/
public theorem Agree.goesOn {scope : Scope} {v : LabelTree} {s₁ s₂ : Signal}
    (h : Agree scope v s₁ s₂) : s₁.goesOn = s₂.goesOn := by
  cases s₁ <;> cases s₂ <;> simp_all [Agree, Signal.goesOn]

/-- Stopping signals that agree at a secret value tree leave the loop agreeing at `.leaf false`. -/
private theorem Agree.leave {scope : Scope} {s₁ s₂ : Signal} (h : Agree scope (.leaf true) s₁ s₂)
    (stop : s₁.goesOn = false) : Agree scope (.leaf false) s₁.leave s₂.leave := by
  cases s₁ <;> cases s₂ <;> simp_all [Agree, Signal.goesOn, Signal.leave]
  exact ValAgree.refl _ _

/-- Iteration step site for `visitIterate_tail`. This is data. -/
private structure IterVisitSite where
  /-- execution context -/
  ctx : Ctx
  /-- per-iteration visit generator -/
  vis : Nat → State → List Visit
  /-- per-iteration step evaluator -/
  step : Nat → State → Option Outcome
  /-- remaining iteration count after the first step -/
  count : Nat
  /-- current loop counter -/
  counter : Nat
  /-- starting store -/
  st : State
  /-- outcome of the first iteration -/
  out : Outcome

/-- A typed visit list for `visitIterate` restricts to the remaining iterations after one
continuing iteration. -/
private theorem visitIterate_tail {s : IterVisitSite}
    (h : VisitsTyped s.ctx (visitIterate s.vis s.step (s.count + 1) s.counter s.st))
    (hs : s.step s.counter s.st = some s.out) (go : s.out.signal.goesOn = true) :
    VisitsTyped s.ctx (visitIterate s.vis s.step s.count (s.counter + 1) s.out.state) := by
  intro _ mv
  cases ho : s.out with
  | mk sig st' =>
    rw [ho] at hs go mv
    exact h _ (by cases sig <;> simp_all [Signal.goesOn, visitIterate])

/-- Iterating a loop body whose visits are typed preserves aggregate cell lengths. -/
private theorem iterate_agg_len_eq {ctx : Ctx} {body : Exp} {ty : Scalar} :
    ∀ {count counter : Nat} {st : State} {r : Outcome},
      VisitsTyped ctx
          (visitIterate (fun i s => visits ctx body (s.push (.scalar ty i))) (loopBody ctx ty body)
            count counter st) →
        Exp.iterate (loopBody ctx ty body) count counter st = some r → AggLenKept st r.state
  | 0, _, _, _, _, ev => by
    cases ev
    exact .refl _
  | count + 1, counter, st, r, vis, ev => by
    obtain ⟨y, hy, rest⟩ := iterate_succ ev
    have one : AggLenKept st y.state := by
      obtain ⟨_, ev', rfl⟩ := Option.map_eq_some_iff.mp hy
      have typB :=
        vis ⟨body, st.push (.scalar ty counter)⟩
          (by
            simp only [visitIterate, List.mem_append]
            left
            cases body <;> exact .head _)
      exact (typB.aggLenKept ev').of_pop
    rcases rest with ⟨g, it⟩ | ⟨_, rfl⟩
    · exact
        one.trans
          (iterate_agg_len_eq (visitIterate_tail (s := ⟨ctx, _, _, count, counter, st, y⟩) vis hy g)
            it)
    · exact one

/-- Iteration leakage site for `iterateLeak_succ`. This is data. -/
private structure IterLeakSite where
  /-- per-iteration step evaluator -/
  step : Nat → State → Option Outcome
  /-- per-iteration leakage evaluator -/
  leak : Nat → State → Option LeakTrace
  /-- remaining iteration count after the first step -/
  count : Nat
  /-- current loop counter -/
  counter : Nat
  /-- starting store -/
  st : State
  /-- outcome of the first iteration -/
  out : Outcome

/-- One non-zero step of `Exp.iterateLeak` yields the head trace and splits by
`s.out.signal.goesOn`. -/
private theorem iterateLeak_succ {s : IterLeakSite} {tr : LeakTrace}
    (hs : s.step s.counter s.st = some s.out)
    (hl : Exp.iterateLeak s.step s.leak (s.count + 1) s.counter s.st = some tr) :
    ∃ hd,
      s.leak s.counter s.st = some hd ∧
        ((s.out.signal.goesOn = true →
            ∃ rest,
              Exp.iterateLeak s.step s.leak s.count (s.counter + 1) s.out.state = some rest ∧
                tr = hd ++ rest) ∧
          (s.out.signal.goesOn = false → tr = hd)) := by
  cases ho : s.out with
  | mk sig st' =>
    rw [ho] at hs
    simp only [Exp.iterateLeak, hs] at hl
    rcases hlk : s.leak s.counter s.st with _ | hd <;> simp only [hlk] at hl
    · cases hl
    cases sig with
    | normal _
    | cont =>
      obtain ⟨rest, hrest, rfl⟩ := Option.map_eq_some_iff.mp hl
      exact ⟨hd, rfl, ⟨fun _ => ⟨rest, by simpa [ho] using hrest, rfl⟩, nofun⟩⟩
    | brk
    | ret _ => exact ⟨hd, rfl, ⟨nofun, fun _ => (Option.some.inj hl).symm⟩⟩

/-- Optional leakage-equality conclusion for `Exp.iterateLeak` over `count` iterations. -/
private abbrev IterLeakEq (lc : LockCtx) (lopt : Option LeakFn) (ty : Scalar) (body : Exp)
    (count counter : Nat) (sp : Pair State) : Prop :=
  match lopt with
  | none => True
  | some fnLeak =>
    ∀ {tr₁ tr₂ : LeakTrace},
      Exp.iterateLeak (loopBody lc.ctx₁ ty body)
            (fun i s =>
              body.leak ⟨lc.ctx₁, lc.scope.labels, fnLeak lc.oracle₁⟩ (s.push (.scalar ty i)))
            count counter sp.left =
          some tr₁ →
        Exp.iterateLeak (loopBody lc.ctx₂ ty body)
            (fun i s =>
              body.leak ⟨lc.ctx₂, lc.scope.labels, fnLeak lc.oracle₂⟩ (s.push (.scalar ty i)))
            count counter sp.right =
          some tr₂ →
        tr₁ = tr₂

/-- Loop iteration parameters shared by `iterLeakEq_succ` and `iterate_lock`. This is data. -/
private structure LoopIterSite where
  /-- two-run context -/
  lc : LockCtx
  /-- optional constant-time callee leakage model -/
  lopt : Option LeakFn
  /-- loop counter scalar type -/
  ty : Scalar
  /-- loop body expression -/
  body : Exp
  /-- remaining iteration count -/
  count : Nat
  /-- current loop counter -/
  counter : Nat
  /-- starting stores -/
  sp : Pair State

/-- Premises for `iterLeakEq_succ`. This is proof-only evidence. -/
private structure IterLeakEqOk (s : LoopIterSite) (yp : Pair Outcome) : Prop where
  /-- first run's body iteration yields `yp.left` -/
  hy₁ : loopBody s.lc.ctx₁ s.ty s.body s.counter s.sp.left = some yp.left
  /-- second run's body iteration yields `yp.right` -/
  hy₂ : loopBody s.lc.ctx₂ s.ty s.body s.counter s.sp.right = some yp.right
  /-- both iterations agree on whether the loop continues -/
  hgo : yp.left.signal.goesOn = yp.right.signal.goesOn
  /-- the head iteration emits identical leakage traces -/
  hhead :
    LeakEq s.lc s.lopt s.body
      ⟨s.sp.left.push (.scalar s.ty s.counter), s.sp.right.push (.scalar s.ty s.counter)⟩
  /-- remaining iterations emit identical leakage traces when continuing -/
  htail :
    yp.left.signal.goesOn = true →
      IterLeakEq s.lc s.lopt s.ty s.body s.count (s.counter + 1) ⟨yp.left.state, yp.right.state⟩

/-- One step of `IterLeakEq` when both iterations agree on `goesOn`. -/
private theorem iterLeakEq_succ {s : LoopIterSite} {yp : Pair Outcome} (ok : IterLeakEqOk s yp) :
    IterLeakEq s.lc s.lopt s.ty s.body (s.count + 1) s.counter s.sp := by
  cases hopt : s.lopt with
  | none => trivial
  | some fnLeak =>
    intro tr₁ tr₂ hl₁ hl₂
    obtain ⟨hd₁, shd₁, step₁⟩ :=
      iterateLeak_succ (s :=
        ⟨loopBody s.lc.ctx₁ s.ty s.body, _, s.count, s.counter, s.sp.left, yp.left⟩) ok.hy₁ hl₁
    obtain ⟨hd₂, shd₂, step₂⟩ :=
      iterateLeak_succ (s :=
        ⟨loopBody s.lc.ctx₂ s.ty s.body, _, s.count, s.counter, s.sp.right, yp.right⟩) ok.hy₂ hl₂
    have hdEq : hd₁ = hd₂ :=
      (by simpa [hopt] using ok.hhead : LeakEq s.lc (some fnLeak) _ _) shd₁ shd₂
    cases g₁ : yp.left.signal.goesOn
    · rw [step₁.2 g₁, step₂.2 (ok.hgo.symm.trans g₁), hdEq]
    · obtain ⟨rest₁, hrest₁, rfl⟩ := step₁.1 g₁
      obtain ⟨rest₂, hrest₂, rfl⟩ := step₂.1 (ok.hgo.symm.trans g₁)
      have htail := ok.htail g₁
      simp only [hopt] at htail
      rw [hdEq, htail hrest₁ hrest₂]

/-- Configuration for `iterate_lock`. This is data. -/
private structure IterLockCfg where
  /-- shared relational context, leakage model, and lock environment -/
  cfg : LockCfg
  /-- loop counter scalar type -/
  ty : Scalar
  /-- loop body expression -/
  body : Exp
  /-- loop exit flag -/
  exit : Bool
  /-- re-checked body outcome for confined tails -/
  confOut : Out

/-- Inductive step and confinement premises for `iterate_lock`. This is proof-only evidence. -/
private structure IterLockRules (s : IterLockCfg) : Prop where
  /-- each paired body iteration preserves `RelMode`, signal agreement, and `LeakEq` -/
  step :
    ∀ (i : Nat) (sp : Pair State) (op : Pair Outcome),
      RelMode (s.cfg.le.modeEnv s.cfg.lc.scope) sp.left sp.right →
        VisitsTyped s.cfg.lc.ctx₁ (visits s.cfg.lc.ctx₁ s.body (sp.left.push (.scalar s.ty i))) →
        VisitsTyped s.cfg.lc.ctx₂ (visits s.cfg.lc.ctx₂ s.body (sp.right.push (.scalar s.ty i))) →
        loopBody s.cfg.lc.ctx₁ s.ty s.body i sp.left = some op.left →
        loopBody s.cfg.lc.ctx₂ s.ty s.body i sp.right = some op.right →
        (RelMode (s.cfg.le.modeEnv s.cfg.lc.scope) op.left.state op.right.state ∧
            (s.exit = false → Agree s.cfg.lc.scope (.leaf true) op.left.signal op.right.signal)) ∧
          LeakEq s.cfg.lc s.cfg.lopt s.body
            ⟨sp.left.push (.scalar s.ty i), sp.right.push (.scalar s.ty i)⟩
  /-- when `s.exit = true`, every single-run iteration is confined under `pc = true` -/
  conf :
    s.exit = true →
      ∀ (o : Oracle) (i : Nat) (st : State) (r : Outcome),
        Holds s.cfg.le.cells st →
          loopBody ⟨s.cfg.lc.width, s.cfg.lc.env o, o⟩ s.ty s.body i st = some r →
          Ran ⟨s.cfg.le.cells, true, s.confOut⟩ st r
  /-- constant-time leakage mode is absent when `s.exit = true` -/
  noLeakOnExit : s.exit = true → s.cfg.lopt = none

/-- Paired runtime premises for `iterate_lock`. This is proof-only evidence. -/
private structure IterLockRun (s : IterLockCfg) (count counter : Nat) (ep : EvalPair) : Prop where
  /-- starting stores satisfy `RelMode` -/
  rel : RelMode (s.cfg.le.modeEnv s.cfg.lc.scope) ep.sp.left ep.sp.right
  /-- first run's iteration visits are typed -/
  vis₁ :
    VisitsTyped s.cfg.lc.ctx₁
      (visitIterate (fun i st => visits s.cfg.lc.ctx₁ s.body (st.push (.scalar s.ty i)))
        (loopBody s.cfg.lc.ctx₁ s.ty s.body) count counter ep.sp.left)
  /-- second run's iteration visits are typed -/
  vis₂ :
    VisitsTyped s.cfg.lc.ctx₂
      (visitIterate (fun i st => visits s.cfg.lc.ctx₂ s.body (st.push (.scalar s.ty i)))
        (loopBody s.cfg.lc.ctx₂ s.ty s.body) count counter ep.sp.right)
  /-- first run iterates to `ep.op.left` -/
  ev₁ : Exp.iterate (loopBody s.cfg.lc.ctx₁ s.ty s.body) count counter ep.sp.left = some ep.op.left
  /-- second run iterates to `ep.op.right` -/
  ev₂ :
    Exp.iterate (loopBody s.cfg.lc.ctx₂ s.ty s.body) count counter ep.sp.right = some ep.op.right

/-- Paired loop-iteration induction for `LockMode × IterLeakEq`, handling synchronized
continuations, synchronized stops, and one-sided confined tails when `s.exit = true`. -/
private theorem iterate_lock {s : IterLockCfg} {count counter : Nat} {ep : EvalPair}
    (rules : IterLockRules s) (run : IterLockRun s count counter ep) :
    LockMode s.cfg.lc.scope (s.cfg.le.withOut (.at false (.leaf false) s.exit)) ep.op ∧
      IterLeakEq s.cfg.lc s.cfg.lopt s.ty s.body count counter ep.sp := by
  induction count generalizing counter ep with
  | zero =>
    rw [Pair.ext_eq (Option.some.inj run.ev₁).symm (Option.some.inj run.ev₂).symm]
    refine ⟨⟨run.rel, fun _ => ?_⟩, ?_⟩
    · simpa [Agree, Out.at, LabelTree.raise_false] using ValAgree.refl _ _
    cases hopt : s.cfg.lopt with
    | none => simp [IterLeakEq]
    | some _ =>
      intro _ _ hl₁ hl₂
      simp only [Exp.iterateLeak, Option.some.injEq] at hl₁ hl₂
      rw [← hl₁, ← hl₂]
  | succ count ih =>
    obtain ⟨y₁, hy₁, e₁⟩ := iterate_succ run.ev₁
    obtain ⟨y₂, hy₂, e₂⟩ := iterate_succ run.ev₂
    obtain ⟨mid, headLeak⟩ :=
      rules.step counter ep.sp ⟨y₁, y₂⟩ run.rel
        (fun _ mv => run.vis₁ _ (by simp [visitIterate, mv]))
        (fun _ mv => run.vis₂ _ (by simp [visitIterate, mv])) hy₁ hy₂
    have tv₁ g₁ :=
      visitIterate_tail (s := ⟨s.cfg.lc.ctx₁, _, _, count, counter, ep.sp.left, y₁⟩) run.vis₁ hy₁ g₁
    have tv₂ g₂ :=
      visitIterate_tail (s := ⟨s.cfg.lc.ctx₂, _, _, count, counter, ep.sp.right, y₂⟩) run.vis₂ hy₂
        g₂
    rcases e₁ with ⟨g₁, it₁⟩ | ⟨g₁, hr₁⟩ <;> rcases e₂ with ⟨g₂, it₂⟩ | ⟨g₂, hr₂⟩
    · have tail :=
        ih (counter := counter + 1) (ep := ⟨⟨y₁.state, y₂.state⟩, ep.op⟩)
          ⟨mid.1, tv₁ g₁, tv₂ g₂, it₁, it₂⟩
      exact
        ⟨tail.1,
          iterLeakEq_succ (s := ⟨s.cfg.lc, s.cfg.lopt, s.ty, s.body, count, counter, ep.sp⟩) (yp :=
            ⟨y₁, y₂⟩) ⟨hy₁, hy₂, by simp [g₁, g₂], headLeak, fun _ => tail.2⟩⟩
    · cases xe : s.exit
      · exact absurd (mid.2 xe).goesOn (by simp [g₁, g₂])
      · have ran :=
          iterate_ran (re := ⟨s.cfg.le.cells, true, s.confOut⟩) (rules.conf xe s.cfg.lc.oracle₁)
            count (counter + 1) y₁.state ep.op.left mid.1.rel.holds₁ it₁
        refine ⟨⟨?_, fun e => by simp [Out.at] at e⟩, by simp [rules.noLeakOnExit xe, IterLeakEq]⟩
        rw [hr₂]
        exact mid.1.keep₁ ⟨ran.keeps rfl, ran.holds, iterate_agg_len_eq (tv₁ g₁) it₁⟩
    · cases xe : s.exit
      · exact absurd (mid.2 xe).goesOn (by simp [g₁, g₂])
      · have ran :=
          iterate_ran (re := ⟨s.cfg.le.cells, true, s.confOut⟩) (rules.conf xe s.cfg.lc.oracle₂)
            count (counter + 1) y₂.state ep.op.right mid.1.rel.holds₂ it₂
        refine ⟨⟨?_, fun e => by simp [Out.at] at e⟩, by simp [rules.noLeakOnExit xe, IterLeakEq]⟩
        rw [hr₁]
        exact mid.1.keep₂ ⟨ran.keeps rfl, ran.holds, iterate_agg_len_eq (tv₂ g₂) it₂⟩
    · cases xe : s.exit
      · exact
          ⟨⟨by simpa [hr₁, hr₂] using mid.1, fun _ => by
              rw [hr₁, hr₂]
              simpa [Out.at, xe, LabelTree.raise_false, Agree] using (mid.2 xe).leave g₁⟩,
            iterLeakEq_succ (s := ⟨s.cfg.lc, s.cfg.lopt, s.ty, s.body, count, counter, ep.sp⟩)
              (yp := ⟨y₁, y₂⟩) ⟨hy₁, hy₂, by simp [g₁, g₂], headLeak, fun h => by simp [g₁] at h⟩⟩
      · exact
          ⟨⟨by simpa [hr₁, hr₂] using mid.1, fun e => by simp [Out.at] at e⟩, by
            simp [rules.noLeakOnExit xe, IterLeakEq]⟩

/-- Re-checked loop body site for `loop_recheck_conf`. This is data. -/
private structure LoopRecheckSite where
  /-- two-run context -/
  lc : LockCtx
  /-- active lock environment -/
  le : LockEnv
  /-- loop counter scalar type -/
  ty : Scalar
  /-- loop body expression -/
  body : Exp
  /-- re-checked body outcome -/
  out : Out

/-- Single-iteration step data for `loop_recheck_conf`. This is data. -/
private structure LoopConfStep where
  /-- oracle for the run -/
  oracle : Oracle
  /-- iteration counter -/
  iter : Nat
  /-- starting store -/
  st : State
  /-- resulting outcome -/
  res : Outcome

/-- One re-checked loop body step is confined under `pc = true`. -/
private theorem loop_recheck_conf {s : LoopRecheckSite} {step : LoopConfStep}
    (envOk : EnvLabelled s.lc.scope.labels s.lc.env)
    (ho' : ((s.le.checkEnv s.lc.scope false).enter true).check s.body = .ok s.out)
    (h : Holds s.le.cells step.st)
    (k :
      loopBody ⟨s.lc.width, s.lc.env step.oracle, step.oracle⟩ s.ty s.body step.iter step.st =
        some step.res) :
    Ran ⟨s.le.cells, true, s.out⟩ step.st step.res := by
  obtain ⟨r', ey, hr⟩ := Option.map_eq_some_iff.mp k
  rw [← hr]
  exact
    (runMode (env := s.lc.env) (s :=
        ⟨s.lc.width, step.oracle, (s.le.checkEnv s.lc.scope false).enter true, s.body, s.out,
          step.st.push (.scalar s.ty step.iter), r'⟩)
        envOk ho'
        (h.push (c := ⟨.leaf true, false⟩) (v := .scalar s.ty step.iter) ⟨fun _ => rfl, nofun⟩)
        ey).pop

/-- Loop body parameters for `loop_public_step`. This is data. -/
private structure LoopStepHead where
  /-- loop counter scalar type -/
  ty : Scalar
  /-- loop body expression -/
  body : Exp
  /-- checked body outcome -/
  bo : Out

/-- Premises for `loop_public_step`. This is data. -/
private structure LoopPubStepOk (cfg : LockCfg) (hd : LoopStepHead) (ep : EvalPair) where
  /-- iteration counter -/
  iter : Nat
  /-- body checks with counter cell pushed -/
  bodyOk :
    ((cfg.le.withOut hd.bo).push ⟨.leaf false, false⟩ false).check cfg.lc.scope cfg.lopt hd.body =
      .ok hd.bo
  /-- call sites inside `hd.body` noninterfere -/
  calls : CallsOk cfg.lc.scope cfg.lc.env cfg.lc.width (Lower.callSites hd.body)
  /-- call sites inside `hd.body` satisfy `LeakAssm` -/
  leak : LeakAssm cfg.lc cfg.lopt (Lower.callSites hd.body)
  /-- starting stores satisfy `RelMode` -/
  rel : RelMode ((cfg.le.forOpt cfg.lopt).modeEnv cfg.lc.scope) ep.sp.left ep.sp.right
  /-- first run's body visits are typed -/
  vis₁ : VisitsTyped cfg.lc.ctx₁ (visits cfg.lc.ctx₁ hd.body (ep.sp.left.push (.scalar hd.ty iter)))
  /-- second run's body visits are typed -/
  vis₂ :
    VisitsTyped cfg.lc.ctx₂ (visits cfg.lc.ctx₂ hd.body (ep.sp.right.push (.scalar hd.ty iter)))
  /-- first run evaluates one loop iteration -/
  ev₁ : loopBody cfg.lc.ctx₁ hd.ty hd.body iter ep.sp.left = some ep.op.left
  /-- second run evaluates one loop iteration -/
  ev₂ : loopBody cfg.lc.ctx₂ hd.ty hd.body iter ep.sp.right = some ep.op.right

/-- One iteration of a public-bounds loop satisfies `LockMode` and `LeakEq`. -/
private theorem loop_public_step {cfg : LockCfg} {hd : LoopStepHead} {ep : EvalPair}
    (ihBody : RelIH cfg.lc.ctx₁ cfg.lc.ctx₂ (LockPost cfg.lc cfg.lopt) hd.body)
    (ok : LoopPubStepOk cfg hd ep) :
    LockMode cfg.lc.scope ((cfg.le.forOpt cfg.lopt).withOut hd.bo) ep.op ∧
      LeakEq cfg.lc cfg.lopt hd.body
        ⟨ep.sp.left.push (.scalar hd.ty ok.iter), ep.sp.right.push (.scalar hd.ty ok.iter)⟩ := by
  obtain ⟨r₁', ey₁, hr₁⟩ := Option.map_eq_some_iff.mp ok.ev₁
  obtain ⟨r₂', ey₂, hr₂⟩ := Option.map_eq_some_iff.mp ok.ev₂
  have res :=
    ihBody ey₁ ey₂ ((cfg.le.withOut hd.bo).push ⟨.leaf false, false⟩ false) ok.bodyOk
      (by
        rw [LockEnv.forOpt_push]
        exact
          ok.rel.push_free (tree := .leaf false) (fixedLen := false) (vp :=
            ⟨.scalar hd.ty ok.iter, .scalar hd.ty ok.iter⟩) rfl rfl (ValAgree.refl _ _)
            fun _ _ f _ h1 _ => by cases h1)
      ⟨ok.vis₁, ok.vis₂⟩ ok.calls ok.leak
  rw [Pair.ext_eq hr₁.symm hr₂.symm]
  exact ⟨res.1.popOpt, res.2⟩

/-- Unified inversion for `le.check lc.scope lopt (.loop hd.ty hd.lo hd.hi hd.limit body) = .ok le.out`. -/
private theorem checkOpt_loop {lc : LockCtx} {lopt : Option LeakFn} {le : LockEnv} {hd : LoopHead}
    {body : Exp} :
    LeakAssm lc lopt (Lower.callSites body) →
      le.check lc.scope lopt (.loop hd.ty hd.lo hd.hi hd.limit body) = .ok le.out →
      ∃ bounds bo,
        OptUnpack (LoopOk ((le.forOpt lopt).checkEnv lc.scope false) hd body le.out bo bounds)
          ((bounds.left.isSecret || bounds.right.isSecret) = false →
            ((le.withOut bo).push ⟨.leaf false, false⟩ false).check lc.scope lopt body = .ok bo)
          (lopt.isSome = true →
            (bounds.left.isSecret || bounds.right.isSecret) = false ∧ bo.exit = false) := by
  intro leakAssm h
  cases lopt with
  | none =>
    obtain ⟨bounds, bo, chk⟩ := checkMode_loop (hd := hd) h
    exact
      ⟨bounds, bo,
        ⟨chk, fun inner => by
          obtain ⟨hlo, hhi⟩ := Bool.or_eq_false_iff.mp inner
          simpa [CheckEnv.enter, Bool.false_or, hlo, hhi] using chk.bodyOk, nofun⟩⟩
  | some
    _ =>
    obtain ⟨llo, hlo, h'⟩ := bind_eq_ok (by simpa only [LockEnv.check, ctCheck] using h)
    obtain ⟨lhi, hhi, h'⟩ := bind_eq_ok h'
    obtain ⟨hpub, h'⟩ := guard_ok h'
    obtain ⟨hloP, hhiP⟩ := Bool.or_eq_false_iff.mp hpub
    obtain ⟨bo, hbo, hout⟩ := bind_eq_ok h'
    have hboCt := unbind_ok hbo
    have hboEx := leakAssm.1.exitFalse hboCt
    simp only [hboEx, Bool.false_and, Bool.false_eq_true, ite_false] at hout
    exact
      ⟨⟨llo, lhi⟩, bo,
        ⟨⟨hlo, hhi, by
            simpa [CheckEnv.check, CheckEnv.enter, Bool.false_or, hloP, hhiP, pushMode, check] using
              leakAssm.1.impliesCheck hboCt,
            .quiet (by simpa [hboEx] using (Except.ok.inj hout).symm) fun _ => hboEx⟩,
          fun _ => hboCt, fun _ => ⟨hpub, hboEx⟩⟩⟩

/-- Premises for `loop_public_lock`. This is data. -/
private structure LoopPubLockOk (cfg : LockCfg) (hd : LoopHead) (body : Exp) (ep : EvalPair) where
  /-- environment satisfies `EnvLabelled` -/
  envOk : EnvLabelled cfg.lc.scope.labels cfg.lc.env
  /-- bound label trees -/
  bounds : Pair LabelTree
  /-- body checked outcome -/
  bo : Out
  /-- underlying `checkMode` inversion witness -/
  chk : LoopOk ((cfg.le.forOpt cfg.lopt).checkEnv cfg.lc.scope false) hd body cfg.le.out bo bounds
  /-- body checks with counter cell pushed -/
  hbody :
    ((cfg.le.withOut bo).push ⟨.leaf false, false⟩ false).check cfg.lc.scope cfg.lopt body = .ok bo
  /-- both bounds are public -/
  inner : (bounds.left.isSecret || bounds.right.isSecret) = false
  /-- constant-time mode ensures `bo.exit = false` -/
  hctQuiet : cfg.lopt.isSome = true → bo.exit = false
  /-- shared relational evaluation hypotheses -/
  hyp : LockHyp cfg (.loop hd.ty hd.lo hd.hi hd.limit body) ep

/-- Premises for `loop_public_recheck`. This is data. -/
private structure LoopRecheckOk (cfg : LockCfg) (hd : LoopHead) (body : Exp) (ep : EvalPair) where
  /-- enclosing public-loop premises -/
  pub : LoopPubLockOk cfg hd body ep
  /-- re-checked body outcome under `pc = true` -/
  out' : Out
  /-- evaluated lower loop bound -/
  loVal : Nat
  /-- evaluated upper loop bound -/
  hiVal : Nat
  /-- original body outcome allows early exit -/
  hexBo : pub.bo.exit = true
  /-- re-checking the body under `pc = true` succeeds with `out'` -/
  ho' : (((cfg.le.forOpt cfg.lopt).checkEnv cfg.lc.scope false).enter true).check body = .ok out'
  /-- overall loop outcome matches `out'.exit` -/
  hout : cfg.le.out = .at false (.leaf false) out'.exit
  /-- paired iteration runtime premises -/
  run :
    IterLockRun ⟨⟨cfg.lc, cfg.lopt, cfg.le.forOpt cfg.lopt⟩, hd.ty, body, out'.exit, out'⟩
      (hiVal - loVal) loVal ⟨ep.sp.tick, ep.op⟩

/-- Re-checked public-bounds branch of `loop_public_lock` when `bo.exit = true`. -/
private theorem loop_public_recheck {cfg : LockCfg} {hd : LoopHead} {body : Exp} {ep : EvalPair}
    (ihBody : RelIH cfg.lc.ctx₁ cfg.lc.ctx₂ (LockPost cfg.lc cfg.lopt) body)
    (ok : LoopRecheckOk cfg hd body ep) :
    LockMode cfg.lc.scope (cfg.le.forOpt cfg.lopt) ep.op ∧
      LeakEq cfg.lc cfg.lopt (.loop hd.ty hd.lo hd.hi hd.limit body) ep.sp := by
  have hnone : cfg.lopt = none := by
    cases hopt : cfg.lopt with
    | none => rfl
    | some _ => exact absurd (ok.pub.hctQuiet (by simp [hopt])) (by simp [ok.hexBo])
  have hle : cfg.le.forOpt cfg.lopt = cfg.le := by simp [hnone, LockEnv.forOpt]
  rw [hle, cfg.le.eq_withOut ok.hout]
  have conf o'' i st r h k :=
    loop_recheck_conf (s := ⟨cfg.lc, cfg.le, hd.ty, body, ok.out'⟩) (step := ⟨o'', i, st, r⟩)
      ok.pub.envOk (by simpa [hle] using ok.ho') h k
  have iterRes :=
    iterate_lock (s := ⟨⟨cfg.lc, none, cfg.le⟩, hd.ty, body, ok.out'.exit, ok.out'⟩) (count :=
      ok.hiVal - ok.loVal) (counter := ok.loVal) (ep := ⟨ep.sp.tick, ep.op⟩)
      ⟨fun i p q rel' v₁ v₂ k₁ k₂ =>
        ⟨⟨by
            have step :=
              loop_public_step (cfg := cfg) (hd := ⟨hd.ty, body, ok.pub.bo⟩) (ep := ⟨p, q⟩) ihBody
                ⟨i, ok.pub.hbody, ok.pub.hyp.calls, ok.pub.hyp.leak, by simpa [hle] using rel', v₁,
                  v₂, k₁, k₂⟩
            simpa [hle] using step.1.rel, fun e => by
            obtain ⟨_, hs₁⟩ := (conf cfg.lc.oracle₁ i p.left q.left rel'.rel.holds₁ k₁).normal rfl e
            obtain ⟨_, hs₂⟩ :=
              (conf cfg.lc.oracle₂ i p.right q.right rel'.rel.holds₂ k₂).normal rfl e
            dsimp only at hs₁ hs₂
            simp [hs₁, hs₂, Agree, ValAgree]⟩,
          trivial⟩,
        fun _ => conf, fun _ => rfl⟩
      ⟨by simpa [hle] using ok.run.rel, ok.run.vis₁, ok.run.vis₂, ok.run.ev₁, ok.run.ev₂⟩
  exact ⟨iterRes.1, by simp [hnone, LeakEq]⟩

/-- Public-bounds case of `.loop ty lo hi limit body`. -/
private theorem loop_public_lock {cfg : LockCfg} {hd : LoopHead} {body : Exp} {ep : EvalPair}
    (ihBody : RelIH cfg.lc.ctx₁ cfg.lc.ctx₂ (LockPost cfg.lc cfg.lopt) body)
    (ok : LoopPubLockOk cfg hd body ep) :
    LockMode cfg.lc.scope (cfg.le.forOpt cfg.lopt) ep.op ∧
      LeakEq cfg.lc cfg.lopt (.loop hd.ty hd.lo hd.hi hd.limit body) ep.sp := by
  obtain ⟨hlo, hhi⟩ := Bool.or_eq_false_iff.mp ok.inner
  have scl :=
    ok.hyp.rel.rel.atom_scalar (q := ⟨cfg.lc.width, hd.lo, ok.bounds.left⟩) (ty := hd.ty)
      ⟨ok.chk.loOk, hlo⟩
  have sch :=
    ok.hyp.rel.rel.atom_scalar (q := ⟨cfg.lc.width, hd.hi, ok.bounds.right⟩) (ty := hd.ty)
      ⟨ok.chk.hiOk, hhi⟩
  have ev₁ := ok.hyp.ev₁
  have ev₂ := ok.hyp.ev₂
  dsimp only [Exp.eval] at ev₁ ev₂
  rcases hlo₁ : hd.lo.evalScalar cfg.lc.width ep.sp.left.cells hd.ty with _ | loVal <;>
    rw [hlo₁] at ev₁ scl <;>
    try cases ev₁
  rcases hhi₁ : hd.hi.evalScalar cfg.lc.width ep.sp.left.cells hd.ty with _ | hiVal <;>
    rw [hhi₁] at ev₁ sch <;>
    try cases ev₁
  have hlo₂ : hd.lo.evalScalar cfg.lc.width ep.sp.right.cells hd.ty = some loVal := scl.symm
  have hhi₂ : hd.hi.evalScalar cfg.lc.width ep.sp.right.cells hd.ty = some hiVal := sch.symm
  rw [hlo₂, hhi₂] at ev₂
  by_cases hlim : hiVal - loVal ≤ hd.limit <;> simp only [hlim, ite_true, ite_false] at ev₁ ev₂ <;>
    try cases ev₁
  have ivis₁ : VisitsTyped cfg.lc.ctx₁ _ := fun _ mv =>
    ok.hyp.vis.1 _ (by simpa [visits, hlo₁, hhi₁, hlim] using Or.inr mv)
  have ivis₂ : VisitsTyped cfg.lc.ctx₂ _ := fun _ mv =>
    ok.hyp.vis.2 _ (by simpa [visits, hlo₂, hhi₂, hlim] using Or.inr mv)
  cases hbr : ok.chk.exitBranch with
  | quiet hout quiet =>
    rw [(cfg.le.forOpt cfg.lopt).eq_withOut hout]
    have hq : ok.bo.exit = false := quiet (by simp [hlo, hhi])
    have iterRes :=
      iterate_lock (s :=
        ⟨⟨cfg.lc, cfg.lopt, cfg.le.forOpt cfg.lopt⟩, hd.ty, body, ok.bo.exit, ok.bo⟩) (count :=
        hiVal - loVal) (counter := loVal) (ep := ⟨ep.sp.tick, ep.op⟩)
        ⟨fun i p q rel' v₁ v₂ k₁ k₂ =>
            let res :=
            loop_public_step (cfg := cfg) (hd := ⟨hd.ty, body, ok.bo⟩) (ep := ⟨p, q⟩) ihBody
              ⟨i, ok.hbody, ok.hyp.calls, ok.hyp.leak, rel', v₁, v₂, k₁, k₂⟩
            ⟨⟨res.1.rel, fun e => (res.1.agree e).mono fun _ _ _ => ValAgree.of_allSecret rfl⟩,
            res.2⟩,
          fun e => by simp [hq] at e, fun e => by simp [hq] at e⟩
        ⟨ok.hyp.rel.tick, ivis₁, ivis₂, ev₁, ev₂⟩
    refine ⟨iterRes.1, ?_⟩
    cases hopt : cfg.lopt with
    | none => simp [LeakEq]
    | some _ =>
      exact fun lk₁ lk₂ =>
        map_leak_eq (by simpa only [Exp.leak, hlo₁, hhi₁, hlim, ite_true] using lk₁)
          (by simpa only [Exp.leak, hlo₂, hhi₂, hlim, ite_true] using lk₂) fun _ _ => by
          simpa [hopt] using iterRes.2
  | recheck o' _ hexBo ho' hout =>
    exact
      loop_public_recheck ihBody
        ⟨ok, o', loVal, hiVal, hexBo, ho', hout, ⟨ok.hyp.rel.tick, ivis₁, ivis₂, ev₁, ev₂⟩⟩

/-- Loop expressions `.loop ty lo hi limit body` lock and preserve leakage traces. -/
private theorem loop_lock {lc : LockCtx} {lopt : Option LeakFn}
    (envOk : EnvLabelled lc.scope.labels lc.env) {hd : LoopHead} {body : Exp}
    (ihBody : RelIH lc.ctx₁ lc.ctx₂ (LockPost lc lopt) body) :
    RelIH lc.ctx₁ lc.ctx₂ (LockPost lc lopt) (.loop hd.ty hd.lo hd.hi hd.limit body) := by
  intro st₁ st₂ r₁ r₂ ev₁ ev₂ le h rel vis calls leakAssm
  obtain ⟨bounds, bo, ok⟩ := checkOpt_loop (hd := hd) (body := body) leakAssm h
  have loopUnit {ctx : Ctx} {st : State} {r : Outcome} {v : Val}
    (ev : (Exp.loop hd.ty hd.lo hd.hi hd.limit body).eval ctx st = some r)
    (hs : r.signal = .normal v) : v = .unit := by
    simp only [Exp.eval] at ev
    split at ev <;> try cases ev
    split at ev <;> try cases ev
    exact iterate_unit ev hs
  refine
    lock_branch (le := le.forOpt lopt) (ep := ⟨⟨st₁, st₂⟩, ⟨r₁, r₂⟩⟩)
      ⟨envOk, bounds.left.isSecret || bounds.right.isSecret, rel, vis, ev₁, ev₂, fun inner =>
        loop_public_lock (cfg := ⟨lc, lopt, le⟩) (hd := hd) (body := body) (ep :=
          ⟨⟨st₁, st₂⟩, ⟨r₁, r₂⟩⟩) ihBody
          ⟨envOk, bounds, bo, ok.base, ok.sub inner, inner, fun hs => (ok.ct hs).2,
            ⟨rel, vis, calls, leakAssm, ev₁, ev₂⟩⟩,
        fun inner => ?_, fun _ _ vp h₁ h₂ => by
        rw [loopUnit ev₁ h₁, loopUnit ev₂ h₂]
        exact ValAgree.refl _ _, fun inner => by
        cases lopt with
        | none => trivial
        | some _ => exact absurd (ok.ct rfl).1 (by simp [inner])⟩
  cases ok.base.exitBranch with
  | quiet hout
    _ =>
    refine
      ⟨.at true (.leaf false) bo.exit, ?_, by
        rw [show (le.forOpt lopt).out = le.out from rfl, hout]
        rfl⟩
    simp [CheckEnv.check, checkMode, checkLoopWith, ok.base.loOk, ok.base.hiOk, Bool.true_or,
      unbind, bind, Except.bind, pure, Except.pure,
      show
          checkMode lc.scope (⟨.leaf true, false⟩ :: (le.forOpt lopt).cells)
              (pushMode (le.forOpt lopt).mode false) true body =
            .ok bo
          by simpa [CheckEnv.check, CheckEnv.enter, Bool.false_or, inner] using ok.base.bodyOk]
  | recheck _ off _ _ _ => simp [inner] at off

/-! ## Calls and shared `CallBoundary` -/

/-- The labels of a call of `callee` with summary `own`, parameter types `tys`, and instantiation
`inst`, packaging parameter labels, final labels, result label, and slice flags. -/
@[expose]
public def callLabels (callee : Callee) (own : FnLabels) (tys : List Ty) (inst : Nat → Bool) :
    CallLabels :=
  ⟨own.paramTreesList.map (·.at inst), finalLabels callee own tys inst, own.resTree.at inst,
    own.slices⟩

/-- Every extern call noninterferes for the labels the check gives it. This is a `Prop`. -/
@[expose]
public def ExternsNoninterfere (width : Width) (labels : Callee → Option FnLabels) : Prop :=
  ∀ (name : ExternName) (sig : Sig) (own : FnLabels) (inst : Nat → Bool),
    labels (calleeOf name) = some own →
      (own.paramTreesList.all (·.fixed) && own.resTree.fixed &&
          (own.paramTreesList == own.params.map SigLabelTree.leaf) &&
          (own.resTree == .leaf own.result)) =
        true →
      own.paramTreesList.length = sig.params.length →
      slicesFit own.slices sig.params = true →
      Noninterferes labels sig.params (callLabels (calleeOf name) own sig.params inst)
        (fun o => (⟨width, fun _ _ _ => none, o⟩ : Ctx).callExtern name sig) width

/-- What a callee gives back holds no reference. -/
private theorem call_free {scope : Scope} {env : Oracle → Env} {width : Width}
    (envOk : EnvLabelled scope.labels env) :
    ∀ {oracle : Oracle} {callee : Callee} {sig : Sig} {passed : List Val} {world : World}
      {res : CallResult},
      (∀ v ∈ passed, refFree v = true) →
        (⟨width, env oracle, oracle⟩ : Ctx).call callee sig passed world = some res →
        ∀ f ∈ res.finals, refFree f = true := by
  intro oracle callee sig passed world res free hc
  cases callee with
  | fn sym => exact (envOk.refFree sym oracle passed world res free hc).2
  | externC _
  | syscall _ =>
    exact
      (callExtern_refFree ⟨⟨width, env oracle, oracle⟩, _, sig, passed, world⟩
          (by simpa only [Ctx.call] using hc)).2

/-- Agreement on lists implies agreement on their head elements. -/
public theorem PublicAgree.head {l : LabelTree} {ls : List LabelTree} {v₁ v₂ : Val}
    {vs₁ vs₂ : List Val} (h : PublicAgree (l :: ls) (v₁ :: vs₁) (v₂ :: vs₂)) : ValAgree l v₁ v₂ :=
  h.2 0 l rfl v₁ v₂ rfl rfl

/-- Agreement on lists implies agreement on their tail elements. -/
public theorem PublicAgree.tail {l : LabelTree} {ls : List LabelTree} {v₁ v₂ : Val}
    {vs₁ vs₂ : List Val} (h : PublicAgree (l :: ls) (v₁ :: vs₁) (v₂ :: vs₂)) :
    PublicAgree ls vs₁ vs₂ :=
  ⟨by simpa using h.1, fun k t ht v₁ v₂ h₁ h₂ =>
    h.2 (k + 1) t (by simpa using ht) v₁ v₂ (by simpa using h₁) (by simpa using h₂)⟩

/-- Pointwise lookup in `Forall₂` over a zipped list. -/
private theorem forall₂_zip_getElem? {α β γ : Type} {R : α × β → γ → Prop} :
    ∀ {xs : List α} {ys : List β} {zs : List γ},
      Forall₂ R (xs.zip ys) zs →
        ∀ {i : Nat} {a : α} {b : β} {c : γ},
          xs[i]? = some a → ys[i]? = some b → zs[i]? = some c → R (a, b) c
  | [], _, _, .nil, _, _, _, _, ha, _, _ | _ :: _, [], _, .nil, _, _, _, _, _, hb, _ => by simp_all
  | _ :: _, _ :: _, _ :: _, .cons hxy hrest, i, a, b, c, ha, hb, hc => by
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at ha hb hc
      subst ha hb hc
      exact hxy
    | succ i => exact forall₂_zip_getElem? hrest ha hb hc

/-- Passing arguments succeeds with length matching `tys.length` and pointwise `State.passArg`,
proved via `Core.State.passArgs_iff_forall₂`. -/
private theorem passArgs_at {st : State} {tys : List Ty} {vals passed : List Val}
    (h : st.passArgs tys vals = some passed) :
    passed.length = tys.length ∧
      ∀ (i : Nat) (ty : Ty) (v : Val),
        tys[i]? = some ty → vals[i]? = some v → passed[i]? = st.passArg ty v := by
  have ⟨hfa, _⟩ := State.passArgs_iff_forall₂.mp h
  have hplen := (State.passArgs_length h).2
  refine ⟨hplen, fun i ty v hty hv => ?_⟩
  have hlt : i < passed.length := by
    rw [hplen]
    exact (List.getElem?_eq_some_iff.mp hty).1
  have hp := List.getElem?_eq_getElem hlt
  rw [hp, (forall₂_zip_getElem? hfa hty hv hp).symm]

/-- `argLabels` returns one label tree per parameter type. -/
public theorem argLabels_length {cells : List Cell} :
    ∀ {tys : List Ty} {args : List Atom} {ls : List LabelTree},
      argLabels cells tys args = .ok ls → ls.length = tys.length
  | [], [], _, h => by
    simp only [argLabels] at h
    cases h
    rfl
  | _ :: _, _ :: _, _, h => by
    simp only [argLabels] at h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨_, hrest, h⟩ := bind_eq_ok h
    cases h
    simp [argLabels_length hrest]
  | [], _ :: _, _, h | _ :: _, [], _, h => by cases h

/-- Pointwise lookup in a `flowsAll` check yields `LabelTree.le` at index `k`. -/
private theorem flowsAll_getElem :
    ∀ {ls ps : List LabelTree} {k : Nat} {p : LabelTree},
      flowsAll ls ps = true → ps[k]? = some p → ∃ l, ls[k]? = some l ∧ LabelTree.le l p = true
  | [], [], _, _, _, hp => by simp at hp
  | l :: _, p :: _, k, _, h, hp => by
    simp only [flowsAll, Bool.and_eq_true] at h
    cases k with
    | zero =>
      simp at hp
      subst hp
      exact ⟨l, rfl, h.1⟩
    | succ _ => simpa using flowsAll_getElem h.2 (by simpa using hp)
  | [], _ :: _, _, _, h, _ | _ :: _, [], _, _, h, _ => by simp [flowsAll] at h

/-- `flowsAll ls ps = true` implies `ls.length = ps.length`. -/
public theorem flowsAll_length :
    ∀ {ls ps : List LabelTree}, flowsAll ls ps = true → ls.length = ps.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by
    simp only [flowsAll, Bool.and_eq_true] at h
    simp [flowsAll_length h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [flowsAll] at h

/-- Premises for `argLabel_slice_leaf`. This is data. -/
private structure ArgSliceOk (ctx : Ctx) (call : TypeSound.CallSite) (cells : List Cell)
    (l : LabelTree) where
  /-- evaluated argument values -/
  vals : List Val
  /-- argument position -/
  idx : Nat
  /-- parameter type at `idx` -/
  ty : Ty
  /-- argument atom -/
  atom : Atom
  /-- target array path of the slice value -/
  ar : Path
  /-- slice start offset -/
  start : Nat
  /-- slice length -/
  len : Nat
  /-- call visit is well-typed -/
  typed : Typed ctx call.visit
  /-- `call.args` evaluate to `vals` -/
  hv : call.args.mapM (Atom.eval ctx.width call.st.cells) = some vals
  /-- `call.sig.params[idx]? = some ty` -/
  paramAt : call.sig.params[idx]? = some ty
  /-- `vals[idx]?` is the slice value -/
  valAt : vals[idx]? = some (.slice ar start len)
  /-- `ty` is passed by reference -/
  byRef : ty.isByRef = true
  /-- `argLabel` checks `atom` at `ty` to `l` -/
  hal : argLabel cells ty atom = .ok l

/-- An argument whose evaluated value is a slice must have a `.leaf` label tree when checked by
`argLabel` and typed at the call site. -/
private theorem argLabel_slice_leaf {ctx : Ctx} {call : TypeSound.CallSite} {cells : List Cell}
    {l : LabelTree} (ok : ArgSliceOk ctx call cells l) : ∃ b, l = .leaf b := by
  have hal := ok.hal
  cases ha : ok.atom with
  | var idx =>
    rw [ha] at hal
    simp only [argLabel, ok.byRef, ite_true] at hal
    obtain ⟨l₀, _, hal'⟩ := bind_eq_ok hal
    cases ht : ok.ty with
    | slice _ _ =>
      rw [ht] at hal'
      cases l₀ with
      | leaf b => exact ⟨b, (Except.ok.inj hal').symm⟩
      | node _ _ =>
        simp only [refuse] at hal'
        cases hal'
    | ref ex target =>
      exact
        False.elim
          (ok.typed.call_not_ref_of_slice ok.hv
            ⟨ok.idx, ex, target, ok.ar, ok.start, ok.len, by simpa [ht] using ok.paramAt, ok.valAt⟩)
    | _ =>
      have hbr := ok.byRef
      rw [ht] at hbr
      simp [Ty.isByRef] at hbr
  | _ =>
    rw [ha] at hal
    simp only [argLabel, ok.byRef, ite_true, refuse] at hal
    cases hal

/-- Premises for `rel_arg_sameRef`. This is data. -/
private structure ArgSameRefOk (env : RelEnv) (sp : Pair State) (vp : Pair Val) where
  /-- target word width -/
  width : Width
  /-- parameter type -/
  ty : Ty
  /-- argument atom -/
  atom : Atom
  /-- checked argument label tree -/
  label : LabelTree
  /-- `argLabel` accepts `atom` at `ty` with `label` -/
  hal : argLabel env.cells ty atom = .ok label
  /-- `ty` is passed by reference -/
  byRef : ty.isByRef = true
  /-- first store evaluates `atom` to `vp.left` -/
  he₁ : atom.eval width sp.left.cells = some vp.left
  /-- second store evaluates `atom` to `vp.right` -/
  he₂ : atom.eval width sp.right.cells = some vp.right
  /-- `label` is not all-secret -/
  nas : label.allSecret = false

/-- Two related evaluations of a checked by-reference argument agree when not all-secret. -/
private theorem rel_arg_sameRef {env : RelEnv} {sp : Pair State} {vp : Pair Val}
    (rel : Rel env sp.left sp.right) (ok : ArgSameRefOk env sp vp) : vp.left = vp.right := by
  have hal := ok.hal
  have he₁ := ok.he₁
  have he₂ := ok.he₂
  cases ha : ok.atom with
  | var idx =>
    rw [ha] at hal he₁ he₂
    simp only [Atom.eval] at he₁ he₂
    rw [(rel.same idx ⟨ok.label, true⟩ (argLabel_var ok.byRef hal)).1 rfl ok.nas, he₂,
      Option.some.injEq] at he₁
    exact he₁.symm
  | _ =>
    rw [ha] at hal
    simp [argLabel, ok.byRef, refuse] at hal

/-- Call-site data for `Rel.passed_agree`. This is data. -/
public structure PassedAgreeSite where
  /-- the target word width -/
  width : Width
  /-- the callee -/
  callee : Callee
  /-- the call signature -/
  sig : Sig
  /-- the argument atoms -/
  args : List Atom
  /-- the first run's evaluated argument values -/
  vals₁ : List Val
  /-- the second run's evaluated argument values -/
  vals₂ : List Val
  /-- the first run's passed values -/
  passed₁ : List Val
  /-- the second run's passed values -/
  passed₂ : List Val
  /-- the checked argument label trees -/
  argTrees : List LabelTree
  /-- the callee's parameter label trees -/
  paramTrees : List LabelTree

/-- Premises for `Rel.passed_agree`. This is proof-only evidence. -/
public structure PassedAgreeOk (cells : List Cell) (st₁ st₂ : State) (ctx₂ : Ctx)
    (s : PassedAgreeSite) : Prop where
  /-- the second call visit is well-typed -/
  typed₂ : Typed ctx₂ ⟨.call s.callee s.sig s.args, st₂⟩
  /-- `ctx₂`'s width equals `s.width` -/
  widthEq : ctx₂.width = s.width
  /-- `argLabels` checks `s.args` to `s.argTrees` -/
  argsOk : argLabels cells s.sig.params s.args = .ok s.argTrees
  /-- `s.argTrees` flow into `s.paramTrees` -/
  flows : flowsAll s.argTrees s.paramTrees = true
  /-- `s.args` evaluate to `s.vals₁` in `st₁` -/
  vals₁Eq : s.args.mapM (Atom.eval s.width st₁.cells) = some s.vals₁
  /-- `s.args` evaluate to `s.vals₂` in `st₂` -/
  vals₂Eq : s.args.mapM (Atom.eval s.width st₂.cells) = some s.vals₂
  /-- passing `s.vals₁` in `st₁` yields `s.passed₁` -/
  pass₁Eq : st₁.passArgs s.sig.params s.vals₁ = some s.passed₁
  /-- passing `s.vals₂` in `st₂` yields `s.passed₂` -/
  pass₂Eq : st₂.passArgs s.sig.params s.vals₂ = some s.passed₂

/-- Premises for `Rel.passArg_agree`. This is data. -/
private structure PassArgAgreeOk (env : RelEnv) (sp : Pair State) (pt : PathTree)
    (ap : Pair Val) where
  /-- parameter type -/
  ty : Ty
  /-- shared reference or slice argument value -/
  val : Val
  /-- `ty` is passed by reference -/
  byRef : ty.isByRef = true
  /-- `val` targets `pt.path` -/
  points : val.target = some pt.path
  /-- `pt.path` lies in a cell of label `pt.tree` -/
  lies : LiesIn env.cells pt.path pt.tree
  /-- slices carry leaf label trees -/
  sliceLeaf : ∀ a s n, val = .slice a s n → ∃ b, pt.tree = .leaf b
  /-- first store passes `val` as `ap.left` -/
  pass₁ : sp.left.passArg ty val = some ap.left
  /-- second store passes `val` as `ap.right` -/
  pass₂ : sp.right.passArg ty val = some ap.right

/-- Two related runs pass values that agree at `pt.tree` for a reference or slice into a cell of
label `pt.tree` with a leaf label on slices. -/
private theorem Rel.passArg_agree {env : RelEnv} {sp : Pair State} {pt : PathTree} {ap : Pair Val}
    (rel : Rel env sp.left sp.right) (ok : PassArgAgreeOk env sp pt ap) :
    ValAgree pt.tree ap.left ap.right := by
  have points := ok.points
  have p₁ := ok.pass₁
  have p₂ := ok.pass₂
  cases hv : ok.val with
  | ref p =>
    rw [hv] at points p₁ p₂
    simp only [Val.target, Option.some.injEq] at points
    have lies := ok.lies
    rw [← points] at lies
    simp only [State.passArg, ok.byRef] at p₁ p₂
    exact rel.get_agree (sp := sp) (pt := ⟨p, pt.tree⟩) (vp := ap) lies ⟨p₁, p₂⟩
  | slice a st len =>
    rw [hv] at points p₁ p₂
    simp only [Val.target, Option.some.injEq] at points
    obtain ⟨b, hb⟩ := ok.sliceLeaf a st len hv
    rw [hb]
    cases b with
    | true => exact ValAgree.of_allSecret rfl
    | false =>
      simp only [State.passArg, ok.byRef] at p₁ p₂
      rcases hg₁ : sp.left.get a with _ | v₁ <;> rw [hg₁] at p₁ <;> try cases p₁
      cases v₁ <;> simp at p₁
      rcases hg₂ : sp.right.get a with _ | v₂ <;> rw [hg₂] at p₂ <;> try cases p₂
      cases v₂ <;> simp at p₂
      have hlies : LiesIn env.cells a (.leaf false) := by
        have lies := ok.lies
        rw [← points, hb] at lies
        exact lies
      have heq := rel.get_same (pt := ⟨a, .leaf false⟩) hlies rfl
      rw [hg₁, hg₂, Option.some.injEq, Val.agg.injEq] at heq
      subst heq
      rw [← p₁, ← p₂]
      exact ValAgree.refl _ _
  | _ =>
    rw [hv] at points
    simp [Val.target] at points

/-- Two related runs pass values that agree at each parameter's label tree. -/
public theorem Rel.passed_agree {env : RelEnv} {st₁ st₂ : State} {ctx₂ : Ctx} {s : PassedAgreeSite}
    (rel : Rel env st₁ st₂) (ok : PassedAgreeOk env.cells st₁ st₂ ctx₂ s) :
    PublicAgree s.paramTrees s.passed₁ s.passed₂ := by
  obtain ⟨plen₁, at₁⟩ := passArgs_at ok.pass₁Eq
  obtain ⟨plen₂, at₂⟩ := passArgs_at ok.pass₂Eq
  have len₁ := (State.passArgs_length ok.pass₁Eq).1
  have len₂ := (State.passArgs_length ok.pass₂Eq).1
  refine ⟨by rw [plen₁, plen₂], fun k t hk w₁ w₂ hw₁ hw₂ => ?_⟩
  obtain ⟨l, hl, fl⟩ := flowsAll_getElem ok.flows hk
  have lt : k < s.sig.params.length := by
    rw [← argLabels_length ok.argsOk]
    exact (List.getElem?_eq_some_iff.mp hl).1
  have hty := List.getElem?_eq_getElem lt
  have h₁ := List.getElem?_eq_getElem (show k < s.vals₁.length by omega)
  have h₂ := List.getElem?_eq_getElem (show k < s.vals₂.length by omega)
  obtain ⟨res₁, aok₁⟩ :=
    rel.holds₁.args (d := ⟨env.cells, st₁, s.width, s.sig.params, s.args, s.vals₁, s.argTrees⟩)
      ok.vals₁Eq ok.argsOk k _ _ hty h₁
  obtain ⟨res₂, aok₂⟩ :=
    rel.holds₂.args (d := ⟨env.cells, st₂, s.width, s.sig.params, s.args, s.vals₂, s.argTrees⟩)
      ok.vals₂Eq ok.argsOk k _ _ hty h₂
  have ev₂' : res₁.atom.eval s.width st₂.cells = some s.vals₂[k] := by
    rw [Option.some.inj (aok₁.argEq.symm.trans aok₂.argEq)]
    exact aok₂.evalEq
  rw [← Option.some.inj (aok₁.labelEq.symm.trans hl)] at fl
  rw [at₁ k _ _ hty h₁] at hw₁
  rw [at₂ k _ _ hty h₂] at hw₂
  cases nas : t.allSecret
  · cases hb : s.sig.params[k].isByRef
    · simp only [State.passArg, hb] at hw₁ hw₂
      cases hw₁
      cases hw₂
      have hal := aok₁.argLabelOk
      simp only [argLabel, hb, Bool.false_eq_true, ite_false] at hal
      exact
        ValAgree.mono fl
          (rel.atom_agree (q := ⟨s.width, res₁.atom, res₁.label⟩) hal aok₁.evalEq ev₂')
    · have nasL : res₁.label.allSecret = false := by
        cases h : res₁.label.allSecret
        · rfl
        · exact absurd (LabelTree.allSecret_of_le h fl) (by simp [nas])
      obtain ⟨pt₁, hpts₁, hlies₁⟩ := aok₁.byRef hb
      have hsame :=
        rel_arg_sameRef (sp := ⟨st₁, st₂⟩) (vp := ⟨s.vals₁[k], s.vals₂[k]⟩) rel
          ⟨s.width, s.sig.params[k], res₁.atom, res₁.label, aok₁.argLabelOk, hb, aok₁.evalEq, ev₂',
            nasL⟩
      dsimp only at hsame
      rw [hsame] at hpts₁ hw₁
      exact
        ValAgree.mono fl
          (rel.passArg_agree (sp := ⟨st₁, st₂⟩) (pt := ⟨pt₁, res₁.label⟩) (ap := ⟨w₁, w₂⟩)
            ⟨s.sig.params[k], s.vals₂[k], hb, hpts₁, hlies₁, fun ar st len hs =>
              argLabel_slice_leaf (call := ⟨s.callee, s.sig, s.args, st₂⟩)
                ⟨s.vals₂, k, s.sig.params[k], res₁.atom, ar, st, len, ok.typed₂, by
                  simpa [ok.widthEq] using ok.vals₂Eq, hty, by rwa [← hs], hb, aok₁.argLabelOk⟩,
              hw₁, hw₂⟩)
  · exact ValAgree.of_allSecret nas

/-- Call-site data for `Rel.passed_shape`. This is data. -/
public structure PassedShapeSite where
  /-- the target word width -/
  width : Width
  /-- the callee -/
  callee : Callee
  /-- the call signature -/
  sig : Sig
  /-- the argument atoms -/
  args : List Atom
  /-- the first run's evaluated argument values -/
  vals₁ : List Val
  /-- the second run's evaluated argument values -/
  vals₂ : List Val
  /-- the first run's passed values -/
  passed₁ : List Val
  /-- the second run's passed values -/
  passed₂ : List Val
  /-- the checked argument label trees -/
  argTrees : List LabelTree

/-- Premises for `Rel.passed_shape`. This is proof-only evidence. -/
public structure PassedShapeOk (cells : List Cell) (st₁ st₂ : State) (ctx₁ ctx₂ : Ctx)
    (s : PassedShapeSite) : Prop where
  /-- the first call visit is well-typed -/
  typed₁ : Typed ctx₁ ⟨.call s.callee s.sig s.args, st₁⟩
  /-- the second call visit is well-typed -/
  typed₂ : Typed ctx₂ ⟨.call s.callee s.sig s.args, st₂⟩
  /-- `argLabels` checks `s.args` to `s.argTrees` -/
  argsOk : argLabels cells s.sig.params s.args = .ok s.argTrees
  /-- `s.args` evaluate to `s.vals₁` in `st₁` -/
  vals₁Eq : s.args.mapM (Atom.eval s.width st₁.cells) = some s.vals₁
  /-- `s.args` evaluate to `s.vals₂` in `st₂` -/
  vals₂Eq : s.args.mapM (Atom.eval s.width st₂.cells) = some s.vals₂
  /-- passing `s.vals₁` in `st₁` yields `s.passed₁` -/
  pass₁Eq : st₁.passArgs s.sig.params s.vals₁ = some s.passed₁
  /-- passing `s.vals₂` in `st₂` yields `s.passed₂` -/
  pass₂Eq : st₂.passArgs s.sig.params s.vals₂ = some s.passed₂

/-- Two related runs pass arrays of the same length for each slice parameter. -/
public theorem Rel.passed_shape {env : RelEnv} {st₁ st₂ : State} {ctx₁ ctx₂ : Ctx}
    {s : PassedShapeSite} (rel : Rel env st₁ st₂)
    (ok : PassedShapeOk env.cells st₁ st₂ ctx₁ ctx₂ s) :
    ShapeAgree (s.sig.params.map Inline.isSlice) s.passed₁ s.passed₂ := by
  obtain ⟨-, at₁⟩ := passArgs_at ok.pass₁Eq
  obtain ⟨-, at₂⟩ := passArgs_at ok.pass₂Eq
  have len₁ := (State.passArgs_length ok.pass₁Eq).1
  have len₂ := (State.passArgs_length ok.pass₂Eq).1
  intro k e₁ e₂ hk g₁ g₂
  obtain ⟨ty, hty, sl⟩ : ∃ ty, s.sig.params[k]? = some ty ∧ Inline.isSlice ty = true := by
    simp only [List.getElem?_map] at hk
    cases h : s.sig.params[k]? <;> simp_all
  have isRef : ty.isByRef = true := by cases ty <;> simp_all [Inline.isSlice, Ty.isByRef]
  have lt : k < s.sig.params.length := (List.getElem?_eq_some_iff.mp hty).1
  have h₁ := List.getElem?_eq_getElem (show k < s.vals₁.length by omega)
  have h₂ := List.getElem?_eq_getElem (show k < s.vals₂.length by omega)
  obtain ⟨res₁, aok₁⟩ :=
    rel.holds₁.args (d := ⟨env.cells, st₁, s.width, s.sig.params, s.args, s.vals₁, s.argTrees⟩)
      ok.vals₁Eq ok.argsOk k ty _ hty h₁
  obtain ⟨res₂, aok₂⟩ :=
    rel.holds₂.args (d := ⟨env.cells, st₂, s.width, s.sig.params, s.args, s.vals₂, s.argTrees⟩)
      ok.vals₂Eq ok.argsOk k ty _ hty h₂
  have haEq : res₁.atom = res₂.atom := Option.some.inj (aok₁.argEq.symm.trans aok₂.argEq)
  rw [at₁ k ty _ hty h₁] at g₁
  rw [at₂ k ty _ hty h₂] at g₂
  have ev₁ := aok₁.evalEq
  have ev₂ : res₁.atom.eval s.width st₂.cells = some s.vals₂[k] := by
    rw [haEq]
    exact aok₂.evalEq
  have hal := aok₁.argLabelOk
  cases ha : res₁.atom with
  | var idx =>
    rw [ha] at ev₁ ev₂
    simp only [Atom.eval] at ev₁ ev₂
    have hs₁ :=
      ok.typed₁.call_slice (call := ⟨s.callee, s.sig, s.args, st₁⟩)
        ⟨k, idx, ty, hty, sl, aok₁.argEq.trans (congrArg some ha), ev₁⟩
    have hs₂ :=
      ok.typed₂.call_slice (call := ⟨s.callee, s.sig, s.args, st₂⟩)
        ⟨k, idx, ty, hty, sl, aok₂.argEq.trans (congrArg some (haEq.symm.trans ha)), ev₂⟩
    cases hv₁ : s.vals₁[k] with
    | slice a₁ s₁ n₁ =>
      cases hv₂ : s.vals₂[k] with
      | slice a₂ s₂ n₂ =>
        rw [hv₁] at ev₁ g₁
        rw [hv₂] at ev₂ g₂
        have eqLen := rel.sliceLen idx a₁ a₂ s₁ s₂ n₁ n₂ ev₁ ev₂
        obtain ⟨_, got₁, _⟩ := ok.typed₁.within idx a₁ s₁ n₁ ev₁
        obtain ⟨_, got₂, _⟩ := ok.typed₂.within idx a₂ s₂ n₂ ev₂
        simp only [State.passArg, isRef, got₁, Option.some.injEq, Val.agg.injEq] at g₁
        simp only [State.passArg, isRef, got₂, Option.some.injEq, Val.agg.injEq] at g₂
        subst g₁ g₂
        simp only [List.length_take, List.length_drop]
        omega
      | _ => simp [hv₂] at hs₂
    | _ => simp [hv₁] at hs₁
  | _ =>
    rw [ha] at hal
    simp [argLabel, isRef, refuse] at hal

/-- Shared call-boundary agreement produced by `call_boundary` for both `LockMode` and `LeakEq`.
This is proof-only evidence. -/
private structure CallBoundaryAgree (lc : LockCtx) (hd : CallHead) (info : CallLabelInfo)
    (d₁ d₂ : EvalCallResult) : Prop where
  /-- first run's passed values fit the call signature -/
  fit₁ : Each (PassedFits · · lc.width) hd.sig.params d₁.passed
  /-- second run's passed values fit the call signature -/
  fit₂ : Each (PassedFits · · lc.width) hd.sig.params d₂.passed
  /-- passed values agree at the instantiated parameter labels -/
  passedAgree :
    PublicAgree (info.own.paramTreesList.map (·.at (instOf info.own.paramTreesList info.argTrees)))
      d₁.passed d₂.passed
  /-- passed values agree in slice shapes -/
  passedShape : ShapeAgree info.own.slices d₁.passed d₂.passed

/-- Shared two-run call site data reused by `call_boundary`, `call_writeBack`,
`call_extern_leak_eq`, `call_leak_eq`, and `call_lock`. This is data. -/
private structure CallPairSite where
  /-- two-run context -/
  lc : LockCtx
  /-- active cell labels -/
  cells : List Cell
  /-- call head -/
  hd : CallHead
  /-- starting stores and outcomes -/
  ep : EvalPair
  /-- first run's decomposed call evaluation -/
  d₁ : EvalCallResult
  /-- second run's decomposed call evaluation -/
  d₂ : EvalCallResult

/-- Premises for `call_boundary`. This is data. -/
private structure CallBoundaryOk (s : CallPairSite) (info : CallLabelInfo) where
  /-- checked call value label -/
  value : LabelTree
  /-- first call visit is typed -/
  typed₁ : Typed s.lc.ctx₁ ⟨.call s.hd.callee s.hd.sig s.hd.args, s.ep.sp.left⟩
  /-- second call visit is typed -/
  typed₂ : Typed s.lc.ctx₂ ⟨.call s.hd.callee s.hd.sig s.hd.args, s.ep.sp.right⟩
  /-- `callLabel` checks the call to `info` -/
  cok :
    CallLabelOk ⟨s.lc.scope.labels, s.cells, false, s.hd.callee, s.hd.sig, s.hd.args, value⟩ info
  /-- first run decomposes as `s.d₁` -/
  ok₁ : EvalCallOk s.lc.ctx₁ s.hd s.ep.sp.left s.ep.op.left s.d₁
  /-- second run decomposes as `s.d₂` -/
  ok₂ : EvalCallOk s.lc.ctx₂ s.hd s.ep.sp.right s.ep.op.right s.d₂

/-- Shared call-boundary lemma extracting fittedness, parameter agreement, and slice-shape
agreement for both `LockMode` and `LeakEq`. -/
private theorem call_boundary {s : CallPairSite} {info : CallLabelInfo}
    (rel : Rel ⟨s.lc.scope.labels, s.cells⟩ s.ep.sp.left s.ep.sp.right)
    (ok : CallBoundaryOk s info) : CallBoundaryAgree s.lc s.hd info s.d₁ s.d₂ :=
  ⟨ok.typed₁.passed (call := ⟨s.hd.callee, s.hd.sig, s.hd.args, s.ep.sp.left⟩) ok.ok₁.valsEq
      ok.ok₁.passedEq,
    ok.typed₂.passed (call := ⟨s.hd.callee, s.hd.sig, s.hd.args, s.ep.sp.right⟩) ok.ok₂.valsEq
      ok.ok₂.passedEq,
    rel.passed_agree (ctx₂ := s.lc.ctx₂) (s :=
      ⟨s.lc.width, s.hd.callee, s.hd.sig, s.hd.args, s.d₁.vals, s.d₂.vals, s.d₁.passed, s.d₂.passed,
        info.argTrees,
        info.own.paramTreesList.map
          (SigLabelTree.at (instOf info.own.paramTreesList info.argTrees))⟩)
      ⟨ok.typed₂, rfl, ok.cok.argsOk, ok.cok.flows, ok.ok₁.valsEq, ok.ok₂.valsEq, ok.ok₁.passedEq,
        ok.ok₂.passedEq⟩,
    ShapeAgree.congr (fun k => (slicesFit_iff ok.cok.slicesOk k).symm)
      (rel.passed_shape (ctx₁ := s.lc.ctx₁) (ctx₂ := s.lc.ctx₂) (s :=
        ⟨s.lc.width, s.hd.callee, s.hd.sig, s.hd.args, s.d₁.vals, s.d₂.vals, s.d₁.passed,
          s.d₂.passed, info.argTrees⟩)
        ⟨ok.typed₁, ok.typed₂, ok.cok.argsOk, ok.ok₁.valsEq, ok.ok₂.valsEq, ok.ok₁.passedEq,
          ok.ok₂.passedEq⟩)⟩

/-- Writing back a single exclusive argument into a non-reference cell leaves all reference cells
unchanged. -/
private theorem writeArg_ref_same {cells : List Cell} {st st' : State} (h : Holds cells st) :
    ∀ {arg final : Val} {path : Path} {tree : LabelTree},
      arg.target = some path →
        LiesIn cells path tree → st.writeArg arg final = some st' → RefsKept cells st st' := by
  intro arg final path tree points lies written
  cases arg <;> try simp [Val.target] at points
  · rw [← points] at lies
    exact RefsKept.of_set h lies written
  · rw [← points] at lies
    cases final <;> simp only [State.writeArg, reduceCtorEq] at written
    split at written <;> try cases written
    split at written <;> try cases written
    exact RefsKept.of_set h lies written

/-- Premises for `Holds.writeBack_refs`. This is proof-only evidence. -/
private structure WriteBackRefsOk (cells : List Cell) (tys : List Ty) (vals finals : List Val)
    (st : State) : Prop where
  /-- store holds `cells` before write-back -/
  holds : Holds cells st
  /-- each exclusive argument targets a valid non-reference cell -/
  args :
    ∀ (i : Nat) (ty : Ty) (v : Val),
      tys[i]? = some ty →
        ty.isExclusive = true →
        vals[i]? = some v → ∃ pt : PathTree, v.target = some pt.path ∧ LiesIn cells pt.path pt.tree
  /-- every final value holds no reference -/
  free : ∀ f ∈ finals, refFree f = true

/-- Single-run write-back through exclusive arguments keeps `Holds` and all reference cells. -/
private theorem Holds.writeBack_refs {cells : List Cell} {tys : List Ty} {vals finals : List Val}
    {st st' : State} (ok : WriteBackRefsOk cells tys vals finals st)
    (w : st.writeBack tys vals finals = some st') : RefsKept cells st st' := by
  match tys, vals, finals with
  | [], [], [] =>
    cases w
    exact .refl _ _
  | ty :: tys, v :: vs, finals =>
    simp only [State.writeBack] at w
    have later := fun i t u ht ex hu => ok.args (i + 1) t u ht ex hu
    split at w
    · split at w <;> try cases w
      split at w <;> try cases w
      rename_i final _ _ _ hw
      obtain ⟨pt, hpts, hlies⟩ := ok.args 0 ty v rfl ‹_› rfl
      have h1 :=
        (ok.holds.writeArg (w := ⟨v, final, pt.path, pt.tree⟩)
            ⟨hpts, hlies, ok.free final (.head _)⟩ hw).1
      exact
        (writeArg_ref_same ok.holds hpts hlies hw).trans
          (Holds.writeBack_refs ⟨h1, later, fun f hf => ok.free f (.tail _ hf)⟩ w)
    · exact Holds.writeBack_refs ⟨ok.holds, later, ok.free⟩ w
  | [], [], _ :: _ | [], _ :: _, _ | _ :: _, [], _ => cases w

/-- Single-step write-back site for `Rel.writeBack_step`. This is data. -/
private structure WriteBackStepSite where
  /-- relational environment -/
  env : RelEnv
  /-- starting stores -/
  sp : Pair State
  /-- ending stores -/
  sp' : Pair State
  /-- exclusive argument values -/
  vp : Pair Val
  /-- returned final values -/
  fp : Pair Val
  /-- target cell label tree -/
  label : LabelTree
  /-- returned final value label tree -/
  finalTree : LabelTree
  /-- target paths -/
  pp : Pair Path

/-- Premises for `Rel.writeBack_step`. This is proof-only evidence. -/
private structure WriteBackStepOk (s : WriteBackStepSite) : Prop where
  /-- final label tree flows into target label tree -/
  flows : LabelTree.le (s.finalTree.raise false) s.label = true
  /-- final values agree at `s.finalTree` -/
  agree : ValAgree s.finalTree s.fp.left s.fp.right
  /-- first argument targets `s.pp.left` -/
  target₁ : s.vp.left.target = some s.pp.left
  /-- second argument targets `s.pp.right` -/
  target₂ : s.vp.right.target = some s.pp.right
  /-- first target lies in a cell of label `s.label` -/
  lies₁ : LiesIn s.env.cells s.pp.left s.label
  /-- second target lies in a cell of label `s.label` -/
  lies₂ : LiesIn s.env.cells s.pp.right s.label
  /-- non-secret target forces equal arguments -/
  sameRef : s.label.allSecret = false → s.vp.left = s.vp.right
  /-- slice arguments carry leaf label trees -/
  sliceLeaf : ∀ a st len, s.vp.left = .slice a st len → ∃ b, s.label = .leaf b
  /-- first final value holds no reference -/
  free₁ : refFree s.fp.left = true
  /-- second final value holds no reference -/
  free₂ : refFree s.fp.right = true
  /-- first store writes `s.fp.left` through `s.vp.left` -/
  write₁ : s.sp.left.writeArg s.vp.left s.fp.left = some s.sp'.left
  /-- second store writes `s.fp.right` through `s.vp.right` -/
  write₂ : s.sp.right.writeArg s.vp.right s.fp.right = some s.sp'.right

/-- One exclusive write-back step preserves `Rel`. -/
private theorem Rel.writeBack_step {s : WriteBackStepSite} (rel : Rel s.env s.sp.left s.sp.right)
    (ok : WriteBackStepOk s) : Rel s.env s.sp'.left s.sp'.right := by
  have hw₁ :=
    rel.holds₁.writeArg (w := ⟨s.vp.left, s.fp.left, s.pp.left, s.label⟩)
      ⟨ok.target₁, ok.lies₁, ok.free₁⟩ ok.write₁
  have hw₂ :=
    rel.holds₂.writeArg (w := ⟨s.vp.right, s.fp.right, s.pp.right, s.label⟩)
      ⟨ok.target₂, ok.lies₂, ok.free₂⟩ ok.write₂
  cases nas : s.label.allSecret
  · have agreeG := ValAgree.mono (by simpa [LabelTree.raise_false] using ok.flows) ok.agree
    have w₁ := ok.write₁
    have w₂ : s.sp.right.writeArg s.vp.left s.fp.right = some s.sp'.right := by
      rw [ok.sameRef nas]
      exact ok.write₂
    have points := ok.target₁
    have hlies := ok.lies₁
    cases harg : s.vp.left with
    | ref p =>
      simp only [harg, Val.target, Option.some.injEq] at points
      rw [← points] at hlies
      rw [harg] at w₁ w₂
      exact
        rel.set_agree (sp := s.sp) (sp' := s.sp') (pt := ⟨p, s.label⟩) (vp := s.fp)
          ⟨hlies, agreeG, hw₁.1, hw₂.1, w₁, w₂⟩
    | slice a st len =>
      simp only [harg, Val.target, Option.some.injEq] at points
      rw [← points] at hlies
      obtain ⟨b, hb⟩ := ok.sliceLeaf a st len harg
      cases b
      · have heq : s.fp.left = s.fp.right :=
          (by rwa [hb] at agreeG : ValAgree (.leaf false) _ _) rfl
        rw [harg] at w₁ w₂
        rw [← heq] at w₂
        cases hg : s.fp.left <;> rw [hg] at w₁ w₂ <;>
          simp only [State.writeArg, reduceCtorEq] at w₁ w₂
        rw [rel.get_same (pt := ⟨a, s.label⟩) hlies (by simp [hb, LabelTree.isSecret])] at w₁
        split at w₂ <;> try cases w₂
        rename_i _ hget
        simp only [hget] at w₁
        split at w₂ <;> try cases w₂
        rename_i hlen
        simp only [hlen, ite_true] at w₁
        exact
          rel.set_agree (sp := s.sp) (sp' := s.sp') (pt := ⟨a, s.label⟩) (vp := ⟨_, _⟩)
            ⟨hlies, ValAgree.refl _ _, hw₁.1, hw₂.1, w₁, w₂⟩
      · simp [hb, LabelTree.allSecret] at nas
    | _ => simp [harg, Val.target] at points
  · exact rel.keeps (hw₁.2 nas) (hw₂.2 nas) hw₁.1 hw₂.1

/-- Premises for `Rel.writeBack`. This is data. -/
private structure WriteBackRelOk (env : RelEnv) (tys : List Ty) (vsp gsp : Pair (List Val))
    (sp sp' : Pair State) where
  /-- argument atoms -/
  args : List Atom
  /-- checked argument label trees -/
  ls : List LabelTree
  /-- final label trees -/
  fs : List LabelTree
  /-- starting stores satisfy `Rel` -/
  rel : Rel env sp.left sp.right
  /-- `writesOk` accepts the write-back labels -/
  writes : writesOk false tys args ls fs = .ok ()
  /-- each exclusive write step preserves `Rel` -/
  step :
    ∀ (i : Nat) (ty : Ty) (vp fp : Pair Val) (s s' : Pair State) (l ft : LabelTree),
      tys[i]? = some ty →
        ty.isExclusive = true →
        vsp.left[i]? = some vp.left →
        vsp.right[i]? = some vp.right →
        ls[i]? = some l →
        LabelTree.le (ft.raise false) l = true →
        ValAgree ft fp.left fp.right →
        refFree fp.left = true →
        refFree fp.right = true →
        Rel env s.left s.right →
        s.left.writeArg vp.left fp.left = some s'.left →
        s.right.writeArg vp.right fp.right = some s'.right → Rel env s'.left s'.right
  /-- returned finals agree at `fs` -/
  agree : PublicAgree fs gsp.left gsp.right
  /-- first run's finals hold no reference -/
  free₁ : ∀ f ∈ gsp.left, refFree f = true
  /-- second run's finals hold no reference -/
  free₂ : ∀ f ∈ gsp.right, refFree f = true
  /-- first store write-back succeeds -/
  w₁ : sp.left.writeBack tys vsp.left gsp.left = some sp'.left
  /-- second store write-back succeeds -/
  w₂ : sp.right.writeBack tys vsp.right gsp.right = some sp'.right

/-- Writing back agreeing reference-free final values across two related stores preserves `Rel`. -/
private theorem Rel.writeBack {env : RelEnv} {tys : List Ty} {vsp gsp : Pair (List Val)}
    {sp sp' : Pair State} (ok : WriteBackRelOk env tys vsp gsp sp sp') :
    Rel env sp'.left sp'.right := by
  match tys, vsp, gsp with
  | [], ⟨vs₁, vs₂⟩, ⟨gs₁, gs₂⟩ =>
    have w₁ := ok.w₁
    have w₂ := ok.w₂
    dsimp only at w₁ w₂
    cases vs₁ <;> cases gs₁ <;> simp [State.writeBack] at w₁
    cases vs₂ <;> cases gs₂ <;> simp [State.writeBack] at w₂
    rw [← w₁, ← w₂]
    exact ok.rel
  | ty :: tys, ⟨v₁ :: vs₁, v₂ :: vs₂⟩,
    ⟨gs₁, gs₂⟩ =>
    have w₁ := ok.w₁
    have w₂ := ok.w₂
    have hw := ok.writes
    rcases hargs : ok.args with _ | ⟨_, args'⟩ <;> rcases hls : ok.ls with _ | ⟨l, ls'⟩ <;>
      rw [hargs, hls] at hw
    · simp [writesOk, refuse] at hw
    · simp [writesOk, refuse] at hw
    · simp [writesOk, refuse] at hw
    have later := fun i t vp fp s s' l' ft ht ex h₁ h₂ hl =>
      ok.step (i + 1) t vp fp s s' l' ft ht ex h₁ h₂ (by simpa [hls] using hl)
    dsimp only [State.writeBack, writesOk] at w₁ w₂ hw
    cases ex : ty.isExclusive <;>
      simp only [ex, Bool.false_eq_true, ite_false, ite_true] at w₁ w₂ hw
    · exact
        Rel.writeBack (vsp := ⟨vs₁, vs₂⟩) (gsp := ⟨gs₁, gs₂⟩) (sp := sp)
          ⟨args', ls', ok.fs, ok.rel, hw, later, ok.agree, ok.free₁, ok.free₂, w₁, w₂⟩
    · rcases hfs : ok.fs with _ | ⟨f, fs⟩ <;> rcases gs₁ with _ | ⟨g₁, gs₁⟩ <;>
        rcases gs₂ with _ | ⟨g₂, gs₂⟩ <;>
        try (simp [hfs, refuse] at hw w₁ w₂)
      split at hw
      · split at hw <;> cases hw
      rename_i fits
      rcases wa₁ : sp.left.writeArg v₁ g₁ with _ | s₁ <;> simp only [wa₁] at w₁ <;> try cases w₁
      rcases wa₂ : sp.right.writeArg v₂ g₂ with _ | s₂ <;> simp only [wa₂] at w₂ <;> try cases w₂
      have hag : PublicAgree (f :: fs) (g₁ :: gs₁) (g₂ :: gs₂) := by simpa [hfs] using ok.agree
      have rel' :=
        ok.step 0 ty ⟨v₁, v₂⟩ ⟨g₁, g₂⟩ sp ⟨s₁, s₂⟩ l f rfl ex rfl rfl (by simp [hls])
          (by simpa using fits) (PublicAgree.head hag) (ok.free₁ g₁ (.head _))
          (ok.free₂ g₂ (.head _)) ok.rel wa₁ wa₂
      exact
        Rel.writeBack (vsp := ⟨vs₁, vs₂⟩) (gsp := ⟨gs₁, gs₂⟩) (sp := ⟨s₁, s₂⟩)
          ⟨args', ls', fs, rel', hw, later, PublicAgree.tail hag, fun g m => ok.free₁ g (.tail _ m),
            fun g m => ok.free₂ g (.tail _ m), w₁, w₂⟩
  | _ :: _, ⟨[], _⟩, _ =>
    have w₁ := ok.w₁
    cases w₁
  | _ :: _, ⟨_ :: _, []⟩, _ =>
    have w₂ := ok.w₂
    cases w₂

/-- Environment and oracle assumptions shared by `call_lock` and `locks`. This is proof-only
evidence. -/
private structure LockEnvAssumptions (lc : LockCtx) : Prop where
  /-- every Core function in `lc.env` satisfies `EnvLabelled` -/
  envOk : EnvLabelled lc.scope.labels lc.env
  /-- every extern callee satisfies `ExternsNoninterfere` -/
  ext : ExternsNoninterfere lc.width lc.scope.labels
  /-- the two oracles agree on public extern events -/
  agree : OraclesAgree lc.scope.labels lc.oracle₁ lc.oracle₂

/-- Resolves `Noninterferes` for a checked call site from `CallsOk` or `ExternsNoninterfere`. -/
private theorem call_nonint {lc : LockCtx} (assm : LockEnvAssumptions lc) {cells : List Cell}
    {hd : CallHead} {value : LabelTree} {info : CallLabelInfo} :
    CallsOk lc.scope lc.env lc.width (Lower.callSites (.call hd.callee hd.sig hd.args)) →
      CallLabelOk ⟨lc.scope.labels, cells, false, hd.callee, hd.sig, hd.args, value⟩ info →
      Noninterferes lc.scope.labels hd.sig.params
        (callLabels hd.callee info.own hd.sig.params (instOf info.own.paramTreesList info.argTrees))
        (fun o => (⟨lc.width, lc.env o, o⟩ : Ctx).call hd.callee hd.sig) lc.width := by
  intro calls cok
  have ofExt (name : ExternName) (heq : hd.callee = calleeOf name) :=
    assm.ext name hd.sig info.own (instOf info.own.paramTreesList info.argTrees)
      (by simpa [← heq] using cok.found) (cok.externFixed (by cases name <;> simp [heq, calleeOf]))
      (by simpa [argLabels_length cok.argsOk] using (flowsAll_length cok.flows).symm) cok.slicesOk
  cases hcal : hd.callee with
  | fn
    sym =>
    have hmem : (sym, hd.sig) ∈ Lower.callSites (.call hd.callee hd.sig hd.args) := by
      rw [hcal]
      exact .head _
    exact calls sym hd.sig hmem info.own _ (by simpa [← hcal] using cok.found)
  | externC sym => exact ofExt (.cfn sym) (by simpa [calleeOf] using hcal)
  | syscall n => exact ofExt (.syscall n) (by simpa [calleeOf] using hcal)

/-- Premises for `call_writeBack`. This is data. -/
private structure CallWriteBackOk (s : CallPairSite) where
  /-- checked call value label -/
  value : LabelTree
  /-- call summary information -/
  info : CallLabelInfo
  /-- first call visit is typed -/
  typed₁ : Typed s.lc.ctx₁ ⟨.call s.hd.callee s.hd.sig s.hd.args, s.ep.sp.left⟩
  /-- `callLabel` checks the call to `info` -/
  cok :
    CallLabelOk ⟨s.lc.scope.labels, s.cells, false, s.hd.callee, s.hd.sig, s.hd.args, value⟩ info
  /-- first run decomposes as `s.d₁` -/
  ok₁ : EvalCallOk s.lc.ctx₁ s.hd s.ep.sp.left s.ep.op.left s.d₁
  /-- second run decomposes as `s.d₂` -/
  ok₂ : EvalCallOk s.lc.ctx₂ s.hd s.ep.sp.right s.ep.op.right s.d₂
  /-- callee's final values agree at the instantiated final labels -/
  finals :
    PublicAgree
      (finalLabels s.hd.callee info.own s.hd.sig.params
        (instOf info.own.paramTreesList info.argTrees))
      s.d₁.res.finals s.d₂.res.finals
  /-- first run's finals hold no reference -/
  free₁ : ∀ f ∈ s.d₁.res.finals, refFree f = true
  /-- second run's finals hold no reference -/
  free₂ : ∀ f ∈ s.d₂.res.finals, refFree f = true

/-- Write-back step of `call_lock`, preserving `Rel` across exclusive arguments. -/
private theorem call_writeBack {s : CallPairSite}
    (rel : Rel ⟨s.lc.scope.labels, s.cells⟩ s.ep.sp.left s.ep.sp.right) (ok : CallWriteBackOk s) :
    Rel ⟨s.lc.scope.labels, s.cells⟩ s.d₁.stAfter s.d₂.stAfter := by
  have each₁ :=
    rel.holds₁.args (d :=
      ⟨s.cells, s.ep.sp.left, s.lc.width, s.hd.sig.params, s.hd.args, s.d₁.vals, ok.info.argTrees⟩)
      ok.ok₁.valsEq ok.cok.argsOk
  have each₂ :=
    rel.holds₂.args (d :=
      ⟨s.cells, s.ep.sp.right, s.lc.width, s.hd.sig.params, s.hd.args, s.d₂.vals, ok.info.argTrees⟩)
      ok.ok₂.valsEq ok.cok.argsOk
  exact
    Rel.writeBack (vsp := ⟨s.d₁.vals, s.d₂.vals⟩) (gsp := ⟨s.d₁.res.finals, s.d₂.res.finals⟩) (sp :=
      s.ep.sp) (sp' := ⟨s.d₁.stAfter, s.d₂.stAfter⟩)
      ⟨s.hd.args, ok.info.argTrees, _, rel, ok.cok.writes,
        fun i ty vp fp st st' l ft hty ex hv₁ hv₂ hl hfl hag hf₁ hf₂ srel wa₁ wa₂ => by
        obtain ⟨res₁, aok₁⟩ := each₁ i ty vp.left hty hv₁
        obtain ⟨res₂, aok₂⟩ := each₂ i ty vp.right hty hv₂
        have haEq : res₁.atom = res₂.atom := Option.some.inj (aok₁.argEq.symm.trans aok₂.argEq)
        have hl₁ : res₁.label = l := Option.some.inj (aok₁.labelEq.symm.trans hl)
        have hl₂ : res₂.label = l := Option.some.inj (aok₂.labelEq.symm.trans hl)
        obtain ⟨pt₁, pts₁, lies₁⟩ := aok₁.byRef (isByRef_of_isExclusive ex)
        obtain ⟨pt₂, pts₂, lies₂⟩ := aok₂.byRef (isByRef_of_isExclusive ex)
        have ev₂' : res₁.atom.eval s.lc.width s.ep.sp.right.cells = some vp.right := by
          rw [haEq]
          exact aok₂.evalEq
        rw [hl₁] at lies₁
        rw [hl₂] at lies₂
        exact
          srel.writeBack_step (s :=
            ⟨⟨s.lc.scope.labels, s.cells⟩, st, st', vp, fp, l, ft, ⟨pt₁, pt₂⟩⟩)
            ⟨hfl, hag, pts₁, pts₂, lies₁, lies₂, fun nas =>
              rel_arg_sameRef rel
                ⟨s.lc.width, ty, res₁.atom, res₁.label, aok₁.argLabelOk, isByRef_of_isExclusive ex,
                  aok₁.evalEq, ev₂', by rwa [hl₁]⟩,
              fun ar st₀ len hs => by
              rw [← hl₁]
              exact
                argLabel_slice_leaf (call := ⟨s.hd.callee, s.hd.sig, s.hd.args, s.ep.sp.left⟩)
                  ⟨s.d₁.vals, i, ty, res₁.atom, ar, st₀, len, ok.typed₁, ok.ok₁.valsEq, hty, by
                    rwa [← hs], isByRef_of_isExclusive ex, aok₁.argLabelOk⟩,
              hf₁, hf₂, wa₁, wa₂⟩,
        ok.finals, ok.free₁, ok.free₂, ok.ok₁.writeEq, ok.ok₂.writeEq⟩

/-- Single-run call write-back site for `call_writeBack_refs`. This is data. -/
private structure CallWriteBackRefsSite where
  /-- execution context -/
  ctx : Ctx
  /-- active cell labels -/
  cells : List Cell
  /-- call head -/
  hd : CallHead
  /-- starting store -/
  st : State
  /-- resulting outcome -/
  res : Outcome
  /-- decomposed call evaluation -/
  ev : EvalCallResult

/-- Single-run write-back of checked call arguments keeps all reference cells unchanged. -/
private theorem call_writeBack_refs {s : CallWriteBackRefsSite} {argTrees : List LabelTree}
    (hh : Holds s.cells s.st) (argsOk : argLabels s.cells s.hd.sig.params s.hd.args = .ok argTrees)
    (ok : EvalCallOk s.ctx s.hd s.st s.res s.ev) (free : ∀ f ∈ s.ev.res.finals, refFree f = true) :
    RefsKept s.cells s.st s.ev.stAfter := by
  have each :=
    hh.args (d := ⟨s.cells, s.st, s.ctx.width, s.hd.sig.params, s.hd.args, s.ev.vals, argTrees⟩)
      ok.valsEq argsOk
  exact
    Holds.writeBack_refs
      ⟨hh, fun i ty v hty ex hv => by
        obtain ⟨res, aok⟩ := each i ty v hty hv
        obtain ⟨pt, pts, lies⟩ := aok.byRef (isByRef_of_isExclusive ex)
        exact ⟨⟨pt, res.label⟩, pts, lies⟩, free⟩
      ok.writeEq

/-- Premises for `call_extern_leak_eq`. This is data. -/
private structure CallExternLeakOk (s : CallPairSite) (fnLeak : LeakFn) (tr₁ tr₂ : LeakTrace) where
  /-- external callee name -/
  name : ExternName
  /-- `s.hd.callee` matches `calleeOf name` -/
  hExt : s.hd.callee = calleeOf name
  /-- first run decomposes as `s.d₁` -/
  ok₁ : EvalCallOk s.lc.ctx₁ s.hd s.ep.sp.left s.ep.op.left s.d₁
  /-- second run decomposes as `s.d₂` -/
  ok₂ : EvalCallOk s.lc.ctx₂ s.hd s.ep.sp.right s.ep.op.right s.d₂
  /-- starting worlds agree on public extern events -/
  hw :
    publicTrace s.lc.scope.labels s.ep.sp.left.world =
      publicTrace s.lc.scope.labels s.ep.sp.right.world
  /-- ending worlds agree on public extern events -/
  hworld' :
    publicTrace s.lc.scope.labels s.d₁.res.world = publicTrace s.lc.scope.labels s.d₂.res.world
  /-- first run emits leakage trace `tr₁` -/
  lk₁ :
    (Exp.call s.hd.callee s.hd.sig s.hd.args).leak
        ⟨s.lc.ctx₁, s.lc.scope.labels, fnLeak s.lc.oracle₁⟩ s.ep.sp.left =
      some tr₁
  /-- second run emits leakage trace `tr₂` -/
  lk₂ :
    (Exp.call s.hd.callee s.hd.sig s.hd.args).leak
        ⟨s.lc.ctx₂, s.lc.scope.labels, fnLeak s.lc.oracle₂⟩ s.ep.sp.right =
      some tr₂

/-- Leakage equality for extern C and syscall calls using public-trace agreement. -/
private theorem call_extern_leak_eq {s : CallPairSite} {fnLeak : LeakFn} {tr₁ tr₂ : LeakTrace}
    (ok : CallExternLeakOk s fnLeak tr₁ tr₂) : tr₁ = tr₂ := by
  have hExt := ok.hExt
  obtain ⟨ev1, -, hev1⟩ :=
    Ctx.callExtern_event ⟨s.lc.ctx₁, ok.name, s.hd.sig, s.d₁.passed, s.ep.sp.left.world⟩
      (by
        cases hn : ok.name <;> rw [hn] at hExt <;>
          simpa [calleeOf, Ctx.call, hExt] using ok.ok₁.callEq)
  obtain ⟨ev2, -, hev2⟩ :=
    Ctx.callExtern_event ⟨s.lc.ctx₂, ok.name, s.hd.sig, s.d₂.passed, s.ep.sp.right.world⟩
      (by
        cases hn : ok.name <;> rw [hn] at hExt <;>
          simpa [calleeOf, Ctx.call, hExt] using ok.ok₂.callEq)
  have heq : publicEvent s.lc.scope.labels ev1 = publicEvent s.lc.scope.labels ev2 := by
    have hworld' := ok.hworld'
    have hw := ok.hw
    rw [hev1, hev2] at hworld'
    simp only [publicTrace, List.map_append, List.map_cons, List.map_nil] at hworld' hw
    rw [hw] at hworld'
    simpa using List.append_cancel_left hworld'
  have hc₁ := ok.ok₁.callEq
  have hc₂ := ok.ok₂.callEq
  have lk₁ := ok.lk₁
  have lk₂ := ok.lk₂
  cases hn : ok.name <;> rw [hn] at hExt <;> simp only [calleeOf] at hExt <;>
    rw [hExt] at hc₁ hc₂ lk₁ lk₂ <;>
    simp only [Exp.leak, ok.ok₁.valsEq, ok.ok₂.valsEq, ok.ok₁.passedEq, ok.ok₂.passedEq, hc₁, hc₂,
      ok.ok₁.writeEq, ok.ok₂.writeEq, hev1, hev2, List.reverse_append, List.reverse_cons,
      List.reverse_nil, List.nil_append, List.cons_append, List.head?_cons,
      Option.some.injEq] at lk₁ lk₂ <;>
    rw [← lk₁, ← lk₂, heq]

/-- Premises for `call_leak_eq`. This is data. -/
private structure CallLeakOk (s : CallPairSite) (lopt : Option LeakFn) where
  /-- checked call value label -/
  value : LabelTree
  /-- call summary information -/
  info : CallLabelInfo
  /-- `callLabel` checks the call to `info` -/
  cok :
    CallLabelOk ⟨s.lc.scope.labels, s.cells, false, s.hd.callee, s.hd.sig, s.hd.args, value⟩ info
  /-- first run decomposes as `s.d₁` -/
  ok₁ : EvalCallOk s.lc.ctx₁ s.hd s.ep.sp.left s.ep.op.left s.d₁
  /-- second run decomposes as `s.d₂` -/
  ok₂ : EvalCallOk s.lc.ctx₂ s.hd s.ep.sp.right s.ep.op.right s.d₂
  /-- shared call-boundary agreement -/
  cb : CallBoundaryAgree s.lc s.hd info s.d₁ s.d₂
  /-- starting worlds agree on public extern events -/
  hw :
    publicTrace s.lc.scope.labels s.ep.sp.left.world =
      publicTrace s.lc.scope.labels s.ep.sp.right.world
  /-- ending worlds agree on public extern events -/
  hworld' :
    publicTrace s.lc.scope.labels s.d₁.res.world = publicTrace s.lc.scope.labels s.d₂.res.world
  /-- callee leakage assumptions -/
  leakAssm : LeakAssm s.lc lopt (Lower.callSites (.call s.hd.callee s.hd.sig s.hd.args))

/-- Leakage component of `call_lock`, reusing `call_boundary` and `call_nonint`. -/
private theorem call_leak_eq {s : CallPairSite} {lopt : Option LeakFn}
    (assm : LockEnvAssumptions s.lc) (ok : CallLeakOk s lopt) :
    LeakEq s.lc lopt (.call s.hd.callee s.hd.sig s.hd.args) s.ep.sp := by
  cases lopt with
  | none => trivial
  | some fnLeak =>
    intro tr₁ tr₂ lk₁ lk₂
    cases hcal : s.hd.callee with
    | externC sym =>
      exact
        call_extern_leak_eq (s := s) ⟨.cfn sym, hcal, ok.ok₁, ok.ok₂, ok.hw, ok.hworld', lk₁, lk₂⟩
    | syscall n =>
      exact
        call_extern_leak_eq (s := s) ⟨.syscall n, hcal, ok.ok₁, ok.ok₂, ok.hw, ok.hworld', lk₁, lk₂⟩
    | fn sym =>
      have hc₁ := ok.ok₁.callEq
      have hc₂ := ok.ok₂.callEq
      have hfound := ok.cok.found
      rw [hcal] at lk₁ lk₂ hc₁ hc₂ hfound
      simp only [Exp.leak, ok.ok₁.valsEq, ok.ok₂.valsEq, ok.ok₁.passedEq, ok.ok₂.passedEq, hc₁, hc₂,
        ok.ok₁.writeEq, ok.ok₂.writeEq] at lk₁ lk₂
      obtain ⟨l₁, hl₁, htr₁⟩ := Option.map_eq_some_iff.mp lk₁
      obtain ⟨l₂, hl₂, htr₂⟩ := Option.map_eq_some_iff.mp lk₂
      let inst := instOf ok.info.own.paramTreesList ok.info.argTrees
      have hmem : (sym, s.hd.sig) ∈ Lower.callSites (.call s.hd.callee s.hd.sig s.hd.args) := by
        rw [hcal]
        exact .head _
      have hct :=
        ok.leakAssm.2 sym s.hd.sig hmem ok.info.own inst hfound s.lc.oracle₁ s.lc.oracle₂
          s.d₁.passed s.d₂.passed s.ep.sp.left.world s.ep.sp.right.world s.d₁.res s.d₂.res l₁ l₂
          assm.agree ok.hw ok.cb.passedAgree ok.cb.passedShape ok.cb.fit₁ ok.cb.fit₂ hc₁ hc₂ hl₁ hl₂
      rw [← htr₁, ← htr₂, hct]

/-- Site data for `call_lock`. This is data. -/
private structure CallLockSite where
  /-- call head -/
  hd : CallHead
  /-- starting stores and resulting outcomes -/
  ep : EvalPair
  /-- first run's decomposed call evaluation -/
  d₁ : EvalCallResult
  /-- second run's decomposed call evaluation -/
  d₂ : EvalCallResult

/-- Call expressions `.call callee sig args` lock and preserve leakage traces. -/
private theorem call_lock {lc : LockCtx} {lopt : Option LeakFn} (assm : LockEnvAssumptions lc)
    {s : CallLockSite} (ok₁ : EvalCallOk lc.ctx₁ s.hd s.ep.sp.left s.ep.op.left s.d₁)
    (ok₂ : EvalCallOk lc.ctx₂ s.hd s.ep.sp.right s.ep.op.right s.d₂) :
    LockPost lc lopt (.call s.hd.callee s.hd.sig s.hd.args) s.ep.sp s.ep.op := by
  intro le h rel vis calls leakAssm
  obtain ⟨value, hl, hout⟩ := checkMode_call (hd := s.hd) (le.toCheckMode leakAssm h)
  obtain ⟨info, cok⟩ :=
    callLabel_ok (s :=
      ⟨lc.scope.labels, (le.forOpt lopt).cells, false, s.hd.callee, s.hd.sig, s.hd.args, value⟩) hl
  have t₁ := visits_root vis.1
  have t₂ := visits_root vis.2
  let cs : CallPairSite := ⟨lc, (le.forOpt lopt).cells, s.hd, s.ep, s.d₁, s.d₂⟩
  have cb := call_boundary (s := cs) rel.rel ⟨value, t₁, t₂, cok, ok₁, ok₂⟩
  let inst := instOf info.own.paramTreesList info.argTrees
  obtain ⟨world, result, finals⟩ :=
    call_nonint assm calls cok lc.oracle₁ lc.oracle₂ s.d₁.passed s.d₂.passed s.ep.sp.left.world
      s.ep.sp.right.world s.d₁.res s.d₂.res assm.agree rel.rel.world cb.passedAgree cb.passedShape
      cb.fit₁ cb.fit₂ ok₁.callEq ok₂.callEq
  have free₁ := call_free assm.envOk (cb.fit₁.mem fun _ _ f => f.refFree) ok₁.callEq
  have free₂ := call_free assm.envOk (cb.fit₂.mem fun _ _ f => f.refFree) ok₂.callEq
  have wbRel :=
    call_writeBack (s := cs) rel.rel ⟨value, info, t₁, cok, ok₁, ok₂, finals, free₁, free₂⟩
  have refs₁ :=
    call_writeBack_refs (s :=
      ⟨lc.ctx₁, (le.forOpt lopt).cells, s.hd, s.ep.sp.left, s.ep.op.left, s.d₁⟩) rel.rel.holds₁
      cok.argsOk ok₁ free₁
  have refs₂ :=
    call_writeBack_refs (s :=
      ⟨lc.ctx₂, (le.forOpt lopt).cells, s.hd, s.ep.sp.right, s.ep.op.right, s.d₂⟩) rel.rel.holds₂
      cok.argsOk ok₂ free₂
  have ev₁ :
    (Exp.call s.hd.callee s.hd.sig s.hd.args).eval lc.ctx₁ s.ep.sp.left = some s.ep.op.left := by
    simp [Exp.eval, ok₁.valsEq, ok₁.passedEq, ok₁.callEq, ok₁.writeEq, ok₁.outEq]
  have ev₂ :
    (Exp.call s.hd.callee s.hd.sig s.hd.args).eval lc.ctx₂ s.ep.sp.right = some s.ep.op.right := by
    simp [Exp.eval, ok₂.valsEq, ok₂.passedEq, ok₂.callEq, ok₂.writeEq, ok₂.outEq]
  have hrelEnd :
    Rel ((le.forOpt lopt).modeEnv lc.scope).toRel s.ep.op.left.state s.ep.op.right.state := by
    rw [ok₁.outEq, ok₂.outEq]
    exact
      ⟨⟨wbRel.holds₁.length, wbRel.holds₁.cell⟩, ⟨wbRel.holds₂.length, wbRel.holds₂.cell⟩,
        wbRel.same, wbRel.sliceLen, world⟩
  refine
    ⟨⟨rel.lift (sp := s.ep.sp) (sp' := s.ep.op.states) hrelEnd
          ⟨by
            dsimp only [Pair.states]
            rw [ok₁.outEq]
            exact refs₁, visits_agg vis.1 ev₁⟩
          ⟨by
            dsimp only [Pair.states]
            rw [ok₂.outEq]
            exact refs₂, visits_agg vis.2 ev₂⟩,
        fun _ => ?_⟩,
      call_leak_eq (s := cs) assm ⟨value, info, cok, ok₁, ok₂, cb, rel.rel.world, world, leakAssm⟩⟩
  have hval : value = info.own.resTree.at inst := cok.resultEq
  rw [ok₁.outEq, ok₂.outEq, show (le.forOpt lopt).out = le.out by cases lopt <;> rfl, hout, hval]
  simpa [Outcome.value, Out.at, LabelTree.raise_false, Agree, callLabels] using result

/-! ## Every term via `Exp.eval_relHoare` -/

/-- Every two runs of a term the check accepts under a public program counter lock and, when
`lopt = some fnLeak`, emit identical leakage traces, proved once via `Exp.eval_relHoare`. -/
private theorem locks {lc : LockCtx} {lopt : Option LeakFn} (assm : LockEnvAssumptions lc)
    (e : Exp) : RelIH lc.ctx₁ lc.ctx₂ (LockPost lc lopt) e :=
  Exp.eval_relHoare
    { leaf := leaf_lock
      call := fun {hd sp op d₁ d₂} ok₁ ok₂ => call_lock assm (s := ⟨hd, ⟨sp, op⟩, d₁, d₂⟩) ok₁ ok₂
      letIn := letIn_lock assm.envOk
      assign := assign_lock assm.envOk
      seq := seq_lock assm.envOk
      ite := ite_lock assm.envOk
      matchEnum := matchEnum_lock assm.envOk
      switch := switch_lock assm.envOk
      loop := loop_lock assm.envOk } e

/-- Inputs and outcomes for two runs of a label-checked expression. This is data. -/
public structure LockSite where
  /-- the two-run execution context -/
  lc : LockCtx
  /-- the expression being evaluated -/
  exp : Exp
  /-- the active cell labels, innermost first -/
  cells : List Cell
  /-- the checked outcome of `exp` -/
  out : Out
  /-- the first starting store -/
  st₁ : State
  /-- the second starting store -/
  st₂ : State
  /-- the first evaluation outcome -/
  r₁ : Outcome
  /-- the second evaluation outcome -/
  r₂ : Outcome

/-- Shared runtime and environment premises for `lock`, `lockLens`, and `lockCt`. This is
proof-only evidence. -/
public structure LockPremises (s : LockSite) : Prop where
  /-- every Core function in `s.lc.env` satisfies `EnvLabelled` -/
  envOk : EnvLabelled s.lc.scope.labels s.lc.env
  /-- every extern callee satisfies `ExternsNoninterfere` -/
  ext : ExternsNoninterfere s.lc.width s.lc.scope.labels
  /-- the two oracles agree on public extern events -/
  agree : OraclesAgree s.lc.scope.labels s.lc.oracle₁ s.lc.oracle₂
  /-- every visit of the first run is typed -/
  typed₁ : ∀ x ∈ visits s.lc.ctx₁ s.exp s.st₁, Typed s.lc.ctx₁ x
  /-- every visit of the second run is typed -/
  typed₂ : ∀ x ∈ visits s.lc.ctx₂ s.exp s.st₂, Typed s.lc.ctx₂ x
  /-- every call site inside `s.exp` noninterferes -/
  calls :
    ∀ sym sig,
      (sym, sig) ∈ Lower.callSites s.exp →
        ∀ own inst,
          s.lc.scope.labels (.fn sym) = some own →
            Noninterferes s.lc.scope.labels sig.params (own.at inst) (fun o => s.lc.env o sym)
              s.lc.width
  /-- the first run evaluates `s.exp` to `s.r₁` -/
  ev₁ : s.exp.eval s.lc.ctx₁ s.st₁ = some s.r₁
  /-- the second run evaluates `s.exp` to `s.r₂` -/
  ev₂ : s.exp.eval s.lc.ctx₂ s.st₂ = some s.r₂

/-- Two runs of a term the plain label check accepts under a public program counter lock. -/
public theorem lock {s : LockSite} (h : check s.lc.scope s.cells false s.exp = .ok s.out)
    (rel : Rel ⟨s.lc.scope.labels, s.cells⟩ s.st₁ s.st₂) (pre : LockPremises s) :
    Lock s.lc.scope s.cells s.out s.r₁ s.r₂ :=
  let lk :=
    (locks (lopt := none) ⟨pre.envOk, pre.ext, pre.agree⟩ s.exp pre.ev₁ pre.ev₂
        ⟨s.cells, none, s.out⟩ h ⟨rel, trivial⟩ ⟨pre.typed₁, pre.typed₂⟩ pre.calls trivial).1
  ⟨lk.rel.1, lk.agree⟩

/-- Additional fixed-length checking and `RelLens` premises for `lockLens`. This is proof-only
evidence. -/
public structure LockLensPremises (s : LockSite) (lens : List Bool) : Prop where
  /-- `checkLens` accepts `s.exp` with `s.out` -/
  checked : checkLens s.lc.scope s.cells lens false s.exp = .ok s.out
  /-- the starting stores satisfy `RelLens` -/
  rel : RelLens ⟨s.lc.scope.labels, s.cells, lens⟩ s.st₁ s.st₂

/-- Two runs of a term the fixed-length label check accepts under a public program counter lock
with `RelLens` preserved. -/
public theorem lockLens {s : LockSite} {lens : List Bool} (pre : LockPremises s)
    (lensPre : LockLensPremises s lens) :
    RelLens ⟨s.lc.scope.labels, s.cells, lens⟩ s.r₁.state s.r₂.state ∧
      (s.out.exit = false → Agree s.lc.scope s.out.tree s.r₁.signal s.r₂.signal) :=
  let lk :=
    (locks (lopt := none) ⟨pre.envOk, pre.ext, pre.agree⟩ s.exp pre.ev₁ pre.ev₂
        ⟨s.cells, some lens, s.out⟩ lensPre.checked lensPre.rel ⟨pre.typed₁, pre.typed₂⟩ pre.calls
        trivial).1
  ⟨lk.rel, lk.agree⟩

/-- Additional constant-time checking and leakage premises for `lockCt`. This is proof-only
evidence. -/
public structure CtLeakPremises (s : LockSite)
    (fnLeak : Oracle → String → List Val → World → Option LeakTrace) (tr₁ tr₂ : LeakTrace) :
    Prop where
  /-- `ctCheck` accepts `s.exp` with `s.out` -/
  ctOk : ctCheck s.lc.scope s.cells false s.exp = .ok s.out
  /-- refinement laws linking `ctCheck` to `LabelCheck.check` -/
  refines : CtRefines s.lc.scope
  /-- every call site inside `s.exp` emits identical leakage traces on secret-equivalent inputs -/
  calleesLeak :
    ∀ sym sig,
      (sym, sig) ∈ Lower.callSites s.exp →
        ∀ own inst,
          s.lc.scope.labels (.fn sym) = some own →
            ∀ (o₁ o₂ : Oracle) (args₁ args₂ : List Val) (w₁ w₂ : World) (r₁ r₂ : CallResult)
              (l₁ l₂ : LeakTrace),
              OraclesAgree s.lc.scope.labels o₁ o₂ →
                publicTrace s.lc.scope.labels w₁ = publicTrace s.lc.scope.labels w₂ →
                PublicAgree (own.at inst).params args₁ args₂ →
                ShapeAgree (own.at inst).slices args₁ args₂ →
                Each (PassedFits · · s.lc.width) sig.params args₁ →
                Each (PassedFits · · s.lc.width) sig.params args₂ →
                s.lc.env o₁ sym args₁ w₁ = some r₁ →
                s.lc.env o₂ sym args₂ w₂ = some r₂ →
                fnLeak o₁ sym args₁ w₁ = some l₁ → fnLeak o₂ sym args₂ w₂ = some l₂ → l₁ = l₂
  /-- the first run emits leakage trace `tr₁` -/
  leak₁ : s.exp.leak ⟨s.lc.ctx₁, s.lc.scope.labels, fnLeak s.lc.oracle₁⟩ s.st₁ = some tr₁
  /-- the second run emits leakage trace `tr₂` -/
  leak₂ : s.exp.leak ⟨s.lc.ctx₂, s.lc.scope.labels, fnLeak s.lc.oracle₂⟩ s.st₂ = some tr₂

/-- Two runs of a term accepted by `ctCheck` under a public program counter both lock and emit
identical leakage traces, proved by instantiating `locks` with `lopt = some fnLeak` and extracting
both components of the product postcondition. -/
public theorem lockCt {s : LockSite}
    {fnLeak : Oracle → String → List Val → World → Option LeakTrace} {tr₁ tr₂ : LeakTrace}
    (rel : Rel ⟨s.lc.scope.labels, s.cells⟩ s.st₁ s.st₂) (pre : LockPremises s)
    (ctPre : CtLeakPremises s fnLeak tr₁ tr₂) :
    Lock s.lc.scope s.cells s.out s.r₁ s.r₂ ∧ tr₁ = tr₂ :=
  let res :=
    locks (lopt := some fnLeak) ⟨pre.envOk, pre.ext, pre.agree⟩ s.exp pre.ev₁ pre.ev₂
      ⟨s.cells, none, s.out⟩ ctPre.ctOk ⟨rel, trivial⟩ ⟨pre.typed₁, pre.typed₂⟩ pre.calls
      ⟨ctPre.refines, ctPre.calleesLeak⟩
  ⟨⟨res.1.rel.1, res.1.agree⟩, res.2 ctPre.leak₁ ctPre.leak₂⟩

end Millipede.LabelSound

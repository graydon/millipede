module

public import Millipede.Compile.LabelSoundRun
import Millipede.Core.SemProofs

/-!
# Lockstep Noninterference for Core Expressions

This file proves the relational lockstep theorems (`lock` and `lockLens`) for Core expressions
checked under a public program counter in either plain or fixed-length mode.

Using the product relation `RelMode = Rel ∩ LensInvOpt`, the `PlaceView` optic, and `Pair` from
`LabelSoundState`, lockstep preservation across both plain and fixed-length modes shares a single
structural induction (`locks` / `armsLocks`) backed by parametric sequential (`lock_then`),
branching (`lock_branch`), and loop-iteration (`lock_iterate_rel`) combinators.
-/

namespace Millipede.LabelSound

open Millipede.Core
open Millipede.Core.Noninterference
open Millipede.LabelCheck
open Millipede.Borrow.NoAlias (bind_eq_ok Visit visits visitArm visitIterate refFree pointsBelow
  mapM_getElem? passArgs_getElem? callExtern_refFree)
open Millipede.TypeSound (Typed)

/-! ## Signals that agree -/

/-- Two signals agree at a value label tree when they finish the same way, with agreeing values
for a normal end or for a return. This is a `Prop`. -/
@[expose]
public def Agree (scope : Scope) (value : LabelTree) : Signal → Signal → Prop
  | .normal v₁, .normal v₂ => ValAgree value v₁ v₂
  | .brk, .brk => True
  | .cont, .cont => True
  | .ret v₁, .ret v₂ => ValAgree scope.result v₁ v₂
  | _, _ => False

/-- Signal agreement is monotone in the value label tree. -/
private theorem Agree.mono {scope : Scope} {v v' : LabelTree} {s₁ s₂ : Signal}
    (h : Agree scope v s₁ s₂) (le : ∀ x y, ValAgree v x y → ValAgree v' x y) :
    Agree scope v' s₁ s₂ := by
  cases s₁ <;> cases s₂ <;>
    first
    | exact le _ _ h
    | exact h

/-- Signals that agree are either both early or both normal. -/
private theorem Agree.early {scope : Scope} {v : LabelTree} {s₁ s₂ : Signal}
    (h : Agree scope v s₁ s₂) : s₁.early = s₂.early := by
  cases s₁ <;> cases s₂ <;> simp_all [Agree, Signal.early]

/-- Agreeing early signals agree at any other value label tree. -/
private theorem Agree.of_early {scope : Scope} {v v' : LabelTree} {s₁ s₂ : Signal}
    (h : Agree scope v s₁ s₂) (e : s₁.early = true) : Agree scope v' s₁ s₂ := by
  cases s₁ <;> cases s₂ <;> simp_all [Agree, Signal.early]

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
    | slots _ len =>
      cases v₁ <;> simp only [TypeSound.Fits, Ty.encode] at f₁ f₂
      all_goals try simp at f₁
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

/-- A `LockMode` outcome widens on the left of a branch join. -/
private theorem LockMode.join_left {scope : Scope} {le : LockEnv} {o₂ : Out} {op : Pair Outcome}
    (h : LockMode scope le op) :
    LockMode scope (le.withOut (.at false (le.out.tree.join o₂.tree) (le.out.exit || o₂.exit)))
      op :=
  h.mono_at (fun e => (Bool.or_eq_false_iff.mp e).1) fun _ _ _ hv =>
    ValAgree.mono (LabelTree.le_join_left le.out.tree o₂.tree) hv

/-- A `LockMode` outcome widens on the right of a branch join. -/
private theorem LockMode.join_right {scope : Scope} {le : LockEnv} {o₁ : Out} {op : Pair Outcome}
    (h : LockMode scope le op) :
    LockMode scope (le.withOut (.at false (o₁.tree.join le.out.tree) (o₁.exit || le.out.exit)))
      op :=
  h.mono_at (fun e => (Bool.or_eq_false_iff.mp e).2) fun _ _ _ hv =>
    ValAgree.mono (LabelTree.le_join_right o₁.tree le.out.tree) hv

/-- Every visit in `vs` satisfies `TypeSound.Typed`. -/
public abbrev VisitsTyped (ctx : Ctx) (vs : List Visit) : Prop :=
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

/-- A `VisitsTyped` witness for `.seq` restricts to its second subexpression after a normal step. -/
private theorem visits_seqSnd {ctx : Ctx} {first second : Exp} {st : State} :
    ∀ {x : Outcome} {v : Val},
      VisitsTyped ctx (visits ctx (.seq first second) st) →
        first.eval ctx st.tick = some x →
        x.signal = .normal v → VisitsTyped ctx (visits ctx second x.state) :=
  fun {x} {v} ok ev sx _ m =>
  ok _ <| by
    cases x with
    | mk sig st' =>
      dsimp only at sx m
      subst sx
      dsimp only [visits]
      rw [ev]
      exact .tail _ (List.mem_append_right _ m)

/-- A `VisitsTyped` witness for `.letIn` restricts to its body after a normal initializer step. -/
public theorem visits_letBody {ctx : Ctx} {ty : Ty} {bound body : Exp} {st : State} :
    ∀ {x : Outcome} {v : Val},
      VisitsTyped ctx (visits ctx (.letIn ty bound body) st) →
        bound.eval ctx st.tick = some x →
        x.signal = .normal v → VisitsTyped ctx (visits ctx body (x.state.push v)) :=
  fun {x} {v} ok ev sx _ m =>
  ok _ <| by
    cases x with
    | mk sig st' =>
      dsimp only at sx m
      subst sx
      dsimp only [visits]
      rw [ev]
      exact .tail _ (List.mem_append_right _ m)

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

/-- Paired evaluation predicate across the two runs of `lc`. -/
private abbrev EvalPair (lc : LockCtx) (e : Exp) (sp : Pair State) (op : Pair Outcome) : Prop :=
  e.eval lc.ctx₁ sp.left = some op.left ∧ e.eval lc.ctx₂ sp.right = some op.right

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

/-- Every two runs of a term the check accepts under a public program counter lock in `lc`. This is
a `Prop`. -/
private def LockOk (lc : LockCtx) (e : Exp) : Prop :=
  ∀ (le : LockEnv) (sp : Pair State) (op : Pair Outcome),
    (le.checkEnv lc.scope false).check e = .ok le.out →
      RelMode (le.modeEnv lc.scope) sp.left sp.right →
      VisitsPair lc e sp →
      CallsOk lc.scope lc.env lc.width (Lower.callSites e) →
      EvalPair lc e sp op → LockMode lc.scope le op

/-- Every two runs of the same arm of a list the check accepts under a public program counter lock
in `lc`. This is a `Prop`. -/
private def ArmsLockOk (lc : LockCtx) (arms : ExpList) : Prop :=
  ∀ (le : LockEnv) (k : Nat) (sp : Pair State) (op : Pair Outcome),
    (le.checkEnv lc.scope false).checkArms arms = .ok le.out →
      RelMode (le.modeEnv lc.scope) sp.left sp.right →
      VisitsTyped lc.ctx₁ (visitArm lc.ctx₁ arms k sp.left) →
      VisitsTyped lc.ctx₂ (visitArm lc.ctx₂ arms k sp.right) →
      CallsOk lc.scope lc.env lc.width (Lower.callSites.armSites arms) →
      arms.evalArm lc.ctx₁ k sp.left = some op.left →
      arms.evalArm lc.ctx₂ k sp.right = some op.right → LockMode lc.scope le op

/-! ## Terms that only compute a value -/

/-- Atoms lock because related stores evaluate checked atoms to agreeing values. -/
private theorem atom_lock (lc : LockCtx) (a : Atom) : LockOk lc (.atom a) := by
  intro le sp op h rel _ _ ev
  obtain ⟨l, hl, h⟩ := bind_eq_ok (by simpa only [CheckEnv.check, checkMode] using h)
  rw [le.eq_withOut (Except.ok.inj h).symm]
  obtain ⟨v₁, hv₁, ho₁⟩ := Option.map_eq_some_iff.mp ev.1
  obtain ⟨v₂, hv₂, ho₂⟩ := Option.map_eq_some_iff.mp ev.2
  rcases op with ⟨r₁, r₂⟩
  dsimp only at ho₁ ho₂
  subst ho₁ ho₂
  exact lock_value (vp := ⟨v₁, v₂⟩) rel (rel.rel.atom_agree (q := ⟨lc.width, a, l⟩) hl hv₁ hv₂)

/-- Binary, checked, and unary arithmetic expressions lock. -/
private theorem arith_lock (lc : LockCtx) (e : Exp) (arith : ArithExp e) : LockOk lc e := by
  intro le sp op h rel _ _ ev
  rcases op with ⟨r₁, r₂⟩
  obtain ⟨ev₁, ev₂⟩ := ev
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
    refine lock_value (vp := ⟨v₁, v₂⟩) rel fun e => ?_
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
    refine lock_value (vp := ⟨v₁, v₂⟩) rel fun e => ?_
    have sa := rel.rel.atom_scalar (q := ⟨lc.width, a, la⟩) (ty := ty) ⟨ha, e⟩
    simp_all

/-- Reading a checked place locks. -/
private theorem read_lock (lc : LockCtx) (p : Place) : LockOk lc (.read p) := by
  intro le sp op h rel _ _ ev
  obtain ⟨l, hl, h⟩ := bind_eq_ok (by simpa only [CheckEnv.check, checkMode] using h)
  rw [le.eq_withOut (Except.ok.inj h).symm]
  rcases op with ⟨r₁, r₂⟩
  obtain ⟨ev₁, ev₂⟩ := ev
  dsimp only [Exp.eval] at ev₁ ev₂
  split at ev₁ <;> try cases ev₁
  rename_i path₁ hp₁
  split at ev₂ <;> try cases ev₂
  rename_i path₂ hp₂
  obtain ⟨v₁, hv₁, rfl⟩ := Option.map_eq_some_iff.mp ev₁
  obtain ⟨v₂, hv₂, rfl⟩ := Option.map_eq_some_iff.mp ev₂
  refine lock_value (vp := ⟨v₁, v₂⟩) rel ?_
  cases hi : l.index with
  | true => exact ValAgree.of_allSecret (LabelTree.allSecret_raise _ rfl)
  | false =>
    cases nas : l.tree.allSecret with
    | true => exact ValAgree.of_allSecret (LabelTree.allSecret_raise_tree _ _ nas)
    | false =>
      rw [LabelTree.raise_false]
      have hres := rel.rel.resolve_eq (pc := ⟨lc.width, p, l⟩) ⟨hl, nas, hi⟩
      rw [hres, hp₂, Option.some.injEq] at hp₁
      subst hp₁
      exact
        rel.rel.get_agree (sp := sp) (pt := ⟨path₂, l.tree⟩) (vp := ⟨v₁, v₂⟩)
          (rel.rel.holds₂.resolve (q := ⟨lc.width, p, l, path₂⟩) ⟨hl, hp₂⟩) ⟨hv₁, hv₂⟩

/-- Length outcome produced by `.len` on a looked-up value `v` in store `st`. -/
private abbrev lenOfVal (st : State) : Option Val → Option Outcome
  | some (.slice _ _ len) => some (Outcome.value (.usize len) st.tick)
  | some (.agg elems) => some (Outcome.value (.usize elems.length) st.tick)
  | _ => none

/-- Unpacks evaluating `.len` on a variable place `idx` to its cell lookup. -/
private theorem eval_len_var {ctx : Ctx} {cells : List Cell} {st : State} {idx : Nat} {r : Outcome}
    (hlen : st.cells.length = cells.length) :
    idx < cells.length →
      (Exp.len (.var idx)).eval ctx st = some r →
      ∃ v, st.cells[idx]? = some v ∧ lenOfVal st (some v) = some r := by
  intro hlt ev
  have lt := Nat.lt_of_lt_of_eq hlt hlen.symm
  simp only [Exp.eval, Place.resolve, lt, ite_true, get_var lt] at ev
  cases hw : st.cells[idx]? with
  | none => simp [hw] at ev
  | some v =>
    rw [hw] at ev
    exact ⟨v, rfl, ev⟩

/-- Reading the length of a reference/slice variable always gives equal lengths. -/
private theorem len_ref_var_lock {lc : LockCtx} {le : LockEnv} {sp : Pair State} {op : Pair Outcome}
    (rel : RelMode (le.modeEnv lc.scope) sp.left sp.right) :
    ∀ {p : Place} {b : Bool},
      EvalPair lc (.len p) sp op →
        isRefVar le.cells p = true →
        LockMode lc.scope (le.withOut (Out.at false (.leaf b) false)) op := by
  intro p b ev refVar
  rcases op with ⟨r₁, r₂⟩
  cases p <;> try simp [isRefVar] at refVar
  rename_i idx
  rcases hc : le.cells[idx]? with _ | cell <;> rw [hc] at refVar <;> try cases refVar
  have lt := (List.getElem?_eq_some_iff.mp hc).1
  obtain ⟨w₁, hw₁, ev₁⟩ := eval_len_var rel.rel.holds₁.length lt ev.1
  obtain ⟨w₂, hw₂, ev₂⟩ := eval_len_var rel.rel.holds₂.length lt ev.2
  obtain ⟨t₁, rt₁⟩ := (rel.rel.holds₁.cell idx cell w₁ hc hw₁).2 refVar
  obtain ⟨t₂, rt₂⟩ := (rel.rel.holds₂.cell idx cell w₂ hc hw₂).2 refVar
  cases w₁ <;> try simp only [lenOfVal, reduceCtorEq] at ev₁ <;> try cases rt₁.points
  rename_i s₁ n₁
  cases w₂ <;> try simp only [lenOfVal, reduceCtorEq] at ev₂ <;> try cases rt₂.points
  rename_i s₂ n₂
  rw [← Option.some.inj ev₁, ← Option.some.inj ev₂,
    rel.rel.sliceLen idx t₁.path t₂.path s₁ s₂ n₁ n₂ hw₁ hw₂]
  exact lock_value (vp := ⟨_, _⟩) rel (fun _ => rfl)

/-- Reading the length of a place accepted by `viewPlace` locks at any secrecy bit at least as
secret as the place's label and index. -/
private theorem len_view_lock {lc : LockCtx} {le : LockEnv} {sp : Pair State} {op : Pair Outcome}
    (rel : RelMode (le.modeEnv lc.scope) sp.left sp.right) :
    ∀ {p : Place} {l : PlaceLabel} {secret : Bool},
      EvalPair lc (.len p) sp op →
        viewPlace le.cells p = .ok l →
        (secret = false → (l.tree.isSecret || l.index) = false) →
        LockMode lc.scope (le.withOut (Out.at false (.leaf secret) false)) op := by
  intro p l secret ev hl hsec
  rcases op with ⟨r₁, r₂⟩
  obtain ⟨ev₁, ev₂⟩ := ev
  dsimp only [Exp.eval] at ev₁ ev₂
  split at ev₁ <;> try simp only [reduceCtorEq] at ev₁
  rename_i path₁ hp₁
  split at ev₂ <;> try simp only [reduceCtorEq] at ev₂
  rename_i path₂ hp₂
  by_cases e : (l.tree.isSecret || l.index) = false
  · obtain ⟨e1, e2⟩ := Bool.or_eq_false_iff.mp e
    have view :=
      rel.rel.view_eq (width := lc.width) hl (LabelTree.not_allSecret_of_not_isSecret e1) e2
    have same := view.2 e1 _ hp₁
    rw [view.1, hp₂, Option.some.injEq] at hp₁
    subst hp₁
    rw [same] at ev₁
    split at ev₂ <;> simp only [*, reduceCtorEq, Option.some.injEq] at ev₁ ev₂ <;>
      rw [← ev₁, ← ev₂] <;>
      exact lock_value (le := le.withOut _) (vp := ⟨_, _⟩) rel (fun _ => rfl)
  · repeat' split at ev₁ <;> try simp only [reduceCtorEq] at ev₁
    all_goals repeat' split at ev₂ <;> try simp only [reduceCtorEq] at ev₂
    all_goals
      rw [← Option.some.inj ev₁, ← Option.some.inj ev₂]
      exact lock_value (le := le.withOut _) (vp := ⟨_, _⟩) rel (fun e' => absurd (hsec e') e)

/-- Premises for `len_agg_lock`. This is proof-only evidence. -/
private structure LenAggOk (le : LockEnv) (lens : List Bool) (sp : Pair State) (op : Pair Outcome)
    (idx : Nat) (cell : Cell) (vp : Pair Val) : Prop where
  /-- fixed-length mode is active with `lens` -/
  modeEq : le.mode = some lens
  /-- cell `idx` in `le.cells` is `cell` -/
  cellEq : le.cells[idx]? = some cell
  /-- `lens` marks cell `idx` as fixed-length -/
  lensEq : lens[idx]? = some true
  /-- cell `idx` is not a reference -/
  noRef : cell.ref = false
  /-- cell `idx` in `sp.left` holds `vp.left` -/
  val₁Eq : sp.left.cells[idx]? = some vp.left
  /-- cell `idx` in `sp.right` holds `vp.right` -/
  val₂Eq : sp.right.cells[idx]? = some vp.right
  /-- `lenOfVal` on `vp.left` yields `op.left` -/
  ev₁ : lenOfVal sp.left (some vp.left) = some op.left
  /-- `lenOfVal` on `vp.right` yields `op.right` -/
  ev₂ : lenOfVal sp.right (some vp.right) = some op.right

/-- Reading the length of a fixed-length non-reference aggregate cell locks publicly. -/
private theorem len_agg_lock {scope : Scope} {le : LockEnv} {lens : List Bool} {sp : Pair State}
    (rel : RelMode (le.modeEnv scope) sp.left sp.right) :
    ∀ {op : Pair Outcome} {idx : Nat} {cell : Cell} {vp : Pair Val} {b : Bool},
      LenAggOk le lens sp op idx cell vp →
        LockMode scope (le.withOut (Out.at false (.leaf b) false)) op := by
  intro op idx cell vp b p
  have hm := p.modeEq
  have hc := p.cellEq
  have hlen := p.lensEq
  have hnr := p.noRef
  have hw₁ := p.val₁Eq
  have hw₂ := p.val₂Eq
  have ev₁ := p.ev₁
  have ev₂ := p.ev₂
  rcases op with ⟨r₁, r₂⟩
  rcases vp with ⟨v₁, v₂⟩
  have relL := rel.toLens hm
  have wf₁ := (relL.1.holds₁.cell idx cell v₁ hc hw₁).1 hnr
  have wf₂ := (relL.1.holds₂.cell idx cell v₂ hc hw₂).1 hnr
  cases v₁ <;> try simp only [lenOfVal, reduceCtorEq] at ev₁
  · cases v₂ <;> try simp only [lenOfVal, reduceCtorEq] at ev₂
    · simp only [Option.some.injEq] at ev₁ ev₂
      subst ev₁ ev₂
      rw [relL.2.arrLen idx cell _ _ hc hlen hnr hw₁ hw₂]
      exact lock_value (vp := ⟨_, _⟩) rel (fun _ => rfl)
    · cases wf₂
  · cases wf₁

/-- Premises for `len_fixed_lock`. This is proof-only evidence. -/
private structure LenFixedOk (lc : LockCtx) (le : LockEnv) (lens : List Bool) (sp : Pair State)
    (op : Pair Outcome) (p : Place) (l : PlaceLabel) : Prop where
  /-- fixed-length mode is active with `lens` -/
  modeEq : le.mode = some lens
  /-- `.len p` evaluates to `op` across both runs -/
  ev : EvalPair lc (.len p) sp op
  /-- `viewPlace` accepts `p` with `l` -/
  viewOk : viewPlace le.cells p = .ok l
  /-- `placeFixedLen` tracks `p` -/
  fixed : placeFixedLen le.cells lens p = true
  /-- `p` is not a reference variable -/
  notRef : isRefVar le.cells p ≠ true

/-- Reading the length of a place tracked by `placeFixedLen` under fixed-length mode locks
publicly. -/
private theorem len_fixed_lock {lc : LockCtx} {le : LockEnv} {lens : List Bool} {sp : Pair State}
    (rel : RelMode (le.modeEnv lc.scope) sp.left sp.right) :
    ∀ {op : Pair Outcome} {p : Place} {l : PlaceLabel} {b : Bool},
      LenFixedOk lc le lens sp op p l →
        LockMode lc.scope (le.withOut (Out.at false (.leaf b) false)) op := by
  intro op p l b ok
  have hm := ok.modeEq
  have ev := ok.ev
  have hl := ok.viewOk
  have fixed := ok.fixed
  have notRef := ok.notRef
  have relL := rel.toLens hm
  match p with
  |
  .var idx =>
    have hlen := getElem?_eq_some_true_of_getD (by simpa [placeFixedLen] using fixed)
    rcases hc : le.cells[idx]? with _ | cell
    · simp [viewPlace, viewLabel, hc, refuse] at hl
    have hnr : cell.ref = false := by cases hr : cell.ref <;> simp_all [isRefVar]
    have lt := (List.getElem?_eq_some_iff.mp hc).1
    obtain ⟨w₁, hw₁, ev₁⟩ := eval_len_var relL.1.holds₁.length lt ev.1
    obtain ⟨w₂, hw₂, ev₂⟩ := eval_len_var relL.1.holds₂.length lt ev.2
    exact len_agg_lock rel (vp := ⟨w₁, w₂⟩) ⟨hm, hc, hlen, hnr, hw₁, hw₂, ev₁, ev₂⟩
  | .deref (.var idx) =>
    obtain ⟨ev₁, ev₂⟩ := ev
    dsimp only [Exp.eval] at ev₁ ev₂
    simp only [placeFixedLen] at fixed
    rcases hc : le.cells[idx]? with _ | cell <;> rw [hc] at fixed <;> try cases fixed
    obtain ⟨hcr, hfl⟩ := Bool.and_eq_true _ _ |>.mp fixed
    have hlen := getElem?_eq_some_true_of_getD hfl
    have lt := (List.getElem?_eq_some_iff.mp hc).1
    have lt₁ := Nat.lt_of_lt_of_eq lt relL.1.holds₁.length.symm
    have lt₂ := Nat.lt_of_lt_of_eq lt relL.1.holds₂.length.symm
    simp only [Place.resolve, lt₁, lt₂, ite_true, get_var lt₁, get_var lt₂] at ev₁ ev₂
    rcases hw₁ : sp.left.cells[idx]? with _ | v₁ <;> rw [hw₁] at ev₁ <;> try cases ev₁
    cases v₁ <;> try cases ev₁
    rename_i p₁
    rcases hw₂ : sp.right.cells[idx]? with _ | v₂ <;> rw [hw₂] at ev₂ <;> try cases ev₂
    cases v₂ <;> try cases ev₂
    rename_i p₂
    obtain rfl : p₁ = p₂ := relL.2.refLen idx cell p₁ p₂ hc hlen hcr hw₁ hw₂
    obtain ⟨plt, psel, ptgt⟩ := relL.2.refTarget idx cell p₁ hc hlen hcr (.inl hw₁)
    obtain ⟨_, rt⟩ := (relL.1.holds₁.cell idx cell _ hc hw₁).2 hcr
    have tcell := rt.cell
    rw [← Option.some.inj rt.points] at tcell
    dsimp only at plt ev₁ ev₂
    have he₁ := get_eq (Nat.lt_of_lt_of_eq plt relL.1.holds₁.length.symm)
    have he₂ := get_eq (Nat.lt_of_lt_of_eq plt relL.1.holds₂.length.symm)
    rw [he₁, relL.1.holds₁.length, psel] at ev₁
    rw [he₂, relL.1.holds₂.length, psel] at ev₂
    dsimp only [Option.bind, Val.get] at ev₁ ev₂
    rcases hg₁ : sp.left.cells[le.cells.length - 1 - p₁.root]? with _ | g₁ <;>
      simp only [hg₁] at ev₁ <;>
      try cases ev₁
    rcases hg₂ : sp.right.cells[le.cells.length - 1 - p₁.root]? with _ | g₂ <;>
      simp only [hg₂] at ev₂ <;>
      try cases ev₂
    exact len_agg_lock rel (vp := ⟨g₁, g₂⟩) ⟨hm, tcell, ptgt, rt.noRef, hg₁, hg₂, ev₁, ev₂⟩
  | .field .. | .index .. | .deref (.field ..) | .deref (.index ..) | .deref (.deref ..) =>
    simp [placeFixedLen] at fixed

/-- Length queries `.len p` lock in both plain and fixed-length modes. -/
private theorem len_lock (lc : LockCtx) (p : Place) : LockOk lc (.len p) := by
  intro le sp op h rel _ _ ev
  obtain ⟨b, hb, h⟩ := bind_eq_ok (by simpa only [CheckEnv.check, checkMode] using h)
  rw [le.eq_withOut (Except.ok.inj h).symm]
  cases hmode : le.mode with
  | none =>
    simp only [hmode, lenLabelMode, lenLabel] at hb
    obtain ⟨l, hl, hb⟩ := bind_eq_ok hb
    cases hb
    by_cases refVar : isRefVar le.cells p = true
    · exact len_ref_var_lock rel ev refVar
    · exact len_view_lock rel ev hl (fun e' => by simpa [refVar] using e')
  | some lens =>
    simp only [hmode, lenLabelMode, lenLabelLens] at hb
    obtain ⟨l, hl, hb⟩ := bind_eq_ok hb
    cases hb
    by_cases refVar : isRefVar le.cells p = true
    · exact len_ref_var_lock rel ev refVar
    · by_cases fixed : placeFixedLen le.cells lens p = true
      · exact len_fixed_lock rel ⟨hmode, ev, hl, fixed, refVar⟩
      · exact len_view_lock rel ev hl (fun e' => by simpa [refVar, fixed] using e')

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
  | a :: as, ts, ⟨es₁, es₂⟩, hts, he₁, he₂ => by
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
private theorem mk_lock (lc : LockCtx) (ty : Ty) (args : List Atom) : LockOk lc (.mk ty args) := by
  intro le sp op h rel _ _ ev
  obtain ⟨ls, hls, h⟩ := bind_eq_ok (by simpa only [CheckEnv.check, checkMode] using h)
  rw [le.eq_withOut (Except.ok.inj h).symm]
  rcases op with ⟨r₁, r₂⟩
  obtain ⟨vs₁, hv₁, rfl⟩ := Option.map_eq_some_iff.mp ev.1
  obtain ⟨vs₂, hv₂, rfl⟩ := Option.map_eq_some_iff.mp ev.2
  cases ty with
  | struct _ _ =>
    exact
      lock_value (vp := ⟨.agg vs₁, .agg vs₂⟩) rel
        (fun _ => mapM_atom_agree rel.rel (ep := ⟨vs₁, vs₂⟩) hls hv₁ hv₂)
  | _ =>
    refine lock_value (vp := ⟨.agg vs₁, .agg vs₂⟩) rel fun e => ?_
    have hcongr :
      args.mapM (Atom.eval lc.width sp.left.cells) =
        args.mapM (Atom.eval lc.width sp.right.cells) :=
      mapM_congr fun a ha => by
        obtain ⟨l, hl, ha⟩ := mapM_mem hls a ha
        have hpub : l.isSecret = false := by
          cases hsec : l.isSecret
          · rfl
          · exact absurd (List.any_eq_true.mpr ⟨l, hl, hsec⟩) (by simp_all)
        exact rel.rel.atom_eq (q := ⟨lc.width, a, l⟩) ⟨ha, hpub⟩
    rw [hcongr, hv₂, Option.some.injEq] at hv₁
    rw [hv₁]

/-- Enum variant constructors `.ctor ty tag a` lock. -/
private theorem ctor_lock (lc : LockCtx) (ty : Ty) (tag : Nat) (a : Atom) :
    LockOk lc (.ctor ty tag a) := by
  intro le sp op h rel _ _ ev
  obtain ⟨l, hl, h⟩ := bind_eq_ok (by simpa only [CheckEnv.check, checkMode] using h)
  rw [le.eq_withOut (Except.ok.inj h).symm]
  rcases op with ⟨r₁, r₂⟩
  obtain ⟨v₁, hv₁, rfl⟩ := Option.map_eq_some_iff.mp ev.1
  obtain ⟨v₂, hv₂, rfl⟩ := Option.map_eq_some_iff.mp ev.2
  refine lock_value (vp := ⟨.enum tag v₁, .enum tag v₂⟩) rel fun e => ?_
  rw [rel.rel.atom_eq (q := ⟨lc.width, a, l⟩) ⟨hl, e⟩] at hv₁
  simp_all

/-- Loop-exit terms `.brk` and `.cont` lock. -/
private theorem exit_lock (lc : LockCtx) (e : Exp) (leaves : e = .brk ∨ e = .cont) :
    LockOk lc e := by
  intro le _ op h rel _ _ ev
  obtain ⟨-, hout⟩ := checkMode_exit leaves h
  rw [le.eq_withOut hout]
  rcases op with ⟨r₁, r₂⟩
  obtain ⟨ev₁, ev₂⟩ := ev
  rcases leaves with rfl | rfl <;> cases ev₁ <;> cases ev₂ <;> exact ⟨rel.tick, fun _ => trivial⟩

/-- Return expressions `.ret a` lock. -/
private theorem ret_lock (lc : LockCtx) (a : Atom) : LockOk lc (.ret a) := by
  intro le _ op h rel _ _ ev
  obtain ⟨l, rok⟩ := checkMode_ret h
  rw [le.eq_withOut rok.outEq]
  have leq := rok.flows
  rcases op with ⟨r₁, r₂⟩
  obtain ⟨v₁, hv₁, rfl⟩ := Option.map_eq_some_iff.mp ev.1
  obtain ⟨v₂, hv₂, rfl⟩ := Option.map_eq_some_iff.mp ev.2
  refine ⟨rel.tick, fun _ => ?_⟩
  rw [LabelTree.raise_false] at leq
  exact ValAgree.mono leq (rel.rel.atom_agree (q := ⟨lc.width, a, l⟩) rok.atomOk hv₁ hv₂)

/-! ## Terms that run a part first -/

/-- The continuation outcome of a two-step evaluation whose first step yielded `r'`. This is
proof-only evidence. -/
private abbrev ThenStep (k : Val → State → Option Outcome) (r' r : Outcome) : Prop :=
  (∃ v, r'.signal = .normal v ∧ k v r'.state = some r) ∨ (r'.signal.early = true ∧ r = r')

/-- A run of a term that runs a part first either goes on from a normal end or ends with the
part's early signal. -/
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

/-- Premises for the two-stage relational sequencing combinator `lock_then`. This is proof-only
evidence. -/
private structure LockThenOk (scope : Scope) (le : LockEnv) (firstOut : Out) (xp op : Pair Outcome)
    (kp : Pair (Val → State → Option Outcome)) : Prop where
  /-- a quiet outer outcome implies a quiet first-stage outcome -/
  exit : le.out.exit = false → firstOut.exit = false
  /-- both-normal continuations lock -/
  both :
    ∀ vp : Pair Val,
      xp.left.signal = .normal vp.left →
        xp.right.signal = .normal vp.right →
        kp.left vp.left xp.left.state = some op.left →
        kp.right vp.right xp.right.state = some op.right → LockMode scope le op
  /-- a one-sided left continuation is confined when the first stage may exit -/
  one₁ :
    firstOut.exit = true →
      ∀ v,
        xp.left.signal = .normal v →
          kp.left v xp.left.state = some op.left → ConfStep le.cells xp.left.state op.left.state
  /-- a one-sided right continuation is confined when the first stage may exit -/
  one₂ :
    firstOut.exit = true →
      ∀ v,
        xp.right.signal = .normal v →
          kp.right v xp.right.state = some op.right →
          ConfStep le.cells xp.right.state op.right.state
  /-- the first run follows `ThenStep` -/
  step₁ : ThenStep kp.left xp.left op.left
  /-- the second run follows `ThenStep` -/
  step₂ : ThenStep kp.right xp.right op.right

/-- Two-stage relational sequencing combinator: if the first stage locks and continuations lock on
both-normal runs and confine on one-sided early exits, the whole expression locks. -/
private theorem lock_then {scope : Scope} {le : LockEnv} {firstOut : Out} {xp op : Pair Outcome}
    (first : LockMode scope (le.withOut firstOut) xp) :
    ∀ {kp : Pair (Val → State → Option Outcome)},
      LockThenOk scope le firstOut xp op kp → LockMode scope le op := by
  intro kp p
  have split : xp.left.signal.early ≠ xp.right.signal.early → firstOut.exit = true := fun ne => by
    cases ae : firstOut.exit
    · exact absurd (first.agree ae).early ne
    · rfl
  have ev₁ := p.step₁
  have ev₂ := p.step₂
  rcases op with ⟨r₁, r₂⟩
  rcases ev₁ with ⟨v₁, s₁, k₁⟩ | ⟨e₁, hr₁⟩ <;> rcases ev₂ with ⟨v₂, s₂, k₂⟩ | ⟨e₂, hr₂⟩
  · exact p.both ⟨v₁, v₂⟩ s₁ s₂ k₁ k₂
  · have ae :=
      split
        (by
          rw [s₁, e₂]
          simp [Signal.early])
    dsimp only at hr₂
    subst hr₂
    exact ⟨first.rel.keep₁ (p.one₁ ae v₁ s₁ k₁), fun e => by simp [p.exit e] at ae⟩
  · have ae :=
      split
        (by
          rw [s₂, e₁]
          simp [Signal.early])
    dsimp only at hr₁
    subst hr₁
    exact ⟨first.rel.keep₂ (p.one₂ ae v₂ s₂ k₂), fun e => by simp [p.exit e] at ae⟩
  · dsimp only at hr₁ hr₂
    subst hr₁ hr₂
    exact ⟨first.rel, fun e => (first.agree (p.exit e)).of_early e₁⟩

/-- Sequential composition `.seq first second` locks. -/
private theorem seq_lock {lc : LockCtx} (envOk : EnvLabelled lc.scope.labels lc.env)
    {first second : Exp} (okFirst : LockOk lc first) (okSecond : LockOk lc second) :
    LockOk lc (.seq first second) := by
  intro le sp op h rel vis calls ev
  obtain ⟨a, b, sqOk⟩ := checkMode_seq h
  obtain ⟨x₁, hx₁, ev₁⟩ := eval_then ev.1
  obtain ⟨x₂, hx₂, ev₂⟩ := eval_then ev.2
  have hfirst :=
    okFirst (le.withOut a) sp.tick ⟨x₁, x₂⟩ sqOk.firstOk rel.tick
      ⟨fun _ m => vis.1 _ (.tail _ (List.mem_append_left _ m)), fun _ m =>
        vis.2 _ (.tail _ (List.mem_append_left _ m))⟩
      (fun sym sig m => calls sym sig (List.mem_append_left _ m)) ⟨hx₁, hx₂⟩
  have conf (ae : a.exit = true) {o : Oracle} {x r : Outcome} (hh : Holds le.cells x.state)
    (vsec : VisitsTyped ⟨lc.width, lc.env o, o⟩ (visits ⟨lc.width, lc.env o, o⟩ second x.state))
    (evs : second.eval ⟨lc.width, lc.env o, o⟩ x.state = some r) :
    ConfStep le.cells x.state r.state := by
    have hb := sqOk.secondOk
    simp only [CheckEnv.raise, ae, Bool.false_or] at hb
    have ran :=
      runMode (env := lc.env) (s := ⟨lc.width, o, le.checkEnv lc.scope true, second, b, x.state, r⟩)
        envOk hb hh evs
    exact ⟨ran.keeps rfl, ran.holds, visits_agg vsec evs⟩
  refine
    lock_then (xp := ⟨x₁, x₂⟩) (kp :=
      ⟨fun _ st => second.eval lc.ctx₁ st, fun _ st => second.eval lc.ctx₂ st⟩) hfirst
      ⟨fun e =>
        (Bool.or_eq_false_iff.mp
            (by
              rw [sqOk.outEq] at e
              exact e)).1,
        fun vp s₁ s₂ k₁ k₂ => ?_, fun ae _ s k =>
        conf ae hfirst.rel.rel.holds₁ (visits_seqSnd vis.1 hx₁ s) k, fun ae _ s k =>
        conf ae hfirst.rel.rel.holds₂ (visits_seqSnd vis.2 hx₂ s) k, ev₁, ev₂⟩
  rw [le.eq_withOut sqOk.outEq]
  cases ae : a.exit
  · have hb := sqOk.secondOk
    simp only [CheckEnv.raise, ae, Bool.or_false] at hb
    exact
      (okSecond (le.withOut b) ⟨x₁.state, x₂.state⟩ op hb hfirst.rel
            ⟨visits_seqSnd vis.1 hx₁ s₁, visits_seqSnd vis.2 hx₂ s₂⟩
            (fun sym sig m => calls sym sig (List.mem_append_right _ m)) ⟨k₁, k₂⟩).mono_at
        (fun e => (Bool.or_eq_false_iff.mp e).2) fun _ _ _ hv => hv
  · exact
      lock_keeps (le := le.withOut (.at false b.tree (true || b.exit))) (sp := ⟨x₁.state, x₂.state⟩)
        hfirst.rel (conf ae hfirst.rel.rel.holds₁ (visits_seqSnd vis.1 hx₁ s₁) k₁)
        (conf ae hfirst.rel.rel.holds₂ (visits_seqSnd vis.2 hx₂ s₂) k₂) (by simp [Out.at])

/-- The store update an assignment performs once its right-hand side finishes with value `v` by
writing `v` at `p`. -/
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
    dsimp only [Exp.eval]
    rw [hx]
    have hsig : x = ⟨.normal v, x.state⟩ := by
      cases x
      dsimp only at sx
      simp [sx]
    rw [hsig]
    exact kr
  obtain ⟨scopeR, tyR, at_⟩ := typ
  have runRhs : TypeSound.Run ctx scopeR rhs st.tick :=
    at_.run.tickSub ⟨fun _ m => by simp [visits, m], fun _ m => by simpa [Lower.callSites] using m⟩
  obtain ⟨tyRhs, htyRhs⟩ := typeOf_assign_rhs at_.typeOf
  exact
    storeOk_aggLenKept (TypeSound.exp_ok ctx rhs scopeR st.tick tyRhs x runRhs htyRhs hx).1
      (TypeSound.exp_ok ctx (.assign p rhs) scopeR st tyR r at_.run at_.typeOf ev_full).1

/-- Premises for `assign_both_lock`. This is proof-only evidence. -/
private structure AssignBothOk (scope : Scope) (le : LockEnv) (width : Width) (p : Place) (r' : Out)
    (l : PlaceLabel) (xp op : Pair Outcome) (vp : Pair Val) : Prop where
  /-- `placeLabel` accepts `p` with `l` -/
  placeOk : placeLabel le.cells p = .ok l
  /-- the raised right-hand-side label flows into `l.tree` -/
  flows : LabelTree.le (r'.tree.raise l.index) l.tree = true
  /-- an early-exiting right-hand side has an all-secret tree -/
  exitSecret : r'.exit = true → r'.tree.allSecret = true
  /-- the right-hand side locks at `r'` -/
  first : LockMode scope (le.withOut r') xp
  /-- both right-hand-side signals hold no reference -/
  frees : xp.left.signal.free = true ∧ xp.right.signal.free = true
  /-- both right-hand sides end normally with `vp` -/
  sigs : xp.left.signal = .normal vp.left ∧ xp.right.signal = .normal vp.right
  /-- both writes produce `op` -/
  writes :
    assignRest width p vp.left xp.left.state = some op.left ∧
      assignRest width p vp.right xp.right.state = some op.right
  /-- both writes preserve aggregate cell lengths -/
  aggs : AggLenKept xp.left.state op.left.state ∧ AggLenKept xp.right.state op.right.state

/-- The final write step of an assignment locks when both right-hand sides finish normally. -/
private theorem assign_both_lock {scope : Scope} {le : LockEnv} {width : Width} {p : Place} :
    ∀ {r' : Out} {l : PlaceLabel} {xp op : Pair Outcome} {vp : Pair Val},
      AssignBothOk scope le width p r' l xp op vp →
        LockMode scope (le.withOut (.at false (.leaf false) r'.exit)) op := by
  intro r' l xp op vp ok
  have placeOk := ok.placeOk
  have flows := ok.flows
  have exitSecret := ok.exitSecret
  have first := ok.first
  have frees := ok.frees
  have sigs := ok.sigs
  have aggs := ok.aggs
  obtain ⟨ev₁, ev₂⟩ := ok.writes
  unfold assignRest at ev₁ ev₂
  split at ev₁ <;> try cases ev₁
  rename_i path₁ hp₁
  split at ev₂ <;> try cases ev₂
  rename_i path₂ hp₂
  obtain ⟨st₁', hs₁, hr₁⟩ := Option.map_eq_some_iff.mp ev₁
  obtain ⟨st₂', hs₂, hr₂⟩ := Option.map_eq_some_iff.mp ev₂
  rcases op with ⟨ro₁, ro₂⟩
  dsimp only at hr₁ hr₂ aggs
  subst hr₁ hr₂
  have lies₁ := first.rel.rel.holds₁.resolve (q := ⟨width, p, l, path₁⟩) ⟨placeOk, hp₁⟩
  have lies₂ := first.rel.rel.holds₂.resolve (q := ⟨width, p, l, path₂⟩) ⟨placeOk, hp₂⟩
  have w₁ := first.rel.rel.holds₁.set lies₁ (by simpa [sigs.1, Signal.free] using frees.1) hs₁
  have w₂ := first.rel.rel.holds₂.set lies₂ (by simpa [sigs.2, Signal.free] using frees.2) hs₂
  refine ⟨?_, fun _ _ => rfl⟩
  cases nas : l.tree.allSecret
  · have hidx : l.index = false := by
      cases hi : l.index <;>
        first
        | rfl
        |
          exact
            absurd (LabelTree.allSecret_of_le (LabelTree.allSecret_raise _ hi) flows)
              (by simp [nas])
    have hle : r'.tree.le l.tree = true := by simpa [hidx, LabelTree.raise_false] using flows
    have ox : r'.exit = false := by
      cases hx : r'.exit <;>
        first
        | rfl
        | exact absurd (LabelTree.allSecret_of_le (exitSecret hx) hle) (by simp [nas])
    have hag := first.agree ox
    rw [sigs.1, sigs.2] at hag
    obtain rfl : path₁ = path₂ :=
      Option.some.inj
        (hp₁.symm.trans
          ((first.rel.rel.resolve_eq (pc := ⟨width, p, l⟩) ⟨placeOk, nas, hidx⟩).trans hp₂))
    exact
      first.rel.lift (sp := xp.states) (sp' := ⟨st₁', st₂'⟩)
        (first.rel.rel.set_agree (sp := xp.states) (sp' := ⟨st₁', st₂'⟩) (pt := ⟨path₁, l.tree⟩)
          (vp := vp) ⟨lies₂, ValAgree.mono hle hag, w₁.1, w₂.1, hs₁, hs₂⟩)
        ⟨RefsKept.of_set first.rel.rel.holds₁ lies₁ hs₁, aggs.1⟩
        ⟨RefsKept.of_set first.rel.rel.holds₂ lies₂ hs₂, aggs.2⟩
  · exact
      first.rel.confined (sp := xp.states) (sp' := ⟨st₁', st₂'⟩) ⟨w₁.2 nas, w₁.1, aggs.1⟩
        ⟨w₂.2 nas, w₂.1, aggs.2⟩

/-- Assignment expressions `.assign p rhs` lock. -/
private theorem assign_lock {lc : LockCtx} (envOk : EnvLabelled lc.scope.labels lc.env) {p : Place}
    {rhs : Exp} (okRhs : LockOk lc rhs) : LockOk lc (.assign p rhs) := by
  intro le sp op h rel vis calls ev
  obtain ⟨r', l, asgOk⟩ := checkMode_assign h
  obtain ⟨x₁, hx₁, ev₁⟩ := eval_then ev.1
  obtain ⟨x₂, hx₂, ev₂⟩ := eval_then ev.2
  have first :=
    okRhs (le.withOut r') sp.tick ⟨x₁, x₂⟩ asgOk.rhsOk rel.tick
      ⟨fun _ m => vis.1 _ (.tail _ m), fun _ m => vis.2 _ (.tail _ m)⟩ calls ⟨hx₁, hx₂⟩
  have free₁ :=
    (runMode (env := lc.env) (s :=
        ⟨lc.width, lc.oracle₁, le.checkEnv lc.scope false, rhs, r', sp.left.tick, x₁⟩) envOk
        asgOk.rhsOk rel.rel.holds₁.tick hx₁).free
  have free₂ :=
    (runMode (env := lc.env) (s :=
        ⟨lc.width, lc.oracle₂, le.checkEnv lc.scope false, rhs, r', sp.right.tick, x₂⟩) envOk
        asgOk.rhsOk rel.rel.holds₂.tick hx₂).free
  have bounded := checkMode_bounded rhs (le.checkEnv lc.scope false) r' asgOk.rhsOk
  have confStep {ctx : Ctx} {st : State} {x r : Outcome} {v : Val} (hw : ctx.width = lc.width)
    (ae : r'.exit = true) (hh : Holds le.cells x.state) (hf : x.signal.free = true)
    (typ : Typed ctx ⟨.assign p rhs, st⟩) (hx : rhs.eval ctx st.tick = some x)
    (sx : x.signal = .normal v) (kr : assignRest lc.width p v x.state = some r) :
    ConfStep le.cells x.state r.state := by
    have kr' := kr
    unfold assignRest at kr
    split at kr <;> try cases kr
    obtain ⟨_, hs, hres⟩ := Option.map_eq_some_iff.mp kr
    have w :=
      hh.set (hh.resolve (q := ⟨lc.width, p, l, _⟩) ⟨asgOk.placeOk, ‹_›⟩)
        (by simpa [sx, Signal.free] using hf) hs
    have hsec :=
      LabelTree.allSecret_of_le (LabelTree.allSecret_raise_tree _ _ (bounded.exitValue ae))
        asgOk.flows
    have hagg := assign_agg_len typ hx sx (by rwa [hw])
    rw [← hres]
    exact ⟨w.2 hsec, w.1, by simpa [hres] using hagg⟩
  have hout := asgOk.outEq
  refine
    lock_then (xp := ⟨x₁, x₂⟩) (kp := ⟨assignRest lc.width p, assignRest lc.width p⟩) first
      ⟨fun e => by simpa [hout, Out.at] using e, fun vp s₁ s₂ k₁ k₂ => by
        rw [le.eq_withOut hout]
        exact
          assign_both_lock
            ⟨asgOk.placeOk, asgOk.flows, bounded.exitValue, first, ⟨free₁, free₂⟩, ⟨s₁, s₂⟩,
              ⟨k₁, k₂⟩,
              ⟨assign_agg_len (visits_root vis.1) hx₁ s₁ k₁,
                assign_agg_len (visits_root vis.2) hx₂ s₂ k₂⟩⟩,
        fun ae _ s k => confStep rfl ae first.rel.rel.holds₁ free₁ (visits_root vis.1) hx₁ s k,
        fun ae _ s k => confStep rfl ae first.rel.rel.holds₂ free₂ (visits_root vis.2) hx₂ s k, ev₁,
        ev₂⟩

/-! ## Reference bindings and `let` -/

/-- The signal of a slice computed from its resolved path, its bounds, and the store reader. This
is data. -/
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

/-- Evidence unpacked from `refBound cells (.slice x p lo hi) = some (.ok (cell, direct))`. This
is proof-only evidence. -/
private structure RefBoundSliceOk (cells : List Cell) (width : Width) (p : Place) (lo hi : Atom)
    (cell : Cell) (pl : PlaceLabel) (bounds : Pair LabelTree) : Prop where
  /-- `viewPlace` accepts `p` with `pl` -/
  viewOk : viewPlace cells p = .ok pl
  /-- `lo` checks as an all-public atom -/
  loPub : PublicAtom cells ⟨width, lo, bounds.left⟩
  /-- `hi` checks as an all-public atom -/
  hiPub : PublicAtom cells ⟨width, hi, bounds.right⟩
  /-- a non-all-secret slice has public place index and `pl.tree` is a leaf matching `cell` -/
  shape :
    (pl.tree.allSecret = false → pl.index = false) ∧
      (∃ s, pl.tree = .leaf s) ∧ cell = ⟨pl.tree, true⟩

/-- A `refBound` success on a slice expression yields `RefBoundSliceOk`. -/
private theorem refBound_slice_ok {cells : List Cell} {width : Width} {x : Bool} {p : Place}
    {lo hi : Atom} :
    ∀ {cell : Cell} {direct : Option (Nat × List Nat)},
      refBound cells (.slice x p lo hi) = some (.ok (cell, direct)) →
        ∃ pl bounds, RefBoundSliceOk cells width p lo hi cell pl bounds := by
  intro cell direct h
  obtain ⟨l, hl, h⟩ := bind_eq_ok (Option.some.inj h)
  obtain ⟨llo, hlo, h⟩ := bind_eq_ok h
  obtain ⟨lhi, hhi, h⟩ := bind_eq_ok h
  dsimp only at h
  split at h
  · cases h
  have hb : llo.isSecret = false ∧ lhi.isSecret = false := by
    cases h1 : llo.isSecret <;> cases h2 : lhi.isSecret <;> simp_all
  cases ht : l.tree with
  | node _ _ => simp [ht, refuse] at h
  | leaf s =>
    simp only [ht] at h
    split at h
    · cases h
    · have hcell : cell = ⟨.leaf s, true⟩ := (congrArg Prod.fst (Except.ok.inj h)).symm
      exact
        ⟨l, ⟨llo, lhi⟩,
          ⟨hl, ⟨hlo, hb.1⟩, ⟨hhi, hb.2⟩,
            ⟨fun nas => by cases h' : l.index <;> simp_all [LabelTree.allSecret], ⟨s, ht⟩, by
              rw [hcell, ht]⟩⟩⟩

/-- A `refBound` success on a variable atom resolves to a reference cell in `cells`. -/
private theorem refBound_var_cell {cells : List Cell} {idx : Nat} {cell : Cell}
    {direct : Option (Nat × List Nat)}
    (h : refBound cells (.atom (.var idx)) = some (.ok (cell, direct))) :
    cells[idx]? = some cell ∧ cell.ref = true := by
  dsimp only [refBound] at h
  split at h <;> try cases h
  split at h <;> cases h
  exact ⟨‹_›, ‹_›⟩

/-- Reading a local variable evaluates to its cell value ticked once. -/
private theorem eval_read_var {ctx : Ctx} {st : State} {idx : Nat} (lt : idx < st.cells.length) :
    (Exp.read (.var idx)).eval ctx st = st.cells[idx]?.map (Outcome.value · st.tick) := by
  simp only [Exp.eval, Place.resolve, lt, ite_true, get_var lt]

/-- Slice case of `Rel.refBound_eq_view`. -/
private theorem Rel.refBound_eq_view_slice {env : RelEnv} {sp : Pair State} {ctxs : Pair Ctx}
    (rel : Rel env sp.left sp.right) :
    ∀ {width : Width} {x : Bool} {p : Place} {lo hi : Atom} {cell : Cell}
      {direct : Option (Nat × List Nat)},
      ctxs.left.width = width →
        ctxs.right.width = width →
        refBound env.cells (.slice x p lo hi) = some (.ok (cell, direct)) →
        cell.label.allSecret = false →
        ((Exp.slice x p lo hi).eval ctxs.left sp.left).map (·.signal) =
          ((Exp.slice x p lo hi).eval ctxs.right sp.right).map (·.signal) := by
  intro width x p lo hi cell direct hw₁ hw₂ h nas
  obtain ⟨pl, bounds, sok⟩ := refBound_slice_ok (width := width) h
  obtain ⟨sec, htree⟩ := sok.shape.2.1
  rw [sok.shape.2.2] at nas
  have hs : sec = false := by
    rw [htree] at nas
    cases sec <;> simp_all [LabelTree.allSecret]
  have view := rel.view_eq (width := width) sok.viewOk nas (sok.shape.1 nas)
  rw [slice_signal, slice_signal, hw₁, hw₂, view.1, rel.atom_scalar sok.loPub,
    rel.atom_scalar sok.hiPub]
  cases hr : p.resolve width sp.right with
  | none => rfl
  | some path =>
    exact
      sliceSignal_congr
        (view.2
          (by
            rw [htree, hs]
            rfl)
          path (view.1.trans hr))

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
  match bound with
  | .borrow _ p =>
    obtain ⟨l, hl, h⟩ := bind_eq_ok (Option.some.inj h)
    split at h
    · cases h
    · have hcell : cell = ⟨l.tree, true⟩ := (Prod.mk.inj (Except.ok.inj h)).1.symm
      rw [hcell] at nas
      have fits : l.index = false := by cases h' : l.index <;> simp_all
      simp only [Exp.eval, Option.map_map, hw₁, hw₂,
        rel.resolve_eq (pc := ⟨width, p, l⟩) ⟨hl, nas, fits⟩]
      rfl
  | .slice x p lo hi => exact rel.refBound_eq_view_slice hw₁ hw₂ h nas
  | .atom (.var idx) =>
    obtain ⟨hc, hr⟩ := refBound_var_cell h
    simp only [Exp.eval, Atom.eval, Option.map_map, (rel.same idx _ hc).1 hr nas]
    rfl
  | .read (.var idx) =>
    obtain ⟨hc, hr⟩ := refBound_var_cell h
    have lt := (List.getElem?_eq_some_iff.mp hc).1
    rw [eval_read_var (Nat.lt_of_lt_of_eq lt rel.holds₁.length.symm),
      eval_read_var (Nat.lt_of_lt_of_eq lt rel.holds₂.length.symm), (rel.same idx _ hc).1 hr nas]
    simp only [Option.map_map]
    rfl
  | .atom (.lit ..) | .atom .unit | .read (.field ..) | .read (.index ..) | .read (.deref ..) |
    .bin .. | .checked .. | .un .. | .borrow2 .. | .len .. | .mk .. | .ctor .. | .call .. |
    .letIn .. | .assign .. | .seq .. | .ite .. | .matchEnum .. | .switch .. | .loop .. | .brk |
    .cont | .ret .. => cases h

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

/-- Slice case of `Rel.refBound_sliceLen`. -/
private theorem Rel.refBound_sliceLen_slice {env : RelEnv} {sp sp' : Pair State} {ctxs : Pair Ctx}
    {vp : Pair Val} (rel : Rel env sp.left sp.right) :
    ∀ {width : Width} {sb : SliceBound} {cell : Cell} {direct : Option (Nat × List Nat)},
      RefBoundEval env sp sp' ctxs vp width (.slice sb.isMut sb.place sb.lo sb.hi) cell direct →
        ∀ a₁ a₂ s₁ s₂ n₁ n₂, vp.left = .slice a₁ s₁ n₁ → vp.right = .slice a₂ s₂ n₂ → n₁ = n₂ := by
  intro width sb cell direct ev a₁ a₂ s₁ s₂ n₁ n₂ heq₁ heq₂
  have ev₁ := ev.ev₁
  have ev₂ := ev.ev₂
  rw [heq₁] at ev₁
  rw [heq₂] at ev₂
  obtain ⟨_, _, sok⟩ := refBound_slice_ok (width := width) ev.refOk
  have hsig := congrArg (Option.map (·.signal)) ev₁
  have hsig' := congrArg (Option.map (·.signal)) ev₂
  rw [slice_signal, ev.width₁] at hsig
  rw [slice_signal, ev.width₂] at hsig'
  simp only [Option.map_some, Outcome.value] at hsig hsig'
  rw [rel.atom_scalar sok.loPub, rel.atom_scalar sok.hiPub] at hsig
  cases hr₁ : sb.place.resolve width sp.left <;> cases hr₂ : sb.place.resolve width sp.right <;>
    cases ha : sb.lo.evalScalar width sp.right.cells .usize <;>
    cases hb' : sb.hi.evalScalar width sp.right.cells .usize <;>
    simp only [hr₁, hr₂, ha, hb', sliceSignal, reduceCtorEq] at hsig hsig'
  exact (sliceSignal_len hsig).trans (sliceSignal_len hsig').symm

/-- When `refBound` gives a slice, both runs produce slices of the same length even for a secret
target because a cut slice uses public bounds and a copy reads the variable's cell. -/
public theorem Rel.refBound_sliceLen {env : RelEnv} {sp sp' : Pair State} {ctxs : Pair Ctx}
    {vp : Pair Val} (rel : Rel env sp.left sp.right) :
    ∀ {width : Width} {bound : Exp} {cell : Cell} {direct : Option (Nat × List Nat)},
      RefBoundEval env sp sp' ctxs vp width bound cell direct →
        ∀ a₁ a₂ s₁ s₂ n₁ n₂, vp.left = .slice a₁ s₁ n₁ → vp.right = .slice a₂ s₂ n₂ → n₁ = n₂ := by
  intro width bound cell direct ev a₁ a₂ s₁ s₂ n₁ n₂ heq₁ heq₂
  have h := ev.refOk
  have ev₁ := ev.ev₁
  have ev₂ := ev.ev₂
  rcases sp' with ⟨st₁', st₂'⟩
  dsimp only at ev₁ ev₂
  match bound with
  | .borrow _ _ =>
    rw [heq₁] at ev₁
    obtain ⟨_, _, e⟩ := Option.map_eq_some_iff.mp ev₁
    cases e
  | .slice x p lo hi =>
    exact
      rel.refBound_sliceLen_slice (sp' := ⟨st₁', st₂'⟩) (sb := ⟨x, p, lo, hi⟩)
        ⟨ev.width₁, ev.width₂, h, ev₁, ev₂⟩ a₁ a₂ s₁ s₂ n₁ n₂ heq₁ heq₂
  | .atom (.var idx) | .read (.var idx) =>
    rw [heq₁] at ev₁
    rw [heq₂] at ev₂
    first
    | ( obtain ⟨hc, -⟩ := refBound_var_cell h
        have lt := (List.getElem?_eq_some_iff.mp hc).1
        rw [eval_read_var (Nat.lt_of_lt_of_eq lt rel.holds₁.length.symm)] at ev₁
        rw [eval_read_var (Nat.lt_of_lt_of_eq lt rel.holds₂.length.symm)] at ev₂)
    | skip
    obtain ⟨_, hv₁, e₁⟩ := Option.map_eq_some_iff.mp ev₁
    obtain ⟨_, hv₂, e₂⟩ := Option.map_eq_some_iff.mp ev₂
    cases e₁
    cases e₂
    exact rel.sliceLen idx a₁ a₂ s₁ s₂ n₁ n₂ hv₁ hv₂
  | .atom (.lit ..) | .atom .unit | .read (.field ..) | .read (.index ..) | .read (.deref ..) |
    .bin .. | .checked .. | .un .. | .borrow2 .. | .len .. | .mk .. | .ctor .. | .call .. |
    .letIn .. | .assign .. | .seq .. | .ite .. | .matchEnum .. | .switch .. | .loop .. | .brk |
    .cont | .ret .. => cases h

/-- Any cell returned by `refBound` has `ref = true`. -/
private theorem refBound_ref {cells : List Cell} {bound : Exp} {cell : Cell}
    {direct : Option (Nat × List Nat)} (h : refBound cells bound = some (.ok (cell, direct))) :
    cell.ref = true := by
  match bound with
  | .borrow _ _ =>
    obtain ⟨_, _, h⟩ := bind_eq_ok (Option.some.inj h)
    split at h <;> cases h
    rfl
  | .slice .. =>
    obtain ⟨_, _, ok⟩ := refBound_slice_ok (width := .w64) h
    rw [ok.shape.2.2]
  | .atom (.var _) | .read (.var _) => exact (refBound_var_cell h).2
  | .atom (.lit ..) | .atom .unit | .read (.field ..) | .read (.index ..) | .read (.deref ..) |
    .bin .. | .checked .. | .un .. | .borrow2 .. | .len .. | .mk .. | .ctor .. | .call .. |
    .letIn .. | .assign .. | .seq .. | .ite .. | .matchEnum .. | .switch .. | .loop .. | .brk |
    .cont | .ret .. => cases h

/-- The local variable index referenced by a forwarding form accepted by `refBound`. This is
data. -/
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
      rcases hc : cells[idx]? with _ | c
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
    rename_i p'
    obtain ⟨_, hx', he⟩ := Option.map_eq_some_iff.mp hx
    cases hx'
    obtain rfl : p' = p := (by simpa [Outcome.value] using he : _ ∧ _).1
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
  intro st' p cd hlen_st hl hfb hx
  match bound with
  | .borrow ex pl => exact refBound_ref_source_borrow hlen_st hl hfb hx
  | .slice .. =>
    have hsig := congrArg (Option.map (·.signal)) hx
    rw [slice_signal] at hsig
    dsimp only [sliceSignal] at hsig
    simp only [Option.map_some] at hsig
    repeat' (split at hsig <;> try cases hsig)
  | .atom (.var idx) | .read
      (.var idx) =>
    obtain ⟨hc, hr⟩ := refBound_var_cell hl
    have hlen := getElem?_eq_some_true_of_getD (by simpa [refBoundFixedLen] using hfb)
    first
    | rw [eval_read_var (by simp [State.tick, hlen_st, (List.getElem?_eq_some_iff.mp hc).1])] at hx
    | simp only [Exp.eval, Atom.eval] at hx
    obtain ⟨v, hv, he⟩ := Option.map_eq_some_iff.mp hx
    obtain rfl : v = .ref p := (by simpa [Outcome.value] using he : _ ∧ _).1
    exact .var idx cd.1 rfl hc hlen hr (by simpa [State.tick] using hv)
  | .atom (.lit ..) | .atom .unit | .read (.field ..) | .read (.index ..) | .read (.deref ..) |
    .bin .. | .checked .. | .un .. | .borrow2 .. | .len .. | .mk .. | .ctor .. | .call .. |
    .letIn .. | .assign .. | .seq .. | .ite .. | .matchEnum .. | .switch .. | .loop .. | .brk |
    .cont | .ret .. => cases hl

/-- Two runs of a fixed-length `refBound` expression satisfy `LensPushOk` for pushing the bound
reference cell. -/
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
    cases refBound_ref_source rel.1.holds₁.length href hfb ev₁ with
    | direct _ hb₁ hlt₁ hsel₁ _ =>
      cases refBound_ref_source rel.1.holds₂.length href hfb ev₂ with
      | direct _ hb₂ hlt₂ hsel₂
        _ =>
        have hroot : env.cells.length - 1 - p₁.root = env.cells.length - 1 - p₂.root :=
          Place.var.inj (Exp.borrow.inj (hb₁.symm.trans hb₂)).2
        cases p₁
        cases p₂
        dsimp only at hlt₁ hlt₂ hsel₁ hsel₂ hroot
        subst hsel₁ hsel₂
        congr 1
        omega
      | var _ _ hv₂ _ _ hr _ => simp [hb₁, refBoundVarIdx] at hv₂
    | var idx₁ c₁ hv₁ hc₁ hfl₁ hr₁ hw₁' =>
      cases refBound_ref_source rel.1.holds₂.length href hfb ev₂ with
      | direct _ hb₂ _ _ _ => simp [hb₂, refBoundVarIdx] at hv₁
      | var idx₂ c₂ hv₂ hc₂ _ _
        hw₂' =>
        obtain rfl : idx₁ = idx₂ := Option.some.inj (hv₁.symm.trans hv₂)
        obtain rfl : c₁ = c₂ := Option.some.inj (hc₁.symm.trans hc₂)
        exact rel.2.refLen idx₁ c₁ p₁ p₂ hc₁ hfl₁ hr₁ hw₁' hw₂'
  · intro hfb _ p gor
    rcases gor with hw | hw
    all_goals
      dsimp only at hw
      first
      | rw [hw] at ev₁
      | rw [hw] at ev₂
      first
      |
        (cases refBound_ref_source rel.1.holds₁.length href hfb ev₁ with
          | direct _ _ hlt hsel hfl => exact ⟨hlt, hsel, hfl⟩
          | var idx c _ hc hfl hr hv => exact rel.2.refTarget idx c p hc hfl hr (.inl hv))
      |
        (cases refBound_ref_source rel.1.holds₂.length href hfb ev₂ with
          | direct _ _ hlt hsel hfl => exact ⟨hlt, hsel, hfl⟩
          | var idx c _ hc hfl hr hv => exact rel.2.refTarget idx c p hc hfl hr (.inr hv))

/-- Evaluating a `let` body and popping its cell preserves aggregate lengths. -/
private theorem letIn_agg_body {ctx : Ctx} {ty : Ty} {bound body : Exp} {st : State} :
    ∀ {x r : Outcome} {v : Val},
      VisitsTyped ctx (visits ctx (.letIn ty bound body) st) →
        bound.eval ctx st.tick = some x →
        x.signal = .normal v →
        (body.eval ctx (x.state.push v)).map Outcome.pop = some r → AggLenKept x.state r.state := by
  intro x r v vis hx sx kr
  obtain ⟨r', ev, rfl⟩ := Option.map_eq_some_iff.mp kr
  exact (visits_agg (visits_letBody vis hx sx) ev).of_pop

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

/-- Two related evaluations of a `refBound`-accepted expression satisfy `RelPushOk` for pushing
the bound reference or slice cell onto plain `Rel`. -/
public theorem Rel.refBound_pushOk {env : RelEnv} {sp : Pair State} {ctxs : Pair Ctx}
    {vp : Pair Val} (rel : Rel env sp.left sp.right) :
    ∀ {width : Width} {bound : Exp} {cell : Cell} {direct : Option (Nat × List Nat)},
      RefBoundEval env sp sp.tick ctxs vp width bound cell direct →
        RelPushOk env.cells ⟨cell, vp.left, vp.right⟩ := by
  intro width bound cell direct ev
  obtain ⟨_, hw₁', top₁⟩ :=
    refBound_run (s := ⟨env.cells, bound, cell, direct, ctxs.left, sp.left, _⟩) ev.refOk rel.holds₁
      ev.ev₁
  obtain ⟨_, hw₂', top₂⟩ :=
    refBound_run (s := ⟨env.cells, bound, cell, direct, ctxs.right, sp.right, _⟩) ev.refOk
      rel.holds₂ ev.ev₂
  simp only [Outcome.value, Outcome.mk.injEq, Signal.normal.injEq] at hw₁' hw₂'
  rw [← hw₁'.1] at top₁
  rw [← hw₂'.1] at top₂
  exact
    ⟨top₁, top₂, fun _ nas => by
      have h' := rel.refBound_eq_view (sp := sp) (ctxs := ctxs) ev.width₁ ev.width₂ ev.refOk nas
      rw [ev.ev₁, ev.ev₂] at h'
      simpa [Outcome.value] using h', fun nr => absurd (refBound_ref ev.refOk) (by simpa using nr),
      rel.refBound_sliceLen ev⟩

/-- Premises for `letIn_ref_lock`. This is proof-only evidence. -/
private structure LetRefLockOk (lc : LockCtx) (le : LockEnv) (ty : Ty) (bound body : Exp)
    (sp : Pair State) (op : Pair Outcome) (cell : Cell) (direct : Option (Nat × List Nat)) :
    Prop where
  /-- starting stores are related under `RelMode` -/
  rel : RelMode (le.modeEnv lc.scope) sp.left sp.right
  /-- all visits of both runs are well-typed -/
  vis : VisitsPair lc (.letIn ty bound body) sp
  /-- all call sites inside `.letIn` noninterfere -/
  calls : CallsOk lc.scope lc.env lc.width (Lower.callSites (.letIn ty bound body))
  /-- `.letIn` evaluates to `op` across both runs -/
  ev : EvalPair lc (.letIn ty bound body) sp op
  /-- `refBound` accepts `bound` with `(cell, direct)` -/
  refOk : refBound le.cells bound = some (.ok (cell, direct))
  /-- `body` checks under the pushed cell -/
  bodyOk :
    ((le.checkEnv lc.scope false).push cell (refBoundMode le.cells le.mode bound)).check body =
      .ok le.out

/-- Reference-binding branch of `letIn_lock`. -/
private theorem letIn_ref_lock {lc : LockCtx} {le : LockEnv} {ty : Ty} {bound body : Exp}
    (okBody : LockOk lc body) :
    ∀ {sp : Pair State} {op : Pair Outcome} {cell : Cell} {direct : Option (Nat × List Nat)},
      LetRefLockOk lc le ty bound body sp op cell direct → LockMode lc.scope le op := by
  intro sp op cell direct p
  obtain ⟨x₁, hx₁, ev₁⟩ := eval_then p.ev.1
  obtain ⟨x₂, hx₂, ev₂⟩ := eval_then p.ev.2
  obtain ⟨w₁, hw₁, -⟩ :=
    refBound_run (s := ⟨le.cells, bound, cell, direct, lc.ctx₁, sp.left.tick, x₁⟩) p.refOk
      p.rel.rel.holds₁.tick hx₁
  obtain ⟨w₂, hw₂, -⟩ :=
    refBound_run (s := ⟨le.cells, bound, cell, direct, lc.ctx₂, sp.right.tick, x₂⟩) p.refOk
      p.rel.rel.holds₂.tick hx₂
  dsimp only at hw₁ hw₂
  subst hw₁ hw₂
  rcases ev₁ with ⟨_, s₁, k₁⟩ | ⟨e₁, -⟩
  · rcases ev₂ with ⟨_, s₂, k₂⟩ | ⟨e₂, -⟩
    · cases s₁
      cases s₂
      obtain ⟨r₁', ey₁, hr₁⟩ := Option.map_eq_some_iff.mp k₁
      obtain ⟨r₂', ey₂, hr₂⟩ := Option.map_eq_some_iff.mp k₂
      have pushRel :=
        p.rel.tick.tick.push (sp := sp.tick.tick)
          (p.rel.rel.tick.refBound_pushOk (sp := sp.tick) (ctxs := ⟨lc.ctx₁, lc.ctx₂⟩) (vp :=
            ⟨w₁, w₂⟩) ⟨rfl, rfl, p.refOk, hx₁, hx₂⟩)
          (b := refBoundMode le.cells le.mode bound) fun lens hm => by
          dsimp only [refBoundMode]
          rw [show le.mode = some lens from hm]
          exact
            refBound_lensPushOk (ctxs := ⟨lc.ctx₁, lc.ctx₂⟩) (sp := sp) (sp' := sp.tick.tick) (vp :=
              ⟨w₁, w₂⟩) (p.rel.toLens hm) p.refOk hx₁ hx₂
      rcases op with ⟨r₁, r₂⟩
      dsimp only at hr₁ hr₂
      rw [← hr₁, ← hr₂]
      exact
        (okBody (le.push cell (refBoundMode le.cells le.mode bound)) (sp.tick.tick.push ⟨w₁, w₂⟩)
            ⟨r₁', r₂'⟩ p.bodyOk pushRel
            ⟨visits_letBody p.vis.1 hx₁ rfl, visits_letBody p.vis.2 hx₂ rfl⟩
            (fun sym sig m => p.calls sym sig (List.mem_append_right _ m)) ⟨ey₁, ey₂⟩).pop
    · simp [Outcome.value, Signal.early] at e₂
  · simp [Outcome.value, Signal.early] at e₁

/-- Premises for `letIn_val_conf`. This is proof-only evidence. -/
private structure LetValConfOk (lc : LockCtx) (le : LockEnv) (ty : Ty) (bound body : Exp)
    (b o : Out) (t : LabelTree) (oracle : Oracle) (st : State) (x r : Outcome) (v : Val) :
    Prop where
  /-- value-binding `letIn` check evidence -/
  valOk : LetInValOk (le.checkEnv lc.scope false) ty bound body le.out b o t
  /-- the initializer may exit early -/
  bExit : b.exit = true
  /-- the post-initializer store satisfies `Holds` -/
  holds : Holds le.cells x.state
  /-- the initializer signal holds no reference -/
  free : x.signal.free = true
  /-- all visits of the run are well-typed -/
  vis :
    VisitsTyped ⟨lc.width, lc.env oracle, oracle⟩
      (visits ⟨lc.width, lc.env oracle, oracle⟩ (.letIn ty bound body) st)
  /-- `bound` evaluates to `x` -/
  evBound : bound.eval ⟨lc.width, lc.env oracle, oracle⟩ st.tick = some x
  /-- `x` ended normally with `v` -/
  sigEq : x.signal = .normal v
  /-- `body` evaluates and pops to `r` -/
  evBody : (body.eval ⟨lc.width, lc.env oracle, oracle⟩ (x.state.push v)).map Outcome.pop = some r

/-- Confined continuation step of a value-binding `let` when the initializer may exit under a
secret program counter. -/
private theorem letIn_val_conf {lc : LockCtx} {le : LockEnv} {ty : Ty} {bound body : Exp}
    (envOk : EnvLabelled lc.scope.labels lc.env) :
    ∀ {b o : Out} {t : LabelTree} {oracle : Oracle} {st : State} {x r : Outcome} {v : Val},
      LetValConfOk lc le ty bound body b o t oracle st x r v →
        ConfStep le.cells x.state r.state := by
  intro b o t oracle st x r v p
  obtain ⟨r', ev, hr⟩ := Option.map_eq_some_iff.mp p.evBody
  have hb := p.valOk.bodyOk
  simp only [CheckEnv.raise, p.bExit, Bool.false_or] at hb
  have hpush : Holds (⟨t, false⟩ :: le.cells) (x.state.push v) :=
    p.holds.push (c := ⟨t, false⟩) ⟨fun _ => by simpa [p.sigEq, Signal.free] using p.free, nofun⟩
  have ran :=
    runMode (env := lc.env) (s :=
      ⟨lc.width, oracle, (le.checkEnv lc.scope true).push ⟨t, false⟩ ty.isArr, body, o,
        x.state.push v, r'⟩)
      envOk hb hpush ev
  have popped := ran.pop (re := ⟨le.cells, true, o⟩)
  have agg := letIn_agg_body p.vis p.evBound p.sigEq p.evBody
  rw [← hr]
  exact
    ⟨popped.keeps rfl, popped.holds, by
      rw [hr]
      exact agg⟩

/-- Premises for `letIn_val_both_quiet`. This is proof-only evidence. -/
private structure LetValQuietOk (lc : LockCtx) (le : LockEnv) (ty : Ty) (bound body : Exp)
    (sp : Pair State) (xp op : Pair Outcome) (vp : Pair Val) (b o : Out) (t : LabelTree) :
    Prop where
  /-- all visits of both runs are well-typed -/
  vis : VisitsPair lc (.letIn ty bound body) sp
  /-- all call sites inside `.letIn` noninterfere -/
  calls : CallsOk lc.scope lc.env lc.width (Lower.callSites (.letIn ty bound body))
  /-- `bound` evaluates to `xp` across both runs -/
  evBound : EvalPair lc bound sp.tick xp
  /-- value-binding `letIn` check evidence -/
  valOk : LetInValOk (le.checkEnv lc.scope false) ty bound body le.out b o t
  /-- the initializer does not exit early -/
  quiet : b.exit = false
  /-- the initializer locks at `b` -/
  first : LockMode lc.scope (le.withOut b) xp
  /-- both initializer signals hold no reference -/
  frees : xp.left.signal.free = true ∧ xp.right.signal.free = true
  /-- both initializers end normally with `vp` -/
  sigs : xp.left.signal = .normal vp.left ∧ xp.right.signal = .normal vp.right
  /-- both bodies evaluate and pop to `op` -/
  evBody :
    (body.eval lc.ctx₁ (xp.left.state.push vp.left)).map Outcome.pop = some op.left ∧
      (body.eval lc.ctx₂ (xp.right.state.push vp.right)).map Outcome.pop = some op.right

/-- Both-normal continuation of a value-binding `let` when the initializer never exits early. -/
private theorem letIn_val_both_quiet {lc : LockCtx} {le : LockEnv} {ty : Ty} {bound body : Exp}
    (okBody : LockOk lc body) :
    ∀ {sp : Pair State} {xp op : Pair Outcome} {vp : Pair Val} {b o : Out} {t : LabelTree},
      LetValQuietOk lc le ty bound body sp xp op vp b o t → LockMode lc.scope le op := by
  intro sp xp op vp b o t p
  rw [le.eq_withOut p.valOk.outEq, p.quiet]
  obtain ⟨r₁', ey₁, hr₁⟩ := Option.map_eq_some_iff.mp p.evBody.1
  obtain ⟨r₂', ey₂, hr₂⟩ := Option.map_eq_some_iff.mp p.evBody.2
  have same : ValAgree t vp.left vp.right := by
    have h' := p.first.agree p.quiet
    rw [p.sigs.1, p.sigs.2] at h'
    exact p.valOk.raised vp.left vp.right h'
  have hb := p.valOk.bodyOk
  simp only [CheckEnv.raise, p.quiet, Bool.or_false] at hb
  have hArr :
    ty.isArr = true →
      ∀ es₁ es₂, vp.left = .agg es₁ → vp.right = .agg es₂ → es₁.length = es₂.length := by
    cases ty <;> simp [Ty.isArr]
    exact fun es₁ es₂ hv₁ hv₂ =>
      (letIn_arr_len (visits_root p.vis.1) p.evBound.1 (by simpa [hv₁] using p.sigs.1)).trans
        (letIn_arr_len (visits_root p.vis.2) p.evBound.2 (by simpa [hv₂] using p.sigs.2)).symm
  have lk :=
    (okBody ((le.withOut o).push ⟨t, false⟩ ty.isArr) (xp.states.push vp) ⟨r₁', r₂'⟩ hb
          (p.first.rel.push_free (tree := t) (fixedLen := ty.isArr) (vp := vp)
            (by simpa [p.sigs.1, Signal.free] using p.frees.1)
            (by simpa [p.sigs.2, Signal.free] using p.frees.2) same fun _ => hArr)
          ⟨visits_letBody p.vis.1 p.evBound.1 p.sigs.1, visits_letBody p.vis.2 p.evBound.2 p.sigs.2⟩
          (fun sym sig m => p.calls sym sig (List.mem_append_right _ m)) ⟨ey₁, ey₂⟩).pop.mono_at
      (val := o.tree) (exit := false || o.exit) (fun e => (Bool.or_eq_false_iff.mp e).2)
      fun _ _ _ h => h
  cases op
  simp only at hr₁ hr₂
  rw [← hr₁, ← hr₂]
  exact lk

/-- Premises for `letIn_val_lock`. This is proof-only evidence. -/
private structure LetValLockOk (lc : LockCtx) (le : LockEnv) (ty : Ty) (bound body : Exp)
    (sp : Pair State) (op : Pair Outcome) (b o : Out) (t : LabelTree) : Prop where
  /-- starting stores are related under `RelMode` -/
  rel : RelMode (le.modeEnv lc.scope) sp.left sp.right
  /-- all visits of both runs are well-typed -/
  vis : VisitsPair lc (.letIn ty bound body) sp
  /-- all call sites inside `.letIn` noninterfere -/
  calls : CallsOk lc.scope lc.env lc.width (Lower.callSites (.letIn ty bound body))
  /-- `.letIn` evaluates to `op` across both runs -/
  ev : EvalPair lc (.letIn ty bound body) sp op
  /-- value-binding `letIn` check evidence -/
  valOk : LetInValOk (le.checkEnv lc.scope false) ty bound body le.out b o t

/-- Value-binding branch of `letIn_lock`. -/
private theorem letIn_val_lock {lc : LockCtx} {bound body : Exp}
    (envOk : EnvLabelled lc.scope.labels lc.env) (okBound : LockOk lc bound)
    (okBody : LockOk lc body) :
    ∀ {le : LockEnv} {ty : Ty} {sp : Pair State} {op : Pair Outcome} {b o : Out} {t : LabelTree},
      LetValLockOk lc le ty bound body sp op b o t → LockMode lc.scope le op := by
  intro le ty sp op b o t p
  obtain ⟨x₁, hx₁, ev₁⟩ := eval_then p.ev.1
  obtain ⟨x₂, hx₂, ev₂⟩ := eval_then p.ev.2
  have first :=
    okBound (le.withOut b) sp.tick ⟨x₁, x₂⟩ p.valOk.boundOk p.rel.tick
      ⟨fun _ m => p.vis.1 _ (.tail _ (List.mem_append_left _ m)), fun _ m =>
        p.vis.2 _ (.tail _ (List.mem_append_left _ m))⟩
      (fun sym sig m => p.calls sym sig (List.mem_append_left _ m)) ⟨hx₁, hx₂⟩
  have free₁ :=
    (runMode (env := lc.env) (s :=
        ⟨lc.width, lc.oracle₁, le.checkEnv lc.scope false, bound, b, sp.left.tick, x₁⟩) envOk
        p.valOk.boundOk p.rel.rel.holds₁.tick hx₁).free
  have free₂ :=
    (runMode (env := lc.env) (s :=
        ⟨lc.width, lc.oracle₂, le.checkEnv lc.scope false, bound, b, sp.right.tick, x₂⟩) envOk
        p.valOk.boundOk p.rel.rel.holds₂.tick hx₂).free
  refine
    lock_then (xp := ⟨x₁, x₂⟩) (kp :=
      ⟨fun v st => (body.eval lc.ctx₁ (st.push v)).map Outcome.pop, fun v st =>
        (body.eval lc.ctx₂ (st.push v)).map Outcome.pop⟩)
      first
      ⟨fun e => by
        rw [p.valOk.outEq] at e
        exact (Bool.or_eq_false_iff.mp e).1, fun vp s₁ s₂ k₁ k₂ => ?_, fun be _ s k =>
        letIn_val_conf envOk ⟨p.valOk, be, first.rel.rel.holds₁, free₁, p.vis.1, hx₁, s, k⟩,
        fun be _ s k =>
        letIn_val_conf envOk ⟨p.valOk, be, first.rel.rel.holds₂, free₂, p.vis.2, hx₂, s, k⟩, ev₁,
        ev₂⟩
  cases be : b.exit
  · exact
      letIn_val_both_quiet (xp := ⟨x₁, x₂⟩) (vp := vp) okBody
        ⟨p.vis, p.calls, ⟨hx₁, hx₂⟩, p.valOk, be, first, ⟨free₁, free₂⟩, ⟨s₁, s₂⟩, ⟨k₁, k₂⟩⟩
  · rw [le.eq_withOut p.valOk.outEq, be]
    exact
      lock_keeps (le := le.withOut (.at false o.tree (true || o.exit))) (sp := ⟨x₁.state, x₂.state⟩)
        first.rel
        (letIn_val_conf (le := le) envOk
          ⟨p.valOk, be, first.rel.rel.holds₁, free₁, p.vis.1, hx₁, s₁, k₁⟩)
        (letIn_val_conf (le := le) envOk
          ⟨p.valOk, be, first.rel.rel.holds₂, free₂, p.vis.2, hx₂, s₂, k₂⟩)
        (by simp [Out.at])

/-- Let bindings `.letIn ty bound body` lock. -/
private theorem letIn_lock {lc : LockCtx} (envOk : EnvLabelled lc.scope.labels lc.env) {ty : Ty}
    {bound body : Exp} (okBound : LockOk lc bound) (okBody : LockOk lc body) :
    LockOk lc (.letIn ty bound body) := by
  intro le sp op h rel vis calls ev
  cases checkMode_letIn h with
  | byRef cell direct refOk bodyOk =>
    exact letIn_ref_lock okBody ⟨rel, vis, calls, ev, refOk, bodyOk⟩
  | byVal b o t val => exact letIn_val_lock envOk okBound okBody ⟨rel, vis, calls, ev, val⟩

/-! ## Terms that branch -/

/-- Premises for the branching lockstep combinator `lock_branch`. This is proof-only evidence. -/
private structure LockBranchOk (lc : LockCtx) (le : LockEnv) (e : Exp) (sp : Pair State)
    (op : Pair Outcome) (secret : Bool) : Prop where
  /-- starting stores are related under `RelMode` -/
  rel : RelMode (le.modeEnv lc.scope) sp.left sp.right
  /-- all visits of both runs are well-typed -/
  vis : VisitsPair lc e sp
  /-- `e` evaluates to `op` across both runs -/
  ev : EvalPair lc e sp op
  /-- when the discriminant is public, `e` locks directly -/
  onPublic : secret = false → LockMode lc.scope le op
  /-- when the discriminant is secret, `e` re-checks under `pc = true` with the same exit flag -/
  onSecretCheck :
    secret = true → ∃ out', (le.checkEnv lc.scope true).check e = .ok out' ∧ out'.exit = le.out.exit
  /-- when the discriminant is secret and the outcome is quiet, normal values agree -/
  onSecretVal :
    secret = true →
      le.out.exit = false →
      ∀ vp : Pair Val,
        op.left.signal = .normal vp.left →
          op.right.signal = .normal vp.right → ValAgree le.out.tree vp.left vp.right

/-- A branching expression satisfies `LockMode` when its public case locks directly and its secret
case re-checks under a secret program counter so both runs are confined. -/
private theorem lock_branch {lc : LockCtx} {le : LockEnv} {e : Exp}
    (envOk : EnvLabelled lc.scope.labels lc.env) :
    ∀ {sp : Pair State} {op : Pair Outcome} {secret : Bool},
      LockBranchOk lc le e sp op secret → LockMode lc.scope le op := by
  intro sp op secret p
  cases hsec : secret with
  | false => exact p.onPublic hsec
  | true =>
    obtain ⟨out', hchk, hexit⟩ := p.onSecretCheck hsec
    have mkRan {o st r} (hh : Holds le.cells st)
      (he : e.eval ⟨lc.width, lc.env o, o⟩ st = some r) :=
      (runMode (env := lc.env) (s := ⟨lc.width, o, le.checkEnv lc.scope true, e, out', st, r⟩) envOk
            hchk hh he).sub
        (outer := ⟨le.cells, true, le.out⟩) rfl (fun _ => Keeps.refl _ _) id fun _ x =>
        hexit.symm.trans x
    have ran₁ := mkRan p.rel.rel.holds₁ p.ev.1
    have ran₂ := mkRan p.rel.rel.holds₂ p.ev.2
    refine
      ⟨p.rel.confined (sp := sp) (sp' := op.states)
          ⟨ran₁.keeps rfl, ran₁.holds, visits_agg p.vis.1 p.ev.1⟩
          ⟨ran₂.keeps rfl, ran₂.holds, visits_agg p.vis.2 p.ev.2⟩,
        fun he => ?_⟩
    obtain ⟨v₁, h₁⟩ := ran₁.normal rfl he
    obtain ⟨v₂, h₂⟩ := ran₂.normal rfl he
    rw [h₁, h₂]
    exact p.onSecretVal hsec he ⟨v₁, v₂⟩ h₁ h₂

/-- Any two values agree at an outcome whose tree is raised by `secret = true`. -/
private theorem valAgree_of_raised_secret {tree : LabelTree} {secret exit : Bool}
    (hsec : secret = true) (v₁ v₂ : Val) :
    ValAgree (Out.at false (tree.raise secret) exit).tree v₁ v₂ :=
  ValAgree.of_allSecret (LabelTree.allSecret_raise_tree _ _ (LabelTree.allSecret_raise _ hsec))

/-- Conditional expressions `.ite c t f` lock. -/
private theorem ite_lock {lc : LockCtx} (envOk : EnvLabelled lc.scope.labels lc.env) {c : Atom}
    {t f : Exp} (okThen : LockOk lc t) (okElse : LockOk lc f) : LockOk lc (.ite c t f) := by
  intro le sp op h rel vis calls ev
  obtain ⟨lc', outs, icOk⟩ := checkMode_ite h
  rw [le.eq_withOut icOk.outEq]
  refine
    lock_branch (le := le.withOut _) (secret := lc'.isSecret) envOk
      ⟨rel, vis, ev, fun hsec => ?_, fun hsec => ?_, fun hsec _ vp _ _ =>
        valAgree_of_raised_secret hsec vp.left vp.right⟩
  · obtain ⟨ev₁, ev₂⟩ := ev
    simp only [Exp.eval] at ev₁ ev₂
    have sc := rel.rel.atom_scalar (q := ⟨lc.width, c, lc'⟩) (ty := .bool) ⟨icOk.condOk, hsec⟩
    rw [sc] at ev₁
    split at ev₂ <;> try cases ev₂
    · rename_i hv
      simp only [hv] at ev₁
      rw [hsec, LabelTree.raise_false]
      exact
        (okThen (le.withOut outs.left) sp.tick op
            (by simpa [CheckEnv.raise, hsec] using icOk.thenOk) rel.tick
            ⟨fun _ m => vis.1 _ (by simpa [visits, sc, hv] using Or.inr m), fun _ m =>
              vis.2 _ (by simpa [visits, hv] using Or.inr m)⟩
            (fun _ _ m => calls _ _ (List.mem_append_left _ m)) ⟨ev₁, ev₂⟩).join_left
    · rename_i hv
      simp only [hv] at ev₁
      rw [hsec, LabelTree.raise_false]
      exact
        (okElse (le.withOut outs.right) sp.tick op
            (by simpa [CheckEnv.raise, hsec] using icOk.elseOk) rel.tick
            ⟨fun _ m => vis.1 _ (by simpa [visits, sc, hv] using Or.inr m), fun _ m =>
              vis.2 _ (by simpa [visits, hv] using Or.inr m)⟩
            (fun _ _ m => calls _ _ (List.mem_append_right _ m)) ⟨ev₁, ev₂⟩).join_right
  · refine
      ⟨.at true ((outs.left.tree.join outs.right.tree).raise true)
          (outs.left.exit || outs.right.exit),
        ?_, rfl⟩
    simp [CheckEnv.check, checkMode, checkIteWith, icOk.condOk, hsec,
      show checkMode lc.scope le.cells le.mode true t = .ok outs.left by
          simpa [CheckEnv.check, CheckEnv.raise, hsec] using icOk.thenOk,
      show checkMode lc.scope le.cells le.mode true f = .ok outs.right by
          simpa [CheckEnv.check, CheckEnv.raise, hsec] using icOk.elseOk,
      bind, Except.bind, pure, Except.pure]

/-- Switch expressions `.switch a cases arms dflt` lock. -/
private theorem switch_lock {lc : LockCtx} (envOk : EnvLabelled lc.scope.labels lc.env)
    {sw : TypeSound.SwitchExpr} (okArms : ArmsLockOk lc sw.arms) (okDflt : LockOk lc sw.dflt) :
    LockOk lc (.switch sw.head.scrut sw.head.cases sw.arms sw.dflt) := by
  intro le sp op h rel vis calls ev
  obtain ⟨la, outs, scOk⟩ := checkMode_switch (hd := sw.head) h
  rw [le.eq_withOut scOk.outEq]
  refine
    lock_branch (le := le.withOut _) (secret := la.isSecret) envOk
      ⟨rel, vis, ev, fun hsec => ?_, fun hsec => ?_, fun hsec _ vp _ _ =>
        valAgree_of_raised_secret hsec vp.left vp.right⟩
  · obtain ⟨ev₁, ev₂⟩ := ev
    simp only [Exp.eval] at ev₁ ev₂
    have sn := rel.rel.atom_nat (q := ⟨lc.width, sw.head.scrut, la⟩) ⟨scOk.scrutOk, hsec⟩
    rw [sn] at ev₁
    split at ev₂ <;> try cases ev₂
    rename_i n hn
    simp only [hn] at ev₁
    split at ev₂
    · rename_i k hk
      simp only [hk] at ev₁
      rw [hsec, LabelTree.raise_false]
      exact
        (okArms (le.withOut outs.left) k sp.tick op
            (by simpa [CheckEnv.raise, hsec] using scOk.armsOk) rel.tick
            (fun _ m => vis.1 _ (by simpa [visits, sn, hn, hk] using Or.inr m))
            (fun _ m => vis.2 _ (by simpa [visits, hn, hk] using Or.inr m))
            (fun _ _ m => calls _ _ (List.mem_append_left _ m)) ev₁ ev₂).join_left
    · rename_i hk
      simp only [hk] at ev₁
      rw [hsec, LabelTree.raise_false]
      exact
        (okDflt (le.withOut outs.right) sp.tick op
            (by simpa [CheckEnv.raise, hsec] using scOk.dfltOk) rel.tick
            ⟨fun _ m => vis.1 _ (by simpa [visits, sn, hn, hk] using Or.inr m), fun _ m =>
              vis.2 _ (by simpa [visits, hn, hk] using Or.inr m)⟩
            (fun _ _ m => calls _ _ (List.mem_append_right _ m)) ⟨ev₁, ev₂⟩).join_right
  · refine
      ⟨.at true ((outs.left.tree.join outs.right.tree).raise true)
          (outs.left.exit || outs.right.exit),
        ?_, rfl⟩
    simp [CheckEnv.check, checkMode, checkSwitchWith, scOk.scrutOk, hsec,
      show checkArmsMode lc.scope le.cells le.mode true sw.arms = .ok outs.left by
          simpa [CheckEnv.checkArms, CheckEnv.raise, hsec] using scOk.armsOk,
      show checkMode lc.scope le.cells le.mode true sw.dflt = .ok outs.right by
          simpa [CheckEnv.check, CheckEnv.raise, hsec] using scOk.dfltOk,
      bind, Except.bind, pure, Except.pure]

/-- Enum pattern matches `.matchEnum p arms` lock. -/
private theorem matchEnum_lock {lc : LockCtx} (envOk : EnvLabelled lc.scope.labels lc.env)
    {p : Place} {arms : ExpList} (okArms : ArmsLockOk lc arms) : LockOk lc (.matchEnum p arms) := by
  intro le sp op h rel vis calls ev
  obtain ⟨l, oa, mcOk⟩ := checkMode_matchEnum h
  rw [le.eq_withOut mcOk.outEq]
  refine
    lock_branch (le := le.withOut _) (secret := l.tree.isSecret || l.index) envOk
      ⟨rel, vis, ev, fun inner => ?_, fun inner => ?_, fun inner _ vp _ _ =>
        valAgree_of_raised_secret (by simpa [Bool.false_or] using inner) vp.left vp.right⟩
  · obtain ⟨e1, e2⟩ := Bool.or_eq_false_iff.mp inner
    obtain ⟨ev₁, ev₂⟩ := ev
    simp only [Exp.eval] at ev₁ ev₂
    have hr :=
      rel.rel.resolve_eq (pc := ⟨lc.width, p, l⟩)
        ⟨mcOk.scrutOk, LabelTree.not_allSecret_of_not_isSecret e1, e2⟩
    rw [hr] at ev₁
    split at ev₂ <;> try cases ev₂
    rename_i path hp
    simp only [hp] at ev₁
    have hp₁ : p.resolve lc.width sp.left = some path := hr.trans hp
    have hget := rel.rel.lies (q := ⟨lc.width, p, l, path⟩) ⟨mcOk.scrutOk, hp₁⟩ e1
    rw [hget] at ev₁
    split at ev₂ <;> try cases ev₂
    rename_i tag payload got
    simp only [got] at ev₁
    rcases op with ⟨r₁, r₂⟩
    obtain ⟨r₁', ey₁, rfl⟩ := Option.map_eq_some_iff.mp ev₁
    obtain ⟨r₂', ey₂, rfl⟩ := Option.map_eq_some_iff.mp ev₂
    have free : refFree payload = true := by
      simpa [pointsBelow] using
        rel.rel.holds₂.get_free (pr := ⟨path, l.tree, .enum tag payload⟩)
          (rel.rel.holds₂.resolve (q := ⟨lc.width, p, l, path⟩) ⟨mcOk.scrutOk, hp⟩) got
    have pushRel :=
      rel.tick.push_free (tree := .leaf false) (fixedLen := false) (vp := ⟨payload, payload⟩) free
        free (ValAgree.refl _ _) fun _ _ es₁ _ h1 h2 => by
        cases h1
        cases h2
        rfl
    exact
      (okArms ((le.withOut oa).push ⟨.leaf false, false⟩ false) tag
            (sp.tick.push ⟨payload, payload⟩) ⟨r₁', r₂'⟩
            (by simpa [CheckEnv.enter, Bool.false_or, e1, e2] using mcOk.armsOk) pushRel
            (fun _ m => vis.1 _ (by simpa [visits, hp₁, hget, got] using Or.inr m))
            (fun _ m => vis.2 _ (by simpa [visits, hp, got] using Or.inr m)) calls ey₁
            ey₂).pop.mono_at
        id fun _ _ _ hv => by simpa [e1, e2, LabelTree.raise_false] using hv
  · refine ⟨.at true (oa.tree.raise true) oa.exit, ?_, rfl⟩
    simp [CheckEnv.check, checkMode, checkMatchEnumWith, mcOk.scrutOk, Bool.true_or, unbind, bind,
      Except.bind, pure, Except.pure,
      show
          checkArmsMode lc.scope (⟨.leaf true, false⟩ :: le.cells) (pushMode le.mode false) true
              arms =
            .ok oa
          by simpa [CheckEnv.checkArms, CheckEnv.enter, Bool.false_or, inner] using mcOk.armsOk]

/-- Cons of an arm list locks when both the head arm and the tail lock. -/
private theorem cons_lock {lc : LockCtx} {e : Exp} {es : ExpList} (okArm : LockOk lc e)
    (okRest : ArmsLockOk lc es) : ArmsLockOk lc (.cons e es) := by
  intro le k sp op h rel vis₁ vis₂ calls ev₁ ev₂
  obtain ⟨o, os, ccOk⟩ := checkArmsMode_cons h
  rw [le.eq_withOut ccOk.outEq]
  cases k with
  | zero =>
    exact
      (okArm (le.withOut o) sp op ccOk.headOk rel ⟨vis₁, vis₂⟩
            (fun s g m => calls s g (List.mem_append_left _ m)) ⟨ev₁, ev₂⟩).mono
        (fun e => (Bool.or_eq_false_iff.mp e).1)
        (fun _ _ _ hv => ValAgree.mono (LabelTree.le_join_left o.tree os.tree) hv)
  | succ k =>
    exact
      (okRest (le.withOut os) k sp op ccOk.tailOk rel vis₁ vis₂
            (fun s g m => calls s g (List.mem_append_right _ m)) ev₁ ev₂).mono
        (fun e => (Bool.or_eq_false_iff.mp e).2)
        (fun _ _ _ hv => ValAgree.mono (LabelTree.le_join_right o.tree os.tree) hv)

/-! ## Loops -/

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

/-- A `.loop` expression finishes normally only with `()`. -/
private theorem loop_unit {ctx : Ctx} {hd : LoopHead} {body : Exp} {st : State} {res : Outcome}
    (ev : (Exp.loop hd.ty hd.lo hd.hi hd.limit body).eval ctx st = some res) :
    ∀ {v : Val}, res.signal = .normal v → v = .unit := by
  intro v sig
  simp only [Exp.eval] at ev
  split at ev <;> try cases ev
  split at ev
  · exact iterate_unit ev sig
  · cases ev

/-- Signals that agree continue or stop a loop together. -/
public theorem Agree.goesOn {scope : Scope} {v : LabelTree} {s₁ s₂ : Signal}
    (h : Agree scope v s₁ s₂) : s₁.goesOn = s₂.goesOn := by
  cases s₁ <;> cases s₂ <;> simp_all [Agree, Signal.goesOn]

/-- Stopping signals that agree at a secret value tree leave the loop agreeing at `.leaf false`. -/
private theorem Agree.leave {scope : Scope} {s₁ s₂ : Signal} (h : Agree scope (.leaf true) s₁ s₂)
    (stop : s₁.goesOn = false) : Agree scope (.leaf false) s₁.leave s₂.leave := by
  cases s₁ <;> cases s₂ <;> simp_all [Agree, Signal.goesOn, Signal.leave]
  exact ValAgree.refl _ _

/-- Single-run iteration visit and step functions for `visitIterate_tail`. This is data. -/
public structure IterFns where
  /-- the visit generator for each iteration -/
  vis : Nat → State → List Visit
  /-- the evaluation step function for each iteration -/
  step : Nat → State → Option Outcome

/-- Iteration counter, store, and step outcome for `visitIterate_tail`. This is data. -/
public structure IterPoint where
  /-- the remaining iteration count after the current step -/
  count : Nat
  /-- the current counter value -/
  counter : Nat
  /-- the store at the start of the current step -/
  st : State
  /-- the outcome of the current step -/
  stepOut : Outcome

/-- Evidence that an iteration step succeeded and continues the loop. This is proof-only
evidence. -/
public structure IterContOk (fns : IterFns) (pt : IterPoint) : Prop where
  /-- the current step evaluates to `pt.stepOut` -/
  stepEq : fns.step pt.counter pt.st = some pt.stepOut
  /-- `pt.stepOut.signal` continues the loop -/
  goesOn : pt.stepOut.signal.goesOn = true

/-- A typed visit list for `visitIterate` restricts to the remaining iterations after one
continuing iteration. -/
public theorem visitIterate_tail {ctx : Ctx} {fns : IterFns} {pt : IterPoint}
    (h : ∀ x ∈ visitIterate fns.vis fns.step (pt.count + 1) pt.counter pt.st, Typed ctx x)
    (ok : IterContOk fns pt) :
    ∀ x ∈ visitIterate fns.vis fns.step pt.count (pt.counter + 1) pt.stepOut.state, Typed ctx x :=
  fun _ mv =>
  h _ <| by
    have hb := ok.stepEq
    have go := ok.goesOn
    cases ho : pt.stepOut with
    | mk sig st' =>
      rw [ho] at hb go
      cases sig <;> simp_all [Signal.goesOn, visitIterate]

/-- Counter, starting stores, and one-step outcomes for a paired loop iteration. This is data. -/
public structure IterStepPair where
  /-- the remaining iteration count after the current step -/
  count : Nat
  /-- the current loop counter value -/
  counter : Nat
  /-- the first run's starting store -/
  st₁ : State
  /-- the second run's starting store -/
  st₂ : State
  /-- the first run's single-step outcome -/
  out₁ : Outcome
  /-- the second run's single-step outcome -/
  out₂ : Outcome

/-- Iteration count, counter, and starting stores for `IterateRelSpec`. This is data. -/
public structure IterRunPair where
  /-- the remaining iteration count -/
  count : Nat
  /-- the current loop counter value -/
  counter : Nat
  /-- the first run's starting store -/
  st₁ : State
  /-- the second run's starting store -/
  st₂ : State

/-- Parametric relational loop-iteration specification for `lock_iterate_rel`. This is a mix of
step functions and proof-only relation fields. -/
public structure IterateRelSpec where
  /-- the first run's iteration step function -/
  step₁ : Nat → State → Option Outcome
  /-- the second run's iteration step function -/
  step₂ : Nat → State → Option Outcome
  /-- the loop-carried invariant on remaining count, counter, and starting stores -/
  inv : IterRunPair → Prop
  /-- the per-step relation produced after one paired iteration -/
  mid : IterStepPair → Prop
  /-- the relational postcondition on run pair and outcomes -/
  post : IterRunPair → Outcome → Outcome → Prop

/-- Per-step state bundled for `IterateRelOk` branches. This is proof-only evidence. -/
public structure IterStepReady (s : IterateRelSpec) (p : IterStepPair) : Prop where
  /-- the loop invariant holds before the step -/
  inv : s.inv ⟨p.count + 1, p.counter, p.st₁, p.st₂⟩
  /-- the per-step relation holds after both steps -/
  mid : s.mid p
  /-- the first run's step evaluates to `p.out₁` -/
  step₁ : s.step₁ p.counter p.st₁ = some p.out₁
  /-- the second run's step evaluates to `p.out₂` -/
  step₂ : s.step₂ p.counter p.st₂ = some p.out₂

/-- Base-case and inductive-step premises for `lock_iterate_rel`. This is proof-only evidence. -/
public structure IterateRelOk (s : IterateRelSpec) : Prop where
  /-- zero iterations establish `s.post` on the unit outcomes -/
  base :
    ∀ counter st₁ st₂,
      s.inv ⟨0, counter, st₁, st₂⟩ →
        s.post ⟨0, counter, st₁, st₂⟩ (.value .unit st₁) (.value .unit st₂)
  /-- one paired iteration establishes `s.mid` -/
  oneStep :
    ∀ p : IterStepPair,
      s.inv ⟨p.count + 1, p.counter, p.st₁, p.st₂⟩ →
        s.step₁ p.counter p.st₁ = some p.out₁ → s.step₂ p.counter p.st₂ = some p.out₂ → s.mid p
  /-- when both runs continue, `s.post` follows from the inductive hypothesis on the tail -/
  bothGo :
    ∀ (p : IterStepPair) (r₁ r₂ : Outcome),
      IterStepReady s p →
        p.out₁.signal.goesOn = true →
        p.out₂.signal.goesOn = true →
        Exp.iterate s.step₁ p.count (p.counter + 1) p.out₁.state = some r₁ →
        Exp.iterate s.step₂ p.count (p.counter + 1) p.out₂.state = some r₂ →
        (s.inv ⟨p.count, p.counter + 1, p.out₁.state, p.out₂.state⟩ →
          s.post ⟨p.count, p.counter + 1, p.out₁.state, p.out₂.state⟩ r₁ r₂) →
        s.post ⟨p.count + 1, p.counter, p.st₁, p.st₂⟩ r₁ r₂
  /-- when only the first run continues, `s.post` holds on the remaining first-run tail -/
  onlyFirst :
    ∀ (p : IterStepPair) (r₁ : Outcome),
      IterStepReady s p →
        p.out₁.signal.goesOn = true →
        p.out₂.signal.goesOn = false →
        Exp.iterate s.step₁ p.count (p.counter + 1) p.out₁.state = some r₁ →
        s.post ⟨p.count + 1, p.counter, p.st₁, p.st₂⟩ r₁ ⟨p.out₂.signal.leave, p.out₂.state⟩
  /-- when only the second run continues, `s.post` holds on the remaining second-run tail -/
  onlySecond :
    ∀ (p : IterStepPair) (r₂ : Outcome),
      IterStepReady s p →
        p.out₁.signal.goesOn = false →
        p.out₂.signal.goesOn = true →
        Exp.iterate s.step₂ p.count (p.counter + 1) p.out₂.state = some r₂ →
        s.post ⟨p.count + 1, p.counter, p.st₁, p.st₂⟩ ⟨p.out₁.signal.leave, p.out₁.state⟩ r₂
  /-- when both runs stop, `s.post` holds on their leaving outcomes -/
  bothStop :
    ∀ p : IterStepPair,
      IterStepReady s p →
        p.out₁.signal.goesOn = false →
        p.out₂.signal.goesOn = false →
        s.post ⟨p.count + 1, p.counter, p.st₁, p.st₂⟩ ⟨p.out₁.signal.leave, p.out₁.state⟩
          ⟨p.out₂.signal.leave, p.out₂.state⟩

/-- Parametric relational induction over two lock-step `Exp.iterate` runs. -/
public theorem lock_iterate_rel {s : IterateRelSpec} (ok : IterateRelOk s) :
    ∀ (count counter : Nat) (st₁ st₂ : State) (r₁ r₂ : Outcome),
      s.inv ⟨count, counter, st₁, st₂⟩ →
        Exp.iterate s.step₁ count counter st₁ = some r₁ →
        Exp.iterate s.step₂ count counter st₂ = some r₂ → s.post ⟨count, counter, st₁, st₂⟩ r₁ r₂
  | 0, counter, st₁, st₂, _, _, inv, ev₁, ev₂ => by
    cases ev₁
    cases ev₂
    exact ok.base counter st₁ st₂ inv
  | count + 1, counter, st₁, st₂, r₁, r₂, inv, ev₁, ev₂ => by
    obtain ⟨y₁, hy₁, e₁⟩ := iterate_succ ev₁
    obtain ⟨y₂, hy₂, e₂⟩ := iterate_succ ev₂
    let pair : IterStepPair := ⟨count, counter, st₁, st₂, y₁, y₂⟩
    have ready : IterStepReady s pair := ⟨inv, ok.oneStep pair inv hy₁ hy₂, hy₁, hy₂⟩
    rcases e₁ with ⟨g₁, it₁⟩ | ⟨g₁, rfl⟩ <;> rcases e₂ with ⟨g₂, it₂⟩ | ⟨g₂, rfl⟩
    · exact
        ok.bothGo pair r₁ r₂ ready g₁ g₂ it₁ it₂ fun inv' =>
          lock_iterate_rel ok count (counter + 1) y₁.state y₂.state r₁ r₂ inv' it₁ it₂
    · exact ok.onlyFirst pair r₁ ready g₁ g₂ it₁
    · exact ok.onlySecond pair r₂ ready g₁ g₂ it₂
    · exact ok.bothStop pair ready g₁ g₂

/-- One loop iteration evaluates `body` with counter `i` pushed and pops the counter cell. -/
private abbrev loopBody (ctx : Ctx) (ty : Scalar) (body : Exp) (i : Nat) (s : State) :
    Option Outcome :=
  (body.eval ctx (s.push (.scalar ty i))).map Outcome.pop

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
          (iterate_agg_len_eq
            (visitIterate_tail (fns :=
              ⟨fun i s => visits ctx body (s.push (.scalar ty i)), loopBody ctx ty body⟩) (pt :=
              ⟨count, counter, st, y⟩) vis ⟨hy, g⟩)
            it)
    · exact one

/-- Premises for `iterate_tail_conf`. This is proof-only evidence. -/
private structure IterTailConfOk (ctx : Ctx) (cells : List Cell) (confOut : Out) (fn : IterFns)
    (pt : IterPoint) (r' : Outcome) : Prop where
  /-- each iteration step is confined under `pc = true` -/
  conf : ∀ i st r, Holds cells st → fn.step i st = some r → Ran ⟨cells, true, confOut⟩ st r
  /-- typed loop iterations preserve aggregate cell lengths -/
  agg :
    ∀ {count counter st r},
      VisitsTyped ctx (visitIterate fn.vis fn.step count counter st) →
        Exp.iterate fn.step count counter st = some r → AggLenKept st r.state
  /-- post-step store satisfies `Holds` -/
  holds : Holds cells pt.stepOut.state
  /-- all visits of the full loop from `pt.st` are well-typed -/
  vis : VisitsTyped ctx (visitIterate fn.vis fn.step (pt.count + 1) pt.counter pt.st)
  /-- the current step succeeded and continues the loop -/
  cont : IterContOk fn pt
  /-- the remaining iterations evaluate to `r'` -/
  iter : Exp.iterate fn.step pt.count (pt.counter + 1) pt.stepOut.state = some r'

/-- Confines the remaining iterations of one loop run after a continuing step. -/
private theorem iterate_tail_conf {ctx : Ctx} {cells : List Cell} {confOut : Out} {fn : IterFns} :
    ∀ {pt : IterPoint} {r' : Outcome},
      IterTailConfOk ctx cells confOut fn pt r' → ConfStep cells pt.stepOut.state r'.state :=
  fun {pt} {r'} p =>
  let ran :=
    iterate_ran (re := ⟨cells, true, confOut⟩) p.conf pt.count (pt.counter + 1) pt.stepOut.state r'
      p.holds p.iter
  ⟨ran.keeps rfl, ran.holds, p.agg (visitIterate_tail p.vis p.cont) p.iter⟩

/-- Loop invariant maintained before each paired iteration of `iterate_lock`. This is proof-only
evidence. -/
private structure IterLockInv (lc : LockCtx) (le : LockEnv) (fns : Pair IterFns)
    (rp : IterRunPair) : Prop where
  /-- starting stores are related under `RelMode` -/
  rel : RelMode (le.modeEnv lc.scope) rp.st₁ rp.st₂
  /-- all remaining first-run visits are well-typed -/
  vis₁ : VisitsTyped lc.ctx₁ (visitIterate fns.left.vis fns.left.step rp.count rp.counter rp.st₁)
  /-- all remaining second-run visits are well-typed -/
  vis₂ : VisitsTyped lc.ctx₂ (visitIterate fns.right.vis fns.right.step rp.count rp.counter rp.st₂)

/-- Mid-step invariant established by one paired iteration of `iterate_lock`. This is proof-only
evidence. -/
private structure IterLockMid (lc : LockCtx) (le : LockEnv) (exit : Bool) (p : IterStepPair) :
    Prop where
  /-- post-step stores remain related under `RelMode` -/
  rel : RelMode (le.modeEnv lc.scope) p.out₁.state p.out₂.state
  /-- when `exit = false`, the step signals agree at a secret value tree -/
  agree : exit = false → Agree lc.scope (.leaf true) p.out₁.signal p.out₂.signal

/-- Premises for `iterate_lock`. This is proof-only evidence. -/
private structure IterLockPremises (lc : LockCtx) (le : LockEnv) (exit : Bool) (confOut : Out)
    (fns : Pair IterFns) (count counter : Nat) (sp : Pair State) (op : Pair Outcome) : Prop where
  /-- one paired iteration preserves `RelMode` and signal agreement when quiet -/
  step :
    ∀ (i : Nat) (sp' : Pair State) (op' : Pair Outcome),
      RelMode (le.modeEnv lc.scope) sp'.left sp'.right →
        VisitsTyped lc.ctx₁ (fns.left.vis i sp'.left) →
        VisitsTyped lc.ctx₂ (fns.right.vis i sp'.right) →
        fns.left.step i sp'.left = some op'.left →
        fns.right.step i sp'.right = some op'.right →
        IterLockMid lc le exit ⟨0, i, sp'.left, sp'.right, op'.left, op'.right⟩
  /-- first-run steps are confined under `pc = true` when `exit = true` -/
  conf₁ :
    exit = true →
      ∀ i st r, Holds le.cells st → fns.left.step i st = some r → Ran ⟨le.cells, true, confOut⟩ st r
  /-- second-run steps are confined under `pc = true` when `exit = true` -/
  conf₂ :
    exit = true →
      ∀ i st r,
        Holds le.cells st → fns.right.step i st = some r → Ran ⟨le.cells, true, confOut⟩ st r
  /-- first-run iterations preserve aggregate lengths -/
  agg₁ :
    ∀ {count counter st r},
      VisitsTyped lc.ctx₁ (visitIterate fns.left.vis fns.left.step count counter st) →
        Exp.iterate fns.left.step count counter st = some r → AggLenKept st r.state
  /-- second-run iterations preserve aggregate lengths -/
  agg₂ :
    ∀ {count counter st r},
      VisitsTyped lc.ctx₂ (visitIterate fns.right.vis fns.right.step count counter st) →
        Exp.iterate fns.right.step count counter st = some r → AggLenKept st r.state
  /-- starting invariant holds -/
  inv : IterLockInv lc le fns ⟨count, counter, sp.left, sp.right⟩
  /-- first loop run evaluates to `op.left` -/
  ev₁ : Exp.iterate fns.left.step count counter sp.left = some op.left
  /-- second loop run evaluates to `op.right` -/
  ev₂ : Exp.iterate fns.right.step count counter sp.right = some op.right

/-- Iterations of two loop bodies that lock, from related stores, lock; an iteration that stops
only one loop leaves the other loop's remaining iterations confined. -/
private theorem iterate_lock {lc : LockCtx} {le : LockEnv} {exit : Bool} {confOut : Out}
    {fns : Pair IterFns} :
    ∀ {count counter : Nat} {sp : Pair State} {op : Pair Outcome},
      IterLockPremises lc le exit confOut fns count counter sp op →
        LockMode lc.scope (le.withOut (.at false (.leaf false) exit)) op := by
  intro count counter sp op pre
  let spec : IterateRelSpec :=
    { step₁ := fns.left.step, step₂ := fns.right.step
      inv := IterLockInv lc le fns
      mid := IterLockMid lc le exit
      post := fun _ o₁ o₂ =>
        LockMode lc.scope (le.withOut (.at false (.leaf false) exit)) ⟨o₁, o₂⟩ }
  refine
    lock_iterate_rel (s := spec)
      ⟨fun _ _ _ inv => ⟨inv.rel, fun _ => ValAgree.refl _ _⟩, fun p inv hy₁ hy₂ =>
        let m :=
          pre.step p.counter ⟨p.st₁, p.st₂⟩ ⟨p.out₁, p.out₂⟩ inv.rel
            (fun _ mv => inv.vis₁ _ (by simp [visitIterate, mv]))
            (fun _ mv => inv.vis₂ _ (by simp [visitIterate, mv])) hy₁ hy₂
        ⟨m.rel, m.agree⟩,
        fun p _ _ rdy g₁ g₂ _ _ ih =>
        ih
          ⟨rdy.mid.rel,
            visitIterate_tail (fns := fns.left) (pt := ⟨p.count, p.counter, p.st₁, p.out₁⟩)
              rdy.inv.vis₁ ⟨rdy.step₁, g₁⟩,
            visitIterate_tail (fns := fns.right) (pt := ⟨p.count, p.counter, p.st₂, p.out₂⟩)
              rdy.inv.vis₂ ⟨rdy.step₂, g₂⟩⟩,
        fun p r₁' rdy g₁ g₂ it₁ => by
        cases xe : exit
        · exact absurd (rdy.mid.agree xe).goesOn (by simp [g₁, g₂])
        · exact
            ⟨rdy.mid.rel.keep₁
                (iterate_tail_conf (pt := ⟨p.count, p.counter, p.st₁, p.out₁⟩)
                  ⟨pre.conf₁ xe, pre.agg₁, rdy.mid.rel.rel.holds₁, rdy.inv.vis₁, ⟨rdy.step₁, g₁⟩,
                    it₁⟩),
              fun e => by simp [Out.at, xe] at e⟩,
        fun p r₂' rdy g₁ g₂ it₂ => by
        cases xe : exit
        · exact absurd (rdy.mid.agree xe).goesOn (by simp [g₁, g₂])
        · exact
            ⟨rdy.mid.rel.keep₂
                (iterate_tail_conf (pt := ⟨p.count, p.counter, p.st₂, p.out₂⟩)
                  ⟨pre.conf₂ xe, pre.agg₂, rdy.mid.rel.rel.holds₂, rdy.inv.vis₂, ⟨rdy.step₂, g₂⟩,
                    it₂⟩),
              fun e => by simp [Out.at, xe] at e⟩,
        fun p rdy g₁ _ => by
        cases xe : exit
        · exact
            ⟨rdy.mid.rel, fun _ => by
              simpa [Out.at, xe, LabelTree.raise_false, Agree] using (rdy.mid.agree xe).leave g₁⟩
        · exact ⟨rdy.mid.rel, fun e => by simp [Out.at, xe] at e⟩⟩
      count counter sp.left sp.right op.left op.right pre.inv pre.ev₁ pre.ev₂

/-- Premises for `loop_public_step`. This is proof-only evidence. -/
private structure LoopStepPremises (lc : LockCtx) (le : LockEnv) (ty : Scalar) (body : Exp)
    (bo : Out) (i : Nat) (sp : Pair State) (op : Pair Outcome) : Prop where
  /-- `body` checks to `bo` with the public loop counter pushed -/
  bodyOk : ((le.checkEnv lc.scope false).push ⟨.leaf false, false⟩ false).check body = .ok bo
  /-- starting stores are related under `RelMode` -/
  rel : RelMode (le.modeEnv lc.scope) sp.left sp.right
  /-- first-run body visits are well-typed -/
  vis₁ : VisitsTyped lc.ctx₁ (visits lc.ctx₁ body (sp.left.push (.scalar ty i)))
  /-- second-run body visits are well-typed -/
  vis₂ : VisitsTyped lc.ctx₂ (visits lc.ctx₂ body (sp.right.push (.scalar ty i)))
  /-- all call sites inside `body` noninterfere -/
  calls : CallsOk lc.scope lc.env lc.width (Lower.callSites body)
  /-- first-run loop body evaluates to `op.left` -/
  ev₁ : loopBody lc.ctx₁ ty body i sp.left = some op.left
  /-- second-run loop body evaluates to `op.right` -/
  ev₂ : loopBody lc.ctx₂ ty body i sp.right = some op.right

/-- One iteration of a loop with public bounds satisfies `LockMode`. -/
private theorem loop_public_step {lc : LockCtx} {le : LockEnv} {ty : Scalar} {body : Exp}
    (okBody : LockOk lc body) :
    ∀ {bo : Out} {i : Nat} {sp : Pair State} {op : Pair Outcome},
      LoopStepPremises lc le ty body bo i sp op → LockMode lc.scope (le.withOut bo) op := by
  intro bo i sp op p
  obtain ⟨r₁', ey₁, hr₁⟩ := Option.map_eq_some_iff.mp p.ev₁
  obtain ⟨r₂', ey₂, hr₂⟩ := Option.map_eq_some_iff.mp p.ev₂
  rcases op with ⟨ro₁, ro₂⟩
  dsimp only at hr₁ hr₂
  rw [← hr₁, ← hr₂]
  exact
    (okBody ((le.withOut bo).push ⟨.leaf false, false⟩ false) (sp.push ⟨.scalar ty i, .scalar ty i⟩)
        ⟨r₁', r₂'⟩ p.bodyOk
        (p.rel.push_free (tree := .leaf false) (fixedLen := false) (vp :=
          ⟨.scalar ty i, .scalar ty i⟩) rfl rfl (ValAgree.refl _ _) fun _ _ es₁ _ h1 _ => by
          cases h1)
        ⟨p.vis₁, p.vis₂⟩ p.calls ⟨ey₁, ey₂⟩).pop

/-- One re-checked loop body step is confined under `pc = true`. -/
private theorem loop_recheck_conf {lc : LockCtx} {le : LockEnv} {ty : Scalar} {body : Exp}
    (envOk : EnvLabelled lc.scope.labels lc.env) :
    ∀ {o' : Out},
      ((le.checkEnv lc.scope false).enter true).check body = .ok o' →
        ∀ {o'' : Oracle} (i : Nat) (s : State) (res : Outcome),
          Holds le.cells s →
            loopBody ⟨lc.width, lc.env o'', o''⟩ ty body i s = some res →
            Ran ⟨le.cells, true, o'⟩ s res := by
  intro o' ho' o'' i s res h k
  obtain ⟨r', ey, rfl⟩ := Option.map_eq_some_iff.mp k
  exact
    (runMode (env := lc.env) (s :=
        ⟨lc.width, o'', (le.checkEnv lc.scope false).enter true, body, o', s.push (.scalar ty i),
          r'⟩)
        envOk ho' (h.push (c := ⟨.leaf true, false⟩) (v := .scalar ty i) ⟨fun _ => rfl, nofun⟩)
        ey).pop

/-- Premises for `loop_public_lock`. This is proof-only evidence. -/
private structure LoopPublicPremises (lc : LockCtx) (le : LockEnv) (hd : LoopHead) (body : Exp)
    (sp : Pair State) (op : Pair Outcome) (bounds : Pair LabelTree) (bo : Out) : Prop where
  /-- starting stores are related under `RelMode` -/
  rel : RelMode (le.modeEnv lc.scope) sp.left sp.right
  /-- all visits of both runs are well-typed -/
  vis : VisitsPair lc (.loop hd.ty hd.lo hd.hi hd.limit body) sp
  /-- all call sites inside `body` noninterfere -/
  calls : CallsOk lc.scope lc.env lc.width (Lower.callSites body)
  /-- `.loop` evaluates to `op` across both runs -/
  ev : EvalPair lc (.loop hd.ty hd.lo hd.hi hd.limit body) sp op
  /-- loop checking evidence -/
  chk : LoopOk (le.checkEnv lc.scope false) hd body le.out bo bounds
  /-- both loop bounds are public -/
  pubBounds : (bounds.left.isSecret || bounds.right.isSecret) = false

/-- Public-bounds branch of `loop_lock`. -/
private theorem loop_public_lock {lc : LockCtx} {hd : LoopHead} {body : Exp}
    (envOk : EnvLabelled lc.scope.labels lc.env) (okBody : LockOk lc body) :
    ∀ {le : LockEnv} {sp : Pair State} {op : Pair Outcome} {bounds : Pair LabelTree} {bo : Out},
      LoopPublicPremises lc le hd body sp op bounds bo → LockMode lc.scope le op := by
  intro le sp op bounds bo p
  obtain ⟨hlo, hhi⟩ := Bool.or_eq_false_iff.mp p.pubBounds
  obtain ⟨ev₁, ev₂⟩ := p.ev
  simp only [Exp.eval] at ev₁ ev₂
  have scl :=
    p.rel.rel.atom_scalar (q := ⟨lc.width, hd.lo, bounds.left⟩) (ty := hd.ty) ⟨p.chk.loOk, hlo⟩
  have sch :=
    p.rel.rel.atom_scalar (q := ⟨lc.width, hd.hi, bounds.right⟩) (ty := hd.ty) ⟨p.chk.hiOk, hhi⟩
  rw [scl, sch] at ev₁
  split at ev₂ <;> try cases ev₂
  rename_i l u hl hu
  simp only [hl, hu] at ev₁
  split at ev₂ <;> try cases ev₂
  rename_i fits
  simp only [fits, ite_true] at ev₁
  let fns : Pair IterFns :=
    ⟨⟨fun i s => visits lc.ctx₁ body (s.push (.scalar hd.ty i)), loopBody lc.ctx₁ hd.ty body⟩,
      ⟨fun i s => visits lc.ctx₂ body (s.push (.scalar hd.ty i)), loopBody lc.ctx₂ hd.ty body⟩⟩
  have ivis₁ :
    VisitsTyped lc.ctx₁ (visitIterate fns.left.vis fns.left.step (u - l) l sp.left.tick) :=
    fun _ mv => p.vis.1 _ (by simpa [visits, scl, hl, sch, hu, fits] using Or.inr mv)
  have ivis₂ :
    VisitsTyped lc.ctx₂ (visitIterate fns.right.vis fns.right.step (u - l) l sp.right.tick) :=
    fun _ mv => p.vis.2 _ (by simpa [visits, hl, hu, fits] using Or.inr mv)
  have hbody := p.chk.bodyOk
  simp only [CheckEnv.enter, Bool.false_or, hlo, hhi] at hbody
  cases p.chk.exitBranch with
  | quiet hout quiet =>
    rw [le.eq_withOut hout]
    have hq : bo.exit = false := quiet (by simp [hlo, hhi])
    exact
      iterate_lock (le := le) (exit := bo.exit) (confOut := bo) (fns := fns) (sp := sp.tick)
        ⟨fun i sp' op' rel' v₁ v₂ k₁ k₂ =>
          let lk := loop_public_step okBody ⟨hbody, rel', v₁, v₂, p.calls, k₁, k₂⟩
          ⟨lk.rel, fun e => (lk.agree e).mono fun _ _ _ => ValAgree.of_allSecret rfl⟩,
          fun e => by simp [hq] at e, fun e => by simp [hq] at e, iterate_agg_len_eq,
          iterate_agg_len_eq, ⟨p.rel.tick, ivis₁, ivis₂⟩, ev₁, ev₂⟩
  | recheck o' _ ho' hout =>
    rw [le.eq_withOut hout]
    have conf := @loop_recheck_conf lc le hd.ty body envOk o' ho'
    exact
      iterate_lock (le := le) (exit := o'.exit) (confOut := o') (fns := fns) (sp := sp.tick)
        ⟨fun i sp' op' rel' v₁ v₂ k₁ k₂ =>
          ⟨(loop_public_step okBody ⟨hbody, rel', v₁, v₂, p.calls, k₁, k₂⟩).rel, fun e => by
            obtain ⟨_, h₁⟩ := (conf i sp'.left op'.left rel'.rel.holds₁ k₁).normal rfl e
            obtain ⟨_, h₂⟩ := (conf i sp'.right op'.right rel'.rel.holds₂ k₂).normal rfl e
            rw [h₁, h₂]
            exact ValAgree.of_allSecret rfl⟩,
          fun _ => conf, fun _ => conf, iterate_agg_len_eq, iterate_agg_len_eq,
          ⟨p.rel.tick, ivis₁, ivis₂⟩, ev₁, ev₂⟩

/-- Loop expressions `.loop ty lo hi limit body` lock. -/
private theorem loop_lock {lc : LockCtx} (envOk : EnvLabelled lc.scope.labels lc.env)
    {hd : LoopHead} {body : Exp} (okBody : LockOk lc body) :
    LockOk lc (.loop hd.ty hd.lo hd.hi hd.limit body) := by
  intro le sp op h rel vis calls ev
  obtain ⟨bounds, bo, chk⟩ := checkMode_loop (hd := hd) h
  refine
    lock_branch (secret := bounds.left.isSecret || bounds.right.isSecret) envOk
      ⟨rel, vis, ev, fun inner => loop_public_lock envOk okBody ⟨rel, vis, calls, ev, chk, inner⟩,
        fun inner => ?_, fun _ _ vp h₁ h₂ => by
        rw [loop_unit ev.1 h₁, loop_unit ev.2 h₂]
        exact ValAgree.refl _ _⟩
  cases chk.exitBranch with
  | quiet hout _ =>
    refine ⟨.at true (.leaf false) bo.exit, ?_, by simp [hout, Out.at]⟩
    simp [CheckEnv.check, checkMode, checkLoopWith, chk.loOk, chk.hiOk, Bool.true_or, unbind, bind,
      Except.bind, pure, Except.pure,
      show
          checkMode lc.scope (⟨.leaf true, false⟩ :: le.cells) (pushMode le.mode false) true body =
            .ok bo
          by simpa [CheckEnv.check, CheckEnv.enter, Bool.false_or, inner] using chk.bodyOk]
  | recheck _ off _ _ => simp [inner] at off

/-! ## Calls -/

/-- The labels of a call of `callee` with summary `own`, parameter types `tys`, and instantiation
`inst`, packaging parameter labels, final labels, result label, and slice flags. -/
@[expose]
public def callLabels (callee : Callee) (own : FnLabels) (tys : List Ty) (inst : Nat → Bool) :
    CallLabels :=
  ⟨own.paramTreesList.map (·.at inst), finalLabels callee own tys inst, own.resTree.at inst,
    own.slices⟩

/-- Every extern call noninterferes for the labels the check gives it, when the extern's labels
name no label variable, give each parameter a label and say which parameters are slices. Each
final value has the label of its parameter joined with the result's. This is a `Prop`. -/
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

/-- Premises for `callee_noninterferes`. This is proof-only evidence. -/
private structure CalleePremises (scope : Scope) (env : Oracle → Env) (width : Width)
    (callee : Callee) (own : FnLabels) (sig : Sig) (inst : Nat → Bool) : Prop where
  /-- `scope.labels` binds `callee` to `own` -/
  found : scope.labels callee = some own
  /-- if `callee` is a Core function, it satisfies `Noninterferes` -/
  onFn :
    ∀ sym,
      callee = .fn sym →
        Noninterferes scope.labels sig.params (own.at inst) (fun o => env o sym) width
  /-- if `callee` is an extern, its label signature is fixed and flat -/
  onExt :
    (∀ sym, callee = .fn sym → False) →
      (own.paramTreesList.all (·.fixed) && own.resTree.fixed &&
          (own.paramTreesList == own.params.map SigLabelTree.leaf) &&
          (own.resTree == .leaf own.result)) =
        true
  /-- parameter tree count matches `sig.params.length` -/
  len : own.paramTreesList.length = sig.params.length
  /-- slice flags match `sig.params` -/
  slices : slicesFit own.slices sig.params = true

/-- A callee the check accepts noninterferes for the labels of the call, using the call-site
hypothesis for a function and `ExternsNoninterfere` for an extern. -/
private theorem callee_noninterferes {scope : Scope} {env : Oracle → Env} {width : Width}
    (ext : ExternsNoninterfere width scope.labels) :
    ∀ {callee : Callee} {own : FnLabels} {sig : Sig} {inst : Nat → Bool},
      CalleePremises scope env width callee own sig inst →
        Noninterferes scope.labels sig.params (callLabels callee own sig.params inst)
          (fun o => (⟨width, env o, o⟩ : Ctx).call callee sig) width := by
  intro callee own sig inst p
  cases callee with
  | fn sym => exact p.onFn sym rfl
  | externC sym => exact ext (.cfn sym) sig own inst p.found (p.onExt nofun) p.len p.slices
  | syscall n => exact ext (.syscall n) sig own inst p.found (p.onExt nofun) p.len p.slices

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

/-- Passing arguments succeeds with lists matching `tys.length` and pointwise `State.passArg`,
proved via `Core.State.passArgs_iff_forall₂`. -/
private theorem passArgs_at {st : State} {tys : List Ty} {vals passed : List Val}
    (h : st.passArgs tys vals = some passed) :
    vals.length = tys.length ∧
      passed.length = tys.length ∧
      ∀ (i : Nat) (ty : Ty) (v : Val),
        tys[i]? = some ty → vals[i]? = some v → passed[i]? = st.passArg ty v := by
  have ⟨hfa, hlen⟩ := State.passArgs_iff_forall₂.mp h
  have hplen := (State.passArgs_length h).2
  refine ⟨hlen.symm, hplen, fun i ty v hty hv => ?_⟩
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

/-- Two-run target path evidence for a by-reference call argument. This is proof-only evidence. -/
private structure ByRefTarget (cells : List Cell) (l : LabelTree) (vp : Pair Val)
    (paths : Pair Path) : Prop where
  /-- first argument targets `paths.left` -/
  target₁ : vp.left.target = some paths.left
  /-- `paths.left` lies in a non-reference cell of label `l` -/
  lies₁ : LiesIn cells paths.left l
  /-- second argument targets `paths.right` -/
  target₂ : vp.right.target = some paths.right
  /-- `paths.right` lies in a non-reference cell of label `l` -/
  lies₂ : LiesIn cells paths.right l

/-- Evidence relating the `i`-th call argument across two related stores. This is proof-only
evidence. -/
private structure ArgsSameOk (cells : List Cell) (width : Width) (sp : Pair State) (ty : Ty)
    (vp : Pair Val) (a : Atom) (l : LabelTree) : Prop where
  /-- `a` evaluates to `vp.left` in `sp.left` -/
  eval₁ : a.eval width sp.left.cells = some vp.left
  /-- `a` evaluates to `vp.right` in `sp.right` -/
  eval₂ : a.eval width sp.right.cells = some vp.right
  /-- `argLabel` accepts `a` at `ty` with `l` -/
  argLabelOk : argLabel cells ty a = .ok l
  /-- by-reference arguments point into cells of label `l` in both stores -/
  byRef : ty.isByRef = true → ∃ pp, ByRefTarget cells l vp pp
  /-- non-all-secret by-reference arguments are identical across the two runs -/
  sameRef : ty.isByRef = true → l.allSecret = false → vp.left = vp.right
  /-- by-value arguments agree at `l` -/
  sameVal : ty.isByRef = false → ValAgree l vp.left vp.right

/-- Witness produced by `Rel.args_same` for the `i`-th argument across two related stores. This is
proof-only evidence. -/
private structure ArgSameAt (cells : List Cell) (width : Width) (sp : Pair State) (args : List Atom)
    (ls : List LabelTree) (i : Nat) (ty : Ty) (vp : Pair Val) (atom : Atom) (label : LabelTree) :
    Prop where
  /-- `args[i]? = some atom` -/
  argEq : args[i]? = some atom
  /-- `ls[i]? = some label` -/
  labelEq : ls[i]? = some label
  /-- pointwise agreement evidence for `atom` and `label` -/
  ok : ArgsSameOk cells width sp ty vp atom label

/-- Premises for `Rel.args_same`. This is proof-only evidence. -/
private structure ArgsSamePremises (cells : List Cell) (width : Width) (sp : Pair State)
    (tys : List Ty) (args : List Atom) (ls : List LabelTree) (vsp : Pair (List Val)) (i : Nat)
    (ty : Ty) (vp : Pair Val) : Prop where
  /-- `args` evaluate to `vsp.left` in `sp.left` -/
  vals₁ : args.mapM (Atom.eval width sp.left.cells) = some vsp.left
  /-- `args` evaluate to `vsp.right` in `sp.right` -/
  vals₂ : args.mapM (Atom.eval width sp.right.cells) = some vsp.right
  /-- `argLabels` checks `args` to `ls` -/
  argLabelsOk : argLabels cells tys args = .ok ls
  /-- `tys[i]? = some ty` -/
  tyAt : tys[i]? = some ty
  /-- `vsp.left[i]? = some vp.left` -/
  val₁At : vsp.left[i]? = some vp.left
  /-- `vsp.right[i]? = some vp.right` -/
  val₂At : vsp.right[i]? = some vp.right

/-- Two related stores evaluate the `i`-th call argument to related values. -/
private theorem Rel.args_same {env : RelEnv} {width : Width} {sp : Pair State}
    (rel : Rel env sp.left sp.right) :
    ∀ {tys : List Ty} {args : List Atom} {ls : List LabelTree} {vsp : Pair (List Val)} {i : Nat}
      {ty : Ty} {vp : Pair Val},
      ArgsSamePremises env.cells width sp tys args ls vsp i ty vp →
        ∃ a l, ArgSameAt env.cells width sp args ls i ty vp a l := by
  intro tys args ls vsp i ty vp p
  obtain ⟨a, ha, he₁⟩ := mapM_getElem? p.vals₁ i vp.left p.val₁At
  obtain ⟨a₂, ha₂, he₂⟩ := mapM_getElem? p.vals₂ i vp.right p.val₂At
  obtain rfl : a = a₂ := Option.some.inj (ha.symm.trans ha₂)
  obtain ⟨l, hl, hal⟩ := argLabels_getElem p.argLabelsOk i ty a p.tyAt ha
  refine ⟨a, l, ⟨ha, hl, ⟨he₁, he₂, hal, ?_, ?_, fun nref => ?_⟩⟩⟩
  · intro hr
    cases a with
    | var idx =>
      have hc := argLabel_var hr hal
      obtain ⟨t₁, rt₁⟩ := (rel.holds₁.cell idx ⟨l, true⟩ vp.left hc he₁).2 rfl
      obtain ⟨t₂, rt₂⟩ := (rel.holds₂.cell idx ⟨l, true⟩ vp.right hc he₂).2 rfl
      exact ⟨⟨t₁.path, t₂.path⟩, ⟨rt₁.points, rt₁.liesIn, rt₂.points, rt₂.liesIn⟩⟩
    | _ => simp [argLabel, hr, refuse] at hal
  · intro hr nas
    cases a with
    | var idx =>
      simp only [Atom.eval] at he₁ he₂
      rw [(rel.same idx ⟨l, true⟩ (argLabel_var hr hal)).1 rfl nas, he₂, Option.some.injEq] at he₁
      exact he₁.symm
    | _ => simp [argLabel, hr, refuse] at hal
  · simp only [argLabel, nref, Bool.false_eq_true, ite_false] at hal
    exact rel.atom_agree (q := ⟨width, a, l⟩) hal he₁ he₂

/-- Premises for `argLabel_slice_leaf`. This is proof-only evidence. -/
private structure SliceLeafPremises (call : TypeSound.CallSite) (cells : List Cell)
    (vals : List Val) (i : Nat) (ty : Ty) (a : Atom) (l : LabelTree) (ar : Path) (st len : Nat) :
    Prop where
  /-- parameter `i` has type `ty` -/
  paramAt : call.sig.params[i]? = some ty
  /-- evaluated argument `i` is `.slice ar st len` -/
  valAt : vals[i]? = some (.slice ar st len)
  /-- `ty` is passed by reference -/
  byRef : ty.isByRef = true
  /-- `argLabel` checks `a` at `ty` to `l` -/
  argLabelOk : argLabel cells ty a = .ok l

/-- An argument whose evaluated value is a slice must have a `.leaf` label tree when checked by
`argLabel` and typed at the call site. -/
private theorem argLabel_slice_leaf {ctx : Ctx} {call : TypeSound.CallSite} {cells : List Cell}
    {vals : List Val} (typed : Typed ctx call.visit)
    (hv : call.args.mapM (Atom.eval ctx.width call.st.cells) = some vals) :
    ∀ {i : Nat} {ty : Ty} {a : Atom} {l : LabelTree} {ar : Path} {st len : Nat},
      SliceLeafPremises call cells vals i ty a l ar st len → ∃ b, l = .leaf b := by
  intro i ty a l ar st len p
  have hal := p.argLabelOk
  have byRef := p.byRef
  cases a with
  | var idx =>
    simp only [argLabel, byRef, ite_true] at hal
    obtain ⟨l₀, _, hal'⟩ := bind_eq_ok hal
    cases ty with
    | slice _ _ =>
      cases l₀ with
      | leaf b => exact ⟨b, (Except.ok.inj hal').symm⟩
      | node _ _ =>
        simp only [refuse] at hal'
        cases hal'
    | ref ex target =>
      exact
        False.elim (typed.call_not_ref_of_slice hv ⟨i, ex, target, ar, st, len, p.paramAt, p.valAt⟩)
    | _ => simp [Ty.isByRef] at byRef
  | _ =>
    simp only [argLabel, byRef, ite_true, refuse] at hal
    cases hal

/-- Premises for `Rel.passArg_agree`. This is proof-only evidence. -/
private structure PassArgPremises (cells : List Cell) (sp : Pair State) (pt : PathTree) (ty : Ty)
    (v : Val) (ap : Pair Val) : Prop where
  /-- `ty` is passed by reference -/
  byRef : ty.isByRef = true
  /-- `v` targets `pt.path` -/
  points : v.target = some pt.path
  /-- `pt.path` lies in a non-reference cell of label `pt.tree` -/
  lies : LiesIn cells pt.path pt.tree
  /-- if `v` is a slice then `pt.tree` is a leaf -/
  sliceLeaf : ∀ a s n, v = .slice a s n → ∃ b, pt.tree = .leaf b
  /-- passing `v` in `sp.left` yields `ap.left` -/
  pass₁ : sp.left.passArg ty v = some ap.left
  /-- passing `v` in `sp.right` yields `ap.right` -/
  pass₂ : sp.right.passArg ty v = some ap.right

/-- Two related runs pass values that agree at `pt.tree` for a reference or slice into a cell of
label `pt.tree` with a leaf label on slices. -/
private theorem Rel.passArg_agree {env : RelEnv} {sp : Pair State} {pt : PathTree}
    (rel : Rel env sp.left sp.right) :
    ∀ {ty : Ty} {v : Val} {ap : Pair Val},
      PassArgPremises env.cells sp pt ty v ap → ValAgree pt.tree ap.left ap.right := by
  intro ty v ap ok
  have byRef := ok.byRef
  have points := ok.points
  have lies := ok.lies
  have p₁ := ok.pass₁
  have p₂ := ok.pass₂
  cases v with
  | ref p =>
    simp only [Val.target, Option.some.injEq] at points
    rw [← points] at lies
    simp only [State.passArg, byRef] at p₁ p₂
    exact rel.get_agree (sp := sp) (pt := ⟨p, pt.tree⟩) (vp := ap) lies ⟨p₁, p₂⟩
  | slice a s n =>
    simp only [Val.target, Option.some.injEq] at points
    obtain ⟨b, hb⟩ := ok.sliceLeaf a s n rfl
    rw [hb]
    cases b with
    | true => exact ValAgree.of_allSecret rfl
    | false =>
      simp only [State.passArg, byRef] at p₁ p₂
      rcases hg₁ : sp.left.get a with _ | v₁ <;> rw [hg₁] at p₁ <;> try cases p₁
      cases v₁ <;> simp at p₁
      rcases hg₂ : sp.right.get a with _ | v₂ <;> rw [hg₂] at p₂ <;> try cases p₂
      cases v₂ <;> simp at p₂
      have hlies : LiesIn env.cells a (.leaf false) := by
        rw [← points, hb] at lies
        exact lies
      have heq := rel.get_same (pt := ⟨a, .leaf false⟩) hlies rfl
      rw [hg₁, hg₂, Option.some.injEq, Val.agg.injEq] at heq
      subst heq
      rw [← p₁, ← p₂]
      exact ValAgree.refl _ _
  | _ => simp [Val.target] at points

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

/-- Two related runs pass values that agree at each parameter's label tree, since each argument's
label tree flows to its parameter's. -/
public theorem Rel.passed_agree {env : RelEnv} {st₁ st₂ : State} {ctx₂ : Ctx} {s : PassedAgreeSite}
    (rel : Rel env st₁ st₂) (ok : PassedAgreeOk env.cells st₁ st₂ ctx₂ s) :
    PublicAgree s.paramTrees s.passed₁ s.passed₂ := by
  obtain ⟨len₁, plen₁, at₁⟩ := passArgs_at ok.pass₁Eq
  obtain ⟨len₂, plen₂, at₂⟩ := passArgs_at ok.pass₂Eq
  refine ⟨by rw [plen₁, plen₂], fun k t hk w₁ w₂ hw₁ hw₂ => ?_⟩
  obtain ⟨l, hl, fl⟩ := flowsAll_getElem ok.flows hk
  have lt : k < s.sig.params.length := by
    rw [← argLabels_length ok.argsOk]
    exact (List.getElem?_eq_some_iff.mp hl).1
  have hty := List.getElem?_eq_getElem lt
  have h₁ := List.getElem?_eq_getElem (show k < s.vals₁.length by omega)
  have h₂ := List.getElem?_eq_getElem (show k < s.vals₂.length by omega)
  obtain ⟨a, l', asg⟩ :=
    rel.args_same (sp := ⟨st₁, st₂⟩) (vsp := ⟨s.vals₁, s.vals₂⟩) (vp := ⟨s.vals₁[k], s.vals₂[k]⟩)
      ⟨ok.vals₁Eq, ok.vals₂Eq, ok.argsOk, hty, h₁, h₂⟩
  obtain rfl : l' = l := Option.some.inj (asg.labelEq.symm.trans hl)
  rw [at₁ k _ _ hty h₁] at hw₁
  rw [at₂ k _ _ hty h₂] at hw₂
  cases nas : t.allSecret
  · cases hb : s.sig.params[k].isByRef
    · simp only [State.passArg, hb] at hw₁ hw₂
      cases hw₁
      cases hw₂
      exact ValAgree.mono fl (asg.ok.sameVal hb)
    · have nasL : l'.allSecret = false := by
        cases h : l'.allSecret
        · rfl
        · exact absurd (LabelTree.allSecret_of_le h fl) (by simp [nas])
      obtain ⟨pp, tgt⟩ := asg.ok.byRef hb
      have hsame := asg.ok.sameRef hb nasL
      have t₁ := tgt.target₁
      dsimp only at hsame t₁
      rw [hsame] at t₁ hw₁
      exact
        ValAgree.mono fl
          (rel.passArg_agree (sp := ⟨st₁, st₂⟩) (pt := ⟨pp.left, l'⟩) (ap := ⟨w₁, w₂⟩)
            ⟨hb, t₁, tgt.lies₁, fun _ _ _ hs =>
              argLabel_slice_leaf (call := ⟨s.callee, s.sig, s.args, st₂⟩) ok.typed₂
                (by
                  rw [ok.widthEq]
                  exact ok.vals₂Eq)
                ⟨hty, by rwa [← hs], hb, asg.ok.argLabelOk⟩,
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

/-- Two related runs pass arrays of the same length for each slice parameter, because `Rel` gives
every slice variable the same length in both runs and each run's typed visit keeps the slice
within its array. -/
public theorem Rel.passed_shape {env : RelEnv} {st₁ st₂ : State} {ctx₁ ctx₂ : Ctx}
    {s : PassedShapeSite} (rel : Rel env st₁ st₂)
    (ok : PassedShapeOk env.cells st₁ st₂ ctx₁ ctx₂ s) :
    ShapeAgree (s.sig.params.map Inline.isSlice) s.passed₁ s.passed₂ := by
  obtain ⟨len₁, -, at₁⟩ := passArgs_at ok.pass₁Eq
  obtain ⟨len₂, -, at₂⟩ := passArgs_at ok.pass₂Eq
  intro k e₁ e₂ hk g₁ g₂
  obtain ⟨ty, hty, sl⟩ : ∃ ty, s.sig.params[k]? = some ty ∧ Inline.isSlice ty = true := by
    simp only [List.getElem?_map] at hk
    cases h : s.sig.params[k]? <;> simp_all
  have isRef : ty.isByRef = true := by cases ty <;> simp_all [Inline.isSlice, Ty.isByRef]
  have lt : k < s.sig.params.length := (List.getElem?_eq_some_iff.mp hty).1
  have h₁ := List.getElem?_eq_getElem (show k < s.vals₁.length by omega)
  have h₂ := List.getElem?_eq_getElem (show k < s.vals₂.length by omega)
  obtain ⟨a, _, asg⟩ :=
    rel.args_same (sp := ⟨st₁, st₂⟩) (vsp := ⟨s.vals₁, s.vals₂⟩) (vp := ⟨s.vals₁[k], s.vals₂[k]⟩)
      ⟨ok.vals₁Eq, ok.vals₂Eq, ok.argsOk, hty, h₁, h₂⟩
  rw [at₁ k ty _ hty h₁] at g₁
  rw [at₂ k ty _ hty h₂] at g₂
  have ha := asg.argEq
  have ev₁ := asg.ok.eval₁
  have ev₂ := asg.ok.eval₂
  have hal := asg.ok.argLabelOk
  cases a with
  | var idx =>
    simp only [Atom.eval] at ev₁ ev₂
    have hs₁ :=
      ok.typed₁.call_slice (call := ⟨s.callee, s.sig, s.args, st₁⟩) ⟨k, idx, ty, hty, sl, ha, ev₁⟩
    have hs₂ :=
      ok.typed₂.call_slice (call := ⟨s.callee, s.sig, s.args, st₂⟩) ⟨k, idx, ty, hty, sl, ha, ev₂⟩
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
  | _ => simp [argLabel, isRef, refuse] at hal

/-- Evidence linking an exclusive argument pair to its checked label tree and target paths. This
is proof-only evidence. -/
private structure ExclPairOk (cells : List Cell) (ls : List LabelTree) (i : Nat) (vp : Pair Val)
    (l : LabelTree) (pp : Pair Path) : Prop where
  /-- label `i` in `ls` is `l` -/
  labelEq : ls[i]? = some l
  /-- `vp` targets `pp` on both runs -/
  targets : vp.left.target = some pp.left ∧ vp.right.target = some pp.right
  /-- `pp` lies in non-reference cells of label `l` on both runs -/
  lies : LiesIn cells pp.left l ∧ LiesIn cells pp.right l
  /-- non-all-secret exclusive arguments match and slice arguments have leaf labels -/
  sameAndSlice :
    (l.allSecret = false → vp.left = vp.right) ∧
      (∀ a s n, vp.left = .slice a s n → ∃ b, l = .leaf b)

/-- Exclusive-argument witness predicate across a parameter list. -/
private abbrev ExclPairsOk (cells : List Cell) (tys : List Ty) (ls : List LabelTree)
    (vsp : Pair (List Val)) : Prop :=
  ∀ (i : Nat) (ty : Ty) (vp : Pair Val),
    tys[i]? = some ty →
      ty.isExclusive = true →
      vsp.left[i]? = some vp.left →
      vsp.right[i]? = some vp.right → ∃ l pp, ExclPairOk cells ls i vp l pp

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

/-- Evidence that two-run write-back preserves `Rel` and leaves all reference cells unchanged on
both sides. This is proof-only evidence. -/
private structure WriteBackRelOk (env : RelEnv) (sp sp' : Pair State) : Prop where
  /-- updated stores remain related under `Rel` -/
  rel : Rel env sp'.left sp'.right
  /-- first run keeps every reference cell unchanged -/
  refs₁ : RefsKept env.cells sp.left sp'.left
  /-- second run keeps every reference cell unchanged -/
  refs₂ : RefsKept env.cells sp.right sp'.right

/-- Premises for `Rel.writeBack_step`. This is proof-only evidence. -/
private structure WriteBackStepPremises (env : RelEnv) (sp sp' : Pair State) (vp fp : Pair Val)
    (l ft : LabelTree) (pp : Pair Path) (ls : List LabelTree) : Prop where
  /-- final label tree flows into argument label `l` -/
  flows : LabelTree.le (ft.raise false) l = true
  /-- final values agree at `ft` -/
  agree : ValAgree ft fp.left fp.right
  /-- exclusive argument evidence at index 0 -/
  excl : ExclPairOk env.cells (l :: ls) 0 vp l pp
  /-- both final values hold no reference -/
  frees : refFree fp.left = true ∧ refFree fp.right = true
  /-- `State.writeArg` succeeds on both runs -/
  writes :
    sp.left.writeArg vp.left fp.left = some sp'.left ∧
      sp.right.writeArg vp.right fp.right = some sp'.right

/-- One exclusive write-back step preserves `Rel` and leaves all reference cells unchanged. -/
private theorem Rel.writeBack_step {env : RelEnv} {sp sp' : Pair State} {vp fp : Pair Val}
    (rel : Rel env sp.left sp.right) :
    ∀ {l ft : LabelTree} {pp : Pair Path} {ls : List LabelTree},
      WriteBackStepPremises env sp sp' vp fp l ft pp ls → WriteBackRelOk env sp sp' := by
  intro l ft pp ls ok
  have ep := ok.excl
  have frees := ok.frees
  have writes := ok.writes
  have hw₁ :=
    rel.holds₁.writeArg (w := ⟨vp.left, fp.left, pp.left, l⟩) ⟨ep.targets.1, ep.lies.1, frees.1⟩
      writes.1
  have hw₂ :=
    rel.holds₂.writeArg (w := ⟨vp.right, fp.right, pp.right, l⟩) ⟨ep.targets.2, ep.lies.2, frees.2⟩
      writes.2
  refine
    ⟨?_, writeArg_ref_same rel.holds₁ ep.targets.1 ep.lies.1 writes.1,
      writeArg_ref_same rel.holds₂ ep.targets.2 ep.lies.2 writes.2⟩
  cases nas : l.allSecret
  · have agreeG := ValAgree.mono (by simpa [LabelTree.raise_false] using ok.flows) ok.agree
    have w₁ := writes.1
    have w₂ : sp.right.writeArg vp.left fp.right = some sp'.right := by
      rw [ep.sameAndSlice.1 nas]
      exact writes.2
    have points := ep.targets.1
    have lies := ep.lies.1
    cases harg : vp.left with
    | ref p =>
      simp only [harg, Val.target, Option.some.injEq] at points
      rw [← points] at lies
      rw [harg] at w₁ w₂
      exact
        rel.set_agree (sp := sp) (sp' := sp') (pt := ⟨p, l⟩) (vp := fp)
          ⟨lies, agreeG, hw₁.1, hw₂.1, w₁, w₂⟩
    | slice a s n =>
      simp only [harg, Val.target, Option.some.injEq] at points
      rw [← points] at lies
      obtain ⟨b, hb⟩ := ep.sameAndSlice.2 a s n harg
      cases b
      · have heq : fp.left = fp.right := by
          rw [hb] at agreeG
          exact agreeG rfl
        rw [harg] at w₁ w₂
        rw [← heq] at w₂
        cases hg : fp.left <;> rw [hg] at w₁ w₂ <;>
          simp only [State.writeArg, reduceCtorEq] at w₁ w₂
        rw [rel.get_same (pt := ⟨a, l⟩) lies
            (by
              rw [hb]
              rfl)] at w₁
        split at w₂ <;> try cases w₂
        rename_i _ hget
        simp only [hget] at w₁
        split at w₂ <;> try cases w₂
        rename_i hlen
        simp only [hlen, ite_true] at w₁
        exact
          rel.set_agree (sp := sp) (sp' := sp') (pt := ⟨a, l⟩) (vp := ⟨_, _⟩)
            ⟨lies, ValAgree.refl _ _, hw₁.1, hw₂.1, w₁, w₂⟩
      · simp [hb, LabelTree.allSecret] at nas
    | _ => simp [harg, Val.target] at points
  · exact rel.keeps (hw₁.2 nas) (hw₂.2 nas) hw₁.1 hw₂.1

/-- Premises for `Rel.writeBack`. This is proof-only evidence. -/
private structure WriteBackPremises (env : RelEnv) (tys : List Ty) (args : List Atom)
    (ls fs : List LabelTree) (vsp gsp : Pair (List Val)) (sp sp' : Pair State) : Prop where
  /-- `writesOk` accepts the write-back under `pc = false` -/
  writesOk : writesOk false tys args ls fs = .ok ()
  /-- exclusive arguments satisfy `ExclPairsOk` -/
  argsOk : ExclPairsOk env.cells tys ls vsp
  /-- final values agree at `fs` -/
  agree : PublicAgree fs gsp.left gsp.right
  /-- first run's final values hold no reference -/
  free₁ : ∀ f ∈ gsp.left, refFree f = true
  /-- second run's final values hold no reference -/
  free₂ : ∀ f ∈ gsp.right, refFree f = true
  /-- first run's `State.writeBack` yields `sp'.left` -/
  wb₁ : sp.left.writeBack tys vsp.left gsp.left = some sp'.left
  /-- second run's `State.writeBack` yields `sp'.right` -/
  wb₂ : sp.right.writeBack tys vsp.right gsp.right = some sp'.right

/-- Writing back agreeing reference-free final values across two related stores preserves `Rel`
and leaves all reference cells unchanged on both sides. -/
private theorem Rel.writeBack {env : RelEnv} :
    ∀ {tys : List Ty} {args : List Atom} {ls fs : List LabelTree} {vsp gsp : Pair (List Val)}
      {sp sp' : Pair State},
      Rel env sp.left sp.right →
        WriteBackPremises env tys args ls fs vsp gsp sp sp' → WriteBackRelOk env sp sp'
  | [], _, _, _, ⟨vs₁, vs₂⟩, ⟨gs₁, gs₂⟩, ⟨_, _⟩, ⟨_, _⟩, rel, p => by
    have w₁ := p.wb₁
    have w₂ := p.wb₂
    cases vs₁ <;> cases gs₁ <;> simp [State.writeBack] at w₁
    cases vs₂ <;> cases gs₂ <;> simp [State.writeBack] at w₂
    subst w₁ w₂
    exact ⟨rel, .refl _ _, .refl _ _⟩
  | ty :: tys, _ :: _, l :: ls, fs, ⟨v₁ :: vs₁, v₂ :: vs₂⟩, ⟨gs₁, gs₂⟩, sp, sp', rel, p => by
    have hw := p.writesOk
    have w₁ := p.wb₁
    have w₂ := p.wb₂
    have later : ExclPairsOk env.cells tys ls ⟨vs₁, vs₂⟩ := fun i t vp ht ex h₁ h₂ => by
      obtain ⟨l', pp, ep⟩ := p.argsOk (i + 1) t vp ht ex h₁ h₂
      exact ⟨l', pp, ⟨ep.labelEq, ep.targets, ep.lies, ep.sameAndSlice⟩⟩
    dsimp only [State.writeBack, writesOk] at w₁ w₂ hw
    cases ex : ty.isExclusive <;>
      simp only [ex, Bool.false_eq_true, ite_false, ite_true] at w₁ w₂ hw
    · exact
        Rel.writeBack (vsp := ⟨vs₁, vs₂⟩) (gsp := ⟨gs₁, gs₂⟩) rel
          ⟨hw, later, p.agree, p.free₁, p.free₂, w₁, w₂⟩
    · have agree := p.agree
      rcases fs with _ | ⟨f, fs⟩ <;> rcases gs₁ with _ | ⟨g₁, gs₁⟩ <;>
        rcases gs₂ with _ | ⟨g₂, gs₂⟩ <;>
        try (simp [refuse] at hw w₁ w₂)
      split at hw
      · split at hw <;> cases hw
      rename_i fits
      rcases wa₁ : sp.left.writeArg v₁ g₁ with _ | s₁ <;> simp only [wa₁] at w₁ <;> try cases w₁
      rcases wa₂ : sp.right.writeArg v₂ g₂ with _ | s₂ <;> simp only [wa₂] at w₂ <;> try cases w₂
      obtain ⟨l', pp, ep⟩ := p.argsOk 0 ty ⟨v₁, v₂⟩ rfl ex rfl rfl
      obtain rfl : l = l' := Option.some.inj (by simpa using ep.labelEq)
      have step :=
        rel.writeBack_step (sp := sp) (sp' := ⟨s₁, s₂⟩) (vp := ⟨v₁, v₂⟩) (fp := ⟨g₁, g₂⟩)
          ⟨by simpa using fits, PublicAgree.head agree, ep,
            ⟨p.free₁ g₁ (.head _), p.free₂ g₂ (.head _)⟩, ⟨wa₁, wa₂⟩⟩
      have rest :=
        Rel.writeBack (vsp := ⟨vs₁, vs₂⟩) (gsp := ⟨gs₁, gs₂⟩) (sp := ⟨s₁, s₂⟩) step.rel
          ⟨hw, later, PublicAgree.tail agree, fun g hg => p.free₁ g (.tail _ hg), fun g hg =>
            p.free₂ g (.tail _ hg), w₁, w₂⟩
      exact ⟨rest.rel, step.refs₁.trans rest.refs₁, step.refs₂.trans rest.refs₂⟩
  | _ :: _, [], _, _, ⟨_ :: _, _ :: _⟩, _, _, _, _, p | _ :: _, _ :: _, [], _, ⟨_ :: _, _ :: _⟩, _,
    _, _, _, p => by
    have hw := p.writesOk
    simp [writesOk, refuse] at hw
  | _ :: _, _, _, _, ⟨[], _⟩, _, _, _, _, p => by
    have w₁ := p.wb₁
    cases w₁
  | _ :: _, _, _, _, ⟨_ :: _, []⟩, _, _, _, _, p => by
    have w₂ := p.wb₂
    cases w₂

/-- Intermediate values produced by evaluating a Core `.call` expression. This is data. -/
public structure EvalCallResult where
  /-- the evaluated argument values -/
  vals : List Val
  /-- the values passed across the call boundary -/
  passed : List Val
  /-- the callee's result and final values -/
  res : CallResult
  /-- the store after write-back -/
  stAfter : State

/-- Evidence linking `EvalCallResult` to `(Exp.call hd.callee hd.sig hd.args).eval ctx st = some r`.
This is proof-only evidence. -/
public structure EvalCallOk (ctx : Ctx) (hd : CallHead) (st : State) (r : Outcome)
    (ev : EvalCallResult) : Prop where
  /-- `hd.args` evaluate to `ev.vals` -/
  valsEq : hd.args.mapM (Atom.eval ctx.width st.cells) = some ev.vals
  /-- passing `ev.vals` yields `ev.passed` -/
  passedEq : st.passArgs hd.sig.params ev.vals = some ev.passed
  /-- invoking `hd.callee` yields `ev.res` -/
  callEq : ctx.call hd.callee hd.sig ev.passed st.world = some ev.res
  /-- writing back `ev.res.finals` produces `ev.stAfter` -/
  writeEq : st.writeBack hd.sig.params ev.vals ev.res.finals = some ev.stAfter
  /-- the final outcome equals `ev.res.result` with `ev.stAfter.cells`, `ev.res.world`, and ticked
  steps -/
  outEq :
    r =
      .value ev.res.result
        { cells := ev.stAfter.cells, world := ev.res.world, steps := st.steps + 1 }

/-- A successful evaluation of `.call` decomposes into argument evaluation, passing, call
invocation, and write-back. -/
public theorem evalCall_some {ctx : Ctx} {hd : CallHead} {st : State} {r : Outcome}
    (ev : (Exp.call hd.callee hd.sig hd.args).eval ctx st = some r) :
    ∃ res : EvalCallResult, EvalCallOk ctx hd st r res := by
  dsimp only [Exp.eval] at ev
  split at ev <;> try cases ev
  split at ev <;> try cases ev
  split at ev <;> try cases ev
  obtain ⟨st', hw, rfl⟩ := Option.map_eq_some_iff.mp ev
  exact ⟨⟨_, _, _, st'⟩, ⟨‹_›, ‹_›, ‹_›, hw, rfl⟩⟩

/-- Environment and oracle assumptions shared by `call_lock`, `locks`, `armsLocks`, and
`CtSound`. This is proof-only evidence. -/
public structure LockEnvAssumptions (lc : LockCtx) : Prop where
  /-- every Core function in `lc.env` satisfies `EnvLabelled` -/
  envOk : EnvLabelled lc.scope.labels lc.env
  /-- every extern callee satisfies `ExternsNoninterfere` -/
  ext : ExternsNoninterfere lc.width lc.scope.labels
  /-- the two oracles agree on public extern events -/
  agree : OraclesAgree lc.scope.labels lc.oracle₁ lc.oracle₂

/-- Premises for `call_lock_writeBack`. This is proof-only evidence. -/
private structure CallWriteBackPremises (lc : LockCtx) (le : LockEnv) (hd : CallHead)
    (sp : Pair State) (op : Pair Outcome) (value : LabelTree) (info : CallLabelInfo)
    (ep : Pair EvalCallResult) : Prop where
  /-- the first call visit is well-typed -/
  typed₁ : Typed lc.ctx₁ ⟨.call hd.callee hd.sig hd.args, sp.left⟩
  /-- `callLabel` accepted the call -/
  callLabel : CallLabelOk ⟨lc.scope.labels, le.cells, false, hd.callee, hd.sig, hd.args, value⟩ info
  /-- first call evaluation decomposed into `ep.left` -/
  ev₁ : EvalCallOk lc.ctx₁ hd sp.left op.left ep.left
  /-- second call evaluation decomposed into `ep.right` -/
  ev₂ : EvalCallOk lc.ctx₂ hd sp.right op.right ep.right
  /-- final values agree at the instantiated final labels -/
  finals :
    PublicAgree
      (finalLabels hd.callee info.own hd.sig.params (instOf info.own.paramTreesList info.argTrees))
      ep.left.res.finals ep.right.res.finals
  /-- first run's final values hold no reference -/
  free₁ : ∀ f ∈ ep.left.res.finals, refFree f = true
  /-- second run's final values hold no reference -/
  free₂ : ∀ f ∈ ep.right.res.finals, refFree f = true

/-- Exclusive write-back step of `call_lock`. -/
private theorem call_lock_writeBack {lc : LockCtx} {le : LockEnv} {hd : CallHead} {sp : Pair State}
    (rel : Rel (le.modeEnv lc.scope).toRel sp.left sp.right) :
    ∀ {op : Pair Outcome} {value : LabelTree} {info : CallLabelInfo} {ep : Pair EvalCallResult},
      CallWriteBackPremises lc le hd sp op value info ep →
        WriteBackRelOk (le.modeEnv lc.scope).toRel sp ⟨ep.left.stAfter, ep.right.stAfter⟩ :=
  fun {op} {value} {info} {ep} p =>
  rel.writeBack (vsp := ⟨ep.left.vals, ep.right.vals⟩) (gsp :=
    ⟨ep.left.res.finals, ep.right.res.finals⟩) (sp := sp) (sp' :=
    ⟨ep.left.stAfter, ep.right.stAfter⟩)
    ⟨p.callLabel.writes, fun i ty vp hty ex h₁ h₂ => by
      obtain ⟨_, l, asg⟩ :=
        rel.args_same (sp := sp) (vsp := ⟨ep.left.vals, ep.right.vals⟩) (vp := vp)
          ⟨p.ev₁.valsEq, p.ev₂.valsEq, p.callLabel.argsOk, hty, h₁, h₂⟩
      obtain ⟨pp, tgt⟩ := asg.ok.byRef (isByRef_of_isExclusive ex)
      exact
        ⟨l, pp,
          ⟨asg.labelEq, ⟨tgt.target₁, tgt.target₂⟩, ⟨tgt.lies₁, tgt.lies₂⟩,
            ⟨asg.ok.sameRef (isByRef_of_isExclusive ex), fun _ _ _ hs =>
              argLabel_slice_leaf (call := ⟨hd.callee, hd.sig, hd.args, sp.left⟩) p.typed₁
                p.ev₁.valsEq ⟨hty, by rwa [← hs], isByRef_of_isExclusive ex, asg.ok.argLabelOk⟩⟩⟩⟩,
      p.finals, p.free₁, p.free₂, p.ev₁.writeEq, p.ev₂.writeEq⟩

/-- Call expressions `.call callee sig args` lock. -/
private theorem call_lock {lc : LockCtx} (assm : LockEnvAssumptions lc) (hd : CallHead) :
    LockOk lc (.call hd.callee hd.sig hd.args) := by
  intro le sp op h rel vis calls ev
  obtain ⟨value, hl, hout⟩ := checkMode_call (hd := hd) h
  obtain ⟨info, cok⟩ :=
    callLabel_ok (s := ⟨lc.scope.labels, le.cells, false, hd.callee, hd.sig, hd.args, value⟩) hl
  obtain ⟨e₁, ok₁⟩ := evalCall_some (hd := hd) ev.1
  obtain ⟨e₂, ok₂⟩ := evalCall_some (hd := hd) ev.2
  have t₁ := visits_root vis.1
  have t₂ := visits_root vis.2
  have fit₁ := t₁.passed (call := ⟨hd.callee, hd.sig, hd.args, sp.left⟩) ok₁.valsEq ok₁.passedEq
  have fit₂ := t₂.passed (call := ⟨hd.callee, hd.sig, hd.args, sp.right⟩) ok₂.valsEq ok₂.passedEq
  let inst := instOf info.own.paramTreesList info.argTrees
  have nonint :=
    callee_noninterferes (scope := lc.scope) (env := lc.env) assm.ext
      ⟨cok.found, fun sym e => by
        dsimp only at e
        have hmem : (sym, hd.sig) ∈ Lower.callSites (.call hd.callee hd.sig hd.args) := by
          rw [e]
          exact .head _
        exact calls sym hd.sig hmem info.own inst (by simpa [← e] using cok.found), cok.externFixed,
        by simpa [argLabels_length cok.argsOk] using (flowsAll_length cok.flows).symm, cok.slicesOk⟩
  obtain ⟨world, result, finals⟩ :=
    nonint lc.oracle₁ lc.oracle₂ e₁.passed e₂.passed sp.left.world sp.right.world e₁.res e₂.res
      assm.agree rel.rel.world
      (rel.rel.passed_agree (ctx₂ := lc.ctx₂) (s :=
        ⟨lc.width, hd.callee, hd.sig, hd.args, e₁.vals, e₂.vals, e₁.passed, e₂.passed,
          info.argTrees, info.own.paramTreesList.map (SigLabelTree.at inst)⟩)
        ⟨t₂, rfl, cok.argsOk, cok.flows, ok₁.valsEq, ok₂.valsEq, ok₁.passedEq, ok₂.passedEq⟩)
      (ShapeAgree.congr (fun k => (slicesFit_iff cok.slicesOk k).symm)
        (rel.rel.passed_shape (ctx₁ := lc.ctx₁) (ctx₂ := lc.ctx₂) (s :=
          ⟨lc.width, hd.callee, hd.sig, hd.args, e₁.vals, e₂.vals, e₁.passed, e₂.passed,
            info.argTrees⟩)
          ⟨t₁, t₂, cok.argsOk, ok₁.valsEq, ok₂.valsEq, ok₁.passedEq, ok₂.passedEq⟩))
      fit₁ fit₂ ok₁.callEq ok₂.callEq
  have wb :=
    call_lock_writeBack (ep := ⟨e₁, e₂⟩) rel.rel
      ⟨t₁, cok, ok₁, ok₂, finals, call_free assm.envOk (fit₁.mem fun _ _ f => f.refFree) ok₁.callEq,
        call_free assm.envOk (fit₂.mem fun _ _ f => f.refFree) ok₂.callEq⟩
  have hrelEnd : Rel (le.modeEnv lc.scope).toRel op.left.state op.right.state := by
    rw [ok₁.outEq, ok₂.outEq]
    exact
      ⟨⟨wb.rel.holds₁.length, wb.rel.holds₁.cell⟩, ⟨wb.rel.holds₂.length, wb.rel.holds₂.cell⟩,
        wb.rel.same, wb.rel.sliceLen, world⟩
  refine
    ⟨rel.lift (sp := sp) (sp' := op.states) hrelEnd
        ⟨by
          dsimp only [Pair.states]
          rw [ok₁.outEq]
          exact wb.refs₁, visits_agg vis.1 ev.1⟩
        ⟨by
          dsimp only [Pair.states]
          rw [ok₂.outEq]
          exact wb.refs₂, visits_agg vis.2 ev.2⟩,
      fun _ => ?_⟩
  have hval : value = info.own.resTree.at inst := cok.resultEq
  rw [ok₁.outEq, ok₂.outEq, hout, hval]
  simpa [Outcome.value, Out.at, LabelTree.raise_false, Agree, callLabels] using result

/-! ## Every term -/

mutual
/-- Every two runs of a term the check accepts under a public program counter lock, by structural
induction on the term. -/
private theorem locks {lc : LockCtx} (assm : LockEnvAssumptions lc) : (e : Exp) → LockOk lc e
  | .atom a => atom_lock lc a
  | .bin op ty a b => arith_lock lc _ (.bin op ty a b)
  | .checked op ty a b => arith_lock lc _ (.checked op ty a b)
  | .un op ty a => arith_lock lc _ (.un op ty a)
  | .read p => read_lock lc p
  | .borrow .. | .borrow2 .. | .slice .. => fun _ _ _ h _ _ _ ev => by
    simp [CheckEnv.check, checkMode, refuse] at h
  | .len p => len_lock lc p
  | .mk ty args => mk_lock lc ty args
  | .ctor ty tag a => ctor_lock lc ty tag a
  | .call callee sig args => call_lock assm ⟨callee, sig, args⟩
  | .letIn _ bound body => letIn_lock assm.envOk (locks assm bound) (locks assm body)
  | .assign _ rhs => assign_lock assm.envOk (locks assm rhs)
  | .seq first second => seq_lock assm.envOk (locks assm first) (locks assm second)
  | .ite _ t f => ite_lock assm.envOk (locks assm t) (locks assm f)
  | .matchEnum _ arms => matchEnum_lock assm.envOk (armsLocks assm arms)
  | .switch a cs arms dflt =>
    switch_lock assm.envOk (sw := ⟨⟨a, cs⟩, arms, dflt⟩) (armsLocks assm arms) (locks assm dflt)
  | .loop ty lo hi limit body => loop_lock assm.envOk (hd := ⟨ty, lo, hi, limit⟩) (locks assm body)
  | .brk => exit_lock lc _ (.inl rfl)
  | .cont => exit_lock lc _ (.inr rfl)
  | .ret a => ret_lock lc a
/-- Every two runs of the same arm of a list the check accepts lock. -/
private theorem armsLocks {lc : LockCtx} (assm : LockEnvAssumptions lc) :
    (arms : ExpList) → ArmsLockOk lc arms
  | .nil => fun le k sp op h rel vis₁ vis₂ calls ev₁ ev₂ => by cases ev₁
  | .cons e es => cons_lock (locks assm e) (armsLocks assm es)
end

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

/-- Shared runtime and environment premises for `lock` and `lockLens`. This is proof-only
evidence. -/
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
    locks ⟨pre.envOk, pre.ext, pre.agree⟩ s.exp ⟨s.cells, none, s.out⟩ ⟨s.st₁, s.st₂⟩ ⟨s.r₁, s.r₂⟩ h
      ⟨rel, trivial⟩ ⟨pre.typed₁, pre.typed₂⟩ pre.calls ⟨pre.ev₁, pre.ev₂⟩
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
    locks ⟨pre.envOk, pre.ext, pre.agree⟩ s.exp ⟨s.cells, some lens, s.out⟩ ⟨s.st₁, s.st₂⟩
      ⟨s.r₁, s.r₂⟩ lensPre.checked lensPre.rel ⟨pre.typed₁, pre.typed₂⟩ pre.calls ⟨pre.ev₁, pre.ev₂⟩
  ⟨lk.rel, lk.agree⟩

end Millipede.LabelSound

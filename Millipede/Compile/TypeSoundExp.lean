module

public import Millipede.Compile.TypeSoundCall

/-!
# Evaluation keeps the checker's types

`exp_ok` and `visits_typed` are proved together in a single structural pass `exp_sound` over
`Core.Exp`:
- `exp_ok` shows that a run of a checked term keeps `Post`: the store after the run is of the
  scope's types, a normal value is of the term's type when a variable may hold that type, and a
  returned value fits the function's result type.
- `visits_typed` shows that every visit recorded along the run is checked in a scope agreeing with
  its store (`Typed`).

Both rest on `Run`: the store agrees with the scope, every visit's value points below the term's
own cells (from the borrow checker), and every callee satisfies `MeaningFits`.
-/

namespace Millipede.TypeSound

open Millipede.Core
open Millipede.Borrow.NoAlias (Visit visits visitArm visitIterate bind_eq_ok pure_eq_ok throw_ne_ok
  expectAtom_ok holdsRef_get_false pointsBelow)
open Millipede.Lower (callSites)
open Millipede.Lower.Sim (armAt armAt_some)

/-! ## Runs, visits, and postconditions -/

/-- What a run of a term from a state assumes. This is proof-only evidence. -/
public structure Run (ctx : Ctx) (scope : Scope) (e : Exp) (st : State) : Prop where
  /-- Core's word width matches the checker's -/
  width : ctx.width = scope.check.width
  /-- the store agrees with the scope -/
  ok : scope.Ok st
  /-- the function's result type holds no reference -/
  result : Lower.Ty.holdsRef scope.check.result = false
  /-- the value of every term of the run points below the term's own cells -/
  below : ∀ visit ∈ visits ctx e st, visit.valueBelow ctx
  /-- the functions the term calls give back what fits the signatures it calls them at -/
  calls : ∀ sym sig, (sym, sig) ∈ callSites e → MeaningFits sig (ctx.env sym) ctx.width

/-- Evidence that a visit is typed in `scope` with optional result type `ty`. This is proof-only
evidence. -/
public structure TypedAt (ctx : Ctx) (visit : Visit) (scope : Scope) (ty : Option Ty) : Prop where
  /-- the run assumptions hold at the visit -/
  run : Run ctx scope visit.exp visit.state
  /-- the checker accepts the visit's term with type `ty` -/
  typeOf : Check.typeOf scope.check visit.exp = .ok ty

/-- A visit is typed: its term is checked in a scope that agrees with its store, under what a run
assumes. This is a `Prop`. -/
@[expose]
public def Typed (ctx : Ctx) (visit : Visit) : Prop :=
  ∃ scope ty, TypedAt ctx visit scope ty

/-- What a run of a term gives keeps the scope's types: the store is of them, a value the term
finishes with is of its type when a variable may hold that type, and a returned value fits the
function's result type. This is a `Prop`. -/
@[expose]
public def Post (scope : Scope) (ty : Option Ty) (out : Outcome) : Prop :=
  StoreOk scope.env out.state ∧
    match out.signal with
    | .normal v => ∃ t, ty = some t ∧ (Check.localTyOk t = true → ValOk scope.top t v)
    | .ret v => Fits scope.check.result v scope.check.width
    | .brk | .cont => True

/-- Every run of a term the checks accept keeps the types they give. This is a `Prop`. -/
@[expose]
public def ExpOk (ctx : Ctx) (e : Exp) : Prop :=
  ∀ scope st ty out,
    Run ctx scope e st →
      Check.typeOf scope.check e = .ok ty → e.eval ctx st = some out → Post scope ty out

/-- Every visit of every run of a term the checks accept is typed. This is a `Prop`. -/
@[expose]
public def VisitsTyped (ctx : Ctx) (e : Exp) : Prop :=
  ∀ scope st ty,
    Run ctx scope e st → Check.typeOf scope.check e = .ok ty → ∀ x ∈ visits ctx e st, Typed ctx x

/-- Single-pass soundness combining `ExpOk` and `VisitsTyped`. This is a `Prop`. -/
private def ExpSound (ctx : Ctx) (e : Exp) : Prop :=
  ExpOk ctx e ∧ VisitsTyped ctx e

/-- Every arm of a list satisfies `ExpSound`. This is a `Prop`. -/
private abbrev ArmsSound (ctx : Ctx) : ExpList → Prop :=
  ExpList.Forall (ExpSound ctx)

/-- `Lower.Sim.armAt` coincides with `Core.ExpList.armAt`. -/
private theorem armAt_eq : ∀ (arms : ExpList) (k : Nat), armAt arms k = arms.armAt k
  | .nil, _ => rfl
  | .cons _ _, 0 => rfl
  | .cons _ rest, k + 1 => armAt_eq rest k

/-- Selecting an arm from `ArmsSound` yields `ExpSound` for that arm. -/
private theorem ArmsSound.at {ctx : Ctx} {arms : ExpList} {k : Nat} {arm : Exp}
    (ok : ArmsSound ctx arms) (found : armAt arms k = some arm) : ExpSound ctx arm := by
  rw [armAt_eq] at found
  exact ExpList.Forall.at ok found

/-- `visitArm` at a valid arm index equals the visits of that arm. -/
private theorem visitArm_of_armAt {ctx : Ctx} :
    ∀ {arms : ExpList} {k : Nat} {arm : Exp} {st : State},
      armAt arms k = some arm → visitArm ctx arms k st = visits ctx arm st
  | .cons _ _, 0, _, _, found => by
    cases found
    rfl
  | .cons _ rest, k + 1, _, _, found => by
    simpa [visitArm] using visitArm_of_armAt (arms := rest) (k := k) found
  | .nil, _, _, _, found => by simp [armAt] at found

/-- `visitArm` at an out-of-bounds index is empty. -/
private theorem visitArm_none {ctx : Ctx} :
    ∀ {arms : ExpList} {k : Nat} {st : State}, armAt arms k = none → visitArm ctx arms k st = []
  | .nil, _, _, _ => by simp [visitArm]
  | .cons _ _, 0, _, found => by simp [armAt] at found
  | .cons _ rest, k + 1, _, found => by
    simpa [visitArm] using visitArm_none (arms := rest) (k := k) found

/-- Target sub-expression state for `Run.sub`. This is data. -/
public structure RunTarget where
  /-- the scope for the sub-expression -/
  scope : Scope
  /-- the sub-expression -/
  exp : Exp
  /-- the store state at the sub-expression -/
  st : State

/-- Evidence that a sub-expression run inherits `Run` from an enclosing run. This is proof-only
evidence. -/
public structure RunSubOk (ctx : Ctx) (parent : RunTarget) (child : RunTarget) : Prop where
  /-- the child store agrees with the child scope -/
  ok : child.scope.Ok child.st
  /-- the word width is unchanged -/
  width : child.scope.check.width = parent.scope.check.width
  /-- the function result type is unchanged -/
  result : child.scope.check.result = parent.scope.check.result
  /-- every visit of the child is a visit of the parent -/
  visited : ∀ v ∈ visits ctx child.exp child.st, v ∈ visits ctx parent.exp parent.st
  /-- every call site of the child is a call site of the parent -/
  calls : ∀ x ∈ callSites child.exp, x ∈ callSites parent.exp

/-- A run of a part of a term, from a store that agrees with a scope of the same result type. -/
public theorem Run.sub {ctx : Ctx} {parent child : RunTarget}
    (run : Run ctx parent.scope parent.exp parent.st) (sub : RunSubOk ctx parent child) :
    Run ctx child.scope child.exp child.st := by
  refine
    ⟨run.width.trans sub.width.symm, sub.ok, ?_, fun v member => run.below v (sub.visited v member),
      fun sym sig member => run.calls sym sig (sub.calls _ member)⟩
  rw [sub.result]
  exact run.result

/-- Evidence that `e'` is a ticked sub-expression of `parent`. This is proof-only evidence. -/
public structure TickSubOk (ctx : Ctx) (parent : RunTarget) (e' : Exp) : Prop where
  /-- every visit of `e'` at `parent.st.tick` is a visit of `parent` -/
  visited : ∀ v ∈ visits ctx e' parent.st.tick, v ∈ visits ctx parent.exp parent.st
  /-- every call site of `e'` is a call site of `parent.exp` -/
  calls : ∀ x ∈ callSites e', x ∈ callSites parent.exp

/-- A `Run` restricts to a sub-expression evaluated in the same scope after one tick. -/
public theorem Run.tickSub {ctx : Ctx} {scope : Scope} {e e' : Exp} {st : State}
    (run : Run ctx scope e st) (sub : TickSubOk ctx ⟨scope, e, st⟩ e') : Run ctx scope e' st.tick :=
  run.sub (parent := ⟨scope, e, st⟩) (child := ⟨scope, e', st.tick⟩)
    ⟨run.ok.cells rfl, rfl, rfl, sub.visited, sub.calls⟩

/-- A ticked value outcome with a well-typed value satisfies `Post`. -/
private theorem Post.value {scope : Scope} {st : State} {ty : Ty} {v : Val} (ok : scope.Ok st)
    (valOk : ValOk scope.top ty v) : Post scope (some ty) (.value v st.tick) :=
  ⟨(ok.cells (st' := st.tick) rfl).store, ty, rfl, fun _ => valOk⟩

/-- Weakens the optional expected type of `Post`. -/
private theorem Post.mono {scope : Scope} {a b : Option Ty} {out : Outcome}
    (post : Post scope a out) (sub : ∀ t, a = some t → b = some t) : Post scope b out := by
  rcases out with ⟨signal, st⟩
  cases signal <;> simp only [Post] at post ⊢
  · obtain ⟨store, sigP⟩ := post
    obtain ⟨t, rfl, ok⟩ := sigP
    exact ⟨store, t, sub t rfl, ok⟩
  all_goals exact post

/-- A non-normal outcome satisfies `Post` at any expected type. -/
private theorem Post.ofExit {scope : Scope} {a b : Option Ty} {out : Outcome}
    (post : Post scope a out) (hsig : ∀ v, out.signal ≠ .normal v) : Post scope b out := by
  rcases out with ⟨signal, st⟩
  cases signal
  · exact absurd rfl (hsig _)
  all_goals exact post

/-- What a run gives in a scope with one more variable, once the variable is dropped, when its
value points below the variable. -/
private theorem Post.pop {scope : Scope} {var : Check.Var} {t : Option Ty} {out : Outcome}
    (post : Post (scope.push var) t out)
    (below : ∀ v, out.signal = .normal v → pointsBelow scope.tys.length v = true) :
    Post scope t out.pop := by
  rcases out with ⟨signal, st⟩
  obtain ⟨store, post⟩ := post
  refine ⟨store.pop, ?_⟩
  cases signal <;> simp only [Outcome.pop] at post below ⊢
  · obtain ⟨tv, rfl, ok⟩ := post
    exact
      ⟨tv, rfl, fun holds =>
        (ok holds).move ⟨rfl, .inr (below _ rfl), fun i lt => List.getElem?_append_left lt⟩⟩
  · exact post

/-- A value of a type that is neither a reference, a slice nor a pair fits its type, which holds
no reference. -/
private theorem ValOk.plain {frame : TyFrame} {ty : Ty} {v : Val} (ok : ValOk frame ty v)
    (plain : ∀ w, ¬RefOk frame ty w) (single : ∀ a b, ty ≠ .pair a b) :
    Lower.Ty.holdsRef ty = false ∧ Fits ty v frame.width := by
  rcases ok.cases with ok | ref | ⟨pair, pairOk⟩
  · exact ok
  · exact (plain _ ref).elim
  · exact (single pair.tyA pair.tyB pairOk.tyEq).elim

/-- Any reference-free type passes `Check.localTyOk`. -/
public theorem localTyOk_of_noRef {ty : Ty} (noRef : Lower.Ty.holdsRef ty = false) :
    Check.localTyOk ty = true := by
  cases ty with
  | ref _ _
  | slice _ _ => simp [Lower.Ty.holdsRef] at noRef
  | struct fields _ =>
    cases fields with
    | nil => simp [Check.localTyOk, noRef]
    | cons head _ =>
      cases head with
      | ref _ _ => simp [Lower.Ty.holdsRef, Lower.Ty.holdsRef.TyList.holdsRef] at noRef
      | _ => simp [Check.localTyOk, noRef]
  | _ => simp [Check.localTyOk, noRef]

/-- Every member of a reference-free `TyList` holds no reference. -/
private theorem holdsRef_mem_false :
    ∀ {fields : TyList} {t : Ty},
      Lower.Ty.holdsRef.TyList.holdsRef fields = false →
        t ∈ fields.toList → Lower.Ty.holdsRef t = false
  | .nil, _, _, member => by simp [TyList.toList] at member
  | .cons _ rest, _, noRef, member => by
    simp only [Lower.Ty.holdsRef.TyList.holdsRef, Bool.or_eq_false_iff] at noRef
    simp only [TyList.toList, List.mem_cons] at member
    rcases member with rfl | member
    · exact noRef.1
    · exact holdsRef_mem_false (fields := rest) noRef.2 member

/-- A `usize` numeral below `2 ^ frame.width.bits` satisfies `ValOk`. -/
private theorem usize_ok {frame : TyFrame} {n : Nat} (lt : n < 2 ^ frame.width.bits) :
    ValOk frame .usize (.usize n) :=
  .of_fits rfl (fits_scalar.mpr ⟨n, rfl, by simpa [Scalar.size, Width.max] using lt⟩)

/-- If a conditional `throw` succeeds via its `else pure x` branch, the condition is false and
`x = y`. -/
private theorem ite_throw_first {ε β : Type} {c : Bool} {msg : ε} {k : Except ε β} {x y : β}
    (h :
      (if c then
          (do
            throw msg;
            k : Except ε β)
        else pure x) =
        Except.ok y) :
    c = false ∧ x = y := by
  cases c
  · cases h
    exact ⟨rfl, rfl⟩
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h

/-- Any leaf expression whose `visits` list is `[⟨e, st⟩]` upgrades `ExpOk` to `ExpSound`. -/
private theorem leaf_sound {ctx : Ctx} {e : Exp} (single : ∀ st, visits ctx e st = [⟨e, st⟩])
    (ok : ExpOk ctx e) : ExpSound ctx e :=
  ⟨ok, fun scope st ty run typed x member => by
    rw [single, List.mem_singleton] at member
    subst member
    exact ⟨scope, ty, ⟨run, typed⟩⟩⟩

/-! ## Leaf terms -/

/-- Type soundness for `.atom`. -/
private theorem atom_ok (ctx : Ctx) (a : Atom) : ExpOk ctx (.atom a) := by
  intro scope st ty out run typed eval
  obtain ⟨t, typedA, typed⟩ := bind_eq_ok typed
  cases pure_eq_ok typed
  simp only [Exp.eval, run.width, Option.map_eq_some_iff] at eval
  obtain ⟨v, got, rfl⟩ := eval
  exact .value run.ok (run.ok.atom ⟨a, t, v⟩ typedA got)

/-- Type soundness for `.bin`. -/
private theorem bin_ok (ctx : Ctx) (op : BinOp) (s : Scalar) (lhs rhs : Atom) :
    ExpOk ctx (.bin op s lhs rhs) := by
  intro scope st ty out run typed eval
  obtain ⟨_, typedL, typed⟩ := bind_eq_ok typed
  obtain ⟨_, typedR, typed⟩ := bind_eq_ok typed
  obtain ⟨t, binT, typed⟩ := bind_eq_ok typed
  cases pure_eq_ok typed
  simp only [Exp.eval, run.width] at eval
  split at eval <;> try cases eval
  rename_i a b gotA gotB
  obtain ⟨v, applied, rfl⟩ := Option.map_eq_some_iff.mp eval
  exact
    .value run.ok
      (binOp_ok ⟨op, s, a, b, t, v⟩
        ⟨run.ok.scalar ⟨lhs, s, a⟩ (expectAtom_ok typedL) gotA,
          run.ok.scalar ⟨rhs, s, b⟩ (expectAtom_ok typedR) gotB, binT, applied⟩)

/-- Type soundness for `.checked`. -/
private theorem checked_ok (ctx : Ctx) (op : CheckedOp) (s : Scalar) (lhs rhs : Atom) :
    ExpOk ctx (.checked op s lhs rhs) := by
  intro scope st ty out run typed eval
  obtain ⟨_, typedL, rest⟩ := bind_eq_ok typed
  obtain ⟨_, -, typed⟩ := bind_eq_ok rest
  obtain rfl : ty = some (.result .unit (.scalar s)) := by
    split at typed <;>
      first
      | exact pure_eq_ok typed
      | exact absurd typed throw_ne_ok
  simp only [Exp.eval, run.width] at eval
  split at eval <;> try cases eval
  rename_i a b gotA _
  obtain ⟨v, applied, rfl⟩ := Option.map_eq_some_iff.mp eval
  exact
    .value run.ok
      (checkedOp_ok ⟨op, s, a, b, v⟩ (run.ok.scalar ⟨lhs, s, a⟩ (expectAtom_ok typedL) gotA)
        applied)

/-- Type soundness for `.un`. -/
private theorem un_ok (ctx : Ctx) (op : UnOp) (s : Scalar) (arg : Atom) :
    ExpOk ctx (.un op s arg) := by
  intro scope st ty out run typed eval
  obtain ⟨_, typedA, typed⟩ := bind_eq_ok typed
  obtain ⟨t, unT, typed⟩ := bind_eq_ok typed
  cases pure_eq_ok typed
  simp only [Exp.eval, run.width] at eval
  split at eval <;> try cases eval
  rename_i a gotA
  obtain ⟨v, applied, rfl⟩ := Option.map_eq_some_iff.mp eval
  exact
    .value run.ok
      (unOp_ok ⟨op, s, a, t, v⟩
        ⟨run.ok.scalar ⟨arg, s, a⟩ (expectAtom_ok typedA) gotA, unT, applied⟩)

/-- Type soundness for `.read`. -/
private theorem read_ok (ctx : Ctx) (p : Place) : ExpOk ctx (.read p) := by
  intro scope st ty out run typed eval
  obtain ⟨t, typedP, typed⟩ := bind_eq_ok typed
  cases pure_eq_ok typed
  simp only [Exp.eval, run.width] at eval
  split at eval <;> try cases eval
  rename_i path resolved
  obtain ⟨v, got, rfl⟩ := Option.map_eq_some_iff.mp eval
  obtain ⟨w, got', ok⟩ := run.ok.store.get (run.ok.place p typedP resolved)
  rw [got] at got'
  cases got'
  exact .value run.ok ok

/-- Type soundness for `.borrow`. -/
private theorem borrow_ok (ctx : Ctx) (exclusive : Bool) (p : Place) :
    ExpOk ctx (.borrow exclusive p) := by
  intro scope st ty out run typed eval
  obtain ⟨t, typedP, checks⟩ := by simpa only [Check.typeOf, Lower.Sim.except_bind_ok] using typed
  obtain ⟨-, rest⟩ := Lower.Sim.expectWritableIf_ok ⟨scope.check, p, "`&mut`", exclusive⟩ checks
  obtain ⟨ok, hty⟩ := ite_throw_first rest
  cases hty
  simp only [Exp.eval, run.width, Option.map_eq_some_iff] at eval
  obtain ⟨path, resolved, rfl⟩ := eval
  exact .value run.ok (.of_refOk ⟨by simpa using ok, run.ok.place p typedP resolved⟩)

/-- Type soundness for `.borrow2`. -/
private theorem borrow2_ok (ctx : Ctx) (p q : Place) : ExpOk ctx (.borrow2 p q) := by
  intro scope st ty out run typed eval
  obtain ⟨tp, typedP, r1⟩ := bind_eq_ok typed
  obtain ⟨tq, typedQ, r2⟩ := bind_eq_ok r1
  obtain ⟨_, -, r3⟩ := bind_eq_ok r2
  obtain ⟨_, -, rest⟩ := bind_eq_ok r3
  obtain ⟨-, hty⟩ := ite_throw_first rest
  cases hty
  simp only [Exp.eval, run.width] at eval
  split at eval <;> try cases eval
  rename_i pp qp resolvedP resolvedQ
  split at eval <;> cases eval
  refine ⟨(run.ok.cells (st' := st.tick) rfl).store, _, rfl, fun holds => ?_⟩
  simp only [Check.localTyOk, Bool.and_eq_true, Bool.not_eq_true'] at holds
  exact
    (valOk_ref (by simp [Lower.Ty.holdsRef, Lower.Ty.holdsRef.TyList.holdsRef])).mpr
      (.inr
        ⟨⟨.ref true tp, .ref true tq, .ref pp, .ref qp⟩,
          ⟨rfl, rfl, ⟨holds.1, run.ok.place p typedP resolvedP⟩,
            ⟨holds.2, run.ok.place q typedQ resolvedQ⟩⟩⟩)

/-- Type soundness for `.slice`. -/
private theorem slice_ok (ctx : Ctx) (exclusive : Bool) (p : Place) (lo hi : Atom) :
    ExpOk ctx (.slice exclusive p lo hi) := by
  intro scope st ty out run typed eval
  obtain ⟨_, -, r1⟩ := bind_eq_ok typed
  obtain ⟨_, typedHi, r2⟩ := bind_eq_ok r1
  obtain ⟨t, typedP, typed⟩ := bind_eq_ok r2
  simp only [Exp.eval, run.width] at eval
  split at eval <;> try cases eval
  rename_i path l h resolved _ gotH
  have hLt : h < 2 ^ scope.check.width.bits := by
    simpa [Scalar.size, Width.max] using run.ok.scalar ⟨hi, .usize, h⟩ (expectAtom_ok typedHi) gotH
  have to := run.ok.place p typedP resolved
  obtain ⟨w, got, okW⟩ := run.ok.store.get to
  rw [got] at eval
  split at typed
  · obtain rfl :=
      pure_eq_ok (Lower.Sim.expectWritableIf_ok ⟨scope.check, p, "`&mut` slice", exclusive⟩ typed).2
    obtain ⟨noRef, fits⟩ := okW.plain (fun _ => by simp [RefOk]) nofun
    obtain ⟨elems, arr⟩ := fits_arr.mp fits
    rw [arr.valEq] at eval
    simp only at eval
    split at eval <;> cases eval
    have hLen := arr.lengthEq
    have hBound : h - l < 2 ^ scope.top.width.bits := by
      dsimp only
      omega
    exact
      .value run.ok (.of_refOk ⟨by simpa [Lower.Ty.holdsRef] using noRef, hBound, _, by omega, to⟩)
  · split at typed
    · exact absurd typed throw_ne_ok
    cases pure_eq_ok typed
    have ref := okW.asSlice
    cases w <;> simp only [RefOk] at ref
    simp only at eval
    obtain ⟨n, within, arrTo⟩ := ref.inArray
    split at eval <;> cases eval
    have hBound : h - l < 2 ^ scope.top.width.bits := by
      dsimp only
      omega
    exact .value run.ok (.of_refOk ⟨ref.noRef, hBound, n, by omega, arrTo⟩)
  · exact absurd typed throw_ne_ok

/-- Type soundness for `.len`. -/
private theorem len_ok (ctx : Ctx) (p : Place) : ExpOk ctx (.len p) := by
  intro scope st ty out run typed eval
  obtain ⟨t, typedP, typed⟩ := bind_eq_ok typed
  simp only [Exp.eval, run.width] at eval
  split at eval <;> try cases eval
  rename_i path resolved
  obtain ⟨w, got, okW⟩ := run.ok.store.get (run.ok.place p typedP resolved)
  rw [got] at eval
  split at typed
  · rename_i n
    split at typed
    · exact absurd typed (by simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind])
    rename_i small
    cases pure_eq_ok typed
    obtain ⟨-, fits⟩ := okW.plain (fun _ => by simp [RefOk]) nofun
    obtain ⟨elems, arr⟩ := fits_arr.mp fits
    rw [arr.valEq] at eval
    cases eval
    have hLen := arr.lengthEq
    have ltBits : elems.length < 2 ^ scope.check.width.bits := by
      simp at small
      omega
    exact .value run.ok (usize_ok ltBits)
  · cases pure_eq_ok typed
    have ref := okW.asSlice
    cases w <;> simp only [RefOk] at ref
    simp only at eval
    cases eval
    exact .value run.ok (usize_ok ref.lenLt)
  · exact absurd typed throw_ne_ok

/-- Type soundness for `.mk`. -/
private theorem mk_ok (ctx : Ctx) (ty : Ty) (args : List Atom) : ExpOk ctx (.mk ty args) := by
  intro scope st t out run typed eval
  obtain ⟨rfl, noRef, mkArgs⟩ := Lower.Sim.typed_mk typed
  obtain ⟨tys, checked, shape⟩ := mkArgs
  simp only [Exp.eval, run.width, Option.map_eq_some_iff] at eval
  obtain ⟨vs, got, rfl⟩ := eval
  have fit : Each (Fits · · scope.check.width) tys vs :=
    (run.ok.args checked got).mono fun t member v ok =>
      ok.fits
        (by
          rcases shape with ⟨fields, _, rfl, rfl⟩ | ⟨elem, _, rfl, rfl⟩
          · exact holdsRef_mem_false (by simpa [Lower.Ty.holdsRef] using noRef) member
          · rw [List.eq_of_mem_replicate member]
            simpa [Lower.Ty.holdsRef] using noRef)
  refine .value run.ok (.of_fits noRef ?_)
  rcases shape with ⟨_, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩
  · exact fits_struct.mpr ⟨vs, rfl, fit.fieldsFit⟩
  · exact fits_arr.mpr ⟨vs, ⟨rfl, by simpa using fit.length, fit.replicate⟩⟩

/-- Type soundness for `.ctor`. -/
private theorem ctor_ok (ctx : Ctx) (ty : Ty) (tag : Nat) (payload : Atom) :
    ExpOk ctx (.ctor ty tag payload) := by
  intro scope st t out run typed eval
  have tagLt : tag < 2 ^ scope.check.width.bits := by
    have typed' := typed
    simp only [Check.typeOf, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at typed'
    cases ty <;> simp only [] at typed' <;> (repeat' split at typed') <;> cases typed'
    rename_i hlt
    omega
  obtain ⟨rfl, noRef, hEnum⟩ := Lower.Sim.typed_ctor typed
  obtain ⟨payloads, _, hPayload⟩ := hEnum
  obtain ⟨pty, rfl, hChecked⟩ := hPayload
  obtain ⟨found, typedP⟩ := hChecked
  simp only [Exp.eval, run.width, Option.map_eq_some_iff] at eval
  obtain ⟨v, got, rfl⟩ := eval
  have ptyNoRef := holdsRef_get_false (by simpa [Lower.Ty.holdsRef] using noRef) found
  exact
    .value run.ok
      (.of_fits noRef
        (fits_enum.mpr
          ⟨tag, v, pty,
            ⟨rfl, tagLt, found, (run.ok.atom ⟨payload, pty, v⟩ typedP got).fits ptyNoRef⟩⟩))

/-- Type soundness for `.call`. -/
private theorem call_ok (ctx : Ctx) (callee : Callee) (sig : Sig) (args : List Atom) :
    ExpOk ctx (.call callee sig args) := by
  intro scope st t out run typed eval
  obtain ⟨rfl, checked⟩ := Lower.Sim.typed_call typed
  obtain ⟨params, noRef⟩ :
    (∀ ty ∈ sig.params, Borrow.NoAlias.paramTyOk ty = true) ∧
      Lower.Ty.holdsRef sig.result = false :=
    by
    simp only [Check.typeOf] at typed
    split at typed
    · exact absurd typed (by simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind])
    · exact Borrow.NoAlias.ofSig_ok ‹_›
  simp only [Exp.eval, run.width] at eval
  split at eval <;> try cases eval
  rename_i vals got
  split at eval <;> try cases eval
  rename_i passed passedIs
  split at eval <;> try cases eval
  rename_i r called
  obtain ⟨st', written, rfl⟩ := Option.map_eq_some_iff.mp eval
  have each := run.ok.args checked got
  have passedFit := passArgs_fits run.ok.store each params passedIs
  have callFits :
    Fits sig.result r.result scope.check.width ∧
      FinalsFit sig.params passed r.finals scope.check.width := by
    cases callee with
    | fn
      sym =>
      have passedCtx : Each (PassedFits · · ctx.width) sig.params passed := by
        rw [run.width]
        exact passedFit
      have hfit := run.calls sym sig (by simp [callSites]) passed st.world r passedCtx called
      rwa [run.width] at hfit
    | externC _
    | syscall
      _ =>
      have hfit :=
        callExtern_fits ⟨ctx, _, sig, passed, st.world, r⟩ (by simpa [Ctx.call] using called)
      rwa [run.width] at hfit
  have store := writeBack_ok run.ok.store each callFits.2 written
  exact ⟨⟨store.length, store.cells⟩, _, rfl, fun _ => .of_fits noRef callFits.1⟩

/-- Type soundness for `.ret`. -/
private theorem ret_ok (ctx : Ctx) (a : Atom) : ExpOk ctx (.ret a) := by
  intro scope st ty out run typed eval
  simp only [Exp.eval, run.width, Option.map_eq_some_iff] at eval
  obtain ⟨v, got, rfl⟩ := eval
  exact
    ⟨(run.ok.cells (st' := st.tick) rfl).store,
      (run.ok.atom ⟨a, scope.check.result, v⟩ (Lower.Sim.typed_ret typed) got).fits run.result⟩

/-! ## Compound terms (single-pass `ExpOk` + `VisitsTyped`) -/

/-- A normal value returned from a popped sub-expression points below the enclosing scope's cells. -/
private theorem below_pop {ctx : Ctx} {target : RunTarget} {outBody : Outcome}
    (run : Run ctx target.scope target.exp target.st)
    (mem : ⟨target.exp, target.st⟩ ∈ visits ctx target.exp target.st)
    (eval : target.exp.eval ctx target.st = some outBody.pop) :
    ∀ w, outBody.signal = .normal w → pointsBelow target.scope.tys.length w = true := by
  intro w normal
  have h :=
    run.below ⟨target.exp, target.st⟩ mem w outBody.state.pop
      (by
        rcases outBody with ⟨_, _⟩
        cases normal
        exact eval)
  have hlen := run.ok.store.length
  dsimp only [Scope.env] at hlen
  rwa [hlen] at h

/-- Unpacked typing facts for a checked assignment `.assign p rhs`. This is proof-only evidence. -/
private structure AssignTyped (c : Check.Ctx) (p : Place) (rhs : Exp) (ty : Option Ty)
    (targetTy : Ty) (rhsTy : Option Ty) : Prop where
  /-- the place checks to `targetTy` -/
  placeTyped : Check.placeTy c p = .ok targetTy
  /-- `targetTy` holds no reference -/
  noRef : Lower.Ty.holdsRef targetTy = false
  /-- the right-hand side checks to `rhsTy` -/
  rhsTyped : Check.typeOf c rhs = .ok rhsTy
  /-- whenever `rhs` finishes with `r`, `r = targetTy` and `ty = some .unit` -/
  someRhs : ∀ r, rhsTy = some r → r = targetTy ∧ ty = some .unit

/-- A checked assignment `.assign p rhs` yields an `AssignTyped` witness. -/
private theorem unpack_assign {c : Check.Ctx} {p : Place} {rhs : Exp} {ty : Option Ty}
    (typed : Check.typeOf c (.assign p rhs) = .ok ty) : ∃ t tyR, AssignTyped c p rhs ty t tyR := by
  simp only [Check.typeOf] at typed
  obtain ⟨_, -, rest⟩ := bind_eq_ok typed
  obtain ⟨t, typedP, rest⟩ := bind_eq_ok rest
  split at rest
  · exact absurd rest throw_ne_ok
  rename_i noRef
  split at rest
  · exact absurd rest throw_ne_ok
  obtain ⟨tyR, typedR, rest⟩ := bind_eq_ok rest
  refine ⟨t, tyR, ⟨typedP, by simpa using noRef, typedR, fun r hr => ?_⟩⟩
  rw [hr] at rest
  simp only at rest
  split at rest
  · rename_i eq
    cases pure_eq_ok rest
    exact ⟨by simpa using eq, rfl⟩
  · exact absurd rest throw_ne_ok

/-- Unpacked branch types for a checked `if`-expression. This is proof-only evidence. -/
private structure IteTypes (c : Check.Ctx) (thenBranch elseBranch : Exp) (ty tt te : Option Ty) :
    Prop where
  /-- the `then` branch checks to `tt` -/
  thenTyped : Check.typeOf c thenBranch = .ok tt
  /-- the `else` branch checks to `te` -/
  elseTyped : Check.typeOf c elseBranch = .ok te
  /-- a normal `then` type equals `ty` -/
  joinThen : ∀ t, tt = some t → ty = some t
  /-- a normal `else` type equals `ty` -/
  joinElse : ∀ t, te = some t → ty = some t

/-- A checked `.ite` expression yields an `IteTypes` witness. -/
private theorem unpack_ite {c : Check.Ctx} {cond : Atom} {thenBranch elseBranch : Exp}
    {ty : Option Ty} (typed : Check.typeOf c (.ite cond thenBranch elseBranch) = .ok ty) :
    ∃ tt te, IteTypes c thenBranch elseBranch ty tt te := by
  obtain ⟨_, -, h⟩ := bind_eq_ok typed
  obtain ⟨tt, typedT, h⟩ := bind_eq_ok h
  obtain ⟨te, typedE, joined⟩ := bind_eq_ok h
  obtain ⟨jT, jE⟩ := Borrow.NoAlias.join_ok joined
  exact ⟨tt, te, ⟨typedT, typedE, jT, jE⟩⟩

/-- Unpacked arm and default branch types of a checked `switch` expression. This is proof-only
evidence. -/
private structure SwitchTypes (c : Check.Ctx) (n : Nat) (arms : ExpList) (dflt : Exp)
    (ty armsT dfltT : Option Ty) : Prop where
  /-- the arms check to `armsT` -/
  armsTyped : Check.casesTy c n arms = .ok armsT
  /-- the default branch checks to `dfltT` -/
  dfltTyped : Check.typeOf c dflt = .ok dfltT
  /-- a normal arm type equals `ty` -/
  joinArms : ∀ t, armsT = some t → ty = some t
  /-- a normal default type equals `ty` -/
  joinDflt : ∀ t, dfltT = some t → ty = some t

/-- A checked `.switch` expression yields a `SwitchTypes` witness. -/
private theorem unpack_switch {c : Check.Ctx} {hd : SwitchHead} {arms : ExpList} {dflt : Exp}
    {ty : Option Ty} (typed : Check.typeOf c (.switch hd.scrut hd.cases arms dflt) = .ok ty) :
    ∃ armsT dfltT, SwitchTypes c hd.cases.length arms dflt ty armsT dfltT := by
  simp only [Check.typeOf] at typed
  obtain ⟨scrutTy, -, rest⟩ := bind_eq_ok typed
  cases scrutTy with
  | scalar s =>
    simp only at rest
    split at rest
    · obtain ⟨armsT, typedArms, rest⟩ := bind_eq_ok rest
      obtain ⟨dfltT, typedDflt, joined⟩ := bind_eq_ok rest
      obtain ⟨jA, jD⟩ := Borrow.NoAlias.join_ok joined
      exact ⟨armsT, dfltT, ⟨typedArms, typedDflt, jA, jD⟩⟩
    · exact absurd rest throw_ne_ok
  | _ => exact absurd rest throw_ne_ok

/-- Inputs for entering the body of a `.letIn` after its bound expression finishes normally. This
is data. -/
private structure LetEnterSite where
  /-- the enclosing scope -/
  scope : Scope
  /-- the bound variable's type -/
  ty : Ty
  /-- the bound expression -/
  bound : Exp
  /-- the body expression -/
  body : Exp
  /-- the store state at `.letIn` entry -/
  st : State
  /-- the checked type of `.letIn` -/
  resTy : Option Ty
  /-- the checked type of `bound` -/
  boundTy : Option Ty
  /-- the value produced by `bound` -/
  val : Val
  /-- the store state after `bound` -/
  st' : State

/-- Evidence for entering the body of a `.letIn`. This is proof-only evidence. -/
private structure LetEnterPremises (ctx : Ctx) (s : LetEnterSite) : Prop where
  /-- `Run` holds for `.letIn` at `s.st` -/
  run : Run ctx s.scope (.letIn s.ty s.bound s.body) s.st
  /-- `.letIn` checks to `s.resTy` -/
  typed : Check.typeOf s.scope.check (.letIn s.ty s.bound s.body) = .ok s.resTy
  /-- normal completion of `s.bound` constrains `s.ty` and checks `s.body` -/
  someImp :
    ∀ tv,
      s.boundTy = some tv →
        tv = s.ty ∧ Check.typeOf (s.scope.push ⟨s.ty, .local⟩).check s.body = .ok s.resTy
  /-- `s.bound` evaluates normally to `(s.val, s.st')` -/
  evalB : s.bound.eval ctx s.st.tick = some ⟨.normal s.val, s.st'⟩
  /-- `Post` holds for `s.bound`'s outcome -/
  postB : Post s.scope s.boundTy ⟨.normal s.val, s.st'⟩

/-- Entering the body of a `.letIn` establishes its typing and `Run` in the extended scope. -/
private theorem letIn_enter {ctx : Ctx} {s : LetEnterSite} (pre : LetEnterPremises ctx s) :
    Check.typeOf (s.scope.push ⟨s.ty, .local⟩).check s.body = .ok s.resTy ∧
      Run ctx (s.scope.push ⟨s.ty, .local⟩) s.body (s.st'.push s.val) := by
  have holdsOk : Check.localTyOk s.ty = true := by
    have ht := pre.typed
    cases h : Check.localTyOk s.ty
    · simp [Check.typeOf, h, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at ht
    · rfl
  obtain ⟨storeB, sigB⟩ := pre.postB
  obtain ⟨tv, htv, okV⟩ := sigB
  obtain ⟨eqTy, typedBody⟩ := pre.someImp tv htv
  rw [eqTy] at okV
  exact
    ⟨typedBody,
      pre.run.sub (parent := ⟨s.scope, .letIn s.ty s.bound s.body, s.st⟩) (child :=
        ⟨s.scope.push ⟨s.ty, .local⟩, s.body, s.st'.push s.val⟩)
        ⟨Scope.Ok.push ⟨pre.run.ok.vars, storeB⟩ (okV holdsOk), rfl, rfl, fun _ m => by
          simp [visits, pre.evalB, m], fun _ m => by simp [callSites, m]⟩⟩

/-- Single-pass soundness for `.letIn`. -/
private theorem letIn_sound {ctx : Ctx} {ty : Ty} {bound body : Exp} (sBound : ExpSound ctx bound)
    (sBody : ExpSound ctx body) : ExpSound ctx (.letIn ty bound body) := by
  refine ⟨fun scope st t out run typed eval => ?_, fun scope st t run typed x member => ?_⟩
  · obtain ⟨tb, hLet⟩ := Lower.Sim.typed_let typed
    have runB :=
      run.tickSub (e' := bound) ⟨fun _ m => by simp [visits, m], fun _ m => by simp [callSites, m]⟩
    simp only [Exp.eval] at eval
    split at eval
    · rename_i v st' evalB
      obtain ⟨o, evalBody, rfl⟩ := Option.map_eq_some_iff.mp eval
      obtain ⟨typedBody, runBody⟩ :=
        letIn_enter (s := ⟨scope, ty, bound, body, st, t, tb, v, st'⟩)
          ⟨run, typed, hLet.someImp, evalB, sBound.1 _ _ tb _ runB hLet.bound evalB⟩
      exact
        (sBody.1 _ _ t o runBody typedBody evalBody).pop
          (below_pop (target := ⟨scope, .letIn ty bound body, st⟩) run (by simp [visits])
            (by simp [Exp.eval, evalB, evalBody]))
    · rename_i notNorm evalB
      cases eval
      exact (sBound.1 _ _ tb _ runB hLet.bound evalB).ofExit notNorm
    · cases eval
  · obtain ⟨tb, hLet⟩ := Lower.Sim.typed_let typed
    have runB :=
      run.tickSub (e' := bound) ⟨fun _ m => by simp [visits, m], fun _ m => by simp [callSites, m]⟩
    simp only [visits, List.mem_cons, List.mem_append] at member
    rcases member with (rfl | member) | member
    · exact ⟨scope, t, ⟨run, typed⟩⟩
    · exact sBound.2 scope st.tick tb runB hLet.bound x member
    cases evalB : bound.eval ctx st.tick with
    | none => simp [evalB] at member
    | some outB =>
      rcases outB with ⟨signal, st'⟩
      cases signal <;> simp only [evalB, List.not_mem_nil] at member
      obtain ⟨typedBody, runBody⟩ :=
        letIn_enter (s := ⟨scope, ty, bound, body, st, t, tb, _, st'⟩)
          ⟨run, typed, hLet.someImp, evalB, sBound.1 _ _ tb _ runB hLet.bound evalB⟩
      exact sBody.2 _ _ t runBody typedBody x member

/-- Single-pass soundness for `.assign`. -/
private theorem assign_sound {ctx : Ctx} {p : Place} {rhs : Exp} (sRhs : ExpSound ctx rhs) :
    ExpSound ctx (.assign p rhs) := by
  refine ⟨fun scope st ty out run typed eval => ?_, fun scope st ty run typed x member => ?_⟩
  · obtain ⟨t, tyR, ta⟩ := unpack_assign typed
    have runR :=
      run.tickSub (e' := rhs) ⟨fun _ m => by simp [visits, m], fun _ m => by simp [callSites, m]⟩
    simp only [Exp.eval] at eval
    split at eval
    · rename_i v st1 evalR
      split at eval <;> try cases eval
      rename_i path resolved
      obtain ⟨st2, written, rfl⟩ := Option.map_eq_some_iff.mp eval
      have postR := sRhs.1 _ _ tyR _ runR ta.rhsTyped evalR
      obtain ⟨r, rfl, okV⟩ := postR.2
      obtain ⟨rfl, rfl⟩ := ta.someRhs r rfl
      have okR : scope.Ok st1 := ⟨run.ok.vars, postR.1⟩
      rw [run.width] at resolved
      exact
        ⟨postR.1.set (w := ⟨path, _, v⟩)
            ⟨okR.place p ta.placeTyped resolved, ta.noRef,
              (okV (localTyOk_of_noRef ta.noRef)).fits ta.noRef⟩
            written,
          _, rfl, fun _ => .of_fits rfl (fits_unit.mpr rfl)⟩
    · rename_i notNorm evalR
      cases eval
      exact (sRhs.1 _ _ tyR _ runR ta.rhsTyped evalR).ofExit notNorm
    · cases eval
  · obtain ⟨_, tyR, ta⟩ := unpack_assign typed
    simp only [visits, List.mem_cons] at member
    rcases member with rfl | member
    · exact ⟨scope, ty, ⟨run, typed⟩⟩
    · exact
        sRhs.2 scope st.tick tyR
          (run.tickSub ⟨fun _ m => by simp [visits, m], fun _ m => by simp [callSites, m]⟩)
          ta.rhsTyped x member

/-- Single-pass soundness for `.seq`. -/
private theorem seq_sound {ctx : Ctx} {first second : Exp} (sFirst : ExpSound ctx first)
    (sSecond : ExpSound ctx second) : ExpSound ctx (.seq first second) := by
  refine ⟨fun scope st ty out run typed eval => ?_, fun scope st ty run typed x member => ?_⟩
  · obtain ⟨⟨tf, typedF⟩, same⟩ := Borrow.NoAlias.typeOf_seq typed
    have runF :=
      run.tickSub (e' := first) ⟨fun _ m => by simp [visits, m], fun _ m => by simp [callSites, m]⟩
    simp only [Exp.eval] at eval
    split at eval
    · rename_i v st1 evalF
      have postF := sFirst.1 _ _ tf _ runF typedF evalF
      obtain ⟨t, rfl, -⟩ := postF.2
      rw [same t typedF] at typed
      have runS :=
        run.sub (parent := ⟨scope, .seq first second, st⟩) (child := ⟨scope, second, st1⟩)
          ⟨⟨run.ok.vars, postF.1⟩, rfl, rfl, fun _ m => by simp [visits, evalF, m], fun _ m => by
            simp [callSites, m]⟩
      exact sSecond.1 scope st1 ty out runS typed eval
    · rename_i notNorm evalF
      cases eval
      exact (sFirst.1 _ _ tf _ runF typedF evalF).ofExit notNorm
    · cases eval
  · obtain ⟨⟨tf, typedF⟩, same⟩ := Borrow.NoAlias.typeOf_seq typed
    have runF :=
      run.tickSub (e' := first) ⟨fun _ m => by simp [visits, m], fun _ m => by simp [callSites, m]⟩
    simp only [visits, List.mem_cons, List.mem_append] at member
    rcases member with (rfl | member) | member
    · exact ⟨scope, ty, ⟨run, typed⟩⟩
    · exact sFirst.2 scope st.tick tf runF typedF x member
    cases evalF : first.eval ctx st.tick with
    | none => simp [evalF] at member
    | some outF =>
      rcases outF with ⟨signal, st'⟩
      cases signal <;> simp only [evalF, List.not_mem_nil] at member
      have postF := sFirst.1 _ _ tf _ runF typedF evalF
      obtain ⟨t, rfl, -⟩ := postF.2
      rw [same t typedF] at typed
      have runS :=
        run.sub (parent := ⟨scope, .seq first second, st⟩) (child := ⟨scope, second, st'⟩)
          ⟨⟨run.ok.vars, postF.1⟩, rfl, rfl, fun _ m => by simp [visits, evalF, m], fun _ m => by
            simp [callSites, m]⟩
      exact sSecond.2 scope st' ty runS typed x member

/-- Single-pass soundness for `.ite`. -/
private theorem ite_sound {ctx : Ctx} {cond : Atom} {a b : Exp} (sA : ExpSound ctx a)
    (sB : ExpSound ctx b) : ExpSound ctx (.ite cond a b) := by
  refine ⟨fun scope st ty out run typed eval => ?_, fun scope st ty run typed x member => ?_⟩
  · obtain ⟨tt, te, br⟩ := unpack_ite typed
    simp only [Exp.eval] at eval
    split at eval
    · rename_i chosen
      exact
        (sA.1 scope st.tick tt out
              (run.tickSub
                ⟨fun _ m => by simp [visits, chosen, m], fun _ m => by simp [callSites, m]⟩)
              br.thenTyped eval).mono
          br.joinThen
    · rename_i chosen
      exact
        (sB.1 scope st.tick te out
              (run.tickSub
                ⟨fun _ m => by simp [visits, chosen, m], fun _ m => by simp [callSites, m]⟩)
              br.elseTyped eval).mono
          br.joinElse
    · cases eval
  · obtain ⟨tt, te, br⟩ := unpack_ite typed
    simp only [visits, List.mem_cons] at member
    rcases member with rfl | member
    · exact ⟨scope, ty, ⟨run, typed⟩⟩
    split at member
    · rename_i chosen
      exact
        sA.2 scope st.tick tt
          (run.tickSub ⟨fun _ m => by simp [visits, chosen, m], fun _ m => by simp [callSites, m]⟩)
          br.thenTyped x member
    · rename_i chosen
      exact
        sB.2 scope st.tick te
          (run.tickSub ⟨fun _ m => by simp [visits, chosen, m], fun _ m => by simp [callSites, m]⟩)
          br.elseTyped x member
    · simp at member

/-- Evidence for entering a matched `matchEnum` arm with payload type `pty` and arm type `tk`.
This is proof-only evidence. -/
private structure MatchArmReady (ctx : Ctx) (scope : Scope) (st : State) (ty : Option Ty)
    (payload : Val) (arm : Exp) (pty : Ty) (tk : Option Ty) : Prop where
  /-- the arm satisfies `Run` in the payload-extended scope -/
  armRun : Run ctx (scope.push ⟨pty, .payload⟩) arm (st.tick.push payload)
  /-- the arm checks to `tk` in the payload-extended scope -/
  armTyped : Check.typeOf (scope.push ⟨pty, .payload⟩).check arm = .ok tk
  /-- any normal arm type equals `ty` -/
  joined : ∀ u, tk = some u → ty = some u

/-- Inputs for entering a matched `.matchEnum` arm. This is data. -/
private structure MatchEnumSite where
  /-- the enclosing scope -/
  scope : Scope
  /-- the scrutinee place -/
  scrut : Place
  /-- the enum match arms -/
  arms : ExpList
  /-- the store state at `.matchEnum` entry -/
  st : State
  /-- the checked type of `.matchEnum` -/
  ty : Option Ty
  /-- the resolved scrutinee path -/
  path : Path
  /-- the matched enum variant tag -/
  tag : Nat
  /-- the matched enum variant payload -/
  payload : Val
  /-- the selected arm expression -/
  arm : Exp

/-- Evidence for entering a matched `.matchEnum` arm. This is proof-only evidence. -/
private structure MatchEnumPremises (ctx : Ctx) (s : MatchEnumSite) : Prop where
  /-- `Run` holds for `.matchEnum` at `s.st` -/
  run : Run ctx s.scope (.matchEnum s.scrut s.arms) s.st
  /-- `.matchEnum` checks to `s.ty` -/
  typed : Check.typeOf s.scope.check (.matchEnum s.scrut s.arms) = .ok s.ty
  /-- `s.scrut` resolves to `s.path` -/
  resolved : s.scrut.resolve ctx.width s.st = some s.path
  /-- `s.path` holds the enum variant `(s.tag, s.payload)` -/
  got : s.st.get s.path = some (.enum s.tag s.payload)
  /-- arm `s.tag` of `s.arms` is `s.arm` -/
  found : armAt s.arms s.tag = some s.arm

/-- Entering a matched arm of `.matchEnum` yields `MatchArmReady`. -/
private theorem matchEnum_enter {ctx : Ctx} {s : MatchEnumSite} (pre : MatchEnumPremises ctx s) :
    ∃ pty tk, MatchArmReady ctx s.scope s.st s.ty s.payload s.arm pty tk := by
  obtain ⟨t, typedP, typed'⟩ := bind_eq_ok pre.typed
  split at typed'
  rotate_left
  · exact absurd typed' throw_ne_ok
  have at_ := armAt_some pre.found
  have resolved' : s.scrut.resolve s.scope.check.width s.st = some s.path := by
    rw [← pre.run.width]
    exact pre.resolved
  obtain ⟨w, got', okW⟩ := pre.run.ok.store.get (pre.run.ok.place s.scrut typedP resolved')
  rw [pre.got] at got'
  cases got'
  obtain ⟨noRef, fits⟩ := okW.plain (fun _ => by simp [RefOk]) nofun
  obtain ⟨_, _, hEnum⟩ := fits_enum.mp fits
  obtain ⟨pty, ef⟩ := hEnum
  have same := ef.valEq
  cases same
  obtain ⟨tk, typedArm, joined⟩ := Lower.Sim.armsTy_at typed' pre.found ef.payloadAt
  have okP : ValOk s.scope.top pty s.payload :=
    .of_fits (holdsRef_get_false (by simpa [Lower.Ty.holdsRef] using noRef) ef.payloadAt)
      ef.payloadFits
  exact
    ⟨pty, tk,
      ⟨pre.run.sub (parent := ⟨s.scope, .matchEnum s.scrut s.arms, s.st⟩) (child :=
          ⟨s.scope.push ⟨pty, .payload⟩, s.arm, s.st.tick.push s.payload⟩)
          ⟨Scope.Ok.push (pre.run.ok.cells (st' := s.st.tick) rfl) okP, rfl, rfl, fun _ m => by
            simp [visits, pre.resolved, pre.got, at_.visit, m], fun _ m => by
            simp [callSites, at_.calls _ m]⟩,
        typedArm, joined⟩⟩

/-- Single-pass soundness for `.matchEnum`. -/
private theorem matchEnum_sound {ctx : Ctx} {scrut : Place} {arms : ExpList}
    (sArms : ArmsSound ctx arms) : ExpSound ctx (.matchEnum scrut arms) := by
  refine ⟨fun scope st ty out run typed eval => ?_, fun scope st ty run typed x member => ?_⟩
  · simp only [Exp.eval] at eval
    cases resolved : scrut.resolve ctx.width st <;> simp only [resolved, reduceCtorEq] at eval
    rename_i path
    cases got : st.get path <;> simp only [got, reduceCtorEq] at eval
    rename_i scrutVal
    cases scrutVal <;> simp only [reduceCtorEq] at eval
    rename_i tag payload
    obtain ⟨o, ranArm, rfl⟩ := Option.map_eq_some_iff.mp eval
    obtain ⟨arm, hat, evalA⟩ := ExpList.evalArm_eq_some_iff.mp ranArm
    have found : armAt arms tag = some arm := by rwa [armAt_eq]
    obtain ⟨pty, tk, ready⟩ :=
      matchEnum_enter (s := ⟨scope, scrut, arms, st, ty, path, tag, payload, arm⟩)
        ⟨run, typed, resolved, got, found⟩
    exact
      (((sArms.at found).1 _ _ tk o ready.armRun ready.armTyped evalA).pop
            (below_pop (target := ⟨scope, .matchEnum scrut arms, st⟩) run (by simp [visits])
              (by simp [Exp.eval, resolved, got, ExpList.evalArm_of_armAt hat, evalA]))).mono
        ready.joined
  · simp only [visits, List.mem_cons] at member
    rcases member with rfl | member
    · exact ⟨scope, ty, ⟨run, typed⟩⟩
    split at member <;> try simp at member
    rename_i path resolved
    split at member <;> try simp at member
    rename_i tag payload got
    cases found : armAt arms tag with
    | none => simp [visitArm_none found] at member
    | some arm =>
      rw [visitArm_of_armAt found] at member
      obtain ⟨pty, tk, ready⟩ :=
        matchEnum_enter (s := ⟨scope, scrut, arms, st, ty, path, tag, payload, arm⟩)
          ⟨run, typed, resolved, got, found⟩
      exact (sArms.at found).2 _ _ tk ready.armRun ready.armTyped x member

/-- Single-pass soundness for `.switch`. -/
private theorem switch_sound {ctx : Ctx} {hd : SwitchHead} {arms : ExpList} {dflt : Exp}
    (sArms : ArmsSound ctx arms) (sDflt : ExpSound ctx dflt) :
    ExpSound ctx (.switch hd.scrut hd.cases arms dflt) := by
  refine ⟨fun scope st ty out run typed eval => ?_, fun scope st ty run typed x member => ?_⟩
  · obtain ⟨armsT, dfltT, sw⟩ := unpack_switch (hd := hd) typed
    simp only [Exp.eval] at eval
    split at eval <;> try cases eval
    rename_i n gotN
    split at eval
    · rename_i k first
      obtain ⟨arm, hat, evalA⟩ := ExpList.evalArm_eq_some_iff.mp eval
      have found : armAt arms k = some arm := by rwa [armAt_eq]
      have at_ := armAt_some found
      obtain ⟨tk, typedArm, sub⟩ := Lower.Sim.casesTy_at sw.armsTyped found
      exact
        (((sArms.at found).1 scope st.tick tk out
                  (run.tickSub
                    ⟨fun _ m => by simp [visits, gotN, first, at_.visit, m], fun _ m => by
                      simp [callSites, at_.calls _ m]⟩)
                  typedArm evalA).mono
              sub).mono
          sw.joinArms
    · rename_i none'
      exact
        (sDflt.1 scope st.tick dfltT out
              (run.tickSub
                ⟨fun _ m => by simp [visits, gotN, none', m], fun _ m => by simp [callSites, m]⟩)
              sw.dfltTyped eval).mono
          sw.joinDflt
  · obtain ⟨_, dfltT, sw⟩ := unpack_switch (hd := hd) typed
    simp only [visits, List.mem_cons] at member
    rcases member with rfl | member
    · exact ⟨scope, ty, ⟨run, typed⟩⟩
    split at member <;> try simp at member
    rename_i n gotN
    split at member
    · rename_i k first
      cases found : armAt arms k with
      | none => simp [visitArm_none found] at member
      | some arm =>
        rw [visitArm_of_armAt found] at member
        have at_ := armAt_some found
        obtain ⟨tk, typedArm, -⟩ := Lower.Sim.casesTy_at sw.armsTyped found
        exact
          (sArms.at found).2 scope st.tick tk
            (run.tickSub
              ⟨fun _ m => by simp [visits, gotN, first, at_.visit, m], fun _ m => by
                simp [callSites, at_.calls _ m]⟩)
            typedArm x member
    · rename_i none'
      exact
        sDflt.2 scope st.tick dfltT
          (run.tickSub
            ⟨fun _ m => by simp [visits, gotN, none', m], fun _ m => by simp [callSites, m]⟩)
          sw.dfltTyped x member

/-- One iteration step of a `.loop` body with counter type `s`. -/
private abbrev loopStep (ctx : Ctx) (s : Scalar) (body : Exp) : Nat → State → Option Outcome :=
  fun i s' => (body.eval ctx (s'.push (.scalar s i))).map Outcome.pop

/-- Visits produced by iterating a `.loop` body with counter type `s`. -/
private abbrev loopVisits (ctx : Ctx) (s : Scalar) (body : Exp) (count counter : Nat) (st : State) :
    List Visit :=
  visitIterate (fun i s' => visits ctx body (s'.push (.scalar s i))) (loopStep ctx s body) count
    counter st

/-- Typing and `Run` obligations for entering a `.loop` body at any counter below `hi`. This is
proof-only evidence. -/
private structure LoopBodyOk (ctx : Ctx) (scope : Scope) (s : Scalar) (body : Exp) (hi : Nat) :
    Prop where
  /-- the loop body checks in the counter-extended loop scope -/
  typed : ∃ tb, Check.typeOf ((scope.push ⟨.scalar s, .counter⟩).withLoop true).check body = .ok tb
  /-- any counter `i < hi` with a well-typed store and value-below visits satisfies `Run` -/
  runBody :
    ∀ i st,
      i < hi →
        StoreOk scope.env st →
        (∀ x ∈ visits ctx body (st.push (.scalar s i)), x.valueBelow ctx) →
        Run ctx ((scope.push ⟨.scalar s, .counter⟩).withLoop true) body (st.push (.scalar s i))

/-- Entry premises for one `iterate_sound` step. This is proof-only evidence. -/
private structure LoopIterPremises (ctx : Ctx) (scope : Scope) (s : Scalar) (body : Exp)
    (hi count counter : Nat) (st : State) : Prop where
  /-- either no iterations remain or every counter stays below `hi` -/
  within : count = 0 ∨ counter + count ≤ hi
  /-- the store satisfies `StoreOk` -/
  store : StoreOk scope.env st
  /-- every visit produced by the remaining iterations has values below its cells -/
  below : ∀ x ∈ loopVisits ctx s body count counter st, x.valueBelow ctx

/-- Combined postcondition and visit typing for loop iteration. This is proof-only evidence. -/
private structure LoopIterSound (ctx : Ctx) (scope : Scope) (s : Scalar) (body : Exp)
    (count counter : Nat) (st : State) : Prop where
  /-- any completed loop outcome satisfies `Post scope (some .unit)` -/
  post :
    ∀ out,
      Exp.iterate (loopStep ctx s body) count counter st = some out → Post scope (some .unit) out
  /-- every visit during the loop iterations is `Typed` -/
  typed : ∀ x ∈ loopVisits ctx s body count counter st, Typed ctx x

/-- Single-pass loop iteration soundness, proving `Post` and `Typed` for all visits in one
induction on the remaining iteration count. -/
private theorem iterate_sound {ctx : Ctx} {scope : Scope} {s : Scalar} {body : Exp} {hi : Nat}
    (sBody : ExpSound ctx body) :
    LoopBodyOk ctx scope s body hi →
      ∀ count counter st,
        LoopIterPremises ctx scope s body hi count counter st →
          LoopIterSound ctx scope s body count counter st
  | _, 0, _, _, pre =>
    ⟨fun out h => by
      cases h
      exact ⟨pre.store, _, rfl, fun _ => .of_fits rfl (fits_unit.mpr rfl)⟩, fun _ m => by
      simp [loopVisits, visitIterate] at m⟩
  | bodyOk, count + 1, counter, st, pre => by
    obtain ⟨tb, typed⟩ := bodyOk.typed
    have below0 : ∀ x ∈ visits ctx body (st.push (.scalar s counter)), x.valueBelow ctx :=
      fun x m => pre.below x (by simp [loopVisits, visitIterate, m])
    have run :=
      bodyOk.runBody counter st (by rcases pre.within with h | h <;> omega) pre.store below0
    cases evalBody : body.eval ctx (st.push (.scalar s counter)) with
    | none =>
      refine ⟨fun out h => by simp [Exp.iterate, loopStep, evalBody] at h, fun x m => ?_⟩
      simp only [loopVisits, visitIterate, loopStep, evalBody, Option.map_none,
        List.append_nil] at m
      exact sBody.2 _ _ tb run typed x m
    | some outBody =>
      have postB := sBody.1 _ _ tb outBody run typed evalBody
      rcases outBody with ⟨signal, st'⟩
      cases signal with
      | normal _
      | cont =>
        have belowRest :
          ∀ x ∈ loopVisits ctx s body count (counter + 1) st'.pop, x.valueBelow ctx := fun x m =>
          pre.below x (by simp [loopVisits, visitIterate, loopStep, evalBody, Outcome.pop, m])
        have ih :=
          iterate_sound sBody bodyOk count (counter + 1) st'.pop
            ⟨by rcases pre.within with h | h <;> omega, postB.1.pop, belowRest⟩
        refine
          ⟨fun out h =>
            ih.post out (by simpa [Exp.iterate, loopStep, evalBody, Outcome.pop] using h),
            fun x m => ?_⟩
        simp only [loopVisits, visitIterate, loopStep, evalBody, Option.map_some, Outcome.pop,
          List.mem_append] at m
        exact m.elim (sBody.2 _ _ tb run typed x) (ih.typed x)
      | brk =>
        refine ⟨fun out h => ?_, fun x m => ?_⟩
        · simp only [Exp.iterate, loopStep, evalBody, Option.map_some, Outcome.pop,
            Option.some.injEq] at h
          subst h
          exact ⟨postB.1.pop, _, rfl, fun _ => .of_fits rfl (fits_unit.mpr rfl)⟩
        · simp only [loopVisits, visitIterate, loopStep, evalBody, Option.map_some, Outcome.pop,
            List.append_nil] at m
          exact sBody.2 _ _ tb run typed x m
      | ret v =>
        refine ⟨fun out h => ?_, fun x m => ?_⟩
        · simp only [Exp.iterate, loopStep, evalBody, Option.map_some, Outcome.pop,
            Option.some.injEq] at h
          subst h
          exact ⟨postB.1.pop, postB.2⟩
        · simp only [loopVisits, visitIterate, loopStep, evalBody, Option.map_some, Outcome.pop,
            List.append_nil] at m
          exact sBody.2 _ _ tb run typed x m

/-- Inputs for entering a `.loop` expression. This is data. -/
private structure LoopEnterSite where
  /-- the enclosing scope -/
  scope : Scope
  /-- the loop counter scalar type -/
  scalar : Scalar
  /-- the lower bound atom -/
  lo : Atom
  /-- the upper bound atom -/
  hi : Atom
  /-- the iteration limit -/
  limit : Nat
  /-- the loop body expression -/
  body : Exp
  /-- the store state at `.loop` entry -/
  st : State
  /-- the checked type of `.loop` -/
  ty : Option Ty
  /-- the evaluated upper bound numeral -/
  hVal : Nat

/-- Evidence for entering a `.loop` expression. This is proof-only evidence. -/
private structure LoopEnterPremises (ctx : Ctx) (e : LoopEnterSite) : Prop where
  /-- `Run` holds for `.loop` at `e.st` -/
  run : Run ctx e.scope (.loop e.scalar e.lo e.hi e.limit e.body) e.st
  /-- `.loop` checks to `e.ty` -/
  typed : Check.typeOf e.scope.check (.loop e.scalar e.lo e.hi e.limit e.body) = .ok e.ty
  /-- `e.hi` evaluates to `e.hVal` -/
  gotH : e.hi.evalScalar ctx.width e.st.cells e.scalar = some e.hVal

/-- Result of entering a checked `.loop`: its type is `some .unit` and its body satisfies
`LoopBodyOk`. This is proof-only evidence. -/
private structure LoopEnterReady (ctx : Ctx) (e : LoopEnterSite) : Prop where
  /-- the loop's checked type is `some .unit` -/
  tyUnit : e.ty = some .unit
  /-- the loop body satisfies `LoopBodyOk` below `e.hVal` -/
  bodyOk : LoopBodyOk ctx e.scope e.scalar e.body e.hVal

/-- Entering a checked `.loop` yields `LoopEnterReady`. -/
private theorem loop_enter {ctx : Ctx} {e : LoopEnterSite} (pre : LoopEnterPremises ctx e) :
    LoopEnterReady ctx e := by
  obtain ⟨tyUnit, -, typedBody⟩ :=
    Lower.Sim.typed_loop ⟨e.scalar, e.lo, e.hi, e.limit, e.body⟩ pre.typed
  have typedHi : Check.atomTy e.scope.check e.hi = .ok (.scalar e.scalar) := by
    obtain ⟨_, -, t1⟩ := bind_eq_ok pre.typed
    obtain ⟨_, tHi, -⟩ := bind_eq_ok t1
    exact expectAtom_ok tHi
  have gotH' : e.hi.evalScalar e.scope.check.width e.st.cells e.scalar = some e.hVal := by
    rw [← pre.run.width]
    exact pre.gotH
  have hLt := pre.run.ok.scalar ⟨e.hi, e.scalar, e.hVal⟩ typedHi gotH'
  dsimp only at hLt
  refine ⟨tyUnit, typedBody, fun i st' lt store below => ?_⟩
  have iLt : i < e.scalar.size e.scope.top.width := by
    dsimp only
    omega
  exact
    ⟨pre.run.width,
      (Scope.Ok.push ⟨pre.run.ok.vars, store⟩
            (.of_fits rfl (fits_scalar.mpr ⟨i, rfl, iLt⟩))).withLoop
        true,
      pre.run.result, below, fun sym sig m => pre.run.calls sym sig (by simpa [callSites] using m)⟩

/-- Single-pass soundness for `.loop`. -/
private theorem loop_sound {ctx : Ctx} {s : Scalar} {lo hi : Atom} {limit : Nat} {body : Exp}
    (sBody : ExpSound ctx body) : ExpSound ctx (.loop s lo hi limit body) := by
  refine ⟨fun scope st ty out run typed eval => ?_, fun scope st ty run typed x member => ?_⟩
  · simp only [Exp.eval] at eval
    (repeat' split at eval) <;> try cases eval
    rename_i l h gotL gotH small
    have ready := loop_enter (e := ⟨scope, s, lo, hi, limit, body, st, ty, h⟩) ⟨run, typed, gotH⟩
    have hty : ty = some .unit := ready.tyUnit
    rw [hty]
    exact
      (iterate_sound sBody (hi := h) ready.bodyOk (h - l) l st.tick
            ⟨by omega, (run.ok.cells (st' := st.tick) rfl).store, fun y m =>
              run.below y (by simp [visits, gotL, gotH, small, m])⟩).post
        out eval
  · simp only [visits, List.mem_cons] at member
    rcases member with rfl | member
    · exact ⟨scope, ty, ⟨run, typed⟩⟩
    split at member <;> try simp at member
    rename_i l h gotL gotH
    obtain ⟨small, member⟩ := member
    have ready := loop_enter (e := ⟨scope, s, lo, hi, limit, body, st, ty, h⟩) ⟨run, typed, gotH⟩
    exact
      (iterate_sound sBody (hi := h) ready.bodyOk (h - l) l st.tick
            ⟨by omega, (run.ok.cells (st' := st.tick) rfl).store, fun y m =>
              run.below y (by simp [visits, gotL, gotH, small, m])⟩).typed
        x member

/-! ## Single-pass structural induction -/

mutual
/-- Every checked term keeps its types and has typed visits, proved in a single structural pass. -/
private theorem exp_sound (ctx : Ctx) : (e : Exp) → ExpSound ctx e
  | .atom a => leaf_sound (fun _ => rfl) (atom_ok ctx a)
  | .bin op s l r => leaf_sound (fun _ => rfl) (bin_ok ctx op s l r)
  | .checked op s l r => leaf_sound (fun _ => rfl) (checked_ok ctx op s l r)
  | .un op s a => leaf_sound (fun _ => rfl) (un_ok ctx op s a)
  | .read p => leaf_sound (fun _ => rfl) (read_ok ctx p)
  | .borrow ex p => leaf_sound (fun _ => rfl) (borrow_ok ctx ex p)
  | .borrow2 p q => leaf_sound (fun _ => rfl) (borrow2_ok ctx p q)
  | .slice ex p lo hi => leaf_sound (fun _ => rfl) (slice_ok ctx ex p lo hi)
  | .len p => leaf_sound (fun _ => rfl) (len_ok ctx p)
  | .mk t args => leaf_sound (fun _ => rfl) (mk_ok ctx t args)
  | .ctor t tag p => leaf_sound (fun _ => rfl) (ctor_ok ctx t tag p)
  | .call callee sig args => leaf_sound (fun _ => rfl) (call_ok ctx callee sig args)
  | .brk =>
    leaf_sound (fun _ => rfl) fun scope st ty out run _ eval => by
      cases eval
      exact ⟨(run.ok.cells (st' := st.tick) rfl).store, trivial⟩
  | .cont =>
    leaf_sound (fun _ => rfl) fun scope st ty out run _ eval => by
      cases eval
      exact ⟨(run.ok.cells (st' := st.tick) rfl).store, trivial⟩
  | .ret a => leaf_sound (fun _ => rfl) (ret_ok ctx a)
  | .letIn _ bound body => letIn_sound (exp_sound ctx bound) (exp_sound ctx body)
  | .assign _ rhs => assign_sound (exp_sound ctx rhs)
  | .seq first second => seq_sound (exp_sound ctx first) (exp_sound ctx second)
  | .ite _ a b => ite_sound (exp_sound ctx a) (exp_sound ctx b)
  | .matchEnum _ arms => matchEnum_sound (arms_sound ctx arms)
  | .switch scrut cases arms dflt =>
    switch_sound (hd := ⟨scrut, cases⟩) (arms_sound ctx arms) (exp_sound ctx dflt)
  | .loop s lo hi limit body => loop_sound (exp_sound ctx body)
/-- Every arm of an `ExpList` satisfies `ExpSound`. -/
private theorem arms_sound (ctx : Ctx) : (arms : ExpList) → ArmsSound ctx arms
  | .nil => trivial
  | .cons arm rest => ⟨exp_sound ctx arm, arms_sound ctx rest⟩
end

/-- Every run of a term the checks accept keeps the types they give. -/
public theorem exp_ok (ctx : Ctx) (e : Exp) : ExpOk ctx e :=
  (exp_sound ctx e).1

/-- Every visit of a run of a term the checks accept is typed. -/
public theorem visits_typed (ctx : Ctx) (e : Exp) : VisitsTyped ctx e :=
  (exp_sound ctx e).2

end Millipede.TypeSound

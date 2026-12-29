module

public import Millipede.Compile.TypeSoundCall

/-!
# Evaluation keeps the checker's types

`exp_ok` proves, by structural induction on the term, that a run of a term the checks accept keeps
the types they give, `Post`: the store after the run is of the scope's types, a value the term
finishes with is of the term's type, and a returned value fits the function's result type. A run
assumes what `Run` bundles: the store agrees with the scope, the value of every term of the run
points below the term's own cells, as the borrow checker shows, and the functions the term calls
give back what fits the signatures it calls them at.

A value of a type that no variable may hold, a pair of references to places that hold references,
is never kept, so `Post` says nothing of it.
-/

namespace Millipede.TypeSound

open Millipede.Core
open Millipede.Borrow.NoAlias (Visit visits visitArm visitIterate bind_eq_ok pure_eq_ok throw_ne_ok
  expectAtom_ok holdsRef_get_false pointsBelow)
open Millipede.Lower (callSites)
open Millipede.Lower.Sim (armAt armAt_some evalArm_some)

/-! ## Runs and what they give -/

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

/-- Every arm of a list keeps the types. This is a `Prop`. -/
@[expose]
public def ArmsOk (ctx : Ctx) : ExpList → Prop
  | .nil => True
  | .cons arm rest => ExpOk ctx arm ∧ ArmsOk ctx rest

/-- Every visit of every run of a term the checks accept is typed. This is a `Prop`. -/
@[expose]
public def VisitsTyped (ctx : Ctx) (e : Exp) : Prop :=
  ∀ scope st ty,
    Run ctx scope e st → Check.typeOf scope.check e = .ok ty → ∀ x ∈ visits ctx e st, Typed ctx x

/-- Every visit of every run of an arm of a list is typed. This is a `Prop`. -/
@[expose]
public def ArmsTyped (ctx : Ctx) : ExpList → Prop
  | .nil => True
  | .cons arm rest => VisitsTyped ctx arm ∧ ArmsTyped ctx rest

/-- Combined type-preservation and visit-typing invariant for one expression. -/
private abbrev ExpSound (ctx : Ctx) (e : Exp) : Prop :=
  ExpOk ctx e ∧ VisitsTyped ctx e

/-- Combined type-preservation and visit-typing invariant for an arm list. -/
private abbrev ArmsSound (ctx : Ctx) : ExpList → Prop
  | .nil => True
  | .cons arm rest => ExpSound ctx arm ∧ ArmsSound ctx rest

/-- Selecting an arm from `ArmsOk` yields `ExpOk` for that arm. -/
public theorem ArmsOk.at {ctx : Ctx} :
    ∀ {arms : ExpList} {k : Nat} {arm : Exp},
      ArmsOk ctx arms → armAt arms k = some arm → ExpOk ctx arm
  | .cons _ _, 0, _, ok, found => by
    cases found
    exact ok.1
  | .cons _ rest, k + 1, _, ok, found => ArmsOk.at (arms := rest) (k := k) ok.2 found
  | .nil, _, _, _, found => by simp [armAt] at found

/-- Selecting an arm from `ArmsTyped` yields `VisitsTyped` for that arm. -/
public theorem ArmsTyped.at {ctx : Ctx} :
    ∀ {arms : ExpList} {k : Nat} {arm : Exp},
      ArmsTyped ctx arms → armAt arms k = some arm → VisitsTyped ctx arm
  | .cons _ _, 0, _, ok, found => by
    cases found
    exact ok.1
  | .cons _ rest, k + 1, _, ok, found => ArmsTyped.at (arms := rest) (k := k) ok.2 found
  | .nil, _, _, _, found => by simp [armAt] at found

/-- Selecting an arm from `ArmsSound` yields `ExpSound` for that arm. -/
private theorem ArmsSound.at {ctx : Ctx} :
    ∀ {arms : ExpList} {k : Nat} {arm : Exp},
      ArmsSound ctx arms → armAt arms k = some arm → ExpSound ctx arm
  | .cons _ _, 0, _, ok, found => by
    cases found
    exact ok.1
  | .cons _ rest, k + 1, _, ok, found => ArmsSound.at (arms := rest) (k := k) ok.2 found
  | .nil, _, _, _, found => by simp [armAt] at found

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

/-- A leaf expression whose only visit is itself is `ExpSound` once it is `ExpOk`. -/
private theorem leaf_sound {ctx : Ctx} {e : Exp} (leaf : ∀ st, visits ctx e st = [⟨e, st⟩])
    (ok : ExpOk ctx e) : ExpSound ctx e :=
  ⟨ok, fun scope st ty run typed x member => by
    rw [leaf st, List.mem_singleton] at member
    subst member
    exact ⟨scope, ty, ⟨run, typed⟩⟩⟩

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

/-- Restricts a `Run` to a sub-expression evaluated in the same scope after one tick. -/
public theorem Run.tickSub {ctx : Ctx} {scope : Scope} {e e' : Exp} {st : State}
    (run : Run ctx scope e st) (sub : TickSubOk ctx ⟨scope, e, st⟩ e') : Run ctx scope e' st.tick :=
  run.sub (parent := ⟨scope, e, st⟩) (child := ⟨scope, e', st.tick⟩)
    ⟨run.ok.cells rfl, rfl, rfl, sub.visited, sub.calls⟩

/-- A ticked value outcome with a well-typed value satisfies `Post`. -/
public theorem Post.value {scope : Scope} {st : State} {ty : Ty} {v : Val} (ok : scope.Ok st)
    (valOk : ValOk scope.top ty v) : Post scope (some ty) (.value v st.tick) :=
  ⟨(ok.cells (st' := st.tick) rfl).store, ty, rfl, fun _ => valOk⟩

/-- Weakens the optional expected type of `Post`. -/
public theorem Post.mono {scope : Scope} {a b : Option Ty} {out : Outcome} (post : Post scope a out)
    (sub : ∀ t, a = some t → b = some t) : Post scope b out := by
  rcases out with ⟨signal, st⟩
  cases signal <;> simp only [Post] at post ⊢
  · obtain ⟨store, sigPost⟩ := post
    obtain ⟨t, rfl, ok⟩ := sigPost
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
public theorem Post.pop {scope : Scope} {var : Check.Var} {t : Option Ty} {out : Outcome}
    (post : Post (scope.push var) t out)
    (below : ∀ v, out.signal = .normal v → pointsBelow scope.tys.length v = true) :
    Post scope t out.pop := by
  rcases out with ⟨signal, st⟩
  obtain ⟨store, post⟩ := post
  refine ⟨store.pop, ?_⟩
  cases signal <;> simp only [Outcome.pop] at post below ⊢
  · obtain ⟨tv, rfl, ok⟩ := post
    refine ⟨tv, rfl, fun holds => ?_⟩
    exact (ok holds).move ⟨rfl, .inr (below _ rfl), fun i lt => List.getElem?_append_left lt⟩
  · exact post

/-- A value of a type that is neither a reference, a slice nor a pair fits its type, which holds
no reference. -/
public theorem ValOk.plain {frame : TyFrame} {ty : Ty} {v : Val} (ok : ValOk frame ty v)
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
            throw msg
            k : Except ε β)
        else pure x) =
        Except.ok y) :
    c = false ∧ x = y := by
  cases c
  · cases h
    exact ⟨rfl, rfl⟩
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h

/-! ## Terms that make a value -/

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
  have fitsL := run.ok.scalar ⟨lhs, s, a⟩ (expectAtom_ok typedL) gotA
  have fitsR := run.ok.scalar ⟨rhs, s, b⟩ (expectAtom_ok typedR) gotB
  exact .value run.ok (binOp_ok ⟨op, s, a, b, t, v⟩ ⟨fitsL, fitsR, binT, applied⟩)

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
  rename_i a b gotA gotB
  obtain ⟨v, applied, rfl⟩ := Option.map_eq_some_iff.mp eval
  have fitsL := run.ok.scalar ⟨lhs, s, a⟩ (expectAtom_ok typedL) gotA
  exact .value run.ok (checkedOp_ok ⟨op, s, a, b, v⟩ fitsL applied)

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
  have fitsA := run.ok.scalar ⟨arg, s, a⟩ (expectAtom_ok typedA) gotA
  exact .value run.ok (unOp_ok ⟨op, s, a, t, v⟩ ⟨fitsA, unT, applied⟩)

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
  obtain ⟨-, rest⟩ := Lower.Sim.expectWritableIf_ok checks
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
  rename_i path l h resolved gotL gotH
  have hLt : h < 2 ^ scope.check.width.bits := by
    simpa [Scalar.size, Width.max] using run.ok.scalar ⟨hi, .usize, h⟩ (expectAtom_ok typedHi) gotH
  have to := run.ok.place p typedP resolved
  obtain ⟨w, got, okW⟩ := run.ok.store.get to
  rw [got] at eval
  split at typed
  · obtain rfl := pure_eq_ok (Lower.Sim.expectWritableIf_ok typed).2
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
  · rename_i ex elem
    split at typed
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
  have mk := Lower.Sim.typed_mk typed
  obtain ⟨rfl, noRef, rest⟩ := mk
  obtain ⟨tys, checked, shape⟩ := rest
  simp only [Exp.eval, run.width, Option.map_eq_some_iff] at eval
  obtain ⟨vs, got, rfl⟩ := eval
  have each := run.ok.args checked got
  have fit : Each (Fits · · scope.check.width) tys vs :=
    each.mono fun t member v ok =>
      ok.fits
        (by
          rcases shape with ⟨fields, name, rfl, rfl⟩ | ⟨elem, n, rfl, rfl⟩
          · exact holdsRef_mem_false (by simpa [Lower.Ty.holdsRef] using noRef) member
          · rw [List.eq_of_mem_replicate member]
            simpa [Lower.Ty.holdsRef] using noRef)
  refine .value run.ok (.of_fits noRef ?_)
  rcases shape with ⟨fields, name, rfl, rfl⟩ | ⟨elem, n, rfl, rfl⟩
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
  have ctor := Lower.Sim.typed_ctor typed
  obtain ⟨rfl, noRef, r1⟩ := ctor
  obtain ⟨payloads, name, r2⟩ := r1
  obtain ⟨pty, rfl, r3⟩ := r2
  obtain ⟨found, typedP⟩ := r3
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
      rw [run.width] at hfit
      exact hfit
    | externC sym
    | syscall
      _ =>
      have hfit :=
        callExtern_fits ⟨ctx, _, sig, passed, st.world, r⟩ (by simpa [Ctx.call] using called)
      rw [run.width] at hfit
      exact hfit
  have store := writeBack_ok run.ok.store each callFits.2 written
  exact ⟨⟨store.length, store.cells⟩, _, rfl, fun _ => .of_fits noRef callFits.1⟩

/-! ## Terms that leave -/

/-- Type soundness for `.brk`. -/
private theorem brk_ok (ctx : Ctx) : ExpOk ctx .brk := by
  intro scope st ty out run typed eval
  cases eval
  exact ⟨(run.ok.cells (st' := st.tick) rfl).store, trivial⟩

/-- Type soundness for `.cont`. -/
private theorem cont_ok (ctx : Ctx) : ExpOk ctx .cont := by
  intro scope st ty out run typed eval
  cases eval
  exact ⟨(run.ok.cells (st' := st.tick) rfl).store, trivial⟩

/-- Type soundness for `.ret`. -/
private theorem ret_ok (ctx : Ctx) (a : Atom) : ExpOk ctx (.ret a) := by
  intro scope st ty out run typed eval
  simp only [Exp.eval, run.width, Option.map_eq_some_iff] at eval
  obtain ⟨v, got, rfl⟩ := eval
  exact
    ⟨(run.ok.cells (st' := st.tick) rfl).store,
      (run.ok.atom ⟨a, scope.check.result, v⟩ (Lower.Sim.typed_ret typed) got).fits run.result⟩

/-! ## Terms with parts -/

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

/-- Inputs for stepping into the body of a `let` binding. This is data. -/
public structure LetInStep where
  /-- the Core execution context -/
  ctx : Ctx
  /-- the enclosing scope -/
  scope : Scope
  /-- the declared type of the bound variable -/
  ty : Ty
  /-- the bound initializer expression -/
  bound : Exp
  /-- the body expression -/
  body : Exp
  /-- the store before evaluating the `let` -/
  st : State
  /-- the checked type of the whole `let` -/
  wholeTy : Option Ty
  /-- the checked type of `bound` -/
  boundTy : Option Ty
  /-- the value produced by `bound` -/
  val : Val
  /-- the store after evaluating `bound` -/
  stAfter : State

/-- Premises for entering the body of a `let` binding after `bound` finishes normally. This is
proof-only evidence. -/
public structure LetInPremises (s : LetInStep) : Prop where
  /-- the enclosing `let` satisfies `Run` -/
  run : Run s.ctx s.scope (.letIn s.ty s.bound s.body) s.st
  /-- the enclosing `let` type-checks to `s.wholeTy` -/
  typed : Check.typeOf s.scope.check (.letIn s.ty s.bound s.body) = .ok s.wholeTy
  /-- whenever `bound` has a normal type `tv`, `tv = s.ty` and `body` checks in the extended scope -/
  someB :
    ∀ tv,
      s.boundTy = some tv →
        tv = s.ty ∧ Check.typeOf (s.scope.push ⟨s.ty, .local⟩).check s.body = .ok s.wholeTy
  /-- `bound` evaluates to `⟨.normal s.val, s.stAfter⟩` -/
  evalB : s.bound.eval s.ctx s.st.tick = some ⟨.normal s.val, s.stAfter⟩
  /-- `bound`'s outcome satisfies `Post` -/
  postB : Post s.scope s.boundTy ⟨.normal s.val, s.stAfter⟩

/-- Result of stepping into the body of a `let` binding. This is proof-only evidence. -/
public structure LetInBodyReady (s : LetInStep) : Prop where
  /-- `bound` had normal type `some s.ty` -/
  boundTyEq : s.boundTy = some s.ty
  /-- `body` type-checks in the extended scope to `s.wholeTy` -/
  bodyTyped : Check.typeOf (s.scope.push ⟨s.ty, .local⟩).check s.body = .ok s.wholeTy
  /-- `body` satisfies `Run` from the pushed state -/
  bodyRun : Run s.ctx (s.scope.push ⟨s.ty, .local⟩) s.body (s.stAfter.push s.val)

/-- After `bound` finishes normally, the `let` body is typed and satisfies `Run` in the extended
scope. -/
public theorem letIn_body_run {s : LetInStep} (pre : LetInPremises s) : LetInBodyReady s := by
  have holdsOk : Check.localTyOk s.ty = true := by
    cases h : Check.localTyOk s.ty
    · have ht := pre.typed
      simp [Check.typeOf, h, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at ht
    · rfl
  obtain ⟨storeB, sigB⟩ := pre.postB
  obtain ⟨tv, htv, okV⟩ := sigB
  obtain ⟨rfl, typedBody⟩ := pre.someB tv htv
  refine ⟨htv, typedBody, ?_⟩
  exact
    pre.run.sub (parent := ⟨s.scope, .letIn s.ty s.bound s.body, s.st⟩) (child :=
      ⟨s.scope.push ⟨s.ty, .local⟩, s.body, s.stAfter.push s.val⟩)
      ⟨Scope.Ok.push ⟨pre.run.ok.vars, storeB⟩ (okV holdsOk), rfl, rfl, fun x member => by
        simp [visits, pre.evalB, member], fun x member => by simp [callSites, member]⟩

/-- Type and visit soundness for `.letIn`. -/
private theorem letIn_sound {ctx : Ctx} {ty : Ty} {bound body : Exp} (okBound : ExpSound ctx bound)
    (okBody : ExpSound ctx body) : ExpSound ctx (.letIn ty bound body) := by
  have setup :
    ∀ {scope st t},
      Run ctx scope (.letIn ty bound body) st →
        Check.typeOf scope.check (.letIn ty bound body) = .ok t →
        ∃ tb,
          Check.typeOf scope.check bound = .ok tb ∧
            (∀ tv,
              tb = some tv → tv = ty ∧ Check.typeOf (scope.push ⟨ty, .local⟩).check body = .ok t) ∧
            Run ctx scope bound st.tick :=
    fun run typed => by
    obtain ⟨tb, typedB, rest⟩ := Lower.Sim.typed_let typed
    exact
      ⟨tb, typedB, rest.2,
        run.tickSub ⟨fun _ m => by simp [visits, m], fun _ m => by simp [callSites, m]⟩⟩
  refine ⟨fun scope st t out run typed eval => ?_, fun scope st t run typed x member => ?_⟩
  · obtain ⟨tb, typedB, rest⟩ := setup run typed
    obtain ⟨someB, runB⟩ := rest
    simp only [Exp.eval] at eval
    cases evalB : bound.eval ctx st.tick with
    | none => simp [evalB] at eval
    | some outB =>
      have postB := okBound.1 scope st.tick tb outB runB typedB evalB
      rcases outB with ⟨signal, st'⟩
      cases signal with
      | normal v =>
        simp only [evalB, Option.map_eq_some_iff] at eval
        obtain ⟨outBody, evalBody, rfl⟩ := eval
        have ready :=
          letIn_body_run (s := ⟨ctx, scope, ty, bound, body, st, t, tb, v, st'⟩)
            ⟨run, typed, someB, evalB, postB⟩
        refine
          (okBody.1 _ _ t outBody ready.bodyRun ready.bodyTyped evalBody).pop
            (below_pop (target := ⟨scope, .letIn ty bound body, st⟩) run (by simp [visits])
              (by simp [Exp.eval, evalB, evalBody]))
      | ret _
      | brk
      | cont =>
        simp only [evalB, Option.some.injEq] at eval
        subst eval
        exact postB.ofExit nofun
  · obtain ⟨tb, typedB, rest⟩ := setup run typed
    obtain ⟨someB, runB⟩ := rest
    simp only [visits, List.mem_cons, List.mem_append] at member
    rcases member with (rfl | member) | member
    · exact ⟨scope, t, ⟨run, typed⟩⟩
    · exact okBound.2 scope st.tick tb runB typedB x member
    cases evalB : bound.eval ctx st.tick with
    | none => simp [evalB] at member
    | some outB =>
      rcases outB with ⟨signal, st'⟩
      cases signal <;> simp only [evalB, List.not_mem_nil] at member
      have ready :=
        letIn_body_run (s := ⟨ctx, scope, ty, bound, body, st, t, tb, _, st'⟩)
          ⟨run, typed, someB, evalB, okBound.1 scope st.tick tb _ runB typedB evalB⟩
      exact okBody.2 _ _ t ready.bodyRun ready.bodyTyped x member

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

/-- Unpacks `Check.typeOf c (.assign p rhs) = .ok ty` into `AssignTyped`. -/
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

/-- Type and visit soundness for `.assign`. -/
private theorem assign_sound {ctx : Ctx} {p : Place} {rhs : Exp} (okRhs : ExpSound ctx rhs) :
    ExpSound ctx (.assign p rhs) := by
  refine ⟨fun scope st ty out run typed eval => ?_, fun scope st ty run typed x member => ?_⟩
  · obtain ⟨t, tyR, ta⟩ := unpack_assign typed
    simp only [Exp.eval] at eval
    cases evalR : rhs.eval ctx st.tick with
    | none => simp [evalR] at eval
    | some
      outR =>
      have runR :=
        run.tickSub (e' := rhs) ⟨fun _ m => by simp [visits, m], fun _ m => by simp [callSites, m]⟩
      have postR := okRhs.1 scope st.tick tyR outR runR ta.rhsTyped evalR
      rcases outR with ⟨signal, st'⟩
      cases signal with
      | normal v =>
        simp only [evalR, run.width] at eval
        split at eval <;> try cases eval
        rename_i path resolved
        obtain ⟨st'', written, rfl⟩ := Option.map_eq_some_iff.mp eval
        obtain ⟨storeR, r, hr⟩ := postR
        obtain ⟨rfl, okV⟩ := hr
        obtain ⟨rfl, rfl⟩ := ta.someRhs r rfl
        have okR : scope.Ok st' := ⟨run.ok.vars, storeR⟩
        exact
          ⟨storeR.set (w := ⟨path, _, v⟩)
              ⟨okR.place p ta.placeTyped resolved, ta.noRef,
                (okV (localTyOk_of_noRef ta.noRef)).fits ta.noRef⟩
              written,
            _, rfl, fun _ => .of_fits rfl (fits_unit.mpr rfl)⟩
      | ret _
      | brk
      | cont =>
        simp only [evalR, Option.some.injEq] at eval
        subst eval
        exact postR.ofExit nofun
  · obtain ⟨_, tyR, ta⟩ := unpack_assign typed
    simp only [visits, List.mem_cons] at member
    rcases member with rfl | member
    · exact ⟨scope, ty, ⟨run, typed⟩⟩
    · exact
        okRhs.2 scope st.tick tyR
          (run.tickSub ⟨fun _ m => by simp [visits, m], fun _ m => by simp [callSites, m]⟩)
          ta.rhsTyped x member

/-- Type and visit soundness for `.seq`. -/
private theorem seq_sound {ctx : Ctx} {first second : Exp} (okFirst : ExpSound ctx first)
    (okSecond : ExpSound ctx second) : ExpSound ctx (.seq first second) := by
  refine ⟨fun scope st ty out run typed eval => ?_, fun scope st ty run typed x member => ?_⟩
  · obtain ⟨⟨tf, typedF⟩, same⟩ := Borrow.NoAlias.typeOf_seq typed
    simp only [Exp.eval] at eval
    cases evalF : first.eval ctx st.tick with
    | none => simp [evalF] at eval
    | some
      outF =>
      have runF :=
        run.tickSub (e' := first)
          ⟨fun _ m => by simp [visits, m], fun _ m => by simp [callSites, m]⟩
      have postF := okFirst.1 scope st.tick tf outF runF typedF evalF
      rcases outF with ⟨signal, st'⟩
      cases signal with
      | normal v =>
        simp only [evalF] at eval
        obtain ⟨storeF, t, ht⟩ := postF
        obtain ⟨rfl, -⟩ := ht
        rw [same t typedF] at typed
        have runS :=
          run.sub (parent := ⟨scope, .seq first second, st⟩) (child := ⟨scope, second, st'⟩)
            ⟨⟨run.ok.vars, storeF⟩, rfl, rfl, fun _ m => by simp [visits, evalF, m], fun _ m => by
              simp [callSites, m]⟩
        exact okSecond.1 scope st' ty out runS typed eval
      | ret _
      | brk
      | cont =>
        simp only [evalF, Option.some.injEq] at eval
        subst eval
        exact postF.ofExit nofun
  · obtain ⟨⟨tf, typedF⟩, same⟩ := Borrow.NoAlias.typeOf_seq typed
    have runF :=
      run.tickSub (e' := first) ⟨fun _ m => by simp [visits, m], fun _ m => by simp [callSites, m]⟩
    simp only [visits, List.mem_cons, List.mem_append] at member
    rcases member with (rfl | member) | member
    · exact ⟨scope, ty, ⟨run, typed⟩⟩
    · exact okFirst.2 scope st.tick tf runF typedF x member
    cases evalF : first.eval ctx st.tick with
    | none => simp [evalF] at member
    | some outF =>
      rcases outF with ⟨signal, st'⟩
      cases signal <;> simp only [evalF, List.not_mem_nil] at member
      obtain ⟨storeF, t, ht⟩ := okFirst.1 scope st.tick tf _ runF typedF evalF
      obtain ⟨rfl, -⟩ := ht
      rw [same t typedF] at typed
      have runS :=
        run.sub (parent := ⟨scope, .seq first second, st⟩) (child := ⟨scope, second, st'⟩)
          ⟨⟨run.ok.vars, storeF⟩, rfl, rfl, fun _ m => by simp [visits, evalF, m], fun _ m => by
            simp [callSites, m]⟩
      exact okSecond.2 scope st' ty runS typed x member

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

/-- Type and visit soundness for `.ite`. -/
private theorem ite_sound {ctx : Ctx} {cond : Atom} {thenBranch elseBranch : Exp}
    (okThen : ExpSound ctx thenBranch) (okElse : ExpSound ctx elseBranch) :
    ExpSound ctx (.ite cond thenBranch elseBranch) := by
  have unpack :
    ∀ {c : Check.Ctx} {ty},
      Check.typeOf c (.ite cond thenBranch elseBranch) = .ok ty →
        ∃ tt te, IteTypes c thenBranch elseBranch ty tt te :=
    fun h => by
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨tt, typedT, h⟩ := bind_eq_ok h
    obtain ⟨te, typedE, joined⟩ := bind_eq_ok h
    obtain ⟨jT, jE⟩ := Borrow.NoAlias.join_ok joined
    exact ⟨tt, te, ⟨typedT, typedE, jT, jE⟩⟩
  refine ⟨fun scope st ty out run typed eval => ?_, fun scope st ty run typed x member => ?_⟩
  · obtain ⟨tt, te, branches⟩ := unpack typed
    simp only [Exp.eval] at eval
    split at eval
    · rename_i chosen
      exact
        (okThen.1 scope st.tick tt out
              (run.tickSub
                ⟨fun x member => by simp [visits, chosen, member], fun x member => by
                  simp [callSites, member]⟩)
              branches.thenTyped eval).mono
          branches.joinThen
    · rename_i chosen
      exact
        (okElse.1 scope st.tick te out
              (run.tickSub
                ⟨fun x member => by simp [visits, chosen, member], fun x member => by
                  simp [callSites, member]⟩)
              branches.elseTyped eval).mono
          branches.joinElse
    · cases eval
  · obtain ⟨tt, te, branches⟩ := unpack typed
    simp only [visits, List.mem_cons] at member
    rcases member with rfl | member
    · exact ⟨scope, ty, ⟨run, typed⟩⟩
    split at member
    · rename_i chosen
      exact
        okThen.2 scope st.tick tt
          (run.tickSub ⟨fun _ m => by simp [visits, chosen, m], fun _ m => by simp [callSites, m]⟩)
          branches.thenTyped x member
    · rename_i chosen
      exact
        okElse.2 scope st.tick te
          (run.tickSub ⟨fun _ m => by simp [visits, chosen, m], fun _ m => by simp [callSites, m]⟩)
          branches.elseTyped x member
    · simp at member

/-- Inputs for stepping into one arm of a `matchEnum`. This is data. -/
public structure MatchArmStep where
  /-- the Core execution context -/
  ctx : Ctx
  /-- the enclosing scope -/
  scope : Scope
  /-- the scrutinee place -/
  scrut : Place
  /-- the arm list -/
  arms : ExpList
  /-- the store at entry to the match -/
  st : State
  /-- the checked type of the whole match -/
  wholeTy : Option Ty
  /-- the resolved path of the scrutinee -/
  path : Path
  /-- the discriminant tag read from the scrutinee -/
  tag : Nat
  /-- the payload value read from the scrutinee -/
  payload : Val
  /-- the selected arm expression -/
  arm : Exp

/-- Premises for entering a `matchEnum` arm. This is proof-only evidence. -/
public structure MatchArmPremises (s : MatchArmStep) : Prop where
  /-- the enclosing match satisfies `Run` -/
  run : Run s.ctx s.scope (.matchEnum s.scrut s.arms) s.st
  /-- the enclosing match type-checks to `s.wholeTy` -/
  typed : Check.typeOf s.scope.check (.matchEnum s.scrut s.arms) = .ok s.wholeTy
  /-- the scrutinee resolves to `s.path` -/
  resolved : s.scrut.resolve s.scope.check.width s.st = some s.path
  /-- the scrutinee holds `.enum s.tag s.payload` -/
  got : s.st.get s.path = some (.enum s.tag s.payload)
  /-- `s.arm` is the arm at index `s.tag` -/
  found : armAt s.arms s.tag = some s.arm

/-- Result of stepping into a `matchEnum` arm with payload type `pty` and arm type `tk`. This is
proof-only evidence. -/
public structure MatchArmReady (s : MatchArmStep) (pty : Ty) (tk : Option Ty) : Prop where
  /-- the selected arm satisfies `Run` in the payload-extended scope -/
  armRun : Run s.ctx (s.scope.push ⟨pty, .payload⟩) s.arm (s.st.tick.push s.payload)
  /-- the selected arm type-checks to `tk` in the payload-extended scope -/
  armTyped : Check.typeOf (s.scope.push ⟨pty, .payload⟩).check s.arm = .ok tk
  /-- a normal arm type equals `s.wholeTy` -/
  joined : ∀ u, tk = some u → s.wholeTy = some u

/-- Stepping into the chosen arm of a checked `matchEnum` gives `MatchArmReady`. -/
public theorem matchEnum_arm_run {s : MatchArmStep} (pre : MatchArmPremises s) :
    ∃ pty tk, MatchArmReady s pty tk := by
  obtain ⟨t, typedP, typed'⟩ := bind_eq_ok pre.typed
  split at typed'
  rotate_left
  · exact absurd typed' throw_ne_ok
  rename_i payloads linear
  have at_ := armAt_some pre.found
  obtain ⟨w, got', okW⟩ := pre.run.ok.store.get (pre.run.ok.place s.scrut typedP pre.resolved)
  rw [pre.got] at got'
  cases got'
  obtain ⟨noRef, fits⟩ := okW.plain (fun _ => by simp [RefOk]) nofun
  obtain ⟨_, _, rest⟩ := fits_enum.mp fits
  obtain ⟨pty, ef⟩ := rest
  have same := ef.valEq
  cases same
  obtain ⟨tk, typedArm, joined⟩ := Lower.Sim.armsTy_at typed' pre.found ef.payloadAt
  have okP : ValOk s.scope.top pty s.payload :=
    .of_fits (holdsRef_get_false (by simpa [Lower.Ty.holdsRef] using noRef) ef.payloadAt)
      ef.payloadFits
  refine ⟨pty, tk, ?_, typedArm, joined⟩
  exact
    pre.run.sub (parent := ⟨s.scope, .matchEnum s.scrut s.arms, s.st⟩) (child :=
      ⟨s.scope.push ⟨pty, .payload⟩, s.arm, s.st.tick.push s.payload⟩)
      ⟨Scope.Ok.push (pre.run.ok.cells (st' := s.st.tick) rfl) okP, rfl, rfl, fun x member => by
        simp [visits, pre.run.width, pre.resolved, pre.got, at_.visit, member], fun x member => by
        simp [callSites, at_.calls x member]⟩

/-- Type and visit soundness for `.matchEnum`. -/
private theorem matchEnum_sound {ctx : Ctx} {scrut : Place} {arms : ExpList}
    (okArms : ArmsSound ctx arms) : ExpSound ctx (.matchEnum scrut arms) := by
  refine ⟨fun scope st ty out run typed eval => ?_, fun scope st ty run typed x member => ?_⟩
  · simp only [Exp.eval, run.width] at eval
    split at eval <;> try cases eval
    rename_i path resolved
    split at eval <;> try cases eval
    rename_i tag payload got
    obtain ⟨armOut, evalArms, rfl⟩ := Option.map_eq_some_iff.mp eval
    obtain ⟨arm, found, evalA⟩ := evalArm_some evalArms
    obtain ⟨pty, tk, ready⟩ :=
      matchEnum_arm_run (s := ⟨ctx, scope, scrut, arms, st, ty, path, tag, payload, arm⟩)
        ⟨run, typed, resolved, got, found⟩
    refine
      (((okArms.at found).1 _ _ tk armOut ready.armRun ready.armTyped evalA).pop
            (below_pop (target := ⟨scope, .matchEnum scrut arms, st⟩) run (by simp [visits])
              (by simp [Exp.eval, run.width, resolved, got, evalArms]))).mono
        ready.joined
  · simp only [visits, List.mem_cons] at member
    rcases member with rfl | member
    · exact ⟨scope, ty, ⟨run, typed⟩⟩
    rw [run.width] at member
    split at member <;> try simp at member
    rename_i path resolved
    split at member <;> try simp at member
    rename_i tag payload got
    cases found : armAt arms tag with
    | none => simp [visitArm_none found] at member
    | some arm =>
      rw [visitArm_of_armAt found] at member
      obtain ⟨pty, tk, ready⟩ :=
        matchEnum_arm_run (s := ⟨ctx, scope, scrut, arms, st, ty, path, tag, payload, arm⟩)
          ⟨run, typed, resolved, got, found⟩
      exact (okArms.at found).2 _ _ tk ready.armRun ready.armTyped x member

/-- Scrutinee atom and case-value list of a `switch` expression. This is data. -/
private structure SwitchHead where
  /-- the scrutinee atom -/
  scrut : Atom
  /-- the case numerals matched by the arms -/
  cases : List Nat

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

/-- Extracts `SwitchTypes` directly from a checked `.switch` expression. -/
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

/-- Type and visit soundness for `.switch`. -/
private theorem switch_sound {ctx : Ctx} {hd : SwitchHead} {arms : ExpList} {dflt : Exp}
    (okArms : ArmsSound ctx arms) (okDflt : ExpSound ctx dflt) :
    ExpSound ctx (.switch hd.scrut hd.cases arms dflt) := by
  refine ⟨fun scope st ty out run typed eval => ?_, fun scope st ty run typed x member => ?_⟩
  · obtain ⟨armsT, dfltT, sw⟩ := unpack_switch typed
    simp only [Exp.eval] at eval
    split at eval <;> try cases eval
    rename_i n gotN
    split at eval
    · rename_i k first
      obtain ⟨arm, found, evalA⟩ := evalArm_some eval
      have at_ := armAt_some found
      obtain ⟨tk, typedArm, sub⟩ := Lower.Sim.casesTy_at sw.armsTyped found
      exact
        (((okArms.at found).1 scope st.tick tk out
                  (run.tickSub
                    ⟨fun _ m => by simp [visits, gotN, first, at_.visit, m], fun _ m => by
                      simp [callSites, at_.calls _ m]⟩)
                  typedArm evalA).mono
              sub).mono
          sw.joinArms
    · rename_i none
      exact
        (okDflt.1 scope st.tick dfltT out
              (run.tickSub
                ⟨fun _ m => by simp [visits, gotN, none, m], fun _ m => by simp [callSites, m]⟩)
              sw.dfltTyped eval).mono
          sw.joinDflt
  · obtain ⟨armsT, dfltT, sw⟩ := unpack_switch typed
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
          (okArms.at found).2 scope st.tick tk
            (run.tickSub
              ⟨fun _ m => by simp [visits, gotN, first, at_.visit, m], fun _ m => by
                simp [callSites, at_.calls _ m]⟩)
            typedArm x member
    · rename_i none
      exact
        okDflt.2 scope st.tick dfltT
          (run.tickSub
            ⟨fun _ m => by simp [visits, gotN, none, m], fun _ m => by simp [callSites, m]⟩)
          sw.dfltTyped x member

/-- Context for proving loop iteration soundness in `iterate_sound`. This is data. -/
private structure LoopIterCtx where
  /-- the Core execution context -/
  ctx : Ctx
  /-- the scope enclosing the loop -/
  scope : Scope
  /-- the loop counter scalar type -/
  scalar : Scalar
  /-- the loop body expression -/
  body : Exp
  /-- the exclusive upper bound of the loop -/
  hi : Nat

/-- Premises for `iterate_sound`. This is proof-only evidence. -/
private structure LoopIterPremises (c : LoopIterCtx) : Prop where
  /-- the loop body satisfies `ExpSound` -/
  okBody : ExpSound c.ctx c.body
  /-- the upper bound fits in `c.scalar` -/
  hiLt : c.hi < c.scalar.size c.scope.check.width
  /-- each in-bounds iteration satisfies `Run` -/
  runBody :
    ∀ i st,
      i < c.hi →
        StoreOk c.scope.env st →
        (∀ x ∈ visits c.ctx c.body (st.push (.scalar c.scalar i)), x.valueBelow c.ctx) →
        Run c.ctx ((c.scope.push ⟨.scalar c.scalar, .counter⟩).withLoop true) c.body
          (st.push (.scalar c.scalar i))
  /-- the loop body type-checks in the loop scope -/
  typedBody :
    ∃ tb,
      Check.typeOf ((c.scope.push ⟨.scalar c.scalar, .counter⟩).withLoop true).check c.body = .ok tb

/-- The iterations of a loop keep the types and have typed visits. -/
private theorem iterate_sound {c : LoopIterCtx} (pre : LoopIterPremises c) :
    ∀ count counter st,
      count = 0 ∨ counter + count ≤ c.hi →
        StoreOk c.scope.env st →
        (∀
          x ∈
            visitIterate (fun i s' => visits c.ctx c.body (s'.push (.scalar c.scalar i)))
              (fun i s' => (c.body.eval c.ctx (s'.push (.scalar c.scalar i))).map Outcome.pop) count
              counter st,
          x.valueBelow c.ctx) →
        (∀ out,
            Exp.iterate
                  (fun i s' => (c.body.eval c.ctx (s'.push (.scalar c.scalar i))).map Outcome.pop)
                  count counter st =
                some out →
              Post c.scope (some .unit) out) ∧
          (∀
            x ∈
              visitIterate (fun i s' => visits c.ctx c.body (s'.push (.scalar c.scalar i)))
                (fun i s' => (c.body.eval c.ctx (s'.push (.scalar c.scalar i))).map Outcome.pop)
                count counter st,
            Typed c.ctx x)
  | 0, _, st, _, store, _ =>
    ⟨fun out iterated => by
      cases iterated
      exact ⟨store, _, rfl, fun _ => .of_fits rfl (fits_unit.mpr rfl)⟩, fun x member => by
      simp [visitIterate] at member⟩
  | count + 1, counter, st, within, store, below => by
    obtain ⟨tb, typed⟩ := pre.typedBody
    simp only [visitIterate, List.mem_append] at below
    have run := pre.runBody counter st (by omega) store (fun x member => below x (.inl member))
    refine ⟨fun out iterated => ?_, fun x member => ?_⟩
    · simp only [Exp.iterate] at iterated
      cases evalBody : c.body.eval c.ctx (st.push (.scalar c.scalar counter)) with
      | none => simp [evalBody] at iterated
      | some outBody =>
        obtain ⟨store', post⟩ := pre.okBody.1 _ _ tb outBody run typed evalBody
        rcases outBody with ⟨signal, st'⟩
        cases signal with
        | normal _
        | cont =>
          simp only [evalBody, Option.map_some, Outcome.pop] at iterated below post
          exact
            (iterate_sound pre count (counter + 1) _ (by omega) store'.pop
                  (fun x member => below x (.inr member))).1
              out iterated
        | brk =>
          simp only [evalBody, Option.map_some, Outcome.pop] at iterated
          cases iterated
          exact ⟨store'.pop, _, rfl, fun _ => .of_fits rfl (fits_unit.mpr rfl)⟩
        | ret _ =>
          simp only [evalBody, Option.map_some, Outcome.pop] at iterated post
          cases iterated
          exact ⟨store'.pop, post⟩
    · simp only [visitIterate, List.mem_append] at member
      rcases member with member | member
      · exact pre.okBody.2 _ _ tb run typed x member
      cases evalBody : c.body.eval c.ctx (st.push (.scalar c.scalar counter)) with
      | none => simp [evalBody] at member
      | some outBody =>
        obtain ⟨store', -⟩ := pre.okBody.1 _ _ tb outBody run typed evalBody
        rcases outBody with ⟨signal, st'⟩
        cases signal with
        | normal _
        | cont =>
          simp only [evalBody, Option.map_some, Outcome.pop] at below member
          exact
            (iterate_sound pre count (counter + 1) _ (by omega) store'.pop
                  (fun x member => below x (.inr member))).2
              x member
        | brk
        | ret _ => simp only [evalBody, Option.map_some, Outcome.pop, List.not_mem_nil] at member

/-- Inputs for stepping into the body of a `loop`. This is data. -/
public structure LoopBodyStep where
  /-- the Core execution context -/
  ctx : Ctx
  /-- the enclosing scope -/
  scope : Scope
  /-- the loop counter scalar type -/
  scalar : Scalar
  /-- the lower-bound atom -/
  lo : Atom
  /-- the upper-bound atom -/
  hi : Atom
  /-- the static iteration limit -/
  limit : Nat
  /-- the loop body expression -/
  body : Exp
  /-- the store at loop entry -/
  st : State
  /-- the checked type of the whole loop -/
  wholeTy : Option Ty
  /-- the evaluated upper-bound numeral -/
  hiVal : Nat

/-- Premises for entering a `loop` body. This is proof-only evidence. -/
public structure LoopBodyPremises (s : LoopBodyStep) : Prop where
  /-- the enclosing loop satisfies `Run` -/
  run : Run s.ctx s.scope (.loop s.scalar s.lo s.hi s.limit s.body) s.st
  /-- the enclosing loop type-checks to `s.wholeTy` -/
  typed : Check.typeOf s.scope.check (.loop s.scalar s.lo s.hi s.limit s.body) = .ok s.wholeTy
  /-- the upper-bound atom evaluates to `s.hiVal` -/
  gotHi : s.hi.evalScalar s.scope.check.width s.st.cells s.scalar = some s.hiVal

/-- Result of unpacking a checked `loop` into body typing and iteration `Run` facts. This is
proof-only evidence. -/
public structure LoopBodyReady (s : LoopBodyStep) : Prop where
  /-- the loop's checked type is `some .unit` -/
  tyUnit : s.wholeTy = some .unit
  /-- the upper bound fits in `s.scalar` -/
  hiLt : s.hiVal < s.scalar.size s.scope.check.width
  /-- the loop body type-checks in the loop scope -/
  typedBody :
    ∃ tb,
      Check.typeOf ((s.scope.push ⟨.scalar s.scalar, .counter⟩).withLoop true).check s.body = .ok tb
  /-- each in-bounds iteration satisfies `Run` -/
  runBody :
    ∀ i st',
      i < s.hiVal →
        StoreOk s.scope.env st' →
        (∀ x ∈ Borrow.NoAlias.visits s.ctx s.body (st'.push (.scalar s.scalar i)),
          x.valueBelow s.ctx) →
        Run s.ctx ((s.scope.push ⟨.scalar s.scalar, .counter⟩).withLoop true) s.body
          (st'.push (.scalar s.scalar i))

/-- Unpacks a checked `loop` into `LoopBodyReady`. -/
public theorem loop_body_run {s : LoopBodyStep} (pre : LoopBodyPremises s) : LoopBodyReady s := by
  obtain ⟨tyUnit, -, typedBody⟩ := Lower.Sim.typed_loop pre.typed
  have typedHi : Check.atomTy s.scope.check s.hi = .ok (.scalar s.scalar) := by
    obtain ⟨_, -, typed'⟩ := bind_eq_ok pre.typed
    obtain ⟨_, typedHi, -⟩ := bind_eq_ok typed'
    exact expectAtom_ok typedHi
  have hLt := pre.run.ok.scalar ⟨s.hi, s.scalar, s.hiVal⟩ typedHi pre.gotHi
  dsimp only at hLt
  refine ⟨tyUnit, hLt, typedBody, fun i st' lt store below => ?_⟩
  have iLt : i < s.scalar.size s.scope.top.width := by
    dsimp only
    omega
  exact
    ⟨pre.run.width,
      (Scope.Ok.push ⟨pre.run.ok.vars, store⟩
            (.of_fits rfl (fits_scalar.mpr ⟨i, rfl, iLt⟩))).withLoop
        true,
      pre.run.result, below, fun sym sig member =>
      pre.run.calls sym sig (by simpa [callSites] using member)⟩

/-- Type and visit soundness for `.loop`. -/
private theorem loop_sound {ctx : Ctx} {s : Scalar} {lo hi : Atom} {limit : Nat} {body : Exp}
    (okBody : ExpSound ctx body) : ExpSound ctx (.loop s lo hi limit body) := by
  refine ⟨fun scope st ty out run typed eval => ?_, fun scope st ty run typed x member => ?_⟩
  · simp only [Exp.eval, run.width] at eval
    split at eval <;> try cases eval
    rename_i l h gotL gotH
    split at eval <;> try cases eval
    rename_i small
    have ready :=
      loop_body_run (s := ⟨ctx, scope, s, lo, hi, limit, body, st, ty, h⟩) ⟨run, typed, gotH⟩
    have hty : ty = some .unit := ready.tyUnit
    rw [hty]
    have hBound : h - l = 0 ∨ l + (h - l) ≤ h := by omega
    exact
      (iterate_sound (c := ⟨ctx, scope, s, body, h⟩)
            ⟨okBody, ready.hiLt, ready.runBody, ready.typedBody⟩ (h - l) l st.tick hBound
            (run.ok.cells (st' := st.tick) rfl).store
            (fun x member =>
              run.below x (by simp [visits, run.width, gotL, gotH, small, member]))).1
        out eval
  · simp only [visits, List.mem_cons] at member
    rcases member with rfl | member
    · exact ⟨scope, ty, ⟨run, typed⟩⟩
    rw [run.width] at member
    split at member <;> try simp at member
    rename_i l h gotL gotH
    obtain ⟨small, member⟩ := member
    have ready :=
      loop_body_run (s := ⟨ctx, scope, s, lo, hi, limit, body, st, ty, h⟩) ⟨run, typed, gotH⟩
    have hBound : h - l = 0 ∨ l + (h - l) ≤ h := by omega
    exact
      (iterate_sound (c := ⟨ctx, scope, s, body, h⟩)
            ⟨okBody, ready.hiLt, ready.runBody, ready.typedBody⟩ (h - l) l st.tick hBound
            (run.ok.cells (st' := st.tick) rfl).store
            (fun x member =>
              run.below x (by simp [visits, run.width, gotL, gotH, small, member]))).2
        x member

/-! ## Every term -/

mutual
/-- Every run of a term the checks accept keeps the types they give and has typed visits, by
structural induction on the term. -/
private theorem exp_sound (ctx : Ctx) : (e : Exp) → ExpSound ctx e
  | .atom a => leaf_sound (fun _ => rfl) (atom_ok ctx a)
  | .bin op s lhs rhs => leaf_sound (fun _ => rfl) (bin_ok ctx op s lhs rhs)
  | .checked op s lhs rhs => leaf_sound (fun _ => rfl) (checked_ok ctx op s lhs rhs)
  | .un op s arg => leaf_sound (fun _ => rfl) (un_ok ctx op s arg)
  | .read p => leaf_sound (fun _ => rfl) (read_ok ctx p)
  | .borrow exclusive p => leaf_sound (fun _ => rfl) (borrow_ok ctx exclusive p)
  | .borrow2 p q => leaf_sound (fun _ => rfl) (borrow2_ok ctx p q)
  | .slice exclusive p lo hi => leaf_sound (fun _ => rfl) (slice_ok ctx exclusive p lo hi)
  | .len p => leaf_sound (fun _ => rfl) (len_ok ctx p)
  | .mk ty args => leaf_sound (fun _ => rfl) (mk_ok ctx ty args)
  | .ctor ty tag payload => leaf_sound (fun _ => rfl) (ctor_ok ctx ty tag payload)
  | .call callee sig args => leaf_sound (fun _ => rfl) (call_ok ctx callee sig args)
  | .letIn _ bound body => letIn_sound (exp_sound ctx bound) (exp_sound ctx body)
  | .assign _ rhs => assign_sound (exp_sound ctx rhs)
  | .seq first second => seq_sound (exp_sound ctx first) (exp_sound ctx second)
  | .ite _ thenBranch elseBranch => ite_sound (exp_sound ctx thenBranch) (exp_sound ctx elseBranch)
  | .matchEnum _ arms => matchEnum_sound (arms_sound ctx arms)
  | .switch scrut cases arms dflt =>
    switch_sound (hd := ⟨scrut, cases⟩) (arms_sound ctx arms) (exp_sound ctx dflt)
  | .loop _s _lo _hi _limit body => loop_sound (exp_sound ctx body)
  | .brk => leaf_sound (fun _ => rfl) (brk_ok ctx)
  | .cont => leaf_sound (fun _ => rfl) (cont_ok ctx)
  | .ret a => leaf_sound (fun _ => rfl) (ret_ok ctx a)
/-- Every arm of a list keeps the types and has typed visits. -/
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

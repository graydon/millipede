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
public abbrev ArmsOk (ctx : Ctx) : ExpList → Prop :=
  ExpList.Forall (ExpOk ctx)

/-- Every visit of every run of a term the checks accept is typed. This is a `Prop`. -/
@[expose]
public def VisitsTyped (ctx : Ctx) (e : Exp) : Prop :=
  ∀ scope st ty,
    Run ctx scope e st → Check.typeOf scope.check e = .ok ty → ∀ x ∈ visits ctx e st, Typed ctx x

/-- Every visit of every run of an arm of a list is typed. This is a `Prop`. -/
public abbrev ArmsTyped (ctx : Ctx) : ExpList → Prop :=
  ExpList.Forall (VisitsTyped ctx)

/-- `Lower.Sim.armAt` coincides with `Core.ExpList.armAt`. -/
private theorem armAt_eq : ∀ (arms : ExpList) (k : Nat), armAt arms k = arms.armAt k
  | .nil, _ => rfl
  | .cons _ _, 0 => rfl
  | .cons _ rest, k + 1 => armAt_eq rest k

/-- Selecting an arm from `ArmsOk` yields `ExpOk` for that arm. -/
public theorem ArmsOk.at {ctx : Ctx} {arms : ExpList} {k : Nat} {arm : Exp} (ok : ArmsOk ctx arms)
    (found : armAt arms k = some arm) : ExpOk ctx arm := by
  rw [armAt_eq] at found
  exact ExpList.Forall.at ok found

/-- Selecting an arm from `ArmsTyped` yields `VisitsTyped` for that arm. -/
public theorem ArmsTyped.at {ctx : Ctx} {arms : ExpList} {k : Nat} {arm : Exp}
    (ok : ArmsTyped ctx arms) (found : armAt arms k = some arm) : VisitsTyped ctx arm := by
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
  rename_i path l h resolved gotL gotH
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
  obtain ⟨rfl, noRef, mkArgs⟩ := mk
  obtain ⟨tys, checked, shape⟩ := mkArgs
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
  obtain ⟨rfl, noRef, hEnum⟩ := ctor
  obtain ⟨payloads, name, hPayload⟩ := hEnum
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
  obtain ⟨_, _, hEnum⟩ := fits_enum.mp fits
  obtain ⟨pty, ef⟩ := hEnum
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

/-- A checked `.switch` expression yields a `SwitchTypes` witness for its arms and default
branch. -/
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

/-- Context for proving loop iteration soundness. This is data. -/
public structure LoopIterCtx where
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

/-- Body typing and per-iteration `Run` facts shared across loop iteration proofs. This is
proof-only evidence. -/
public structure LoopIterBodyOk (c : LoopIterCtx) : Prop where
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

/-- A checked `loop` yields a `LoopBodyReady` witness for its body and iterations. -/
public theorem loop_body_run {s : LoopBodyStep} (pre : LoopBodyPremises s) : LoopBodyReady s := by
  obtain ⟨tyUnit, -, typedBody⟩ :=
    Lower.Sim.typed_loop ⟨s.scalar, s.lo, s.hi, s.limit, s.body⟩ pre.typed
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

/-! ## Every term keeps the types -/

/-- Leaf obligation of `Exp.eval_hoare` for `exp_ok`. -/
private theorem leaf_ok {ctx : Ctx} {e : Exp} {st : State} {out : Outcome}
    (isLeaf :
      match e with
      | .call .. | .letIn .. | .assign .. | .seq .. | .ite .. | .matchEnum .. | .switch .. |
        .loop .. => False
      | _ => True)
    (eval : e.eval ctx st = some out) :
    ∀ scope ty, Run ctx scope e st → Check.typeOf scope.check e = .ok ty → Post scope ty out := by
  intro scope ty run typed
  cases e with
  | atom a => exact atom_ok ctx a scope st ty out run typed eval
  | bin op s l r => exact bin_ok ctx op s l r scope st ty out run typed eval
  | checked op s l r => exact checked_ok ctx op s l r scope st ty out run typed eval
  | un op s a => exact un_ok ctx op s a scope st ty out run typed eval
  | read p => exact read_ok ctx p scope st ty out run typed eval
  | borrow ex p => exact borrow_ok ctx ex p scope st ty out run typed eval
  | borrow2 p q => exact borrow2_ok ctx p q scope st ty out run typed eval
  | slice ex p lo hi => exact slice_ok ctx ex p lo hi scope st ty out run typed eval
  | len p => exact len_ok ctx p scope st ty out run typed eval
  | mk t args => exact mk_ok ctx t args scope st ty out run typed eval
  | ctor t tag p => exact ctor_ok ctx t tag p scope st ty out run typed eval
  | brk => exact brk_ok ctx scope st ty out run typed eval
  | cont => exact cont_ok ctx scope st ty out run typed eval
  | ret a => exact ret_ok ctx a scope st ty out run typed eval
  | _ => exact False.elim isLeaf

/-- Loop iteration type soundness, proved with `Exp.iterate_inv`. -/
private theorem iterate_ok {c : LoopIterCtx} (okBody : ExpOk c.ctx c.body)
    (bodyOk : LoopIterBodyOk c) :
    ∀ {count counter : Nat} {st : State} {out : Outcome},
      (count = 0 ∨ counter + count ≤ c.hi) →
        StoreOk c.scope.env st →
        (∀
          x ∈
            visitIterate (fun i s' => visits c.ctx c.body (s'.push (.scalar c.scalar i)))
              (fun i s' => (c.body.eval c.ctx (s'.push (.scalar c.scalar i))).map Outcome.pop) count
              counter st,
          x.valueBelow c.ctx) →
        Exp.iterate (fun i s' => (c.body.eval c.ctx (s'.push (.scalar c.scalar i))).map Outcome.pop)
            count counter st =
          some out →
        Post c.scope (some .unit) out := by
  intro count counter st out within store below iter
  obtain ⟨tb, typed⟩ := bodyOk.typedBody
  let step := fun i (s' : State) =>
    (c.body.eval c.ctx (s'.push (.scalar c.scalar i))).map Outcome.pop
  let visit := fun i (s' : State) => visits c.ctx c.body (s'.push (.scalar c.scalar i))
  let inv := fun rem ctr s =>
    (rem = 0 ∨ ctr + rem ≤ c.hi) ∧
      StoreOk c.scope.env s ∧ ∀ x ∈ visitIterate visit step rem ctr s, x.valueBelow c.ctx
  have stepPost :
    ∀ {rem ctr s o},
      inv (rem + 1) ctr s →
        step ctr s = some o →
        ∃ outB,
          o = outB.pop ∧
            Post ((c.scope.push ⟨.scalar c.scalar, .counter⟩).withLoop true) tb outB := by
    intro rem ctr s o ⟨hW, hS, hB⟩ ran
    obtain ⟨outB, evalB, rfl⟩ := Option.map_eq_some_iff.mp ran
    have run :=
      bodyOk.runBody ctr s (by omega) hS fun x m => hB x (by simp [visitIterate, visit, m])
    exact ⟨outB, rfl, okBody _ _ tb outB run typed evalB⟩
  refine
    Exp.iterate_inv (inv := inv) (post := Post c.scope (some .unit)) ⟨?_, ?_, ?_, ?_⟩
      ⟨within, store, below⟩ iter
  · intro _ _ ⟨_, hS, _⟩
    exact ⟨hS, _, rfl, fun _ => .of_fits rfl (fits_unit.mpr rfl)⟩
  · intro rem ctr s o hInv ran hsig
    obtain ⟨outB, rfl, postB⟩ := stepPost hInv ran
    refine ⟨by omega, postB.1.pop, fun x m => hInv.2.2 x ?_⟩
    rcases outB with ⟨sigB, stB⟩
    have hStep : step ctr s = some ⟨sigB, stB.pop⟩ := ran
    simp only [Outcome.pop] at hsig
    simp only [visitIterate, List.mem_append, hStep]
    rcases hsig with rfl | ⟨_, rfl⟩
    · exact .inr m
    · exact .inr m
  · intro rem ctr s st' hInv ran
    obtain ⟨outB, eq, postB⟩ := stepPost hInv ran
    have hst : st' = outB.state.pop := congrArg Outcome.state eq
    rw [hst]
    exact ⟨postB.1.pop, _, rfl, fun _ => .of_fits rfl (fits_unit.mpr rfl)⟩
  · intro rem ctr s v st' hInv ran
    obtain ⟨outB, eq, postB⟩ := stepPost hInv ran
    rcases outB with ⟨sigB, stB⟩
    simp only [Outcome.pop, Outcome.mk.injEq] at eq
    obtain ⟨rfl, rfl⟩ := eq
    exact ⟨postB.1.pop, postB.2⟩

/-- Normal-RHS assignment step for `exp_ok`. -/
private theorem assign_step_ok {ctx : Ctx} {p : Place} {rhs : Exp} :
    ∀ {st v st1 path st2 scope ty},
      (∀ {s o},
          rhs.eval ctx s = some o →
            ∀ sc t, Run ctx sc rhs s → Check.typeOf sc.check rhs = .ok t → Post sc t o) →
        rhs.eval ctx st.tick = some ⟨.normal v, st1⟩ →
        p.resolve ctx.width st1 = some path →
        st1.set path v = some st2 →
        Run ctx scope (.assign p rhs) st →
        Check.typeOf scope.check (.assign p rhs) = .ok ty → Post scope ty (.value .unit st2) := by
  intro st v st1 path st2 scope ty ihR evalR resolved written run typed
  obtain ⟨t, tyR, ta⟩ := unpack_assign typed
  have runR :=
    run.tickSub (e' := rhs) ⟨fun _ m => by simp [visits, m], fun _ m => by simp [callSites, m]⟩
  have postR := ihR evalR scope tyR runR ta.rhsTyped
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

/-- Enum-match, switch, and loop steps for `exp_ok`. -/
private theorem loop_step_ok {ctx : Ctx} {s : Scalar} {lo hi : Atom} {limit : Nat} {body : Exp} :
    ∀ {st l h out scope ty},
      (∀ {s' o},
          body.eval ctx s' = some o →
            ∀ sc t, Run ctx sc body s' → Check.typeOf sc.check body = .ok t → Post sc t o) →
        lo.evalScalar ctx.width st.cells s = some l →
        hi.evalScalar ctx.width st.cells s = some h →
        h - l ≤ limit →
        Exp.iterate (fun i s' => (body.eval ctx (s'.push (.scalar s i))).map Outcome.pop) (h - l) l
            st.tick =
          some out →
        Run ctx scope (.loop s lo hi limit body) st →
        Check.typeOf scope.check (.loop s lo hi limit body) = .ok ty → Post scope ty out := by
  intro st l h out scope ty ihBody gotL gotH small iter run typed
  have gotH' : hi.evalScalar scope.check.width st.cells s = some h := by
    rw [← run.width]
    exact gotH
  have ready :=
    loop_body_run (s := ⟨ctx, scope, s, lo, hi, limit, body, st, ty, h⟩) ⟨run, typed, gotH'⟩
  have hty : ty = some .unit := ready.tyUnit
  rw [hty]
  have hBound : h - l = 0 ∨ l + (h - l) ≤ h := by omega
  exact
    iterate_ok (c := ⟨ctx, scope, s, body, h⟩)
      (fun sc st' t' o' r' ty' ev' => ihBody ev' sc t' r' ty') ⟨ready.runBody, ready.typedBody⟩
      hBound (run.ok.cells (st' := st.tick) rfl).store
      (fun x m => run.below x (by simp [visits, gotL, gotH, small, m])) iter

/-- Enum-match step for `exp_ok`. -/
private theorem matchEnum_step_ok {ctx : Ctx} {scrut : Place} {arms : ExpList} :
    ∀ {st path tag payload arm o scope ty},
      (∀ {s out},
          arm.eval ctx s = some out →
            ∀ sc t, Run ctx sc arm s → Check.typeOf sc.check arm = .ok t → Post sc t out) →
        scrut.resolve ctx.width st = some path →
        st.get path = some (.enum tag payload) →
        arms.armAt tag = some arm →
        arm.eval ctx (st.tick.push payload) = some o →
        Run ctx scope (.matchEnum scrut arms) st →
        Check.typeOf scope.check (.matchEnum scrut arms) = .ok ty → Post scope ty o.pop := by
  intro st path tag payload arm o scope ty ihA resolved got hat evalA run typed
  have found : armAt arms tag = some arm := by rwa [armAt_eq]
  have resolved' : scrut.resolve scope.check.width st = some path := by
    rw [← run.width]
    exact resolved
  obtain ⟨pty, tk, ready⟩ :=
    matchEnum_arm_run (s := ⟨ctx, scope, scrut, arms, st, ty, path, tag, payload, arm⟩)
      ⟨run, typed, resolved', got, found⟩
  exact
    ((ihA evalA _ tk ready.armRun ready.armTyped).pop
          (below_pop (target := ⟨scope, .matchEnum scrut arms, st⟩) run (by simp [visits])
            (by simp [Exp.eval, resolved, got, ExpList.evalArm_of_armAt hat, evalA]))).mono
      ready.joined

/-- Matched switch-case step for `exp_ok`. -/
private theorem switchCase_step_ok {ctx : Ctx} {hd : SwitchHead} {arms : ExpList} {dflt : Exp} :
    ∀ {st n k arm out scope ty},
      (∀ {s o},
          arm.eval ctx s = some o →
            ∀ sc t, Run ctx sc arm s → Check.typeOf sc.check arm = .ok t → Post sc t o) →
        hd.scrut.evalNat ctx.width st.cells = some n →
        firstCase hd.cases n = some k →
        arms.armAt k = some arm →
        arm.eval ctx st.tick = some out →
        Run ctx scope (.switch hd.scrut hd.cases arms dflt) st →
        Check.typeOf scope.check (.switch hd.scrut hd.cases arms dflt) = .ok ty →
        Post scope ty out := by
  intro st n k arm out scope ty ihA gotN first hat evalA run typed
  have found : armAt arms k = some arm := by rwa [armAt_eq]
  obtain ⟨armsT, _, sw⟩ := unpack_switch (hd := hd) typed
  have at_ := armAt_some found
  obtain ⟨tk, typedArm, sub⟩ := Lower.Sim.casesTy_at sw.armsTyped found
  exact
    ((ihA evalA scope tk
              (run.tickSub
                ⟨fun _ m => by simp [visits, gotN, first, at_.visit, m], fun _ m => by
                  simp [callSites, at_.calls _ m]⟩)
              typedArm).mono
          sub).mono
      sw.joinArms

/-- Normal-first sequence step for `exp_ok`. -/
private theorem seq_step_ok {ctx : Ctx} {first second : Exp} :
    ∀ {st v st1 out scope ty},
      (∀ {s o},
          first.eval ctx s = some o →
            ∀ sc t, Run ctx sc first s → Check.typeOf sc.check first = .ok t → Post sc t o) →
        (∀ {s o},
          second.eval ctx s = some o →
            ∀ sc t, Run ctx sc second s → Check.typeOf sc.check second = .ok t → Post sc t o) →
        first.eval ctx st.tick = some ⟨.normal v, st1⟩ →
        second.eval ctx st1 = some out →
        Run ctx scope (.seq first second) st →
        Check.typeOf scope.check (.seq first second) = .ok ty → Post scope ty out := by
  intro st v st1 out scope ty ihF ihS evalF evalS run typed
  obtain ⟨⟨tf, typedF⟩, same⟩ := Borrow.NoAlias.typeOf_seq typed
  have runF :=
    run.tickSub (e' := first) ⟨fun _ m => by simp [visits, m], fun _ m => by simp [callSites, m]⟩
  have postF := ihF evalF scope tf runF typedF
  obtain ⟨t, rfl, -⟩ := postF.2
  rw [same t typedF] at typed
  have runS :=
    run.sub (parent := ⟨scope, .seq first second, st⟩) (child := ⟨scope, second, st1⟩)
      ⟨⟨run.ok.vars, postF.1⟩, rfl, rfl, fun _ m => by simp [visits, evalF, m], fun _ m => by
        simp [callSites, m]⟩
  exact ihS evalS scope ty runS typed

/-- Normal-bound `letIn` step for `exp_ok`. -/
private theorem letIn_step_ok {ctx : Ctx} {t : Ty} {bound body : Exp} :
    ∀ {st v st1 o scope ty},
      (∀ {s out},
          bound.eval ctx s = some out →
            ∀ sc t', Run ctx sc bound s → Check.typeOf sc.check bound = .ok t' → Post sc t' out) →
        (∀ {s out},
          body.eval ctx s = some out →
            ∀ sc t', Run ctx sc body s → Check.typeOf sc.check body = .ok t' → Post sc t' out) →
        bound.eval ctx st.tick = some ⟨.normal v, st1⟩ →
        body.eval ctx (st1.push v) = some o →
        Run ctx scope (.letIn t bound body) st →
        Check.typeOf scope.check (.letIn t bound body) = .ok ty → Post scope ty o.pop := by
  intro st v st1 o scope ty ihB ihBody evalB evalBody run typed
  obtain ⟨tb, hLet⟩ := Lower.Sim.typed_let typed
  have runB :=
    run.tickSub (e' := bound) ⟨fun _ m => by simp [visits, m], fun _ m => by simp [callSites, m]⟩
  have ready :=
    letIn_body_run (s := ⟨ctx, scope, t, bound, body, st, ty, tb, v, st1⟩)
      ⟨run, typed, hLet.someImp, evalB, ihB evalB scope tb runB hLet.bound⟩
  exact
    (ihBody evalBody _ ty ready.bodyRun ready.bodyTyped).pop
      (below_pop (target := ⟨scope, .letIn t bound body, st⟩) run (by simp [visits])
        (by simp [Exp.eval, evalB, evalBody]))

/-- Every run of a term the checks accept keeps the types they give, by `Exp.eval_hoare`. -/
public theorem exp_ok (ctx : Ctx) (e : Exp) : ExpOk ctx e := by
  intro scope st ty out run typed eval
  refine
    Exp.eval_hoare (ctx := ctx) (P := fun e st out =>
      ∀ scope ty, Run ctx scope e st → Check.typeOf scope.check e = .ok ty → Post scope ty out)
      ⟨leaf_ok, ?_, fun ihB ihBody evalB evalBody _ _ run typed =>
        letIn_step_ok ihB ihBody evalB evalBody run typed, ?_,
        fun ihR evalR resolved written _ _ run typed =>
        assign_step_ok ihR evalR resolved written run typed, ?_,
        fun ihF ihS evalF evalS _ _ run typed => seq_step_ok ihF ihS evalF evalS run typed, ?_, ?_,
        ?_, fun ihA resolved got hat evalA _ _ run typed =>
        matchEnum_step_ok ihA resolved got hat evalA run typed,
        fun ihA gotN first hat evalA _ _ run typed =>
        switchCase_step_ok (hd := ⟨_, _⟩) ihA gotN first hat evalA run typed, ?_,
        fun ihB gotL gotH small iter _ _ run typed =>
        loop_step_ok ihB gotL gotH small iter run typed⟩
      e st out eval scope ty run typed
  · intro callee sig args st vals passed r st' got passedIs called written scope ty run typed
    exact
      call_ok ctx callee sig args scope st ty _ run typed
        (by simp [Exp.eval, got, passedIs, called, written])
  · intro t bound body st out ihB evalB hsig scope ty run typed
    obtain ⟨tb, hLet⟩ := Lower.Sim.typed_let typed
    have runB :=
      run.tickSub (e' := bound) ⟨fun _ m => by simp [visits, m], fun _ m => by simp [callSites, m]⟩
    exact (ihB evalB scope tb runB hLet.bound).ofExit hsig
  · intro p rhs st out ihR evalR hsig scope ty run typed
    obtain ⟨_, tyR, ta⟩ := unpack_assign typed
    have runR :=
      run.tickSub (e' := rhs) ⟨fun _ m => by simp [visits, m], fun _ m => by simp [callSites, m]⟩
    exact (ihR evalR scope tyR runR ta.rhsTyped).ofExit hsig
  · intro first second st out ihF evalF hsig scope ty run typed
    obtain ⟨⟨tf, typedF⟩, -⟩ := Borrow.NoAlias.typeOf_seq typed
    have runF :=
      run.tickSub (e' := first) ⟨fun _ m => by simp [visits, m], fun _ m => by simp [callSites, m]⟩
    exact (ihF evalF scope tf runF typedF).ofExit hsig
  · intro cond a b st out ihT isTrue evalA scope ty run typed
    obtain ⟨tt, _, br⟩ := unpack_ite typed
    exact
      (ihT evalA scope tt
            (run.tickSub
              ⟨fun _ m => by simp [visits, isTrue, m], fun _ m => by simp [callSites, m]⟩)
            br.thenTyped).mono
        br.joinThen
  · intro cond a b st out ihE isFalse evalB scope ty run typed
    obtain ⟨_, te, br⟩ := unpack_ite typed
    exact
      (ihE evalB scope te
            (run.tickSub
              ⟨fun _ m => by simp [visits, isFalse, m], fun _ m => by simp [callSites, m]⟩)
            br.elseTyped).mono
        br.joinElse
  · intro scrut cases arms dflt st n out ihD gotN none' evalD scope ty run typed
    obtain ⟨_, dfltT, sw⟩ := unpack_switch (hd := ⟨scrut, cases⟩) typed
    exact
      (ihD evalD scope dfltT
            (run.tickSub
              ⟨fun _ m => by simp [visits, gotN, none', m], fun _ m => by simp [callSites, m]⟩)
            sw.dfltTyped).mono
        sw.joinDflt

/-! ## Every visit is typed -/

/-- Every visit emitted by a loop's `visitIterate` is typed. -/
private theorem visitIterate_typed {c : LoopIterCtx} (vtBody : VisitsTyped c.ctx c.body)
    (bodyOk : LoopIterBodyOk c) :
    ∀ count counter st,
      count = 0 ∨ counter + count ≤ c.hi →
        StoreOk c.scope.env st →
        (∀
          x ∈
            visitIterate (fun i s' => visits c.ctx c.body (s'.push (.scalar c.scalar i)))
              (fun i s' => (c.body.eval c.ctx (s'.push (.scalar c.scalar i))).map Outcome.pop) count
              counter st,
          x.valueBelow c.ctx) →
        ∀
          x ∈
            visitIterate (fun i s' => visits c.ctx c.body (s'.push (.scalar c.scalar i)))
              (fun i s' => (c.body.eval c.ctx (s'.push (.scalar c.scalar i))).map Outcome.pop) count
              counter st,
          Typed c.ctx x
  | 0, _, _, _, _, _, _, member => by simp [visitIterate] at member
  | count + 1, counter, st, within, store, below, x, member => by
    obtain ⟨tb, typed⟩ := bodyOk.typedBody
    simp only [visitIterate, List.mem_append] at below member
    have run := bodyOk.runBody counter st (by omega) store (fun y m => below y (.inl m))
    rcases member with member | member
    · exact vtBody _ _ tb run typed x member
    cases evalBody : c.body.eval c.ctx (st.push (.scalar c.scalar counter)) with
    | none => simp [evalBody] at member
    | some outBody =>
      obtain ⟨store', -⟩ := exp_ok c.ctx c.body _ _ tb outBody run typed evalBody
      rcases outBody with ⟨signal, st'⟩
      cases signal with
      | normal _
      | cont =>
        simp only [evalBody, Option.map_some, Outcome.pop] at below member
        exact
          visitIterate_typed vtBody bodyOk count (counter + 1) _ (by omega) store'.pop
            (fun y m => below y (.inr m)) x member
      | brk
      | ret _ => simp only [evalBody, Option.map_some, Outcome.pop, List.not_mem_nil] at member

/-- Visit typing for `.letIn`. -/
private theorem letIn_visits {ctx : Ctx} {ty : Ty} {bound body : Exp}
    (vtBound : VisitsTyped ctx bound) (vtBody : VisitsTyped ctx body) :
    VisitsTyped ctx (.letIn ty bound body) := by
  intro scope st t run typed x member
  obtain ⟨tb, hLet⟩ := Lower.Sim.typed_let typed
  have runB :=
    run.tickSub (e' := bound) ⟨fun _ m => by simp [visits, m], fun _ m => by simp [callSites, m]⟩
  simp only [visits, List.mem_cons, List.mem_append] at member
  rcases member with (rfl | member) | member
  · exact ⟨scope, t, ⟨run, typed⟩⟩
  · exact vtBound scope st.tick tb runB hLet.bound x member
  cases evalB : bound.eval ctx st.tick with
  | none => simp [evalB] at member
  | some outB =>
    rcases outB with ⟨signal, st'⟩
    cases signal <;> simp only [evalB, List.not_mem_nil] at member
    have ready :=
      letIn_body_run (s := ⟨ctx, scope, ty, bound, body, st, t, tb, _, st'⟩)
        ⟨run, typed, hLet.someImp, evalB, exp_ok ctx bound scope st.tick tb _ runB hLet.bound evalB⟩
    exact vtBody _ _ t ready.bodyRun ready.bodyTyped x member

/-- Visit typing for `.seq`. -/
private theorem seq_visits {ctx : Ctx} {first second : Exp} (vtFirst : VisitsTyped ctx first)
    (vtSecond : VisitsTyped ctx second) : VisitsTyped ctx (.seq first second) := by
  intro scope st ty run typed x member
  obtain ⟨⟨tf, typedF⟩, same⟩ := Borrow.NoAlias.typeOf_seq typed
  have runF :=
    run.tickSub (e' := first) ⟨fun _ m => by simp [visits, m], fun _ m => by simp [callSites, m]⟩
  simp only [visits, List.mem_cons, List.mem_append] at member
  rcases member with (rfl | member) | member
  · exact ⟨scope, ty, ⟨run, typed⟩⟩
  · exact vtFirst scope st.tick tf runF typedF x member
  cases evalF : first.eval ctx st.tick with
  | none => simp [evalF] at member
  | some outF =>
    rcases outF with ⟨signal, st'⟩
    cases signal <;> simp only [evalF, List.not_mem_nil] at member
    have postF := exp_ok ctx first scope st.tick tf _ runF typedF evalF
    obtain ⟨t, rfl, -⟩ := postF.2
    rw [same t typedF] at typed
    have runS :=
      run.sub (parent := ⟨scope, .seq first second, st⟩) (child := ⟨scope, second, st'⟩)
        ⟨⟨run.ok.vars, postF.1⟩, rfl, rfl, fun _ m => by simp [visits, evalF, m], fun _ m => by
          simp [callSites, m]⟩
    exact vtSecond scope st' ty runS typed x member

/-- Visit typing for `.matchEnum`. -/
private theorem matchEnum_visits {ctx : Ctx} {scrut : Place} {arms : ExpList}
    (vtArms : ArmsTyped ctx arms) : VisitsTyped ctx (.matchEnum scrut arms) := by
  intro scope st ty run typed x member
  simp only [visits, List.mem_cons] at member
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
    exact (vtArms.at found) _ _ tk ready.armRun ready.armTyped x member

/-- Visit typing for `.switch`. -/
private theorem switch_visits {ctx : Ctx} {hd : SwitchHead} {arms : ExpList} {dflt : Exp}
    (vtArms : ArmsTyped ctx arms) (vtDflt : VisitsTyped ctx dflt) :
    VisitsTyped ctx (.switch hd.scrut hd.cases arms dflt) := by
  intro scope st ty run typed x member
  obtain ⟨_, dfltT, sw⟩ := unpack_switch typed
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
        (vtArms.at found) scope st.tick tk
          (run.tickSub
            ⟨fun _ m => by simp [visits, gotN, first, at_.visit, m], fun _ m => by
              simp [callSites, at_.calls _ m]⟩)
          typedArm x member
  · rename_i none
    exact
      vtDflt scope st.tick dfltT
        (run.tickSub
          ⟨fun _ m => by simp [visits, gotN, none, m], fun _ m => by simp [callSites, m]⟩)
        sw.dfltTyped x member

mutual
/-- Every visit of a run of a term the checks accept is typed. -/
public theorem visits_typed (ctx : Ctx) : (e : Exp) → VisitsTyped ctx e
  | .letIn _ bound body => letIn_visits (visits_typed ctx bound) (visits_typed ctx body)
  | .assign _ rhs => fun scope st ty run typed x member => by
    obtain ⟨_, tyR, ta⟩ := unpack_assign typed
    simp only [visits, List.mem_cons] at member
    rcases member with rfl | member
    · exact ⟨scope, ty, ⟨run, typed⟩⟩
    · exact
        visits_typed ctx rhs scope st.tick tyR
          (run.tickSub ⟨fun _ m => by simp [visits, m], fun _ m => by simp [callSites, m]⟩)
          ta.rhsTyped x member
  | .seq first second => seq_visits (visits_typed ctx first) (visits_typed ctx second)
  | .ite _ thenBranch elseBranch => fun scope st ty run typed x member => by
    obtain ⟨tt, te, br⟩ := unpack_ite typed
    simp only [visits, List.mem_cons] at member
    rcases member with rfl | member
    · exact ⟨scope, ty, ⟨run, typed⟩⟩
    split at member
    · rename_i chosen
      exact
        visits_typed ctx thenBranch scope st.tick tt
          (run.tickSub ⟨fun _ m => by simp [visits, chosen, m], fun _ m => by simp [callSites, m]⟩)
          br.thenTyped x member
    · rename_i chosen
      exact
        visits_typed ctx elseBranch scope st.tick te
          (run.tickSub ⟨fun _ m => by simp [visits, chosen, m], fun _ m => by simp [callSites, m]⟩)
          br.elseTyped x member
    · simp at member
  | .matchEnum _ arms => matchEnum_visits (arms_typed ctx arms)
  | .switch scrut cases arms dflt =>
    switch_visits (hd := ⟨scrut, cases⟩) (arms_typed ctx arms) (visits_typed ctx dflt)
  | .loop s lo hi limit body => fun scope st ty run typed x member => by
    simp only [visits, List.mem_cons] at member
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
      visitIterate_typed (c := ⟨ctx, scope, s, body, h⟩) (visits_typed ctx body)
        ⟨ready.runBody, ready.typedBody⟩ (h - l) l st.tick hBound
        (run.ok.cells (st' := st.tick) rfl).store
        (fun y m => run.below y (by simp [visits, run.width, gotL, gotH, small, m])) x member
  | .atom _ | .bin .. | .checked .. | .un .. | .read _ | .borrow .. | .borrow2 .. | .slice .. |
    .len _ | .mk .. | .ctor .. | .call .. | .brk | .cont | .ret _ =>
    fun scope st ty run typed x member => by
    rw [show visits ctx _ st = [⟨_, st⟩] from rfl, List.mem_singleton] at member
    subst member
    exact ⟨scope, ty, ⟨run, typed⟩⟩
/-- Every arm of a list has typed visits. -/
private theorem arms_typed (ctx : Ctx) : (arms : ExpList) → ArmsTyped ctx arms
  | .nil => trivial
  | .cons arm rest => ⟨visits_typed ctx arm, arms_typed ctx rest⟩
end

end Millipede.TypeSound

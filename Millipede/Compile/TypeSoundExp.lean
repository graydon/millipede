module

public import Millipede.Compile.TypeSoundCall

/-!
# Evaluation keeps the checker's types

`exp_ok` and `visits_typed` establish type preservation for every checked Core term:
- `exp_ok` instantiates `Core.Exp.eval_hoare` and `Core.Exp.iterate_inv` directly to show that a
  run of a checked term keeps `Post`: the store after the run is of the scope's types, a normal
  value is of the term's type when a variable may hold that type, and a returned value fits the
  function's result type.
- `visits_typed` uses `exp_ok` across compound control-flow constructs to show that every visit
  recorded along a run is checked in a scope agreeing with its store (`Typed`).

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

/-- Hoare predicate carried through `Core.Exp.eval_hoare` in `exp_ok`. -/
private abbrev EvalPost (ctx : Ctx) (e : Exp) (st : State) (out : Outcome) : Prop :=
  ∀ scope ty, Run ctx scope e st → Check.typeOf scope.check e = .ok ty → Post scope ty out

private theorem armAt_eq : ∀ (arms : ExpList) (k : Nat), armAt arms k = arms.armAt k
  | .nil, _ => rfl
  | .cons _ _, 0 => rfl
  | .cons _ rest, k + 1 => armAt_eq rest k

private theorem visitArm_of_armAt {ctx : Ctx} :
    ∀ {arms : ExpList} {k : Nat} {arm : Exp} {st : State},
      armAt arms k = some arm → visitArm ctx arms k st = visits ctx arm st
  | .cons _ _, 0, _, _, found => by
    cases found
    rfl
  | .cons _ rest, k + 1, _, _, found => by
    simpa [visitArm] using visitArm_of_armAt (arms := rest) (k := k) found
  | .nil, _, _, _, found => by simp [armAt] at found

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

private theorem Post.value {scope : Scope} {st : State} {ty : Ty} {v : Val} (ok : scope.Ok st)
    (valOk : ValOk scope.top ty v) : Post scope (some ty) (.value v st.tick) :=
  ⟨(ok.cells (st' := st.tick) rfl).store, ty, rfl, fun _ => valOk⟩

private theorem Post.mono {scope : Scope} {a b : Option Ty} {out : Outcome}
    (post : Post scope a out) (sub : ∀ t, a = some t → b = some t) : Post scope b out := by
  rcases out with ⟨signal, st⟩
  cases signal <;> simp only [Post] at post ⊢
  · obtain ⟨store, sigP⟩ := post
    obtain ⟨t, rfl, ok⟩ := sigP
    exact ⟨store, t, sub t rfl, ok⟩
  all_goals exact post

private theorem Post.ofExit {scope : Scope} {a b : Option Ty} {out : Outcome}
    (post : Post scope a out) (hsig : ∀ v, out.signal ≠ .normal v) : Post scope b out := by
  rcases out with ⟨signal, st⟩
  cases signal
  · exact absurd rfl (hsig _)
  all_goals exact post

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

private theorem usize_ok {frame : TyFrame} {n : Nat} (lt : n < 2 ^ frame.width.bits) :
    ValOk frame .usize (.usize n) :=
  .of_fits rfl (fits_scalar.mpr ⟨n, rfl, by simpa [Scalar.size, Width.max] using lt⟩)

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

/-! ## Leaf and call rules for `Exp.eval_hoare` -/

private theorem leaf_scalar_ok {ctx : Ctx} {e : Exp} {st : State} {out : Outcome}
    (isKind :
      (match e with
        | .atom _ | .bin .. | .checked .. | .un .. | .brk | .cont | .ret _ => true
        | _ => false) =
        true)
    (eval : e.eval ctx st = some out) : EvalPost ctx e st out := by
  intro scope ty run typed
  cases e with
  | atom a =>
    obtain ⟨t, typedA, typed⟩ := bind_eq_ok typed
    cases pure_eq_ok typed
    simp only [Exp.eval, run.width, Option.map_eq_some_iff] at eval
    obtain ⟨v, got, rfl⟩ := eval
    exact .value run.ok (run.ok.atom ⟨a, t, v⟩ typedA got)
  | bin op s lhs rhs =>
    obtain ⟨_, typedL, r1⟩ := bind_eq_ok typed
    obtain ⟨_, typedR, r2⟩ := bind_eq_ok r1
    obtain ⟨t, binT, typed⟩ := bind_eq_ok r2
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
  | checked op s lhs rhs =>
    obtain ⟨_, typedL, r1⟩ := bind_eq_ok typed
    obtain ⟨_, -, typed⟩ := bind_eq_ok r1
    obtain rfl : ty = some (.result .unit (.scalar s)) := by
      split at typed
      · exact pure_eq_ok typed
      · exact absurd typed throw_ne_ok
    simp only [Exp.eval, run.width] at eval
    split at eval <;> try cases eval
    rename_i a b gotA _
    obtain ⟨v, applied, rfl⟩ := Option.map_eq_some_iff.mp eval
    exact
      .value run.ok
        (checkedOp_ok ⟨op, s, a, b, v⟩ (run.ok.scalar ⟨lhs, s, a⟩ (expectAtom_ok typedL) gotA)
          applied)
  | un op s arg =>
    obtain ⟨_, typedA, r1⟩ := bind_eq_ok typed
    obtain ⟨t, unT, typed⟩ := bind_eq_ok r1
    cases pure_eq_ok typed
    simp only [Exp.eval, run.width] at eval
    split at eval <;> try cases eval
    rename_i a gotA
    obtain ⟨v, applied, rfl⟩ := Option.map_eq_some_iff.mp eval
    exact
      .value run.ok
        (unOp_ok ⟨op, s, a, t, v⟩
          ⟨run.ok.scalar ⟨arg, s, a⟩ (expectAtom_ok typedA) gotA, unT, applied⟩)
  | brk
  | cont =>
    cases eval
    exact ⟨(run.ok.cells (st' := st.tick) rfl).store, trivial⟩
  | ret a =>
    simp only [Exp.eval, run.width, Option.map_eq_some_iff] at eval
    obtain ⟨v, got, rfl⟩ := eval
    exact
      ⟨(run.ok.cells (st' := st.tick) rfl).store,
        (run.ok.atom ⟨a, scope.check.result, v⟩ (Lower.Sim.typed_ret typed) got).fits run.result⟩
  | _ => cases isKind

private theorem leaf_ref_ok {ctx : Ctx} {e : Exp} {st : State} {out : Outcome}
    (isKind :
      (match e with
        | .read _ | .borrow .. | .borrow2 .. => true
        | _ => false) =
        true)
    (eval : e.eval ctx st = some out) : EvalPost ctx e st out := by
  intro scope ty run typed
  cases e with
  | read p =>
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
  | borrow exclusive
    p =>
    obtain ⟨t, typedP, checks⟩ := by simpa only [Check.typeOf, Lower.Sim.except_bind_ok] using typed
    obtain ⟨-, rest⟩ := Lower.Sim.expectWritableIf_ok ⟨scope.check, p, "`&mut`", exclusive⟩ checks
    obtain ⟨ok, hty⟩ := ite_throw_first rest
    cases hty
    simp only [Exp.eval, run.width, Option.map_eq_some_iff] at eval
    obtain ⟨path, resolved, rfl⟩ := eval
    exact .value run.ok (.of_refOk ⟨by simpa using ok, run.ok.place p typedP resolved⟩)
  | borrow2 p q =>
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
  | _ => cases isKind

private theorem leaf_slice_ok {ctx : Ctx} {e : Exp} {st : State} {out : Outcome}
    (isKind :
      (match e with
        | .slice .. => true
        | _ => false) =
        true)
    (eval : e.eval ctx st = some out) : EvalPost ctx e st out := by
  intro scope ty run typed
  cases e with
  | slice exclusive p lo hi =>
    obtain ⟨_, -, r1⟩ := bind_eq_ok typed
    obtain ⟨_, typedHi, r2⟩ := bind_eq_ok r1
    obtain ⟨t, typedP, typed⟩ := bind_eq_ok r2
    simp only [Exp.eval, run.width] at eval
    split at eval <;> try cases eval
    rename_i path l h resolved _ gotH
    have hLt : h < 2 ^ scope.check.width.bits := by
      simpa [Scalar.size, Width.max] using
        run.ok.scalar ⟨hi, .usize, h⟩ (expectAtom_ok typedHi) gotH
    have to := run.ok.place p typedP resolved
    obtain ⟨w, got, okW⟩ := run.ok.store.get to
    rw [got] at eval
    split at typed
    · obtain rfl :=
        pure_eq_ok
          (Lower.Sim.expectWritableIf_ok ⟨scope.check, p, "`&mut` slice", exclusive⟩ typed).2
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
        .value run.ok
          (.of_refOk ⟨by simpa [Lower.Ty.holdsRef] using noRef, hBound, _, by omega, to⟩)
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
  | _ => cases isKind

private theorem leaf_len_ok {ctx : Ctx} {p : Place} {st : State} {out : Outcome}
    (eval : (Exp.len p).eval ctx st = some out) : EvalPost ctx (.len p) st out := by
  intro scope ty run typed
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

private theorem mk_ctor_ok {ctx : Ctx} {e : Exp} {st : State} {out : Outcome}
    (isKind :
      (match e with
        | .mk .. | .ctor .. => true
        | _ => false) =
        true)
    (eval : e.eval ctx st = some out) : EvalPost ctx e st out := by
  intro scope t run typed
  cases e with
  | mk ty args =>
    obtain ⟨rfl, noRef, mkArgs⟩ := Lower.Sim.typed_mk typed
    obtain ⟨tys, checked, shape⟩ := mkArgs
    simp only [Exp.eval, run.width, Option.map_eq_some_iff] at eval
    obtain ⟨vs, got, rfl⟩ := eval
    have fit : Each (Fits · · scope.check.width) tys vs :=
      (run.ok.args checked got).mono fun t member v ok =>
        ok.fits
          (by
            rcases shape with ⟨fields, hEq⟩ | ⟨elem, hEq⟩
            · obtain ⟨_, rfl, rfl⟩ := hEq
              exact holdsRef_mem_false (by simpa [Lower.Ty.holdsRef] using noRef) member
            · obtain ⟨_, rfl, rfl⟩ := hEq
              rw [List.eq_of_mem_replicate member]
              simpa [Lower.Ty.holdsRef] using noRef)
    refine .value run.ok (.of_fits noRef ?_)
    rcases shape with ⟨_, hEq⟩ | ⟨_, hEq⟩
    · obtain ⟨_, rfl, rfl⟩ := hEq
      exact fits_struct.mpr ⟨vs, rfl, fit.fieldsFit⟩
    · obtain ⟨_, rfl, rfl⟩ := hEq
      exact fits_arr.mpr ⟨vs, ⟨rfl, by simpa using fit.length, fit.replicate⟩⟩
  | ctor ty tag
    payload =>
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
  | _ => cases isKind

private theorem call_ok {ctx : Ctx} {callee : Callee} {sig : Sig} {args : List Atom} :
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

/-! ## Compound typing helpers and `Core.Exp.eval_hoare` rules -/

/-- Typing evidence unpacked from a checked assignment expression. This is proof-only evidence. -/
private structure AssignTyped (c : Check.Ctx) (p : Place) (rhs : Exp) (ty : Option Ty) (t : Ty)
    (tyR : Option Ty) : Prop where
  /-- the target place has type `t` -/
  placeTy : Check.placeTy c p = .ok t
  /-- the target type holds no reference -/
  noRef : Lower.Ty.holdsRef t = false
  /-- the right-hand side checks to `tyR` -/
  rhsTy : Check.typeOf c rhs = .ok tyR
  /-- any normal right-hand side type matches `t` and forces the assignment type to `unit` -/
  result : ∀ r, tyR = some r → r = t ∧ ty = some .unit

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
  refine ⟨t, tyR, typedP, by simpa using noRef, typedR, fun r hr => ?_⟩
  rw [hr] at rest
  simp only at rest
  split at rest
  · rename_i eq
    cases pure_eq_ok rest
    exact ⟨by simpa using eq, rfl⟩
  · exact absurd rest throw_ne_ok

/-- Typing evidence unpacked from a checked `switch` expression. This is proof-only evidence. -/
private structure SwitchTypes (c : Check.Ctx) (sw : SwitchExpr) (ty armsT dfltT : Option Ty) :
    Prop where
  /-- the case arms check to `armsT` -/
  armsTy : Check.casesTy c sw.head.cases.length sw.arms = .ok armsT
  /-- the default branch checks to `dfltT` -/
  dfltTy : Check.typeOf c sw.dflt = .ok dfltT
  /-- any normal arm type agrees with the whole `switch` type -/
  armsSub : ∀ t, armsT = some t → ty = some t
  /-- any normal default type agrees with the whole `switch` type -/
  dfltSub : ∀ t, dfltT = some t → ty = some t

private theorem unpack_switch {c : Check.Ctx} {sw : SwitchExpr} {ty : Option Ty}
    (typed : Check.typeOf c (.switch sw.head.scrut sw.head.cases sw.arms sw.dflt) = .ok ty) :
    ∃ armsT dfltT, SwitchTypes c sw ty armsT dfltT := by
  simp only [Check.typeOf] at typed
  obtain ⟨scrutTy, -, rest⟩ := bind_eq_ok typed
  cases scrutTy with
  | scalar s =>
    simp only at rest
    split at rest
    · obtain ⟨armsT, typedArms, rest⟩ := bind_eq_ok rest
      obtain ⟨dfltT, typedDflt, joined⟩ := bind_eq_ok rest
      obtain ⟨jA, jD⟩ := Borrow.NoAlias.join_ok joined
      exact ⟨armsT, dfltT, typedArms, typedDflt, jA, jD⟩
    · exact absurd rest throw_ne_ok
  | _ => exact absurd rest throw_ne_ok

private abbrev loopStep (ctx : Ctx) (s : Scalar) (body : Exp) : Nat → State → Option Outcome :=
  fun i s' => (body.eval ctx (s'.push (.scalar s i))).map Outcome.pop

private abbrev loopVisits (ctx : Ctx) (s : Scalar) (body : Exp) (count counter : Nat) (st : State) :
    List Visit :=
  visitIterate (fun i s' => visits ctx body (s'.push (.scalar s i))) (loopStep ctx s body) count
    counter st

/-- Data identifying a checked loop expression and its upper bound value. This is data. -/
private structure LoopSite where
  /-- the enclosing scope -/
  scope : Scope
  /-- the loop counter scalar type -/
  ty : Scalar
  /-- the lower bound atom -/
  lo : Atom
  /-- the upper bound atom -/
  hi : Atom
  /-- the static iteration limit -/
  limit : Nat
  /-- the loop body expression -/
  body : Exp
  /-- the state at loop entry -/
  st : State
  /-- the evaluated upper bound numeral -/
  hiVal : Nat

private abbrev LoopSite.exp (s : LoopSite) : Exp :=
  .loop s.ty s.lo s.hi s.limit s.body

/-- Ready loop-body typing and per-iteration `Run` builder for `s`. This is proof-only evidence. -/
private structure LoopBodyReady (ctx : Ctx) (s : LoopSite) : Prop where
  /-- the loop body checks in the counter-extended loop scope -/
  typed :
    ∃ tb, Check.typeOf ((s.scope.push ⟨.scalar s.ty, .counter⟩).withLoop true).check s.body = .ok tb
  /-- each counter below `s.hiVal` with a valid store and visits yields a body `Run` -/
  mkRun :
    ∀ ctr s',
      ctr < s.hiVal →
        StoreOk s.scope.env s' →
        (∀ x ∈ visits ctx s.body (s'.push (.scalar s.ty ctr)), x.valueBelow ctx) →
        Run ctx ((s.scope.push ⟨.scalar s.ty, .counter⟩).withLoop true) s.body
          (s'.push (.scalar s.ty ctr))

private theorem loop_body_ready {ctx : Ctx} (s : LoopSite) {t : Option Ty}
    (run : Run ctx s.scope s.exp s.st) (typed : Check.typeOf s.scope.check s.exp = .ok t)
    (gotH : s.hi.evalScalar ctx.width s.st.cells s.ty = some s.hiVal) : LoopBodyReady ctx s := by
  obtain ⟨_, -, tbPack⟩ := Lower.Sim.typed_loop ⟨s.ty, s.lo, s.hi, s.limit, s.body⟩ typed
  obtain ⟨_, -, t1⟩ := bind_eq_ok typed
  obtain ⟨_, tHi, -⟩ := bind_eq_ok t1
  have gotH' : s.hi.evalScalar s.scope.check.width s.st.cells s.ty = some s.hiVal := by
    rw [← run.width]
    exact gotH
  have hLt := run.ok.scalar ⟨s.hi, s.ty, s.hiVal⟩ (expectAtom_ok tHi) gotH'
  exact
    ⟨tbPack, fun ctr s' lt store below =>
      ⟨run.width,
        (Scope.Ok.push ⟨run.ok.vars, store⟩
              (.of_fits rfl (fits_scalar.mpr ⟨ctr, rfl, Nat.lt_trans lt hLt⟩))).withLoop
          true,
        run.result, below, fun sym sig m => run.calls sym sig (by simpa [callSites] using m)⟩⟩

/-- Premises for simulating one `Exp.loop` evaluation via `Exp.iterate_inv`. This is proof-only
evidence. -/
private structure LoopHoarePrem (ctx : Ctx) (s : LoopSite) (loVal : Nat) (t : Option Ty)
    (out : Outcome) : Prop where
  /-- induction hypothesis for every evaluating run of the loop body -/
  ihBody : ∀ {s' o}, s.body.eval ctx s' = some o → EvalPost ctx s.body s' o
  /-- evaluating the lower bound produces `loVal` -/
  gotL : s.lo.evalScalar ctx.width s.st.cells s.ty = some loVal
  /-- evaluating the upper bound produces `s.hiVal` -/
  gotH : s.hi.evalScalar ctx.width s.st.cells s.ty = some s.hiVal
  /-- the iteration count fits within `s.limit` -/
  small : s.hiVal - loVal ≤ s.limit
  /-- iterating the loop body yields `out` -/
  iter : Exp.iterate (loopStep ctx s.ty s.body) (s.hiVal - loVal) loVal s.st.tick = some out
  /-- the enclosing loop satisfies `Run` -/
  run : Run ctx s.scope s.exp s.st
  /-- the loop checks to `t` -/
  typed : Check.typeOf s.scope.check s.exp = .ok t

private theorem loop_hoare_rule {ctx : Ctx} (s : LoopSite) {loVal : Nat} {t : Option Ty}
    {out : Outcome} (pre : LoopHoarePrem ctx s loVal t out) : Post s.scope t out := by
  obtain ⟨rfl, -, -⟩ := Lower.Sim.typed_loop ⟨s.ty, s.lo, s.hi, s.limit, s.body⟩ pre.typed
  have ready := loop_body_ready s pre.run pre.typed pre.gotH
  obtain ⟨tb, typedBody⟩ := ready.typed
  let inv := fun rem ctr s' =>
    (rem = 0 ∨ ctr + rem ≤ s.hiVal) ∧
      StoreOk s.scope.env s' ∧ ∀ x ∈ loopVisits ctx s.ty s.body rem ctr s', x.valueBelow ctx
  have stepB :
    ∀ rem ctr s' out',
      inv (rem + 1) ctr s' →
        loopStep ctx s.ty s.body ctr s' = some out' →
        ∃ oB, out' = oB.pop ∧ Post ((s.scope.push ⟨.scalar s.ty, .counter⟩).withLoop true) tb oB :=
    fun rem ctr s' out' hInv ran => by
    obtain ⟨oB, evalB, hPop⟩ := Option.map_eq_some_iff.mp ran
    have runB :=
      ready.mkRun ctr s' (by rcases hInv.1 with h | h <;> omega) hInv.2.1 fun x m =>
        hInv.2.2 x (by simp [loopVisits, visitIterate, m])
    exact ⟨oB, hPop.symm, pre.ihBody evalB _ tb runB typedBody⟩
  refine
    Exp.iterate_inv (inv := inv) (post := Post s.scope (some .unit)) ⟨?_, ?_, ?_, ?_⟩ ?_ pre.iter
  · exact fun hInv => ⟨hInv.2.1, _, rfl, fun _ => .of_fits rfl (fits_unit.mpr rfl)⟩
  · intro rem ctr s' out' hInv ran hsig
    obtain ⟨oB, hPop, postB⟩ := stepB rem ctr s' out' hInv ran
    refine
      ⟨by rcases hInv.1 with h | h <;> omega, by simpa [hPop, Outcome.pop] using postB.1.pop,
        fun x m => ?_⟩
    apply hInv.2.2 x
    rcases out' with ⟨sig', st'⟩
    rcases hsig with rfl | ⟨_, rfl⟩ <;> simp [loopVisits, visitIterate, ran, m]
  · intro rem ctr s' st1 hInv ran
    obtain ⟨oB, hPop, postB⟩ := stepB rem ctr s' _ hInv ran
    have hPopSt : st1 = oB.state.pop := congrArg Outcome.state hPop
    exact ⟨by simpa [hPopSt] using postB.1.pop, _, rfl, fun _ => .of_fits rfl (fits_unit.mpr rfl)⟩
  · intro rem ctr s' v st1 hInv ran
    obtain ⟨oB, hPop, postB⟩ := stepB rem ctr s' _ hInv ran
    rcases oB with ⟨sigB, stB⟩
    simp only [Outcome.pop, Outcome.mk.injEq] at hPop
    rcases hPop with ⟨rfl, rfl⟩
    exact ⟨postB.1.pop, postB.2⟩
  · exact
      ⟨by omega, (pre.run.ok.cells (st' := s.st.tick) rfl).store, fun x m =>
        pre.run.below x (by simp [visits, pre.gotL, pre.gotH, pre.small, m])⟩

/-- Data identifying one `matchEnum` dispatch site. This is data. -/
private structure MatchSite where
  /-- the enclosing scope -/
  scope : Scope
  /-- the scrutinee place -/
  scrut : Place
  /-- the list of enum arms -/
  arms : ExpList
  /-- the store state at match entry -/
  st : State
  /-- the checked result type of the match -/
  ty : Option Ty
  /-- the resolved scrutinee path -/
  path : Path
  /-- the enum variant tag read from the store -/
  tag : Nat
  /-- the enum variant payload read from the store -/
  payload : Val
  /-- the selected arm expression -/
  arm : Exp

/-- Premises ensuring that a `matchEnum` arm is well-typed and ready to run. This is proof-only
evidence. -/
private structure MatchPrem (ctx : Ctx) (m : MatchSite) : Prop where
  /-- the enclosing match satisfies `Run` -/
  run : Run ctx m.scope (.matchEnum m.scrut m.arms) m.st
  /-- the match checks to `m.ty` -/
  typed : Check.typeOf m.scope.check (.matchEnum m.scrut m.arms) = .ok m.ty
  /-- the scrutinee resolves to `m.path` -/
  resolved : m.scrut.resolve ctx.width m.st = some m.path
  /-- reading `m.path` produces `.enum m.tag m.payload` -/
  got : m.st.get m.path = some (.enum m.tag m.payload)
  /-- `m.arms` selects `m.arm` at `m.tag` -/
  found : armAt m.arms m.tag = some m.arm

/-- Ready arm run and typing evidence produced by `matchEnum_arm_ready`. This is proof-only
evidence. -/
private structure MatchArmReady (ctx : Ctx) (m : MatchSite) (pty : Ty) (tk : Option Ty) : Prop where
  /-- the selected arm satisfies `Run` with the payload pushed -/
  run : Run ctx (m.scope.push ⟨pty, .payload⟩) m.arm (m.st.tick.push m.payload)
  /-- the selected arm checks to `tk` -/
  typed : Check.typeOf (m.scope.push ⟨pty, .payload⟩).check m.arm = .ok tk
  /-- any normal arm type agrees with the whole match type -/
  join : ∀ u, tk = some u → m.ty = some u

private theorem matchEnum_arm_ready {ctx : Ctx} (m : MatchSite) (pre : MatchPrem ctx m) :
    ∃ pty tk, MatchArmReady ctx m pty tk := by
  obtain ⟨t, typedP, typed'⟩ := bind_eq_ok pre.typed
  split at typed'
  rotate_left
  · exact absurd typed' throw_ne_ok
  have at_ := armAt_some pre.found
  have resolved' : m.scrut.resolve m.scope.check.width m.st = some m.path := by
    rw [← pre.run.width]
    exact pre.resolved
  obtain ⟨w, got', okW⟩ := pre.run.ok.store.get (pre.run.ok.place m.scrut typedP resolved')
  rw [pre.got] at got'
  cases got'
  obtain ⟨noRef, fits⟩ := okW.plain (fun _ => by simp [RefOk]) nofun
  obtain ⟨_, _, hEnum⟩ := fits_enum.mp fits
  obtain ⟨pty, ef⟩ := hEnum
  have same := ef.valEq
  cases same
  obtain ⟨tk, typedArm, joined⟩ := Lower.Sim.armsTy_at typed' pre.found ef.payloadAt
  have okP : ValOk m.scope.top pty m.payload :=
    .of_fits (holdsRef_get_false (by simpa [Lower.Ty.holdsRef] using noRef) ef.payloadAt)
      ef.payloadFits
  exact
    ⟨pty, tk,
      pre.run.sub (parent := ⟨m.scope, .matchEnum m.scrut m.arms, m.st⟩) (child :=
        ⟨m.scope.push ⟨pty, .payload⟩, m.arm, m.st.tick.push m.payload⟩)
        ⟨Scope.Ok.push (pre.run.ok.cells (st' := m.st.tick) rfl) okP, rfl, rfl, fun _ mem => by
          simp [visits, pre.resolved, pre.got, at_.visit, mem], fun _ mem => by
          simp [callSites, at_.calls _ mem]⟩,
      typedArm, joined⟩

/-- Data and evaluation premises for the `letIn` Hoare rule. This is a mix of data and proof. -/
private structure LetInStep (ctx : Ctx) where
  /-- declared local type -/
  ty : Ty
  /-- bound sub-expression -/
  bound : Exp
  /-- body sub-expression -/
  body : Exp
  /-- state before evaluating `letIn` -/
  st : State
  /-- normal value produced by `bound` -/
  val : Val
  /-- state after evaluating `bound` -/
  st1 : State
  /-- outcome produced by `body` -/
  out : Outcome
  /-- induction hypothesis for `bound` -/
  ihB : ∀ {s o}, bound.eval ctx s = some o → EvalPost ctx bound s o
  /-- induction hypothesis for `body` -/
  ihBody : ∀ {s o}, body.eval ctx s = some o → EvalPost ctx body s o
  /-- evaluating `bound` produces `val` and `st1` -/
  evalB : bound.eval ctx st.tick = some ⟨.normal val, st1⟩
  /-- evaluating `body` with `val` pushed produces `out` -/
  evalBody : body.eval ctx (st1.push val) = some out

private theorem letIn_hoare_rule {ctx : Ctx} (step : LetInStep ctx) :
    EvalPost ctx (.letIn step.ty step.bound step.body) step.st step.out.pop := by
  intro scope t run typed
  obtain ⟨tb, hLet⟩ := Lower.Sim.typed_let typed
  have runB :=
    run.tickSub (e' := step.bound)
      ⟨fun _ m => by simp [visits, m], fun _ m => by simp [callSites, m]⟩
  have postB := step.ihB step.evalB scope tb runB hLet.bound
  obtain ⟨tv, htv, okV⟩ := postB.2
  obtain ⟨rfl, typedBody⟩ := hLet.someImp tv htv
  have localOk : Check.localTyOk step.ty = true := by
    cases h : Check.localTyOk step.ty
    · simp [Check.typeOf, h, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at typed
    · rfl
  have runBody :=
    run.sub (parent := ⟨scope, .letIn step.ty step.bound step.body, step.st⟩) (child :=
      ⟨scope.push ⟨step.ty, .local⟩, step.body, step.st1.push step.val⟩)
      ⟨Scope.Ok.push ⟨run.ok.vars, postB.1⟩ (okV localOk), rfl, rfl, fun _ m => by
        simp [visits, step.evalB, m], fun _ m => by simp [callSites, m]⟩
  exact
    (step.ihBody step.evalBody _ t runBody typedBody).pop
      (below_pop (target := ⟨scope, .letIn step.ty step.bound step.body, step.st⟩) run
        (by simp [visits]) (by simp [Exp.eval, step.evalB, step.evalBody]))

/-- Data and evaluation premises for the `assign` Hoare rule. This is a mix of data and proof. -/
private structure AssignStep (ctx : Ctx) where
  /-- destination place -/
  place : Place
  /-- right-hand side expression -/
  rhs : Exp
  /-- state before evaluating `assign` -/
  st : State
  /-- normal value produced by `rhs` -/
  val : Val
  /-- state after evaluating `rhs` -/
  st1 : State
  /-- resolved destination path -/
  path : Path
  /-- state after writing `val` to `path` -/
  st2 : State
  /-- induction hypothesis for `rhs` -/
  ihR : ∀ {s o}, rhs.eval ctx s = some o → EvalPost ctx rhs s o
  /-- evaluating `rhs` produces `val` and `st1` -/
  evalR : rhs.eval ctx st.tick = some ⟨.normal val, st1⟩
  /-- `place` resolves to `path` in `st1` -/
  resolved : place.resolve ctx.width st1 = some path
  /-- writing `val` to `path` produces `st2` -/
  written : st1.set path val = some st2

private theorem assign_hoare_rule {ctx : Ctx} (step : AssignStep ctx) :
    EvalPost ctx (.assign step.place step.rhs) step.st (.value .unit step.st2) := by
  intro scope ty run typed
  obtain ⟨t, tyR, hA⟩ := unpack_assign typed
  have runR :=
    run.tickSub (e' := step.rhs) ⟨fun _ m => by simp [visits, m], fun _ m => by simp [callSites, m]⟩
  have postR := step.ihR step.evalR scope tyR runR hA.rhsTy
  obtain ⟨r, rfl, okV⟩ := postR.2
  obtain ⟨rfl, rfl⟩ := hA.result r rfl
  have okR : scope.Ok step.st1 := ⟨run.ok.vars, postR.1⟩
  have resolved := step.resolved
  rw [run.width] at resolved
  exact
    ⟨postR.1.set (w := ⟨step.path, _, step.val⟩)
        ⟨okR.place step.place hA.placeTy resolved, hA.noRef,
          (okV (localTyOk_of_noRef hA.noRef)).fits hA.noRef⟩
        step.written,
      _, rfl, fun _ => .of_fits rfl (fits_unit.mpr rfl)⟩

/-- Direct `Core.Exp.eval_hoare` rule table for `exp_ok`. -/
private theorem exp_ok_rules (ctx : Ctx) : EvalRules ctx (EvalPost ctx) :=
  {
    leaf := fun {e st out} isLeaf ran => by
      cases e with
      | atom a
      | bin op s l r
      | checked op s l r
      | un op s a
      | brk
      | cont
      | ret a => exact leaf_scalar_ok rfl ran
      | read p
      | borrow ex p
      | borrow2 p q => exact leaf_ref_ok rfl ran
      | slice ex p lo hi => exact leaf_slice_ok rfl ran
      | len p => exact leaf_len_ok ran
      | mk t args
      | ctor t tag p => exact mk_ctor_ok rfl ran
      | _ => exact False.elim isLeaf,
    call := fun got passedIs called written scope ty run typed =>
      call_ok scope _ ty _ run typed (by simp [Exp.eval, got, passedIs, called, written]),
    letIn := fun {ty bound body st val st1 out} ihB ihBody evalB evalBody =>
      letIn_hoare_rule { ty, bound, body, st, val, st1, out, ihB, ihBody, evalB, evalBody },
    letInEarly := fun {ty bound body st out} ihB evalB notNorm scope _ run typed => by
      obtain ⟨tb, hLet⟩ := Lower.Sim.typed_let typed
      have runB :=
        run.tickSub (e' := bound)
          ⟨fun _ m => by simp [visits, m], fun _ m => by simp [callSites, m]⟩
      exact (ihB evalB scope tb runB hLet.bound).ofExit notNorm,
    assign := fun {p rhs st val st1 path st2} ihR evalR resolved written =>
      assign_hoare_rule { place := p, rhs, st, val, st1, path, st2, ihR, evalR, resolved, written },
    assignEarly := fun {p rhs st out} ihR evalR notNorm scope _ run typed => by
      obtain ⟨_, tyR, hA⟩ := unpack_assign typed
      have runR :=
        run.tickSub (e' := rhs) ⟨fun _ m => by simp [visits, m], fun _ m => by simp [callSites, m]⟩
      exact (ihR evalR scope tyR runR hA.rhsTy).ofExit notNorm,
    seq := fun {first second st v st1 out} ihF ihS evalF evalS scope ty run typed => by
      obtain ⟨⟨tf, typedF⟩, same⟩ := Borrow.NoAlias.typeOf_seq typed
      have runF :=
        run.tickSub (e' := first)
          ⟨fun _ m => by simp [visits, m], fun _ m => by simp [callSites, m]⟩
      have postF := ihF evalF scope tf runF typedF
      obtain ⟨t, rfl, -⟩ := postF.2
      rw [same t typedF] at typed
      have runS :=
        run.sub (parent := ⟨scope, .seq first second, st⟩) (child := ⟨scope, second, st1⟩)
          ⟨⟨run.ok.vars, postF.1⟩, rfl, rfl, fun _ m => by simp [visits, evalF, m], fun _ m => by
            simp [callSites, m]⟩
      exact ihS evalS scope ty runS typed,
    seqEarly := fun {first second st out} ihF evalF notNorm scope _ run typed => by
      obtain ⟨⟨tf, typedF⟩, _⟩ := Borrow.NoAlias.typeOf_seq typed
      have runF :=
        run.tickSub (e' := first)
          ⟨fun _ m => by simp [visits, m], fun _ m => by simp [callSites, m]⟩
      exact (ihF evalF scope tf runF typedF).ofExit notNorm,
    iteTrue := fun ihT chosen evalA scope ty run typed => by
      obtain ⟨_, -, h⟩ := bind_eq_ok typed
      obtain ⟨tt, typedT, h⟩ := bind_eq_ok h
      obtain ⟨_, _, joined⟩ := bind_eq_ok h
      exact
        (ihT evalA scope tt
              (run.tickSub
                ⟨fun _ m => by simp [visits, chosen, m], fun _ m => by simp [callSites, m]⟩)
              typedT).mono
          (Borrow.NoAlias.join_ok joined).1,
    iteFalse := fun ihE chosen evalB scope ty run typed => by
      obtain ⟨_, -, h⟩ := bind_eq_ok typed
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨te, typedE, joined⟩ := bind_eq_ok h
      exact
        (ihE evalB scope te
              (run.tickSub
                ⟨fun _ m => by simp [visits, chosen, m], fun _ m => by simp [callSites, m]⟩)
              typedE).mono
          (Borrow.NoAlias.join_ok joined).2,
    matchEnum :=
      fun {scrut arms st path tag payload arm o} ihA resolved got hat evalA scope ty run typed => by
      have found : armAt arms tag = some arm := by rwa [armAt_eq]
      obtain ⟨pty, tk, hArm⟩ :=
        matchEnum_arm_ready ⟨scope, scrut, arms, st, ty, path, tag, payload, arm⟩
          ⟨run, typed, resolved, got, found⟩
      exact
        ((ihA evalA _ tk hArm.run hArm.typed).pop
              (below_pop (target := ⟨scope, .matchEnum scrut arms, st⟩) run (by simp [visits])
                (by simp [Exp.eval, resolved, got, ExpList.evalArm_of_armAt hat, evalA]))).mono
          hArm.join,
    switchCase :=
      fun {scrut cases_ arms dflt st n k arm out} ihA gotN first hat evalA scope ty run typed => by
      obtain ⟨armsT, _, hSw⟩ := unpack_switch (sw := ⟨⟨scrut, cases_⟩, arms, dflt⟩) typed
      have found : armAt arms k = some arm := by rwa [armAt_eq]
      have at_ := armAt_some found
      obtain ⟨tk, typedArm, sub⟩ := Lower.Sim.casesTy_at hSw.armsTy found
      exact
        ((ihA evalA scope tk
                  (run.tickSub (e' := arm)
                    ⟨fun _ m => by simp [visits, gotN, first, at_.visit, m], fun _ m => by
                      simp [callSites, at_.calls _ m]⟩)
                  typedArm).mono
              sub).mono
          hSw.armsSub,
    switchDefault :=
      fun {scrut cases_ arms dflt st n out} ihD gotN none' evalD scope ty run typed => by
      obtain ⟨_, dfltT, hSw⟩ := unpack_switch (sw := ⟨⟨scrut, cases_⟩, arms, dflt⟩) typed
      exact
        (ihD evalD scope dfltT
              (run.tickSub (e' := dflt)
                ⟨fun _ m => by simp [visits, gotN, none', m], fun _ m => by simp [callSites, m]⟩)
              hSw.dfltTy).mono
          hSw.dfltSub,
    loop :=
      fun {s lo hi limit body st loVal hiVal out} ihBody gotL gotH small iter scope t run typed =>
      loop_hoare_rule { scope, ty := s, lo, hi, limit, body, st, hiVal }
        ⟨ihBody, gotL, gotH, small, iter, run, typed⟩ }

/-- Every run of a term the checks accept keeps the types they give, proved by `Core.Exp.eval_hoare`. -/
public theorem exp_ok (ctx : Ctx) (e : Exp) : ExpOk ctx e := fun scope st ty out run typed eval =>
  Exp.eval_hoare (exp_ok_rules ctx) e st out eval scope ty run typed

/-! ## Visit typing via `exp_ok` -/

/-- State and invariant for one remaining-count step of `visits_typed_iterate`. This is a mix of
data and proof. -/
private structure LoopIterStep (ctx : Ctx) (s : LoopSite) (count : Nat) where
  /-- loop-body typing and per-iteration `Run` builder -/
  ready : LoopBodyReady ctx s
  /-- current loop counter value -/
  counter : Nat
  /-- current store state -/
  st : State
  /-- remaining iterations lie within `s.hiVal` -/
  within : count = 0 ∨ counter + count ≤ s.hiVal
  /-- current store agrees with the enclosing scope -/
  store : StoreOk s.scope.env st
  /-- every remaining loop visit satisfies `valueBelow` -/
  below : ∀ x ∈ loopVisits ctx s.ty s.body count counter st, x.valueBelow ctx

private theorem visits_typed_iterate {ctx : Ctx} {s : LoopSite} (sBody : VisitsTyped ctx s.body) :
    (count : Nat) →
      (it : LoopIterStep ctx s count) →
      ∀ x ∈ loopVisits ctx s.ty s.body count it.counter it.st, Typed ctx x
  | 0, _, _, m => by simp [loopVisits, visitIterate] at m
  | count + 1, it, x, m => by
    obtain ⟨tb, typed⟩ := it.ready.typed
    have run :=
      it.ready.mkRun it.counter it.st (by rcases it.within with h | h <;> omega) it.store
        fun y my => it.below y (by simp [loopVisits, visitIterate, my])
    cases evalBody : s.body.eval ctx (it.st.push (.scalar s.ty it.counter)) with
    | none =>
      simp only [loopVisits, visitIterate, loopStep, evalBody, Option.map_none,
        List.append_nil] at m
      exact sBody _ _ tb run typed x m
    | some outBody =>
      have postB := exp_ok ctx s.body _ _ tb outBody run typed evalBody
      rcases outBody with ⟨signal, st'⟩
      cases signal with
      | normal _
      | cont =>
        simp only [loopVisits, visitIterate, loopStep, evalBody, Option.map_some, Outcome.pop,
          List.mem_append] at m
        exact
          m.elim (sBody _ _ tb run typed x)
            (visits_typed_iterate sBody count
              ⟨it.ready, it.counter + 1, st'.pop, by rcases it.within with h | h <;> omega,
                postB.1.pop, fun y my =>
                it.below y
                  (by simp [loopVisits, visitIterate, loopStep, evalBody, Outcome.pop, my])⟩
              x)
      | brk
      | ret
        _ =>
        simp only [loopVisits, visitIterate, loopStep, evalBody, Option.map_some, Outcome.pop,
          List.append_nil] at m
        exact sBody _ _ tb run typed x m

private theorem visits_typed_letIn {ctx : Ctx} {ty : Ty} {bound body : Exp}
    (vBound : VisitsTyped ctx bound) (vBody : VisitsTyped ctx body) :
    VisitsTyped ctx (.letIn ty bound body) := by
  intro scope st t run typed x member
  obtain ⟨tb, hLet⟩ := Lower.Sim.typed_let typed
  have runB :=
    run.tickSub (e' := bound) ⟨fun _ m => by simp [visits, m], fun _ m => by simp [callSites, m]⟩
  simp only [visits, List.mem_cons, List.mem_append] at member
  rcases member with (rfl | member) | member
  · exact ⟨scope, t, ⟨run, typed⟩⟩
  · exact vBound scope st.tick tb runB hLet.bound x member
  cases evalB : bound.eval ctx st.tick with
  | none => simp [evalB] at member
  | some outB =>
    rcases outB with ⟨signal, st'⟩
    cases signal <;> simp only [evalB, List.not_mem_nil] at member
    have postB := exp_ok ctx bound _ _ tb _ runB hLet.bound evalB
    obtain ⟨tv, htv, okV⟩ := postB.2
    obtain ⟨rfl, typedBody⟩ := hLet.someImp tv htv
    have localOk : Check.localTyOk tv = true := by
      cases h : Check.localTyOk tv
      · simp [Check.typeOf, h, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at typed
      · rfl
    exact
      vBody _ _ t
        (run.sub (parent := ⟨scope, .letIn tv bound body, st⟩) (child :=
          ⟨scope.push ⟨tv, .local⟩, body, st'.push _⟩)
          ⟨Scope.Ok.push ⟨run.ok.vars, postB.1⟩ (okV localOk), rfl, rfl, fun _ m => by
            simp [visits, evalB, m], fun _ m => by simp [callSites, m]⟩)
        typedBody x member

private theorem visits_typed_seq {ctx : Ctx} {first second : Exp} (vFirst : VisitsTyped ctx first)
    (vSecond : VisitsTyped ctx second) : VisitsTyped ctx (.seq first second) := by
  intro scope st ty run typed x member
  obtain ⟨⟨tf, typedF⟩, same⟩ := Borrow.NoAlias.typeOf_seq typed
  have runF :=
    run.tickSub (e' := first) ⟨fun _ m => by simp [visits, m], fun _ m => by simp [callSites, m]⟩
  simp only [visits, List.mem_cons, List.mem_append] at member
  rcases member with (rfl | member) | member
  · exact ⟨scope, ty, ⟨run, typed⟩⟩
  · exact vFirst scope st.tick tf runF typedF x member
  cases evalF : first.eval ctx st.tick with
  | none => simp [evalF] at member
  | some outF =>
    rcases outF with ⟨signal, st'⟩
    cases signal <;> simp only [evalF, List.not_mem_nil] at member
    have postF := exp_ok ctx first _ _ tf _ runF typedF evalF
    obtain ⟨t, rfl, -⟩ := postF.2
    rw [same t typedF] at typed
    exact
      vSecond scope st' ty
        (run.sub (parent := ⟨scope, .seq first second, st⟩) (child := ⟨scope, second, st'⟩)
          ⟨⟨run.ok.vars, postF.1⟩, rfl, rfl, fun _ m => by simp [visits, evalF, m], fun _ m => by
            simp [callSites, m]⟩)
        typed x member

private theorem visits_typed_switch {ctx : Ctx} {sw : SwitchExpr}
    (vArms : sw.arms.Forall (VisitsTyped ctx)) (vDflt : VisitsTyped ctx sw.dflt) :
    VisitsTyped ctx (.switch sw.head.scrut sw.head.cases sw.arms sw.dflt) := by
  intro scope st ty run typed x member
  obtain ⟨_, dfltT, hSw⟩ := unpack_switch (sw := sw) typed
  simp only [visits, List.mem_cons] at member
  rcases member with rfl | member
  · exact ⟨scope, ty, ⟨run, typed⟩⟩
  split at member <;> try simp at member
  rename_i n gotN
  split at member
  · rename_i k first
    cases found : armAt sw.arms k with
    | none => simp [visitArm_none found] at member
    | some arm =>
      rw [visitArm_of_armAt found] at member
      have at_ := armAt_some found
      obtain ⟨tk, typedArm, -⟩ := Lower.Sim.casesTy_at hSw.armsTy found
      exact
        (ExpList.Forall.at vArms (by rwa [← armAt_eq])) scope st.tick tk
          (run.tickSub
            ⟨fun _ m => by simp [visits, gotN, first, at_.visit, m], fun _ m => by
              simp [callSites, at_.calls _ m]⟩)
          typedArm x member
  · rename_i none'
    exact
      vDflt scope st.tick dfltT
        (run.tickSub
          ⟨fun _ m => by simp [visits, gotN, none', m], fun _ m => by simp [callSites, m]⟩)
        hSw.dfltTy x member

private theorem visits_typed_loop {ctx : Ctx} {s : Scalar} {lo hi : Atom} {limit : Nat} {body : Exp}
    (vBody : VisitsTyped ctx body) : VisitsTyped ctx (.loop s lo hi limit body) := by
  intro scope st ty run typed x member
  simp only [visits, List.mem_cons] at member
  rcases member with rfl | member
  · exact ⟨scope, ty, ⟨run, typed⟩⟩
  split at member <;> try simp at member
  rename_i l h gotL gotH
  obtain ⟨small, member⟩ := member
  exact
    visits_typed_iterate (s := ⟨scope, s, lo, hi, limit, body, st, h⟩) vBody (h - l)
      ⟨loop_body_ready ⟨scope, s, lo, hi, limit, body, st, h⟩ run typed gotH, l, st.tick,
        (by omega : h - l = 0 ∨ l + (h - l) ≤ h), (run.ok.cells (st' := st.tick) rfl).store,
        fun y my => run.below y (by simp [visits, gotL, gotH, small, my])⟩
      x member

mutual
/-- Every visit of a run of a term the checks accept is typed, by structural induction on `e`
using `exp_ok` to advance postconditions across sequential and looping sub-expressions. -/
public theorem visits_typed (ctx : Ctx) : (e : Exp) → VisitsTyped ctx e
  | .letIn _ bound body => visits_typed_letIn (visits_typed ctx bound) (visits_typed ctx body)
  | .assign _ rhs => fun scope st ty run typed x member => by
    obtain ⟨_, tyR, hA⟩ := unpack_assign typed
    simp only [visits, List.mem_cons] at member
    rcases member with rfl | member
    · exact ⟨scope, ty, ⟨run, typed⟩⟩
    · exact
        visits_typed ctx rhs scope st.tick tyR
          (run.tickSub ⟨fun _ m => by simp [visits, m], fun _ m => by simp [callSites, m]⟩) hA.rhsTy
          x member
  | .seq first second => visits_typed_seq (visits_typed ctx first) (visits_typed ctx second)
  | .ite _ a b => fun scope st ty run typed x member => by
    obtain ⟨_, -, h⟩ := bind_eq_ok typed
    obtain ⟨tt, typedT, h⟩ := bind_eq_ok h
    obtain ⟨te, typedE, _⟩ := bind_eq_ok h
    simp only [visits, List.mem_cons] at member
    rcases member with rfl | member
    · exact ⟨scope, ty, ⟨run, typed⟩⟩
    split at member
    · rename_i chosen
      exact
        visits_typed ctx a scope st.tick tt
          (run.tickSub ⟨fun _ m => by simp [visits, chosen, m], fun _ m => by simp [callSites, m]⟩)
          typedT x member
    · rename_i chosen
      exact
        visits_typed ctx b scope st.tick te
          (run.tickSub ⟨fun _ m => by simp [visits, chosen, m], fun _ m => by simp [callSites, m]⟩)
          typedE x member
    · simp at member
  | .matchEnum scrut arms => fun scope st ty run typed x member => by
    simp only [visits, List.mem_cons] at member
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
      obtain ⟨pty, tk, hArm⟩ :=
        matchEnum_arm_ready ⟨scope, scrut, arms, st, ty, path, tag, payload, arm⟩
          ⟨run, typed, resolved, got, found⟩
      have vArm := ExpList.Forall.at (arms_visits_typed ctx arms) (by rwa [← armAt_eq])
      exact vArm _ _ tk hArm.run hArm.typed x member
  | .switch scrut cases_ arms dflt =>
    visits_typed_switch (sw := ⟨⟨scrut, cases_⟩, arms, dflt⟩) (arms_visits_typed ctx arms)
      (visits_typed ctx dflt)
  | .loop s lo hi limit body => visits_typed_loop (visits_typed ctx body)
  | .atom _ | .bin .. | .checked .. | .un .. | .read _ | .borrow .. | .borrow2 .. | .slice .. |
    .len _ | .mk .. | .ctor .. | .call .. | .brk | .cont | .ret _ =>
    fun scope st ty run typed x member => by
    rw [visits, List.mem_singleton] at member
    subst member
    exact ⟨scope, ty, ⟨run, typed⟩⟩
/-- Every arm of an `ExpList` satisfies `VisitsTyped`. -/
private theorem arms_visits_typed (ctx : Ctx) : (arms : ExpList) → arms.Forall (VisitsTyped ctx)
  | .nil => trivial
  | .cons arm rest => ⟨visits_typed ctx arm, arms_visits_typed ctx rest⟩
end

end Millipede.TypeSound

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
open Millipede.Borrow.NoAlias (bind_eq_ok pure_eq_ok throw_ne_ok expectAtom_ok visits
  holdsRef_get_false pointsBelow)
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

/-- What a run of a term gives keeps the scope's types: the store is of them, a value the term
finishes with is of its type when a variable may hold that type, and a returned value fits the
function's result type. This is a `Prop`. -/
@[expose] public def Post (scope : Scope) (ty : Option Ty) (out : Outcome) : Prop :=
  StoreOk scope.tys out.state scope.check.width ∧
    match out.signal with
    | .normal v =>
      ∃ t,
        ty = some t ∧
          (Check.localTyOk t = true → ValOk scope.tys scope.tys.length t v scope.check.width)
    | .ret v => Fits scope.check.result v scope.check.width
    | .brk | .cont => True

/-- Every run of a term the checks accept keeps the types they give. This is a `Prop`. -/
@[expose] public def ExpOk (ctx : Ctx) (e : Exp) : Prop :=
  ∀ scope st ty out,
    Run ctx scope e st →
      Check.typeOf scope.check e = .ok ty → e.eval ctx st = some out → Post scope ty out

/-- Every arm of a list keeps the types. This is a `Prop`. -/
@[expose] public def ArmsOk (ctx : Ctx) : ExpList → Prop
  | .nil => True
  | .cons arm rest => ExpOk ctx arm ∧ ArmsOk ctx rest

public theorem ArmsOk.at {ctx : Ctx} :
    ∀ {arms : ExpList} {k : Nat} {arm : Exp},
      ArmsOk ctx arms → armAt arms k = some arm → ExpOk ctx arm
  | .cons _ _, 0, _, ok, found => by
    cases found; exact ok.1
  | .cons _ rest, k + 1, _, ok, found => ArmsOk.at (arms := rest) (k := k) ok.2 found
  | .nil, _, _, _, found => by simp [armAt] at found

/-- A run of a part of a term, from a store that agrees with a scope of the same result type. -/
public theorem Run.sub {ctx : Ctx} {scope scope' : Scope} {e e' : Exp} {st st' : State}
    (run : Run ctx scope e st) (ok : scope'.Ok st')
    (width : scope'.check.width = scope.check.width)
    (result : scope'.check.result = scope.check.result)
    (visited : ∀ v ∈ visits ctx e' st', v ∈ visits ctx e st)
    (calls : ∀ x ∈ callSites e', x ∈ callSites e) : Run ctx scope' e' st' :=
  ⟨run.width.trans width.symm, ok, result ▸ run.result, fun v member => run.below v (visited v member),
    fun sym sig member => run.calls sym sig (calls _ member)⟩

public theorem Run.tickSub {ctx : Ctx} {scope : Scope} {e e' : Exp} {st : State} (run : Run ctx scope e st)
    (visited : ∀ v ∈ visits ctx e' st.tick, v ∈ visits ctx e st)
    (calls : ∀ x ∈ callSites e', x ∈ callSites e) : Run ctx scope e' st.tick :=
  run.sub (run.ok.cells rfl) rfl rfl visited calls

public theorem Post.value {scope : Scope} {st : State} {ty : Ty} {v : Val} (ok : scope.Ok st)
    (valOk : ValOk scope.tys scope.tys.length ty v scope.check.width) :
    Post scope (some ty) (.value v st.tick) :=
  ⟨(ok.cells (st' := st.tick) rfl).store, ty, rfl, fun _ => valOk⟩

public theorem Post.mono {scope : Scope} {a b : Option Ty} {out : Outcome} (post : Post scope a out)
    (sub : ∀ t, a = some t → b = some t) : Post scope b out := by
  rcases out with ⟨signal, st⟩
  cases signal <;> simp only [Post] at post ⊢
  · obtain ⟨store, t, rfl, ok⟩ := post
    exact ⟨store, t, sub t rfl, ok⟩
  all_goals exact post

/-- What a run gives in a scope with one more variable, once the variable is dropped, when its
value points below the variable. -/
public theorem Post.pop {scope : Scope} {check : Check.Ctx} {ty : Ty} {t : Option Ty} {out : Outcome}
    (post : Post ⟨check, scope.tys ++ [ty]⟩ t out) (width : check.width = scope.check.width)
    (result : check.result = scope.check.result)
    (below : ∀ v, out.signal = .normal v → pointsBelow scope.tys.length v = true) :
    Post scope t out.pop := by
  rcases out with ⟨signal, st⟩
  obtain ⟨store, post⟩ := post
  refine ⟨width ▸ store.pop, ?_⟩
  cases signal <;> simp only [Outcome.pop] at post below ⊢
  · obtain ⟨tv, rfl, ok⟩ := post
    exact
      ⟨tv, rfl, fun holds =>
        width ▸ (ok holds).move (.inr (below _ rfl)) fun i lt => List.getElem?_append_left lt⟩
  · rw [← result, ← width]; exact post

/-- A value of a type that is neither a reference, a slice nor a pair fits its type, which holds
no reference. -/
public theorem ValOk.plain {width : Width} {tys : List Ty} {bound : Nat} {ty : Ty} {v : Val}
    (ok : ValOk tys bound ty v width) (plain : ∀ w, ¬RefOk tys bound ty w width)
    (single : ∀ a b, ty ≠ .pair a b) : Lower.Ty.holdsRef ty = false ∧ Fits ty v width := by
  rcases ok.cases with ok | ref | ⟨a, b, _, _, rfl, -⟩
  · exact ok
  · exact (plain _ ref).elim
  · exact (single a b rfl).elim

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

private theorem usize_ok {width : Width} {tys : List Ty} {bound n : Nat} (lt : n < 2 ^ width.bits) :
    ValOk tys bound .usize (.usize n) width :=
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
  · cases h; exact ⟨rfl, rfl⟩
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h

/-! ## Terms that make a value -/

private theorem atom_ok (ctx : Ctx) (a : Atom) : ExpOk ctx (.atom a) := by
  intro scope st ty out run typed eval
  obtain ⟨t, typedA, typed⟩ := bind_eq_ok typed
  cases pure_eq_ok typed
  simp only [Exp.eval, run.width, Option.map_eq_some_iff] at eval
  obtain ⟨v, got, rfl⟩ := eval
  exact .value run.ok (run.ok.atom typedA got)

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
      (binOp_ok (run.ok.scalar (expectAtom_ok typedL) gotA)
        (run.ok.scalar (expectAtom_ok typedR) gotB) binT applied)

private theorem checked_ok (ctx : Ctx) (op : CheckedOp) (s : Scalar) (lhs rhs : Atom) :
    ExpOk ctx (.checked op s lhs rhs) := by
  intro scope st ty out run typed eval
  obtain ⟨_, typedL, _, -, typed⟩ := by
    simpa only [Check.typeOf, Lower.Sim.except_bind_ok] using typed
  obtain rfl : ty = some (.result .unit (.scalar s)) := by
    split at typed
    · exact pure_eq_ok typed
    · exact absurd typed throw_ne_ok
  simp only [Exp.eval, run.width] at eval
  split at eval <;> try cases eval
  rename_i a b gotA gotB
  obtain ⟨v, applied, rfl⟩ := Option.map_eq_some_iff.mp eval
  exact .value run.ok (checkedOp_ok (run.ok.scalar (expectAtom_ok typedL) gotA) applied)

private theorem un_ok (ctx : Ctx) (op : UnOp) (s : Scalar) (arg : Atom) : ExpOk ctx (.un op s arg) := by
  intro scope st ty out run typed eval
  obtain ⟨_, typedA, typed⟩ := bind_eq_ok typed
  obtain ⟨t, unT, typed⟩ := bind_eq_ok typed; cases pure_eq_ok typed
  simp only [Exp.eval, run.width] at eval
  split at eval <;> try cases eval
  rename_i a gotA
  obtain ⟨v, applied, rfl⟩ := Option.map_eq_some_iff.mp eval
  exact .value run.ok (unOp_ok (run.ok.scalar (expectAtom_ok typedA) gotA) unT applied)

private theorem read_ok (ctx : Ctx) (p : Place) : ExpOk ctx (.read p) := by
  intro scope st ty out run typed eval
  obtain ⟨t, typedP, typed⟩ := bind_eq_ok typed; cases pure_eq_ok typed
  simp only [Exp.eval, run.width] at eval
  split at eval <;> try cases eval
  rename_i path resolved
  obtain ⟨v, got, rfl⟩ := Option.map_eq_some_iff.mp eval
  obtain ⟨w, got', ok⟩ := run.ok.store.get (run.ok.place p typedP resolved) (Nat.le_refl _)
  rw [got] at got'; cases got'
  exact .value run.ok ok

private theorem borrow_ok (ctx : Ctx) (exclusive : Bool) (p : Place) : ExpOk ctx (.borrow exclusive p) := by
  intro scope st ty out run typed eval
  obtain ⟨t, typedP, checks⟩ := by simpa only [Check.typeOf, Lower.Sim.except_bind_ok] using typed
  obtain ⟨-, rest⟩ := Lower.Sim.expectWritableIf_ok checks
  obtain ⟨ok, hty⟩ := ite_throw_first rest; cases hty
  have noRef : Lower.Ty.holdsRef t = false := by simpa using ok
  simp only [Exp.eval, run.width, Option.map_eq_some_iff] at eval
  obtain ⟨path, resolved, rfl⟩ := eval
  exact .value run.ok (.of_refOk ⟨noRef, run.ok.place p typedP resolved⟩)

private theorem borrow2_ok (ctx : Ctx) (p q : Place) : ExpOk ctx (.borrow2 p q) := by
  intro scope st ty out run typed eval
  obtain ⟨tp, typedP, tq, typedQ, _, -, _, -, rest⟩ := by
    simpa only [Check.typeOf, Lower.Sim.except_bind_ok] using typed
  obtain ⟨-, hty⟩ := ite_throw_first rest; cases hty
  simp only [Exp.eval, run.width] at eval
  split at eval <;> try cases eval
  rename_i pp qp resolvedP resolvedQ
  split at eval <;> cases eval
  refine ⟨(run.ok.cells (st' := st.tick) rfl).store, _, rfl, fun holds => ?_⟩
  simp only [Check.localTyOk, Bool.and_eq_true, Bool.not_eq_true'] at holds
  exact
    (valOk_ref (by simp [Lower.Ty.holdsRef, Lower.Ty.holdsRef.TyList.holdsRef])).mpr
      (.inr
        ⟨_, _, _, _, rfl, rfl, ⟨holds.1, run.ok.place p typedP resolvedP⟩,
          ⟨holds.2, run.ok.place q typedQ resolvedQ⟩⟩)

private theorem slice_ok (ctx : Ctx) (exclusive : Bool) (p : Place) (lo hi : Atom) :
    ExpOk ctx (.slice exclusive p lo hi) := by
  intro scope st ty out run typed eval
  obtain ⟨_, -, _, typedHi, t, typedP, typed⟩ := by
    simpa only [Check.typeOf, Lower.Sim.except_bind_ok] using typed
  simp only [Exp.eval, run.width] at eval
  split at eval <;> try cases eval
  rename_i path l h resolved gotL gotH
  have hLt : h < 2 ^ scope.check.width.bits := by
    simpa [Scalar.size, Width.max] using run.ok.scalar (expectAtom_ok typedHi) gotH
  obtain ⟨w, got, okW⟩ := run.ok.store.get (run.ok.place p typedP resolved) (Nat.le_refl _)
  have to := run.ok.place p typedP resolved
  rw [got] at eval
  split at typed
  · obtain rfl := pure_eq_ok (Lower.Sim.expectWritableIf_ok typed).2
    obtain ⟨noRef, fits⟩ := okW.plain (fun _ => by simp [RefOk]) nofun
    obtain ⟨elems, rfl, length, -⟩ := fits_arr.mp fits; simp only at eval
    split at eval <;> cases eval
    exact
      .value run.ok
        (.of_refOk ⟨by simpa [Lower.Ty.holdsRef] using noRef, by omega, _, by omega, to⟩)
  · rename_i ex elem
    split at typed
    · exact absurd typed throw_ne_ok
    cases pure_eq_ok typed
    have ref := okW.asSlice
    cases w <;> simp only [RefOk] at ref; simp only at eval
    obtain ⟨noRef, short, n, within, arrTo⟩ := ref
    split at eval <;> cases eval
    exact .value run.ok (.of_refOk ⟨noRef, by omega, n, by omega, arrTo⟩)
  · exact absurd typed throw_ne_ok

private theorem len_ok (ctx : Ctx) (p : Place) : ExpOk ctx (.len p) := by
  intro scope st ty out run typed eval
  obtain ⟨t, typedP, typed⟩ := bind_eq_ok typed
  simp only [Exp.eval, run.width] at eval
  split at eval <;> try cases eval
  rename_i path resolved
  obtain ⟨w, got, okW⟩ := run.ok.store.get (run.ok.place p typedP resolved) (Nat.le_refl _)
  rw [got] at eval
  split at typed
  · -- an array's length fits a word, as the checks require
    rename_i n
    split at typed
    · exact absurd typed (by simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind])
    rename_i small
    cases pure_eq_ok typed
    obtain ⟨-, fits⟩ := okW.plain (fun _ => by simp [RefOk]) nofun
    obtain ⟨elems, rfl, length, -⟩ := fits_arr.mp fits
    cases eval
    exact .value run.ok (usize_ok (by simp at small; omega))
  · -- a slice's length fits a word, as the call that passed it or the slicing gave it
    cases pure_eq_ok typed
    have ref := okW.asSlice
    cases w <;> simp only [RefOk] at ref
    simp only at eval
    cases eval
    exact .value run.ok (usize_ok ref.2.1)
  · exact absurd typed throw_ne_ok

private theorem mk_ok (ctx : Ctx) (ty : Ty) (args : List Atom) : ExpOk ctx (.mk ty args) := by
  intro scope st t out run typed eval
  obtain ⟨rfl, noRef, tys, checked, shape⟩ := Lower.Sim.typed_mk typed
  simp only [Exp.eval, run.width, Option.map_eq_some_iff] at eval
  obtain ⟨vs, got, rfl⟩ := eval
  have each := run.ok.args checked got
  have fit : Each (Fits · · scope.check.width) tys vs := by
    refine each.mono fun t member v ok => ok.fits ?_
    -- the two checks name the same types, which hold no reference
    rcases shape with ⟨fields, name, rfl, rfl⟩ | ⟨elem, n, rfl, rfl⟩
    · exact holdsRef_mem_false (by simpa [Lower.Ty.holdsRef] using noRef) member
    · rw [List.eq_of_mem_replicate member]; simpa [Lower.Ty.holdsRef] using noRef
  refine .value run.ok (.of_fits noRef ?_)
  rcases shape with ⟨fields, name, rfl, rfl⟩ | ⟨elem, n, rfl, rfl⟩
  · exact fits_struct.mpr ⟨vs, rfl, fit.fieldsFit⟩
  · exact fits_arr.mpr ⟨vs, rfl, by simpa using fit.length, fit.replicate⟩

private theorem ctor_ok (ctx : Ctx) (ty : Ty) (tag : Nat) (payload : Atom) :
    ExpOk ctx (.ctor ty tag payload) := by
  intro scope st t out run typed eval
  have tagLt : tag < 2 ^ scope.check.width.bits := by
    have typed' := typed
    simp only [Check.typeOf, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at typed'
    cases ty <;> simp only [] at typed' <;> (repeat' split at typed') <;> cases typed'
    rename_i hlt; omega
  obtain ⟨rfl, noRef, payloads, name, pty, rfl, found, typedP⟩ := Lower.Sim.typed_ctor typed
  simp only [Exp.eval, run.width, Option.map_eq_some_iff] at eval
  obtain ⟨v, got, rfl⟩ := eval
  have ptyNoRef := holdsRef_get_false (by simpa [Lower.Ty.holdsRef] using noRef) found
  exact
    .value run.ok
      (.of_fits noRef
        (fits_enum.mpr ⟨tag, v, pty, rfl, tagLt, found, (run.ok.atom typedP got).fits ptyNoRef⟩))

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
  -- the callee gives back what fits its signature
  obtain ⟨resultFits, finalsFit⟩ :
    Fits sig.result r.result scope.check.width ∧ FinalsFit sig.params passed r.finals scope.check.width := by
    cases callee with
    | fn sym =>
      exact
        run.width ▸
          run.calls sym sig (by simp [callSites]) passed st.world r (run.width ▸ passedFit) called
    | externC sym =>
      exact run.width ▸ callExtern_fits (by simpa [Ctx.call] using called)
    | syscall number =>
      exact run.width ▸ callExtern_fits (by simpa [Ctx.call] using called)
  have store := writeBack_ok run.ok.store each finalsFit written
  exact ⟨⟨store.length, store.cells⟩, _, rfl, fun _ => .of_fits noRef resultFits⟩

/-! ## Terms that leave -/

private theorem brk_ok (ctx : Ctx) : ExpOk ctx .brk := by
  intro scope st ty out run typed eval
  cases eval
  exact ⟨(run.ok.cells (st' := st.tick) rfl).store, trivial⟩

private theorem cont_ok (ctx : Ctx) : ExpOk ctx .cont := by
  intro scope st ty out run typed eval
  cases eval
  exact ⟨(run.ok.cells (st' := st.tick) rfl).store, trivial⟩

private theorem ret_ok (ctx : Ctx) (a : Atom) : ExpOk ctx (.ret a) := by
  intro scope st ty out run typed eval
  simp only [Exp.eval, run.width, Option.map_eq_some_iff] at eval
  obtain ⟨v, got, rfl⟩ := eval
  exact
    ⟨(run.ok.cells (st' := st.tick) rfl).store,
      (run.ok.atom (Lower.Sim.typed_ret typed) got).fits run.result⟩

/-! ## Terms with parts -/

public theorem letIn_body_run {ctx : Ctx} {scope : Scope} {ty : Ty} {bound body : Exp} {st : State}
    {t tb : Option Ty} {v : Val} {st' : State} (run : Run ctx scope (.letIn ty bound body) st)
    (typed : Check.typeOf scope.check (.letIn ty bound body) = .ok t)
    (someB : ∀ tv, tb = some tv → tv = ty ∧ Check.typeOf (scope.check.push ty .local) body = .ok t)
    (evalB : bound.eval ctx st.tick = some ⟨.normal v, st'⟩)
    (postB : Post scope tb ⟨.normal v, st'⟩) :
    tb = some ty ∧
      Check.typeOf (scope.check.push ty .local) body = .ok t ∧
      Run ctx ⟨scope.check.push ty .local, scope.tys ++ [ty]⟩ body (st'.push v) := by
  have holdsOk : Check.localTyOk ty = true := by
    cases h : Check.localTyOk ty
    · simp [Check.typeOf, h, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at typed
    · rfl
  obtain ⟨storeB, tv, rfl, okV⟩ := postB
  obtain ⟨rfl, typedBody⟩ := someB tv rfl
  exact
    ⟨rfl, typedBody,
      run.sub (Scope.Ok.push ⟨run.ok.vars, storeB⟩ (okV holdsOk) rfl rfl) rfl rfl
        (fun x member => by simp [visits, evalB, member])
        (fun x member => by simp [callSites, member])⟩

private theorem letIn_ok {ctx : Ctx} {ty : Ty} {bound body : Exp} (okBound : ExpOk ctx bound)
    (okBody : ExpOk ctx body) : ExpOk ctx (.letIn ty bound body) := by
  intro scope st t out run typed eval
  obtain ⟨tb, typedB, -, someB⟩ := Lower.Sim.typed_let typed
  simp only [Exp.eval] at eval
  cases evalB : bound.eval ctx st.tick with
  | none => simp [evalB] at eval
  | some
    outB =>
    have postB :=
      okBound scope st.tick tb outB
        (run.tickSub (fun v m => by simp [visits, m]) (fun x m => by simp [callSites, m])) typedB
        evalB
    rcases outB with ⟨signal, st'⟩
    cases signal with
    | normal v =>
      simp only [evalB, Option.map_eq_some_iff] at eval
      obtain ⟨outBody, evalBody, rfl⟩ := eval
      obtain ⟨-, typedBody, runBody⟩ := letIn_body_run run typed someB evalB postB
      refine (okBody _ _ t outBody runBody typedBody evalBody).pop rfl rfl fun w normal => ?_
      have :=
        run.below ⟨.letIn ty bound body, st⟩ (by simp [visits]) w outBody.state.pop
          (by
            rcases outBody with ⟨_, _⟩; simp only at normal; subst normal
            simp [Exp.eval, evalB, evalBody, Outcome.pop])
      rwa [run.ok.store.length] at this
    | ret v
    | brk
    | cont =>
      simp only [evalB, Option.some.injEq] at eval; subst eval; exact ⟨postB.1, postB.2⟩

private theorem assign_ok {ctx : Ctx} {p : Place} {rhs : Exp} (okRhs : ExpOk ctx rhs) :
    ExpOk ctx (.assign p rhs) := by
  intro scope st ty out run typed eval
  obtain ⟨-, t, tyR, typedP, noRef, typedR, -, someR⟩ := Lower.Sim.typed_assign typed
  simp only [Exp.eval] at eval
  cases evalR : rhs.eval ctx st.tick with
  | none => simp [evalR] at eval
  | some
    outR =>
    have postR :=
      okRhs scope st.tick tyR outR
        (run.tickSub (fun v m => by simp [visits, m]) (fun x m => by simp [callSites, m])) typedR
        evalR
    rcases outR with ⟨signal, st'⟩
    cases signal with
    | normal v =>
      simp only [evalR, run.width] at eval
      split at eval <;> try cases eval
      rename_i path resolved
      obtain ⟨st'', written, rfl⟩ := Option.map_eq_some_iff.mp eval
      obtain ⟨storeR, r, rfl, okV⟩ := postR
      obtain ⟨rfl, rfl⟩ := someR r rfl
      have okR : scope.Ok st' := ⟨run.ok.vars, storeR⟩
      have store :=
        storeR.set (okR.place p typedP resolved) noRef ((okV (localTyOk_of_noRef noRef)).fits noRef)
          written
      exact ⟨store, _, rfl, fun _ => .of_fits rfl (fits_unit.mpr rfl)⟩
    | ret v
    | brk
    | cont =>
      simp only [evalR, Option.some.injEq] at eval; subst eval
      exact ⟨postR.1, postR.2⟩

private theorem seq_ok {ctx : Ctx} {first second : Exp} (okFirst : ExpOk ctx first)
    (okSecond : ExpOk ctx second) : ExpOk ctx (.seq first second) := by
  intro scope st ty out run typed eval
  obtain ⟨⟨tf, typedF⟩, same⟩ := Borrow.NoAlias.typeOf_seq typed
  simp only [Exp.eval] at eval
  cases evalF : first.eval ctx st.tick with
  | none => simp [evalF] at eval
  | some
    outF =>
    have postF :=
      okFirst scope st.tick tf outF
        (run.tickSub (fun v m => by simp [visits, m]) (fun x m => by simp [callSites, m])) typedF
        evalF
    rcases outF with ⟨signal, st'⟩
    cases signal with
    | normal v =>
      simp only [evalF] at eval
      obtain ⟨storeF, t, rfl, -⟩ := postF
      rw [same t typedF] at typed
      exact
        okSecond scope st' ty out
          (run.sub ⟨run.ok.vars, storeF⟩ rfl rfl
            (fun x member => by simp [visits, evalF, member])
            (fun x member => by simp [callSites, member]))
          typed eval
    | ret v
    | brk
    | cont =>
      simp only [evalF, Option.some.injEq] at eval; subst eval
      exact ⟨postF.1, postF.2⟩

private theorem ite_ok {ctx : Ctx} {cond : Atom} {thenBranch elseBranch : Exp}
    (okThen : ExpOk ctx thenBranch) (okElse : ExpOk ctx elseBranch) :
    ExpOk ctx (.ite cond thenBranch elseBranch) := by
  intro scope st ty out run typed eval
  obtain ⟨_, -, typed⟩ := bind_eq_ok typed
  obtain ⟨tt, typedT, typed⟩ := bind_eq_ok typed
  obtain ⟨te, typedE, joined⟩ := bind_eq_ok typed
  have joined := Borrow.NoAlias.join_ok joined
  simp only [Exp.eval] at eval
  split at eval
  · rename_i chosen
    exact
      (okThen scope st.tick tt out
            (run.tickSub (fun x member => by simp [visits, chosen, member])
              (fun x member => by simp [callSites, member]))
            typedT eval).mono
        joined.1
  · rename_i chosen
    exact
      (okElse scope st.tick te out
            (run.tickSub (fun x member => by simp [visits, chosen, member])
              (fun x member => by simp [callSites, member]))
            typedE eval).mono
        joined.2
  · cases eval

public theorem matchEnum_arm_run {ctx : Ctx} {scope : Scope} {scrut : Place} {arms : ExpList} {st : State}
    {ty : Option Ty} {path : Path} {tag : Nat} {payload : Val} {arm : Exp}
    (run : Run ctx scope (.matchEnum scrut arms) st)
    (typed : Check.typeOf scope.check (.matchEnum scrut arms) = .ok ty)
    (resolved : scrut.resolve scope.check.width st = some path)
    (got : st.get path = some (.enum tag payload))
    (found : armAt arms tag = some arm) :
    ∃ pty tk,
      Run ctx ⟨scope.check.push pty .payload, scope.tys ++ [pty]⟩ arm (st.tick.push payload) ∧
        Check.typeOf (scope.check.push pty .payload) arm = .ok tk ∧
        (∀ u, tk = some u → ty = some u) := by
  obtain ⟨t, typedP, typed'⟩ := bind_eq_ok typed
  split at typed'
  rotate_left; · exact absurd typed' throw_ne_ok
  rename_i payloads linear
  have at_ := armAt_some found
  obtain ⟨w, got', okW⟩ := run.ok.store.get (run.ok.place scrut typedP resolved) (Nat.le_refl _)
  rw [got] at got'; cases got'
  obtain ⟨noRef, fits⟩ := okW.plain (fun _ => by simp [RefOk]) nofun
  obtain ⟨_, _, pty, same, -, foundP, fitsP⟩ := fits_enum.mp fits
  cases same
  obtain ⟨tk, typedArm, joined⟩ := Lower.Sim.armsTy_at typed' found foundP
  have okP : ValOk scope.tys scope.tys.length pty payload scope.check.width :=
    .of_fits (holdsRef_get_false (by simpa [Lower.Ty.holdsRef] using noRef) foundP) fitsP
  exact
    ⟨pty, tk,
      run.sub
        (Scope.Ok.push (run.ok.cells (st' := st.tick) rfl) okP (check :=
          scope.check.push pty .payload) rfl rfl)
        rfl rfl (fun x member => by simp [visits, run.width, resolved, got, at_.visit, member])
        (fun x member => by simp [callSites, at_.calls x member]),
      typedArm, joined⟩

private theorem matchEnum_ok {ctx : Ctx} {scrut : Place} {arms : ExpList} (okArms : ArmsOk ctx arms) :
    ExpOk ctx (.matchEnum scrut arms) := by
  intro scope st ty out run typed eval
  simp only [Exp.eval, run.width] at eval
  split at eval <;> try cases eval
  rename_i path resolved
  split at eval <;> try cases eval
  rename_i tag payload got
  obtain ⟨armOut, evalArms, rfl⟩ := Option.map_eq_some_iff.mp eval
  obtain ⟨arm, found, evalA⟩ := evalArm_some evalArms
  obtain ⟨pty, tk, runArm, typedArm, joined⟩ := matchEnum_arm_run run typed resolved got found
  refine
    ((okArms.at found _ _ tk armOut runArm typedArm evalA).pop rfl rfl fun v normal => ?_).mono
      joined
  -- the arm's value is the `match`'s, which points below its cells
  have :=
    run.below ⟨.matchEnum scrut arms, st⟩ (by simp [visits]) v armOut.state.pop
      (by
        rcases armOut with ⟨_, _⟩; simp only at normal; subst normal
        simp [Exp.eval, run.width, resolved, got, evalArms, Outcome.pop])
  rwa [run.ok.store.length] at this

private theorem switch_ok {ctx : Ctx} {scrut : Atom} {cases : List Nat} {arms : ExpList} {dflt : Exp}
    (okArms : ArmsOk ctx arms) (okDflt : ExpOk ctx dflt) :
    ExpOk ctx (.switch scrut cases arms dflt) := by
  intro scope st ty out run typed eval
  obtain ⟨s, armsT, dfltT, -, -, -, typedArms, typedDflt, joined⟩ := Lower.Sim.typed_switch typed
  have joined := Borrow.NoAlias.join_ok joined
  simp only [Exp.eval] at eval
  split at eval <;> try cases eval
  rename_i n gotN
  split at eval
  · rename_i k first
    obtain ⟨arm, found, evalA⟩ := evalArm_some eval
    have at_ := armAt_some found
    obtain ⟨tk, typedArm, sub⟩ := Lower.Sim.casesTy_at typedArms found
    exact
      ((okArms.at found scope st.tick tk out
                (run.tickSub (fun x member => by simp [visits, gotN, first, at_.visit, member])
                  (fun x member => by simp [callSites, at_.calls x member]))
                typedArm evalA).mono
            sub).mono
        joined.1
  · rename_i none
    exact
      (okDflt scope st.tick dfltT out
            (run.tickSub (fun x member => by simp [visits, gotN, none, member])
              (fun x member => by simp [callSites, member]))
            typedDflt eval).mono
        joined.2

/-- The iterations of a loop keep the types: each runs the body with the counter pushed, below
the loop's bound, and drops it. -/
private theorem iterate_ok {ctx : Ctx} {scope : Scope} {s : Scalar} {body : Exp} {h : Nat}
    (okBody : ExpOk ctx body) (hLt : h < s.size scope.check.width)
    (runBody :
      ∀ i st,
        i < h →
          StoreOk scope.tys st scope.check.width →
          (∀ x ∈ visits ctx body (st.push (.scalar s i)), x.valueBelow ctx) →
          Run ctx ⟨(scope.check.push (.scalar s) .counter).withLoop true, scope.tys ++ [.scalar s]⟩
            body (st.push (.scalar s i)))
    (typedBody :
      ∃ tb, Check.typeOf ((scope.check.push (.scalar s) .counter).withLoop true) body = .ok tb) :
    ∀ count counter st out,
      count = 0 ∨ counter + count ≤ h →
        StoreOk scope.tys st scope.check.width →
        (∀
          x ∈
            Borrow.NoAlias.visitIterate (fun i s' => visits ctx body (s'.push (.scalar s i)))
              (fun i s' => (body.eval ctx (s'.push (.scalar s i))).map Outcome.pop) count counter
              st,
          x.valueBelow ctx) →
        Exp.iterate (fun i s' => (body.eval ctx (s'.push (.scalar s i))).map Outcome.pop) count
            counter st =
          some out →
        Post scope (some .unit) out
  | 0, _, st, out, _, store, _, iterated => by
    cases iterated; exact ⟨store, _, rfl, fun _ => .of_fits rfl (fits_unit.mpr rfl)⟩
  | count + 1, counter, st, out, within, store, below, iterated => by
    obtain ⟨tb, typed⟩ := typedBody
    simp only [Exp.iterate] at iterated
    simp only [Borrow.NoAlias.visitIterate, List.mem_append] at below
    cases evalBody : body.eval ctx (st.push (.scalar s counter)) with
    | none => simp [evalBody] at iterated
    | some
      outBody =>
      obtain ⟨store', post⟩ :=
        okBody _ _ tb outBody
          (runBody counter st (by omega) store (fun x member => below x (.inl member))) typed
          evalBody
      rcases outBody with ⟨signal, st'⟩
      cases signal <;> simp only [evalBody, Option.map_some, Outcome.pop] at iterated below post
      · exact
          iterate_ok okBody hLt runBody ⟨tb, typed⟩ count (counter + 1) _ out (by omega) store'.pop
            (fun x member => below x (.inr member)) iterated
      · cases iterated; exact ⟨store'.pop, _, rfl, fun _ => .of_fits rfl (fits_unit.mpr rfl)⟩
      · exact
          iterate_ok okBody hLt runBody ⟨tb, typed⟩ count (counter + 1) _ out (by omega) store'.pop
            (fun x member => below x (.inr member)) iterated
      · cases iterated; exact ⟨store'.pop, post⟩

public theorem loop_body_run {ctx : Ctx} {scope : Scope} {s : Scalar} {lo hi : Atom} {limit : Nat}
    {body : Exp} {st : State} {ty : Option Ty} {h : Nat}
    (run : Run ctx scope (.loop s lo hi limit body) st)
    (typed : Check.typeOf scope.check (.loop s lo hi limit body) = .ok ty)
    (gotH : hi.evalScalar scope.check.width st.cells s = some h) :
    ty = some .unit ∧
      h < s.size scope.check.width ∧
      (∃ tb, Check.typeOf ((scope.check.push (.scalar s) .counter).withLoop true) body = .ok tb) ∧
      ∀ i st',
        i < h →
          StoreOk scope.tys st' scope.check.width →
          (∀ x ∈ Borrow.NoAlias.visits ctx body (st'.push (.scalar s i)), x.valueBelow ctx) →
          Run ctx ⟨(scope.check.push (.scalar s) .counter).withLoop true, scope.tys ++ [.scalar s]⟩
            body (st'.push (.scalar s i)) := by
  obtain ⟨rfl, -, typedBody⟩ := Lower.Sim.typed_loop typed
  have typedHi : Check.atomTy scope.check hi = .ok (.scalar s) := by
    obtain ⟨_, -, typed'⟩ := bind_eq_ok typed
    obtain ⟨_, typedHi, -⟩ := bind_eq_ok typed'
    exact expectAtom_ok typedHi
  have hLt := run.ok.scalar typedHi gotH
  refine
    ⟨rfl, hLt, typedBody, fun i st' lt store below =>
      ⟨run.width,
        Scope.Ok.push ⟨run.ok.vars, store⟩
          (.of_fits rfl (fits_scalar.mpr ⟨i, rfl, by omega⟩)) (check :=
          (scope.check.push (.scalar s) .counter).withLoop true) rfl rfl,
        run.result, below, fun sym sig member =>
        run.calls sym sig (by simpa [callSites] using member)⟩⟩

private theorem loop_ok {ctx : Ctx} {s : Scalar} {lo hi : Atom} {limit : Nat} {body : Exp}
    (okBody : ExpOk ctx body) : ExpOk ctx (.loop s lo hi limit body) := by
  intro scope st ty out run typed eval
  simp only [Exp.eval, run.width] at eval
  split at eval <;> try cases eval
  rename_i l h gotL gotH
  split at eval <;> try cases eval
  rename_i small
  obtain ⟨rfl, hLt, typedBody, runBody⟩ := loop_body_run run typed gotH
  exact
    iterate_ok okBody hLt runBody typedBody (h - l) l st.tick out (by omega)
      (run.ok.cells (st' := st.tick) rfl).store
      (fun x member => run.below x (by simp [visits, run.width, gotL, gotH, small, member])) eval

/-! ## Every term -/

mutual
/-- Every run of a term the checks accept keeps the types they give, by structural induction on
the term. -/
public theorem exp_ok (ctx : Ctx) : (e : Exp) → ExpOk ctx e
  | .atom a => atom_ok ctx a
  | .bin op s lhs rhs => bin_ok ctx op s lhs rhs
  | .checked op s lhs rhs => checked_ok ctx op s lhs rhs
  | .un op s arg => un_ok ctx op s arg
  | .read p => read_ok ctx p
  | .borrow exclusive p => borrow_ok ctx exclusive p
  | .borrow2 p q => borrow2_ok ctx p q
  | .slice exclusive p lo hi => slice_ok ctx exclusive p lo hi
  | .len p => len_ok ctx p
  | .mk ty args => mk_ok ctx ty args
  | .ctor ty tag payload => ctor_ok ctx ty tag payload
  | .call callee sig args => call_ok ctx callee sig args
  | .letIn _ bound body => letIn_ok (exp_ok ctx bound) (exp_ok ctx body)
  | .assign _ rhs => assign_ok (exp_ok ctx rhs)
  | .seq first second => seq_ok (exp_ok ctx first) (exp_ok ctx second)
  | .ite _ thenBranch elseBranch => ite_ok (exp_ok ctx thenBranch) (exp_ok ctx elseBranch)
  | .matchEnum _ arms => matchEnum_ok (arms_ok ctx arms)
  | .switch _ _ arms dflt => switch_ok (arms_ok ctx arms) (exp_ok ctx dflt)
  | .loop _ _ _ _ body => loop_ok (exp_ok ctx body)
  | .brk => brk_ok ctx
  | .cont => cont_ok ctx
  | .ret a => ret_ok ctx a
/-- Every arm of a list keeps the types. -/
private theorem arms_ok (ctx : Ctx) : (arms : ExpList) → ArmsOk ctx arms
  | .nil => trivial
  | .cons arm rest => ⟨exp_ok ctx arm, arms_ok ctx rest⟩
end

end Millipede.TypeSound

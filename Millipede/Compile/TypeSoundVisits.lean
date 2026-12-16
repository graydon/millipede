module

public import Millipede.Compile.TypeSoundFn

/-!
# Every point of a run is typed

`exp_ok` says what a run of a term gives. This file says what holds along the way: at every visit
of a run of a term the checks accept, the visit's term is checked in a scope that agrees with the
visit's store, `Typed`. `visits_typed` proves it by structural induction on the term, from the
same steps as `exp_ok`.

At a typed visit every slice in the store lies within its array, `Typed.within`, because a slice
is of its type and the array it views is of the array type. The proof of Core's label check uses
this to show that a slice passes as many elements as its length.
-/

@[expose] public section

namespace Millipede.TypeSound

open Millipede.Core
open Millipede.Borrow.NoAlias (Visit visits visitArm visitIterate bind_eq_ok throw_ne_ok
  expectAtom_ok holdsRef_get_false)
open Millipede.Lower (callSites)
open Millipede.Lower.Sim (armAt armAt_some evalArm_some)

/-- A visit is typed: its term is checked in a scope that agrees with its store, under what a run
assumes. This is a `Prop`. -/
def Typed (ctx : Ctx) (visit : Visit) : Prop :=
  ∃ scope ty, Run ctx scope visit.exp visit.state ∧ Check.typeOf scope.check visit.exp = .ok ty

/-- Every visit of every run of a term the checks accept is typed. This is a `Prop`. -/
def VisitsTyped (ctx : Ctx) (e : Exp) : Prop :=
  ∀ scope st ty, Run ctx scope e st → Check.typeOf scope.check e = .ok ty →
    ∀ x ∈ visits ctx e st, Typed ctx x

/-- Every visit of every run of an arm of a list is typed. This is a `Prop`. -/
def ArmsTyped (ctx : Ctx) : ExpList → Prop
  | .nil => True
  | .cons arm rest => VisitsTyped ctx arm ∧ ArmsTyped ctx rest

theorem ArmsTyped.at {ctx : Ctx} : ∀ {arms : ExpList} {k : Nat} {arm : Exp}, ArmsTyped ctx arms →
    armAt arms k = some arm → VisitsTyped ctx arm
  | .cons _ _, 0, _, ok, found => by cases found; exact ok.1
  | .cons _ rest, k + 1, _, ok, found => ArmsTyped.at (arms := rest) (k := k) ok.2 found
  | .nil, _, _, _, found => by simp [armAt] at found

theorem visitArm_of_armAt {ctx : Ctx} : ∀ {arms : ExpList} {k : Nat} {arm : Exp} {st : State},
    armAt arms k = some arm → visitArm ctx arms k st = visits ctx arm st
  | .cons _ _, 0, _, _, found => by cases found; rfl
  | .cons _ rest, k + 1, _, _, found => by
    simpa [visitArm] using visitArm_of_armAt (arms := rest) (k := k) found
  | .nil, _, _, _, found => by simp [armAt] at found

theorem visitArm_none {ctx : Ctx} : ∀ {arms : ExpList} {k : Nat} {st : State},
    armAt arms k = none → visitArm ctx arms k st = []
  | .nil, _, _, _ => by simp [visitArm]
  | .cons _ _, 0, _, found => by simp [armAt] at found
  | .cons _ rest, k + 1, _, found => by
    simpa [visitArm] using visitArm_none (arms := rest) (k := k) found

/-- A term without parts has only its own visit. -/
theorem leaf_typed {ctx : Ctx} {e : Exp} (leaf : ∀ st, visits ctx e st = [⟨e, st⟩]) :
    VisitsTyped ctx e := by
  intro scope st ty run typed x member
  rw [leaf st] at member
  simp only [List.mem_singleton] at member; subst member
  exact ⟨scope, ty, run, typed⟩

theorem letIn_typed {ctx : Ctx} {ty : Ty} {bound body : Exp} (okBound : VisitsTyped ctx bound)
    (okBody : VisitsTyped ctx body) : VisitsTyped ctx (.letIn ty bound body) := by
  intro scope st t run typed x member
  obtain ⟨tb, typedB, -, someB⟩ := Lower.Sim.typed_let typed
  have holdsOk : Check.localTyOk ty = true := by
    cases isLocal : Check.localTyOk ty
    · simp [Check.typeOf, isLocal, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at typed
    · rfl
  have runB : Run ctx scope bound st.tick := run.sub (run.ok.cells rfl) rfl
    (fun v member => by simp [visits, member]) (fun x member => by simp [callSites, member])
  simp only [visits, List.mem_cons, List.mem_append] at member
  rcases member with (rfl | member) | member
  · exact ⟨scope, t, run, typed⟩
  · exact okBound scope st.tick tb runB typedB x member
  cases evalB : bound.eval ctx st.tick with
  | none => simp [evalB] at member
  | some outB =>
  rcases outB with ⟨signal, st'⟩
  cases signal <;> simp only [evalB, List.not_mem_nil] at member
  rename_i v
  obtain ⟨storeB, tv, rfl, okV⟩ := exp_ok ctx bound scope st.tick tb _ runB typedB evalB
  obtain ⟨rfl, typedBody⟩ := someB tv rfl
  have runBody : Run ctx ⟨scope.check.push tv .local, scope.tys ++ [tv]⟩ body (st'.push v) :=
    run.sub (Scope.Ok.push ⟨run.ok.width, run.ok.vars, storeB⟩ (okV holdsOk) rfl rfl) rfl
      (fun x member => by simp [visits, evalB, member])
      (fun x member => by simp [callSites, member])
  exact okBody _ _ t runBody typedBody x member

theorem assign_typed {ctx : Ctx} {p : Place} {rhs : Exp} (okRhs : VisitsTyped ctx rhs) :
    VisitsTyped ctx (.assign p rhs) := by
  intro scope st ty run typed x member
  obtain ⟨-, t, tyR, typedP, noRef, typedR, -, someR⟩ := Lower.Sim.typed_assign typed
  simp only [visits, List.mem_cons] at member
  rcases member with rfl | member
  · exact ⟨scope, ty, run, typed⟩
  · exact okRhs scope st.tick tyR (run.sub (run.ok.cells rfl) rfl
      (fun v member => by simp [visits, member]) (fun x member => by simp [callSites, member]))
      typedR x member

theorem seq_typed {ctx : Ctx} {first second : Exp} (okFirst : VisitsTyped ctx first)
    (okSecond : VisitsTyped ctx second) : VisitsTyped ctx (.seq first second) := by
  intro scope st ty run typed x member
  obtain ⟨⟨tf, typedF⟩, same⟩ := Borrow.NoAlias.typeOf_seq typed
  have runF : Run ctx scope first st.tick := run.sub (run.ok.cells rfl) rfl
    (fun v member => by simp [visits, member]) (fun x member => by simp [callSites, member])
  simp only [visits, List.mem_cons, List.mem_append] at member
  rcases member with (rfl | member) | member
  · exact ⟨scope, ty, run, typed⟩
  · exact okFirst scope st.tick tf runF typedF x member
  cases evalF : first.eval ctx st.tick with
  | none => simp [evalF] at member
  | some outF =>
  rcases outF with ⟨signal, st'⟩
  cases signal <;> simp only [evalF, List.not_mem_nil] at member
  obtain ⟨storeF, t, rfl, -⟩ := exp_ok ctx first scope st.tick tf _ runF typedF evalF
  rw [same t typedF] at typed
  exact okSecond scope st' ty (run.sub ⟨run.ok.width, run.ok.vars, storeF⟩ rfl
      (fun x member => by simp [visits, evalF, member])
      (fun x member => by simp [callSites, member])) typed x member

theorem ite_typed {ctx : Ctx} {cond : Atom} {thenBranch elseBranch : Exp}
    (okThen : VisitsTyped ctx thenBranch) (okElse : VisitsTyped ctx elseBranch) :
    VisitsTyped ctx (.ite cond thenBranch elseBranch) := by
  intro scope st ty run typed x member
  have typed' := typed
  obtain ⟨_, -, typed'⟩ := bind_eq_ok typed'
  obtain ⟨tt, typedT, typed'⟩ := bind_eq_ok typed'
  obtain ⟨te, typedE, -⟩ := bind_eq_ok typed'
  simp only [visits, List.mem_cons] at member
  rcases member with rfl | member
  · exact ⟨scope, ty, run, typed⟩
  split at member
  · rename_i chosen
    exact okThen scope st.tick tt (run.sub (run.ok.cells rfl) rfl
      (fun x member => by simp [visits, chosen, member])
      (fun x member => by simp [callSites, member])) typedT x member
  · rename_i chosen
    exact okElse scope st.tick te (run.sub (run.ok.cells rfl) rfl
      (fun x member => by simp [visits, chosen, member])
      (fun x member => by simp [callSites, member])) typedE x member
  · simp at member

theorem matchEnum_typed {ctx : Ctx} {scrut : Place} {arms : ExpList} (okArms : ArmsTyped ctx arms) :
    VisitsTyped ctx (.matchEnum scrut arms) := by
  intro scope st ty run typed x member
  have typed' := typed
  obtain ⟨t, typedP, typed'⟩ := bind_eq_ok typed'
  simp only [visits, List.mem_cons] at member
  rcases member with rfl | member
  · exact ⟨scope, ty, run, typed⟩
  split at typed'
  rotate_left; · exact absurd typed' throw_ne_ok
  rename_i payloads linear
  rw [run.width] at member
  split at member <;> try simp at member
  rename_i path resolved
  split at member <;> try simp at member
  rename_i tag payload got
  cases found : armAt arms tag with
  | none => simp [visitArm_none found] at member
  | some arm =>
  rw [visitArm_of_armAt found] at member
  have at_ := armAt_some found
  obtain ⟨w, got', okW⟩ := run.ok.store.get (run.ok.place scrut typedP resolved) (Nat.le_refl _)
  rw [got] at got'; cases got'
  obtain ⟨noRef, fits⟩ := okW.plain (fun _ => by simp [RefOk]) nofun
  obtain ⟨_, _, pty, same, -, foundP, fitsP⟩ := fits_enum.mp fits
  cases same
  obtain ⟨tk, typedArm, -⟩ := Lower.Sim.armsTy_at typed' found foundP
  have okP : ValOk scope.tys scope.tys.length pty payload :=
    .of_fits (holdsRef_get_false (by simpa [Lower.Ty.holdsRef] using noRef) foundP) fitsP
  have runArm : Run ctx ⟨scope.check.push pty .payload, scope.tys ++ [pty]⟩ arm
      (st.tick.push payload) :=
    run.sub (Scope.Ok.push (run.ok.cells (st' := st.tick) rfl) okP
      (check := scope.check.push pty .payload) rfl rfl) rfl
      (fun x member => by simp [visits, run.width, resolved, got, at_.visit, member])
      (fun x member => by simp [callSites, at_.calls x member])
  exact okArms.at found _ _ tk runArm typedArm x member

theorem switch_typed {ctx : Ctx} {scrut : Atom} {cases : List Nat} {arms : ExpList} {dflt : Exp}
    (okArms : ArmsTyped ctx arms) (okDflt : VisitsTyped ctx dflt) :
    VisitsTyped ctx (.switch scrut cases arms dflt) := by
  intro scope st ty run typed x member
  obtain ⟨s, armsT, dfltT, -, -, -, typedArms, typedDflt, -⟩ := Lower.Sim.typed_switch typed
  simp only [visits, List.mem_cons] at member
  rcases member with rfl | member
  · exact ⟨scope, ty, run, typed⟩
  split at member <;> try simp at member
  rename_i n gotN
  split at member
  · rename_i k first
    cases found : armAt arms k with
    | none => simp [visitArm_none found] at member
    | some arm =>
    rw [visitArm_of_armAt found] at member
    have at_ := armAt_some found
    obtain ⟨tk, typedArm, -⟩ := Lower.Sim.casesTy_at typedArms found
    exact okArms.at found scope st.tick tk (run.sub (run.ok.cells rfl) rfl
      (fun x member => by simp [visits, gotN, first, at_.visit, member])
      (fun x member => by simp [callSites, at_.calls x member])) typedArm x member
  · rename_i none
    exact okDflt scope st.tick dfltT (run.sub (run.ok.cells rfl) rfl
      (fun x member => by simp [visits, gotN, none, member])
      (fun x member => by simp [callSites, member])) typedDflt x member

/-- The visits of the iterations of a loop are typed. -/
theorem iterate_typed {ctx : Ctx} {scope : Scope} {s : Scalar} {body : Exp} {h : Nat}
    (okBody : VisitsTyped ctx body)
    (runBody : ∀ i st, i < h → StoreOk scope.tys st →
      (∀ x ∈ visits ctx body (st.push (.scalar s i)), x.valueBelow ctx) →
      Run ctx ⟨(scope.check.push (.scalar s) .counter).withLoop true, scope.tys ++ [.scalar s]⟩
        body (st.push (.scalar s i)))
    (typedBody : ∃ tb, Check.typeOf ((scope.check.push (.scalar s) .counter).withLoop true) body =
      .ok tb) :
    ∀ count counter st, count = 0 ∨ counter + count ≤ h → StoreOk scope.tys st →
      (∀ x ∈ visitIterate (fun i s' => visits ctx body (s'.push (.scalar s i)))
        (fun i s' => (body.eval ctx (s'.push (.scalar s i))).map Outcome.pop) count counter st,
        x.valueBelow ctx) →
      ∀ x ∈ visitIterate (fun i s' => visits ctx body (s'.push (.scalar s i)))
        (fun i s' => (body.eval ctx (s'.push (.scalar s i))).map Outcome.pop) count counter st,
        Typed ctx x
  | 0, _, _, _, _, _, x, member => by simp [visitIterate] at member
  | count + 1, counter, st, within, store, below, x, member => by
    obtain ⟨tb, typed⟩ := typedBody
    simp only [visitIterate, List.mem_append] at below member
    have run := runBody counter st (by omega) store (fun x member => below x (.inl member))
    rcases member with member | member
    · exact okBody _ _ tb run typed x member
    cases evalBody : body.eval ctx (st.push (.scalar s counter)) with
    | none => simp [evalBody] at member
    | some outBody =>
    obtain ⟨store', -⟩ := exp_ok ctx body _ _ tb outBody run typed evalBody
    rcases outBody with ⟨signal, st'⟩
    cases signal <;>
      simp only [evalBody, Option.map_some, Outcome.pop, List.not_mem_nil] at below member
    · exact iterate_typed okBody runBody ⟨tb, typed⟩ count (counter + 1) _ (by omega)
        store'.pop (fun x member => below x (.inr member)) x member
    · exact iterate_typed okBody runBody ⟨tb, typed⟩ count (counter + 1) _ (by omega)
        store'.pop (fun x member => below x (.inr member)) x member

theorem loop_typed {ctx : Ctx} {s : Scalar} {lo hi : Atom} {limit : Nat} {body : Exp}
    (okBody : VisitsTyped ctx body) : VisitsTyped ctx (.loop s lo hi limit body) := by
  intro scope st ty run typed x member
  have typedHi : Check.atomTy scope.check hi = .ok (.scalar s) := by
    have typed' := typed
    obtain ⟨_, -, typed'⟩ := bind_eq_ok typed'
    obtain ⟨_, typedHi, -⟩ := bind_eq_ok typed'
    exact expectAtom_ok typedHi
  have typed' := typed
  obtain ⟨rfl, -, typedBody⟩ := Lower.Sim.typed_loop typed'
  simp only [visits, List.mem_cons] at member
  rcases member with rfl | member
  · exact ⟨scope, _, run, typed⟩
  rw [run.width] at member
  split at member <;> try simp at member
  rename_i l h gotL gotH
  obtain ⟨small, member⟩ := member
  replace small : h - l ≤ limit := by omega
  have hLt := run.ok.scalar typedHi gotH
  exact iterate_typed okBody (fun i st' lt store below => ⟨run.width,
    Scope.Ok.push ⟨run.ok.width, run.ok.vars, store⟩
      (.of_fits rfl (fits_scalar.mpr ⟨i, rfl, by omega⟩))
      (check := (scope.check.push (.scalar s) .counter).withLoop true) rfl rfl,
    run.result, below, fun sym sig member => run.calls sym sig (by simpa [callSites] using member)⟩)
    typedBody (h - l) l st.tick (by omega) (run.ok.cells (st' := st.tick) rfl).store
    (fun x member => run.below x (by simp [visits, run.width, gotL, gotH, small, member])) x member

mutual
/-- Every visit of a run of a term the checks accept is typed, by structural induction on the
term. -/
theorem visits_typed (ctx : Ctx) : (e : Exp) → VisitsTyped ctx e
  | .letIn _ bound body => letIn_typed (visits_typed ctx bound) (visits_typed ctx body)
  | .assign _ rhs => assign_typed (visits_typed ctx rhs)
  | .seq first second => seq_typed (visits_typed ctx first) (visits_typed ctx second)
  | .ite _ thenBranch elseBranch =>
    ite_typed (visits_typed ctx thenBranch) (visits_typed ctx elseBranch)
  | .matchEnum _ arms => matchEnum_typed (arms_typed ctx arms)
  | .switch _ _ arms dflt => switch_typed (arms_typed ctx arms) (visits_typed ctx dflt)
  | .loop _ _ _ _ body => loop_typed (visits_typed ctx body)
  | .atom _ | .bin .. | .checked .. | .un .. | .read _ | .borrow .. | .borrow2 .. | .slice ..
  | .len _ | .mk .. | .ctor .. | .call .. | .brk | .cont | .ret _ =>
    leaf_typed fun _ => by simp only [visits]
/-- Every visit of a run of an arm of a list is typed. -/
theorem arms_typed (ctx : Ctx) : (arms : ExpList) → ArmsTyped ctx arms
  | .nil => trivial
  | .cons arm rest => ⟨visits_typed ctx arm, arms_typed ctx rest⟩
end

/-! ## Functions and slices -/

/-- Every visit of a run of a checked function, passed what fits its signature, is typed. -/
theorem fn_typed {ctx : Ctx} {f : Fn} (premises : FnPremises ctx f) {passed : List Val}
    {world : World} (passedFit : Each PassedFits f.sig.params passed) :
    ∀ x ∈ Borrow.NoAlias.fnVisits ctx f passed world, Typed ctx x := by
  intro x member
  unfold Borrow.NoAlias.fnVisits at member
  split at member
  rotate_left; · simp at member
  rename_i entry entryIs
  have free := passedFit.mem fun _ _ fits => fits.refFree
  let check := entryCheck f
  obtain ⟨⟨params, noRef⟩, tyB, typed, -⟩ := checked_fn premises.checked
  obtain ⟨targets, paramsOk⟩ := entry_ok passedFit params entryIs
  let tys := targetTys f.sig.params passed ++ f.sig.params
  have len := (Borrow.NoAlias.entrySpec free entryIs).len
  have store : StoreOk tys
      { cells := entry.params.reverse ++ entry.targets.reverse, world, steps := 0 } := by
    refine ⟨by simp [tys, len, targets.length, Nat.add_comm], fun level t v found got => ?_⟩
    rw [Borrow.NoAlias.start_cellAt] at got
    by_cases below : level < entry.targets.length
    · rw [List.getElem?_append_left below] at got
      rw [List.getElem?_append_left (by rw [← targets.length]; exact below)] at found
      obtain ⟨_, got', noRef, fits⟩ := targets.get found
      rw [got] at got'; cases got'
      exact .of_fits noRef fits
    · rw [List.getElem?_append_right (by omega)] at got
      rw [List.getElem?_append_right (by rw [← targets.length]; omega)] at found
      obtain ⟨_, got', ok⟩ := (paramsOk tys level (fun k t got => by
        rw [Nat.zero_add, List.getElem?_append_left (List.getElem?_eq_some_iff.mp got).1]
        exact got) (by rw [← targets.length]; omega)).get found
      rw [← targets.length, got] at got'; cases got'
      exact ok
  have ok : Scope.Ok ⟨check, tys⟩ _ := ⟨rfl, ⟨targetTys f.sig.params passed, by
    simp [tys, check, entryCheck, Function.comp_def]⟩, store⟩
  have run : Run ctx ⟨check, tys⟩ f.body _ := ⟨premises.width, ok, noRef, fun visit member =>
    Borrow.NoAlias.valueNoEscape ctx (callSites f.body) f passed world
      ⟨by rw [premises.width]; exact premises.checked, by rw [premises.width]; exact premises.borrowed,
        free, premises.calleesRefFree⟩ visit (by simp [Borrow.NoAlias.fnVisits, entryIs, member]),
    premises.calls⟩
  exact visits_typed ctx f.body _ _ tyB run typed x member

/-- Every slice the store holds lies within its array. This is a `Prop`. -/
def _root_.Millipede.Core.State.SlicesWithin (st : State) : Prop :=
  ∀ (idx : Nat) (array : Path) (start len : Nat), st.cells[idx]? = some (.slice array start len) →
    ∃ elems, st.get array = some (.agg elems) ∧ start + len ≤ elems.length

/-- In a store of its types every slice lies within its array, because the array is of an array
type as long as the slice's type says. -/
theorem StoreOk.within {tys : List Ty} {st : State} (store : StoreOk tys st) : st.SlicesWithin := by
  intro idx array start len got
  have lt : idx < st.cells.length := (List.getElem?_eq_some_iff.mp got).1
  have cell : st.cellAt (st.cells.length - 1 - idx) = some (.slice array start len) := by
    simp only [State.cellAt, show st.cells.length - 1 - idx < st.cells.length by omega, ite_true,
      show st.cells.length - 1 - (st.cells.length - 1 - idx) = idx by omega, got]
  obtain ⟨ty, found⟩ : ∃ ty, tys[st.cells.length - 1 - idx]? = some ty :=
    ⟨_, List.getElem?_eq_getElem (by rw [← store.length]; omega)⟩
  have ok := store.cells _ ty _ found cell
  cases holds : Lower.Ty.holdsRef ty
  · have := (ok.fits holds).refFree
    simp [Borrow.NoAlias.pointsBelow] at this
  rw [valOk_ref holds] at ok
  rcases ok with ok | ⟨_, _, _, _, -, h, -⟩
  · cases ty <;> simp only [RefOk] at ok
    rename_i elem
    obtain ⟨noRef, -, n, fits, to⟩ := ok
    obtain ⟨w, gotW, okW⟩ := store.get to (by rw [← store.length]; omega)
    have arrNoRef : Lower.Ty.holdsRef (.arr elem n) = false := by
      simpa [Lower.Ty.holdsRef] using noRef
    obtain ⟨vs, rfl, lenVs, -⟩ := fits_arr.mp (okW.fits arrNoRef)
    exact ⟨vs, gotW, lenVs ▸ fits⟩
  · cases h

/-- At a typed visit every slice the store holds lies within its array. -/
theorem Typed.within {ctx : Ctx} {x : Borrow.NoAlias.Visit} (typed : Typed ctx x) :
    x.state.SlicesWithin := by
  obtain ⟨_, _, run, -⟩ := typed
  exact run.ok.store.within

/-- At a typed visit of a call, what the call passes fits the parameters of the signature it calls
at. -/
theorem Typed.passed {ctx : Ctx} {callee : Callee} {sig : Sig} {args : List Atom} {st : State}
    (typed : Typed ctx ⟨.call callee sig args, st⟩) {vals passed : List Val}
    (got : args.mapM (Atom.eval ctx.width st.cells) = some vals)
    (passedIs : st.passArgs sig.params vals = some passed) : Each PassedFits sig.params passed := by
  obtain ⟨scope, ty, run, typedCall⟩ := typed
  obtain ⟨-, checked⟩ := Lower.Sim.typed_call typedCall
  have params : ∀ ty ∈ sig.params, Borrow.NoAlias.paramTyOk ty = true := by
    simp only [Check.typeOf] at typedCall
    split at typedCall
    · exact absurd typedCall (by simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind])
    · exact (Borrow.NoAlias.ofSig_ok ‹_›).1
  exact passArgs_fits run.ok.store (run.ok.args checked (run.width ▸ got)) params passedIs

theorem checkArgs_at {ctx : Check.Ctx} : ∀ {tys : List Ty} {args : List Atom},
    Check.checkArgs ctx tys args = .ok () →
    ∀ (k : Nat) (ty : Ty) (a : Atom), tys[k]? = some ty → args[k]? = some a →
      Check.atomTy ctx a = .ok ty
  | ty :: tys, a :: args, checked, 0, t, b, ht, hb => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at ht hb; subst ht hb
    obtain ⟨_, expected, -⟩ := bind_eq_ok checked
    exact expectAtom_ok expected
  | _ :: tys, _ :: args, checked, k + 1, t, b, ht, hb => by
    obtain ⟨_, -, rest⟩ := bind_eq_ok checked
    exact checkArgs_at rest k t b (by simpa using ht) (by simpa using hb)
  | [], _, _, _, _, _, ht, _ => by simp at ht
  | _ :: _, [], checked, _, _, _, _, _ => by simp [Check.checkArgs] at checked

/-- At a typed visit of a call, an argument variable for a slice parameter holds a slice. -/
theorem Typed.call_slice {ctx : Ctx} {callee : Callee} {sig : Sig} {args : List Atom} {st : State}
    (typed : Typed ctx ⟨.call callee sig args, st⟩) {k idx : Nat} {ty : Ty} {v : Val}
    (hty : sig.params[k]? = some ty) (sl : Inline.isSlice ty = true)
    (ha : args[k]? = some (.var idx)) (hv : st.cells[idx]? = some v) :
    ∃ array start len, v = .slice array start len := by
  obtain ⟨scope, _, run, typedCall⟩ := typed
  obtain ⟨-, checked⟩ := Lower.Sim.typed_call typedCall
  have atomT := checkArgs_at checked k ty (.var idx) hty ha
  have ok := run.ok.atom atomT (by simpa [Atom.eval] using hv)
  cases ty <;> simp only [Inline.isSlice, Bool.false_eq_true] at sl
  rcases ok.cases with ⟨noRef, -⟩ | ref | ⟨_, _, _, _, isPair, -⟩
  · simp [Lower.Ty.holdsRef] at noRef
  · cases v <;> simp only [RefOk] at ref
    exact ⟨_, _, _, rfl⟩
  · cases isPair

end Millipede.TypeSound

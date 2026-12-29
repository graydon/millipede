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

namespace Millipede.TypeSound

open Millipede.Core
open Millipede.Borrow.NoAlias (bind_eq_ok expectAtom_ok)

/-! ## Functions and slices -/

/-- Every visit of a run of a checked function, passed what fits its signature, is typed. -/
public theorem fn_typed {ctx : Ctx} {f : Fn} (premises : FnPremises ctx f) {passed : List Val}
    {world : World} (passedFit : Each (PassedFits · · ctx.width) f.sig.params passed) :
    ∀ x ∈ Borrow.NoAlias.fnVisits ctx f passed world, Typed ctx x := by
  intro x member
  unfold Borrow.NoAlias.fnVisits at member
  split at member
  rotate_left
  · simp at member
  rename_i entry entryIs
  obtain ⟨tyB, ready⟩ := fn_entry_run (e := ⟨passed, world, entry⟩) premises passedFit entryIs
  exact visits_typed ctx f.body _ _ tyB ready.bodyRun ready.bodyTyped x member

/-- Every slice the store holds lies within its array. This is a `Prop`. -/
@[expose]
public def _root_.Millipede.Core.State.SlicesWithin (st : State) : Prop :=
  ∀ (idx : Nat) (array : Path) (start len : Nat),
    st.cells[idx]? = some (.slice array start len) →
      ∃ elems, st.get array = some (.agg elems) ∧ start + len ≤ elems.length

/-- In a store of its types every slice lies within its array, because the array is of an array
type as long as the slice's type says. -/
public theorem StoreOk.within {env : TyEnv} {st : State} (store : StoreOk env st) :
    st.SlicesWithin := by
  intro idx array start len got
  have lt : idx < st.cells.length := (List.getElem?_eq_some_iff.mp got).1
  have cell : st.cellAt (st.cells.length - 1 - idx) = some (.slice array start len) := by
    simp only [State.cellAt, show st.cells.length - 1 - idx < st.cells.length by omega, ite_true,
      show st.cells.length - 1 - (st.cells.length - 1 - idx) = idx by omega, got]
  have idxLtEnv : st.cells.length - 1 - idx < env.tys.length := by
    rw [← store.length]
    omega
  obtain ⟨ty, found⟩ : ∃ ty, env.tys[st.cells.length - 1 - idx]? = some ty :=
    ⟨_, List.getElem?_eq_getElem idxLtEnv⟩
  have ok := store.cells _ ty _ found cell
  cases holds : Lower.Ty.holdsRef ty
  · have hfree := (ok.fits holds).refFree
    simp [Borrow.NoAlias.pointsBelow] at hfree
  rw [valOk_ref holds] at ok
  rcases ok with ok | ⟨_, pairOk⟩
  · cases ty <;> simp only [RefOk] at ok
    rename_i elem
    obtain ⟨n, fits, to⟩ := ok.inArray
    have arrLt : array.root < env.top.bound := by
      have hlt := to.rootLt
      dsimp only at hlt ⊢
      omega
    have toTop : PathTo env.top array (.arr elem n) := to.move arrLt (fun _ _ => rfl)
    obtain ⟨w, gotW, okW⟩ := store.get toTop
    have arrNoRef : Lower.Ty.holdsRef (.arr elem n) = false := by
      simpa [Lower.Ty.holdsRef] using ok.noRef
    obtain ⟨vs, arr⟩ := fits_arr.mp (okW.fits arrNoRef)
    rw [arr.valEq] at gotW
    refine ⟨vs, gotW, ?_⟩
    rw [arr.lengthEq]
    exact fits
  · cases pairOk.valEq

/-- At a typed visit every slice the store holds lies within its array. -/
public theorem Typed.within {ctx : Ctx} {x : Borrow.NoAlias.Visit} (typed : Typed ctx x) :
    x.state.SlicesWithin := by
  obtain ⟨_, _, at_⟩ := typed
  exact at_.run.ok.store.within

/-- A call expression together with the store state at the call visit. This is data. -/
public structure CallSite where
  /-- the callee being invoked -/
  callee : Callee
  /-- the call site's Core signature -/
  sig : Sig
  /-- the argument atoms -/
  args : List Atom
  /-- the store state at the call -/
  st : State

/-- The `Visit` corresponding to a `CallSite`. -/
public abbrev CallSite.visit (call : CallSite) : Borrow.NoAlias.Visit :=
  ⟨.call call.callee call.sig call.args, call.st⟩

/-- At a typed visit of a call, what the call passes fits the parameters of the signature it calls
at. -/
public theorem Typed.passed {ctx : Ctx} {call : CallSite} {vals passed : List Val}
    (typed : Typed ctx call.visit)
    (got : call.args.mapM (Atom.eval ctx.width call.st.cells) = some vals)
    (passedIs : call.st.passArgs call.sig.params vals = some passed) :
    Each (PassedFits · · ctx.width) call.sig.params passed := by
  obtain ⟨scope, ty, at_⟩ := typed
  obtain ⟨-, checked⟩ := Lower.Sim.typed_call at_.typeOf
  have params : ∀ ty ∈ call.sig.params, Borrow.NoAlias.paramTyOk ty = true := by
    have ht := at_.typeOf
    simp only [Check.typeOf] at ht
    split at ht
    · exact absurd ht (by simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind])
    · exact (Borrow.NoAlias.ofSig_ok ‹_›).1
  have gotScope : call.args.mapM (Atom.eval scope.check.width call.st.cells) = some vals := by
    rw [← at_.run.width]
    exact got
  have res := passArgs_fits at_.run.ok.store (at_.run.ok.args checked gotScope) params passedIs
  rw [at_.run.width]
  exact res

/-- Evidence that parameter `k` of `sig` has a reference type while argument `k` evaluated to a
slice value. This is a mix of data fields naming the index, types, and slice components, and
proof-only fields linking them to `sig` and `vals`. -/
public structure SliceRefConflict (sig : Sig) (vals : List Val) where
  /-- the parameter index where the conflict occurs -/
  index : Nat
  /-- the exclusivity flag of the reference parameter -/
  exclusive : Bool
  /-- the target type of the reference parameter -/
  target : Ty
  /-- the backing array path of the slice value -/
  array : Path
  /-- the starting element index of the slice value -/
  start : Nat
  /-- the length of the slice value -/
  len : Nat
  /-- parameter `index` has type `.ref exclusive target` -/
  paramEq : sig.params[index]? = some (.ref exclusive target)
  /-- argument `index` evaluated to `.slice array start len` -/
  valEq : vals[index]? = some (.slice array start len)

/-- At a typed visit of a call, an argument whose evaluated value is a slice cannot have a
reference parameter type. -/
public theorem Typed.call_not_ref_of_slice {ctx : Ctx} {call : CallSite} {vals : List Val}
    (typed : Typed ctx call.visit)
    (got : call.args.mapM (Atom.eval ctx.width call.st.cells) = some vals)
    (conflict : SliceRefConflict call.sig vals) : False := by
  obtain ⟨scope, _, at_⟩ := typed
  obtain ⟨-, checked⟩ := Lower.Sim.typed_call at_.typeOf
  let rec go :
    ∀ {tys : List Ty} {vs : List Val} {i : Nat},
      Each (ValOk scope.top) tys vs →
        tys[i]? = some (.ref conflict.exclusive conflict.target) →
        vs[i]? = some (.slice conflict.array conflict.start conflict.len) → False
    | _ :: _, _ :: _, 0, ⟨h, _⟩, rfl, rfl => by
      rw [valOk_ref (by simp [Lower.Ty.holdsRef])] at h
      rcases h with h | ⟨_, pairOk⟩
      · simp [RefOk] at h
      · cases pairOk.tyEq
    | _ :: _, _ :: _, _ + 1, ⟨_, rest⟩, ht, hv => go rest ht hv
  have gotScope : call.args.mapM (Atom.eval scope.check.width call.st.cells) = some vals := by
    rw [← at_.run.width]
    exact got
  exact go (at_.run.ok.args checked gotScope) conflict.paramEq conflict.valEq

/-- Every argument accepted by `Check.checkArgs` checks to its corresponding parameter type. -/
private theorem checkArgs_at {ctx : Check.Ctx} :
    ∀ {tys : List Ty} {args : List Atom},
      Check.checkArgs ctx tys args = .ok () →
        ∀ (k : Nat) (ty : Ty) (a : Atom),
          tys[k]? = some ty → args[k]? = some a → Check.atomTy ctx a = .ok ty
  | ty :: tys, a :: args, checked, 0, t, b, ht, hb => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at ht hb
    subst ht hb
    obtain ⟨_, expected, -⟩ := bind_eq_ok checked
    exact expectAtom_ok expected
  | _ :: tys, _ :: args, checked, k + 1, t, b, ht, hb => by
    obtain ⟨_, -, rest⟩ := bind_eq_ok checked
    exact checkArgs_at rest k t b (by simpa using ht) (by simpa using hb)
  | [], _, _, _, _, _, ht, _ => by simp at ht
  | _ :: _, [], checked, _, _, _, _, _ => by simp [Check.checkArgs] at checked

/-- Evidence that argument `index` of `call` is variable `varIdx` holding value `v` for a slice
parameter of type `ty`. This is a mix of data fields naming the positions and type, and
proof-only fields linking them to `call` and `v`. -/
public structure SliceArgAt (call : CallSite) (v : Val) where
  /-- the parameter position in `call.sig.params` -/
  index : Nat
  /-- the local variable index passed as argument `index` -/
  varIdx : Nat
  /-- the parameter type at `index` -/
  ty : Ty
  /-- parameter `index` has type `ty` -/
  paramEq : call.sig.params[index]? = some ty
  /-- `ty` is a slice type -/
  isSlice : Inline.isSlice ty = true
  /-- argument `index` is `.var varIdx` -/
  argEq : call.args[index]? = some (.var varIdx)
  /-- cell `varIdx` in `call.st` holds `v` -/
  cellEq : call.st.cells[varIdx]? = some v

/-- At a typed visit of a call, an argument variable for a slice parameter holds a slice. -/
public theorem Typed.call_slice {ctx : Ctx} {call : CallSite} {v : Val}
    (typed : Typed ctx call.visit) (arg : SliceArgAt call v) :
    ∃ array start len, v = .slice array start len := by
  obtain ⟨scope, _, at_⟩ := typed
  obtain ⟨-, checked⟩ := Lower.Sim.typed_call at_.typeOf
  have atomT := checkArgs_at checked arg.index arg.ty (.var arg.varIdx) arg.paramEq arg.argEq
  have ok :=
    at_.run.ok.atom ⟨.var arg.varIdx, arg.ty, v⟩ atomT (by simpa [Atom.eval] using arg.cellEq)
  have sl := arg.isSlice
  cases hty : arg.ty <;> simp only [hty, Inline.isSlice, Bool.false_eq_true] at sl
  rw [hty] at ok
  have ref := ok.asSlice
  cases v <;> simp only [RefOk] at ref
  exact ⟨_, _, _, rfl⟩

end Millipede.TypeSound

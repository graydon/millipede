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
  rotate_left; · simp at member
  rename_i entry entryIs
  obtain ⟨-, tyB, typed, -, -, run⟩ := fn_entry_run premises passedFit entryIs
  exact visits_typed ctx f.body _ _ tyB run typed x member

/-- Every slice the store holds lies within its array. This is a `Prop`. -/
@[expose] public def _root_.Millipede.Core.State.SlicesWithin (st : State) : Prop :=
  ∀ (idx : Nat) (array : Path) (start len : Nat),
    st.cells[idx]? = some (.slice array start len) →
      ∃ elems, st.get array = some (.agg elems) ∧ start + len ≤ elems.length

/-- In a store of its types every slice lies within its array, because the array is of an array
type as long as the slice's type says. -/
public theorem StoreOk.within {width : Width} {tys : List Ty} {st : State}
    (store : StoreOk tys st width) : st.SlicesWithin := by
  intro idx array start len got
  have lt : idx < st.cells.length := (List.getElem?_eq_some_iff.mp got).1
  have cell : st.cellAt (st.cells.length - 1 - idx) = some (.slice array start len) := by
    simp only [State.cellAt, show st.cells.length - 1 - idx < st.cells.length by omega, ite_true,
      show st.cells.length - 1 - (st.cells.length - 1 - idx) = idx by omega, got]
  obtain ⟨ty, found⟩ : ∃ ty, tys[st.cells.length - 1 - idx]? = some ty :=
    ⟨_,
      List.getElem?_eq_getElem
        (by
          rw [← store.length]; omega)⟩
  have ok := store.cells _ ty _ found cell
  cases holds : Lower.Ty.holdsRef ty
  · have := (ok.fits holds).refFree
    simp [Borrow.NoAlias.pointsBelow] at this
  rw [valOk_ref holds] at ok
  rcases ok with ok | ⟨_, _, _, _, -, h, -⟩
  · cases ty <;> simp only [RefOk] at ok
    rename_i elem
    obtain ⟨noRef, -, n, fits, to⟩ := ok
    obtain ⟨w, gotW, okW⟩ :=
      store.get to
        (by
          rw [← store.length]; omega)
    have arrNoRef : Lower.Ty.holdsRef (.arr elem n) = false := by
      simpa [Lower.Ty.holdsRef] using noRef
    obtain ⟨vs, rfl, lenVs, -⟩ := fits_arr.mp (okW.fits arrNoRef)
    exact ⟨vs, gotW, lenVs ▸ fits⟩
  · cases h

/-- At a typed visit every slice the store holds lies within its array. -/
public theorem Typed.within {ctx : Ctx} {x : Borrow.NoAlias.Visit} (typed : Typed ctx x) :
    x.state.SlicesWithin := by
  obtain ⟨_, _, run, -⟩ := typed
  exact run.ok.store.within

/-- At a typed visit of a call, what the call passes fits the parameters of the signature it calls
at. -/
public theorem Typed.passed {ctx : Ctx} {callee : Callee} {sig : Sig} {args : List Atom} {st : State}
    (typed : Typed ctx ⟨.call callee sig args, st⟩) {vals passed : List Val}
    (got : args.mapM (Atom.eval ctx.width st.cells) = some vals)
    (passedIs : st.passArgs sig.params vals = some passed) :
    Each (PassedFits · · ctx.width) sig.params passed := by
  obtain ⟨scope, ty, run, typedCall⟩ := typed
  obtain ⟨-, checked⟩ := Lower.Sim.typed_call typedCall
  have params : ∀ ty ∈ sig.params, Borrow.NoAlias.paramTyOk ty = true := by
    simp only [Check.typeOf] at typedCall
    split at typedCall
    · exact absurd typedCall (by simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind])
    · exact (Borrow.NoAlias.ofSig_ok ‹_›).1
  exact run.width ▸ passArgs_fits run.ok.store (run.ok.args checked (run.width ▸ got)) params passedIs

/-- At a typed visit of a call, an argument whose evaluated value is a slice cannot have a
reference parameter type. -/
public theorem Typed.call_not_ref_of_slice {ctx : Ctx} {callee : Callee} {sig : Sig}
    {args : List Atom} {st : State} {vals : List Val}
    (typed : Typed ctx ⟨.call callee sig args, st⟩)
    (got : args.mapM (Atom.eval ctx.width st.cells) = some vals)
    {k : Nat} {ex : Bool} {target : Ty} {a' : Path} {s' n' : Nat}
    (hty : sig.params[k]? = some (.ref ex target))
    (hs : vals[k]? = some (.slice a' s' n')) : False := by
  obtain ⟨w, _, run, typedCall⟩ := typed
  obtain ⟨-, checked⟩ := Lower.Sim.typed_call typedCall
  let rec go : ∀ {tys : List Ty} {vs : List Val} {i : Nat},
      Each (fun ty v => ValOk w.tys w.tys.length ty v w.check.width) tys vs →
        tys[i]? = some (.ref ex target) → vs[i]? = some (.slice a' s' n') → False
    | _ :: _, _ :: _, 0, ⟨h, _⟩, rfl, rfl => by
      dsimp only at h
      rw [valOk_ref (by simp [Lower.Ty.holdsRef])] at h
      rcases h with h | ⟨_, _, _, _, eq, _⟩
      · simp [RefOk] at h
      · cases eq
    | _ :: _, _ :: _, _ + 1, ⟨_, rest⟩, ht, hv => go rest ht hv
  exact go (run.ok.args checked (run.width ▸ got)) hty hs

private theorem checkArgs_at {ctx : Check.Ctx} :
    ∀ {tys : List Ty} {args : List Atom},
      Check.checkArgs ctx tys args = .ok () →
        ∀ (k : Nat) (ty : Ty) (a : Atom),
          tys[k]? = some ty → args[k]? = some a → Check.atomTy ctx a = .ok ty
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
public theorem Typed.call_slice {ctx : Ctx} {callee : Callee} {sig : Sig} {args : List Atom} {st : State}
    (typed : Typed ctx ⟨.call callee sig args, st⟩) {k idx : Nat} {ty : Ty} {v : Val}
    (hty : sig.params[k]? = some ty) (sl : Inline.isSlice ty = true)
    (ha : args[k]? = some (.var idx)) (hv : st.cells[idx]? = some v) :
    ∃ array start len, v = .slice array start len := by
  obtain ⟨scope, _, run, typedCall⟩ := typed
  obtain ⟨-, checked⟩ := Lower.Sim.typed_call typedCall
  have atomT := checkArgs_at checked k ty (.var idx) hty ha
  have ok := run.ok.atom atomT (by simpa [Atom.eval] using hv)
  cases ty <;> simp only [Inline.isSlice, Bool.false_eq_true] at sl
  have ref := ok.asSlice
  cases v <;> simp only [RefOk] at ref
  exact ⟨_, _, _, rfl⟩

end Millipede.TypeSound

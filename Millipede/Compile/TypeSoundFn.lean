module

public import Millipede.Compile.TypeSoundExp
public import Millipede.Compile.Inline

/-!
# A checked function gives back what fits its signature

`fn_fits` proves that a function that passes the checks gives back what fits its signature,
`MeaningFits`, when it is passed what fits it and the functions it calls do the same at the
signatures it calls them at. Its body starts from cells of the types `targetTys` and the
parameters', `entry_ok`, keeps them by `exp_ok`, and finishes with a result of its result type and
target cells whose final values fit the exclusive parameters, `finals_fit`.
-/

namespace Millipede.TypeSound

open Millipede.Core
open Millipede.Borrow.NoAlias (paramTyOk)
open Millipede.Lower (callSites)

/-- The types of the target cells of a function's reference and slice parameters, given what is
passed for them: a reference's target type, and an array of a slice's elements as long as the
array passed. -/
@[expose] public def targetTys : List Ty → List Val → List Ty
  | .ref _ t :: tys, _ :: vs => t :: targetTys tys vs
  | .slice _ elem :: tys, .agg elems :: vs => .arr elem elems.length :: targetTys tys vs
  | _ :: tys, _ :: vs => targetTys tys vs
  | _, _ => []

private theorem targetTys_ref {ex : Bool} {t : Ty} {tys : List Ty} {v : Val} {vs : List Val} :
    targetTys (.ref ex t :: tys) (v :: vs) = t :: targetTys tys vs :=
  rfl

private theorem targetTys_slice {ex : Bool} {e : Ty} {tys : List Ty} {elems : List Val}
    {vs : List Val} :
    targetTys (.slice ex e :: tys) (.agg elems :: vs) = .arr e elems.length :: targetTys tys vs :=
  rfl

private theorem targetTys_cons_shift {t0 : Ty} {ts : List Ty} {tys : List Ty} {bound : Nat}
    (found : ∀ k t, (t0 :: ts)[k]? = some t → tys[bound + k]? = some t) (k : Nat) (t : Ty)
    (got : ts[k]? = some t) : tys[(bound + 1) + k]? = some t := by
  simpa [Nat.add_assoc, Nat.add_comm 1] using found (k + 1) t (by simpa using got)

/-- The cells a call starts its callee with are of their types: each target cell fits its type,
which holds no reference, and each parameter is of its type in any store whose types hold the
target types from level `next`. -/
private theorem entry_ok {width : Width} :
    ∀ {params : List Ty} {passed : List Val} {next : Nat} {entry : EntryCells},
      Each (PassedFits · · width) params passed →
        (∀ ty ∈ params, paramTyOk ty = true) →
        entryCells params passed next = some entry →
        Each (fun t v => Lower.Ty.holdsRef t = false ∧ Fits t v width) (targetTys params passed)
            entry.targets ∧
          ∀ (tys : List Ty) (bound : Nat),
            (∀ k t, (targetTys params passed)[k]? = some t → tys[next + k]? = some t) →
              next + (targetTys params passed).length ≤ bound →
              Each (ValOk tys bound · · width) params entry.params
  | [], [], _, entry, _, _, made => by
    simp only [entryCells, Option.some.injEq] at made; subst made
    exact ⟨by simp [targetTys, Each], fun _ _ _ _ => by simp [Each]⟩
  | ty :: params, v :: passed, next, entry, each, ok, made => by
    have tyOk := ok ty (by simp)
    have restOk := fun t member => ok t (List.mem_cons_of_mem ty member)
    cases ty with
    | ref exclusive target =>
      simp only [entryCells, Option.map_eq_some_iff] at made
      obtain ⟨later, laterIs, rfl⟩ := made
      have noRef : Lower.Ty.holdsRef target = false := by simpa [paramTyOk] using tyOk
      obtain ⟨targets, params'⟩ := entry_ok each.2 restOk laterIs
      refine ⟨⟨⟨noRef, each.1⟩, targets⟩, fun tys bound found le => ?_⟩
      rw [targetTys_ref] at found le
      exact
        ⟨.of_refOk
            ⟨noRef, by
              simp only [List.length_cons] at le ⊢; omega, target, found 0 target rfl, by
              simp [Ty.select]⟩,
          params' tys bound (targetTys_cons_shift found)
            (by
              simp only [List.length_cons] at le; omega)⟩
    | slice exclusive elem =>
      obtain ⟨elems, rfl, short, fits⟩ := each.1
      simp only [entryCells, Option.map_eq_some_iff] at made
      obtain ⟨later, laterIs, rfl⟩ := made
      have noRef : Lower.Ty.holdsRef elem = false := by simpa [paramTyOk] using tyOk
      obtain ⟨targets, params'⟩ := entry_ok each.2 restOk laterIs
      refine
        ⟨⟨⟨by simpa [Lower.Ty.holdsRef] using noRef, fits⟩, targets⟩, fun tys bound found le => ?_⟩
      rw [targetTys_slice] at found le
      exact
        ⟨.of_refOk
            ⟨noRef, short, elems.length, by simp, by
              simp only [List.length_cons] at le ⊢; omega, _, found 0 _ rfl, by simp [Ty.select]⟩,
          params' tys bound (targetTys_cons_shift found)
            (by
              simp only [List.length_cons] at le; omega)⟩
    | _ =>
      simp only [entryCells, Option.map_eq_some_iff] at made
      obtain ⟨later, laterIs, rfl⟩ := made
      obtain ⟨targets, params'⟩ := entry_ok each.2 restOk laterIs
      exact
        ⟨targets, fun tys bound found le =>
          ⟨.of_fits (by simpa [paramTyOk] using tyOk) each.1, params' tys bound found le⟩⟩
  | [], _ :: _, _, _, each, _, _ | _ :: _, [], _, _, each, _, _ => each.elim

private theorem finals_fit_byRef {width : Width} {st : State} {ty : Ty} {v : Val}
    {params : List Ty} {passed : List Val} {next : Nat} {finals : List Val}
    {targetTy : Ty} (ex : Bool) (eqEx : ty.isExclusive = ex) (eqRef : ty.isByRef = true)
    (headTy : (targetTys (ty :: params) (v :: passed))[0]? = some targetTy)
    (fit : ∀ k t w, (targetTys (ty :: params) (v :: passed))[k]? = some t →
      st.cellAt (next + k) = some w → Fits t w width)
    (later : ∀ fs, finalValues st params (next + 1) = some fs → FinalsFit params passed fs width)
    (read : (if ty.isByRef then if ty.isExclusive then
      match st.cellAt next, finalValues st params (next + 1) with
      | some w, some fs => some (w :: fs) | _, _ => none
      else finalValues st params (next + 1) else finalValues st params next) = some finals)
    (mkHead : ∀ w, Fits targetTy w width → FinalFits ty v w width) :
    FinalsFit (ty :: params) (v :: passed) finals width := by
  simp only [eqEx, eqRef, ↓reduceIte] at read
  cases ex
  · simp only [Bool.false_eq_true, ↓reduceIte] at read
    have := later finals read
    simp only [FinalsFit, eqEx, Bool.false_eq_true, ↓reduceIte]; exact this
  · simp only [↓reduceIte] at read
    split at read <;> cases read
    simp only [FinalsFit, eqEx, ↓reduceIte]
    exact ⟨_, _, rfl, mkHead _ (fit 0 targetTy _ headTy ‹_›), later _ ‹_›⟩

/-- The final values of the target cells, read back after the body, fit the exclusive parameters
when the target cells from level `next` fit their types. -/
private theorem finals_fit {width : Width} {st : State} :
    ∀ {params : List Ty} {passed : List Val} {next : Nat} {finals : List Val},
      Each (PassedFits · · width) params passed →
        (∀ k t v,
          (targetTys params passed)[k]? = some t →
            st.cellAt (next + k) = some v → Fits t v width) →
        finalValues st params next = some finals → FinalsFit params passed finals width
  | [], [], _, finals, _, _, read => by
    simp only [finalValues, Option.some.injEq] at read; subst read; rfl
  | ty :: params, v :: passed, next, finals, each, fit, read => by
    simp only [finalValues] at read
    have later :
      ∀ shift fs,
        (∀ k t,
            (targetTys params passed)[k]? = some t →
              (targetTys (ty :: params) (v :: passed))[k + shift]? = some t) →
          finalValues st params (next + shift) = some fs → FinalsFit params passed fs width :=
      fun shift _ shifted read =>
      finals_fit each.2
        (fun k t w got cell =>
          fit (k + shift) t w (shifted k t got)
            (by rwa [Nat.add_assoc, Nat.add_comm shift] at cell))
        read
    cases ty with
    | ref exclusive target =>
      exact finals_fit_byRef exclusive rfl rfl (by rw [targetTys_ref]; rfl) fit
        (later 1 · fun k t got => by rw [targetTys_ref]; simpa using got) read
        fun _ hw => hw
    | slice exclusive elem =>
      obtain ⟨elems, rfl, -, -⟩ := by simpa [PassedFits] using each.1
      exact finals_fit_byRef exclusive rfl rfl (by rw [targetTys_slice]; rfl) fit
        (later 1 · fun k t got => by rw [targetTys_slice]; simpa using got) read
        fun _ hw => ⟨elems, rfl, hw⟩
    | _ =>
      simp only [Ty.isByRef, Ty.isExclusive, Bool.false_eq_true, ↓reduceIte, FinalsFit] at read ⊢
      exact later 0 _ (fun _ _ got => got) read
  | [], _ :: _, _, _, each, _, _ | _ :: _, [], _, _, each, _, _ => each.elim

/-- What a function's theorem assumes of it and of the functions it calls. This is proof-only
evidence. -/
public structure FnPremises (ctx : Ctx) (f : Fn) : Prop where
  /-- its types and signature pass the checks -/
  checked : Check.fn ctx.width (callSites f.body) f = .ok ()
  /-- its linearity and borrows pass the checks -/
  borrowed : Borrow.fn ctx.width f = .ok ()
  /-- the functions it calls give back what fits the signatures it calls them at -/
  calls : ∀ sym sig, (sym, sig) ∈ callSites f.body → MeaningFits sig (ctx.env sym) ctx.width
  /-- the functions it calls give back no reference when passed none -/
  calleesRefFree : ∀ sym ∈ f.body.callees, Inline.RefFree (ctx.env sym)

public theorem Each.get {rel : Ty → Val → Prop} :
    ∀ {tys : List Ty} {vs : List Val} {k : Nat} {t : Ty},
      Each rel tys vs → tys[k]? = some t → ∃ v, vs[k]? = some v ∧ rel t v
  | _ :: _, _ :: _, 0, _, each, found => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at found; subst found
    exact ⟨_, rfl, each.1⟩
  | _ :: _, _ :: _, k + 1, _, each, found => by simpa using Each.get each.2 (by simpa using found)
  | [], _, _, _, _, found => by simp at found
  | _ :: _, [], _, _, each, _ => each.elim

/-- What a call passes that fits its parameters holds no reference. -/
public theorem PassedFits.refFree {width : Width} {ty : Ty} {v : Val}
    (fits : PassedFits ty v width) : Borrow.NoAlias.refFree v = true := by
  cases ty <;> simp only [PassedFits] at fits
  all_goals
    first
    | exact fits.refFree
    | (obtain ⟨_, -, -, fits⟩ := fits; exact fits.refFree)

public theorem Each.mem {rel : Ty → Val → Prop} {p : Val → Prop} (each_ : ∀ ty v, rel ty v → p v) :
    ∀ {tys : List Ty} {vs : List Val}, Each rel tys vs → ∀ v ∈ vs, p v
  | [], [], _ => by simp
  | _ :: _, _ :: _, each => by
    simp only [List.mem_cons, forall_eq_or_imp]
    exact ⟨each_ _ _ each.1, Each.mem each_ each.2⟩
  | [], _ :: _, each | _ :: _, [], each => each.elim

/-- The checker's state at a function's body. -/
@[expose] public def entryCheck (f : Fn) (width : Width := .w64) : Check.Ctx :=
  ⟨width, f.sig.params.reverse.map (fun ty => ⟨ty, .param⟩), f.sig.result, false, callSites f.body⟩

/-- What the checks of a function's types say: its parameter types hold references only as
`Check.fn` allows, its result type holds none, and its body has the result type, if any. -/
public theorem checked_fn {width : Width} {f : Fn}
    (checked : Check.fn width (callSites f.body) f = .ok ()) :
    ((∀ ty ∈ f.sig.params, paramTyOk ty = true) ∧ Lower.Ty.holdsRef f.sig.result = false) ∧
      ∃ tyB,
        Check.typeOf (entryCheck f width) f.body = .ok tyB ∧
          ∀ t, tyB = some t → t = f.sig.result := by
  unfold Check.fn at checked
  split at checked
  · cases checked
  · refine ⟨Borrow.NoAlias.ofSig_ok ‹_›, ?_⟩
    dsimp only at checked
    split at checked
    · cases checked
    · exact ⟨_, ‹_›, by simp⟩
    · split at checked
      · exact
          ⟨_, ‹_›, fun _ h' => by
            cases h'; simpa using ‹(_ == f.sig.result) = true›⟩
      · cases checked

/-- What a checked function starts from: its entry store, target cells, and run facts. -/
public theorem fn_entry_run {ctx : Ctx} {f : Fn} (premises : FnPremises ctx f) {passed : List Val}
    {world : World} {entry : EntryCells}
    (passedFit : Each (PassedFits · · ctx.width) f.sig.params passed)
    (entryIs : entryCells f.sig.params passed 0 = some entry) :
    let tys := targetTys f.sig.params passed ++ f.sig.params
    Each (fun t v => Lower.Ty.holdsRef t = false ∧ Fits t v ctx.width)
        (targetTys f.sig.params passed) entry.targets ∧
      ∃ tyB,
        Check.typeOf (entryCheck f ctx.width) f.body = .ok tyB ∧
          (∀ t, tyB = some t → t = f.sig.result) ∧
          Lower.Ty.holdsRef f.sig.result = false ∧
          Run ctx ⟨entryCheck f ctx.width, tys⟩ f.body
            { cells := entry.params.reverse ++ entry.targets.reverse, world, steps := 0 } := by
  have free := passedFit.mem fun _ _ fits => fits.refFree
  obtain ⟨⟨params, noRef⟩, tyB, typed, tyIs⟩ := checked_fn premises.checked
  obtain ⟨targets, paramsOk⟩ := entry_ok passedFit params entryIs
  let tys := targetTys f.sig.params passed ++ f.sig.params
  have len := (Borrow.NoAlias.entrySpec free entryIs).len
  have store :
    StoreOk tys { cells := entry.params.reverse ++ entry.targets.reverse, world, steps := 0 }
      ctx.width := by
    refine ⟨by simp [tys, len, targets.length, Nat.add_comm], fun level t v found got => ?_⟩
    rw [Borrow.NoAlias.start_cellAt] at got
    by_cases below : level < entry.targets.length
    · rw [List.getElem?_append_left below] at got
      rw [List.getElem?_append_left
          (by
            rw [← targets.length]; exact below)] at found
      obtain ⟨_, got', noRef, fits⟩ := targets.get found
      rw [got] at got'; cases got'
      exact .of_fits noRef fits
    · rw [List.getElem?_append_right (by omega)] at got
      rw [List.getElem?_append_right
          (by
            rw [← targets.length]; omega)] at found
      obtain ⟨_, got', ok⟩ :=
        (paramsOk tys level
              (fun k t got => by
                rw [Nat.zero_add, List.getElem?_append_left (List.getElem?_eq_some_iff.mp got).1]
                exact got)
              (by
                rw [← targets.length]; omega)).get
          found
      rw [← targets.length, got] at got'; cases got'
      exact ok
  have ok : Scope.Ok ⟨entryCheck f ctx.width, tys⟩ _ :=
    ⟨⟨targetTys f.sig.params passed, by simp [tys, entryCheck, Function.comp_def]⟩, store⟩
  refine
    ⟨targets, tyB, typed, tyIs, noRef, rfl, ok, noRef, fun visit member =>
      Borrow.NoAlias.valueNoEscape ctx (callSites f.body) f passed world
        ⟨premises.checked, premises.borrowed, free, premises.calleesRefFree⟩
        visit (by simp [Borrow.NoAlias.fnVisits, entryIs, member]),
      premises.calls⟩

/-- **A checked function gives back what fits its signature** when it is passed what fits it and
the functions it calls do the same. -/
public theorem fn_fits {ctx : Ctx} {f : Fn} (premises : FnPremises ctx f) :
    MeaningFits f.sig (f.meaning ctx) ctx.width := by
  intro passed world r passedFit called
  simp only [Fn.meaning] at called
  split at called <;> (try cases called)
  rename_i entry entryIs
  split at called <;> (try cases called)
  rename_i out evalBody
  split at called <;> (try cases called)
  rename_i result finals resultIs finalsIs
  obtain ⟨targets, tyB, typed, tyIs, noRef, run⟩ := fn_entry_run premises passedFit entryIs
  obtain ⟨storeOut, post⟩ := exp_ok ctx f.body _ _ tyB out run typed evalBody
  refine ⟨?_, finals_fit passedFit (fun k t v found cell => ?_) finalsIs⟩
  · rcases out with ⟨signal, st⟩
    cases signal <;> simp only [Signal.result, reduceCtorEq, Option.some.injEq] at resultIs post <;>
      subst resultIs
    · obtain ⟨t, rfl, valOk⟩ := post; cases tyIs t rfl;
      exact (valOk (localTyOk_of_noRef noRef)).fits noRef
    · exact post
  · obtain ⟨_, -, noRef, -⟩ := targets.get found
    exact
      (storeOut.cells k t v
            (by
              rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp found).1]; exact found)
            (by simpa using cell)).fits
        noRef

end Millipede.TypeSound

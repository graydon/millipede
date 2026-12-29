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
@[expose]
public def targetTys : List Ty → List Val → List Ty
  | .ref _ t :: tys, _ :: vs => t :: targetTys tys vs
  | .slice _ elem :: tys, .agg elems :: vs => .arr elem elems.length :: targetTys tys vs
  | _ :: tys, _ :: vs => targetTys tys vs
  | _, _ => []

/-- Unfolding equation of `targetTys` on a reference parameter. -/
private theorem targetTys_ref {ex : Bool} {t : Ty} {tys : List Ty} {v : Val} {vs : List Val} :
    targetTys (.ref ex t :: tys) (v :: vs) = t :: targetTys tys vs :=
  rfl

/-- Unfolding equation of `targetTys` on a slice parameter. -/
private theorem targetTys_slice {ex : Bool} {e : Ty} {tys : List Ty} {elems : List Val}
    {vs : List Val} :
    targetTys (.slice ex e :: tys) (.agg elems :: vs) = .arr e elems.length :: targetTys tys vs :=
  rfl

/-- Shifting an index lookup in `targetTys` past one prepended target type. -/
private theorem targetTys_cons_shift {t0 : Ty} {ts tys : List Ty} {bound : Nat}
    (found : ∀ k t, (t0 :: ts)[k]? = some t → tys[bound + k]? = some t) (k : Nat) (t : Ty) :
    ts[k]? = some t → tys[(bound + 1) + k]? = some t := fun got => by
  simpa [Nat.add_assoc, Nat.add_comm 1] using found (k + 1) t (by simpa using got)

/-- The cells a call starts its callee with are of their types: each target cell fits its type,
which holds no reference, and each parameter is of its type in any frame whose types hold the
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
              Each (ValOk ⟨tys, bound, width⟩) params entry.params
  | [], [], _, entry, _, _, made => by
    simp only [entryCells, Option.some.injEq] at made
    subst made
    exact ⟨by simp [targetTys, Each], fun _ _ _ _h => by simp [Each]⟩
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
      have lt0 : next < bound := by
        simp only [List.length_cons] at le
        omega
      have leRest : next + 1 + (targetTys params passed).length ≤ bound := by
        simp only [List.length_cons] at le
        omega
      exact
        ⟨.of_refOk ⟨noRef, ⟨lt0, target, found 0 target rfl, by simp [Ty.select]⟩⟩,
          params' tys bound (targetTys_cons_shift found) leRest⟩
    | slice exclusive elem =>
      obtain ⟨elems, hVal, hSlice⟩ := each.1
      subst hVal
      obtain ⟨short, fits⟩ := hSlice
      simp only [entryCells, Option.map_eq_some_iff] at made
      obtain ⟨later, laterIs, rfl⟩ := made
      have noRef : Lower.Ty.holdsRef elem = false := by simpa [paramTyOk] using tyOk
      obtain ⟨targets, params'⟩ := entry_ok each.2 restOk laterIs
      refine
        ⟨⟨⟨by simpa [Lower.Ty.holdsRef] using noRef, fits⟩, targets⟩, fun tys bound found le => ?_⟩
      rw [targetTys_slice] at found le
      have lt0 : next < bound := by
        simp only [List.length_cons] at le
        omega
      have leRest : next + 1 + (targetTys params passed).length ≤ bound := by
        simp only [List.length_cons] at le
        omega
      exact
        ⟨.of_refOk
            ⟨noRef, short, elems.length, by simp, ⟨lt0, _, found 0 _ rfl, by simp [Ty.select]⟩⟩,
          params' tys bound (targetTys_cons_shift found) leRest⟩
    | _ =>
      simp only [entryCells, Option.map_eq_some_iff] at made
      obtain ⟨later, laterIs, rfl⟩ := made
      obtain ⟨targets, params'⟩ := entry_ok each.2 restOk laterIs
      exact
        ⟨targets, fun tys bound found le =>
          ⟨.of_fits (by simpa [paramTyOk] using tyOk) each.1, params' tys bound found le⟩⟩
  | [], _ :: _, _, _, each, _, _ | _ :: _, [], _, _, each, _, _ => each.elim

/-- Inputs for one by-reference parameter step of `finals_fit`. This is data. -/
private structure FinalsByRefSite where
  /-- the target word width -/
  width : Width
  /-- the store at function exit -/
  st : State
  /-- the head parameter type -/
  ty : Ty
  /-- the head passed argument value -/
  val : Val
  /-- the remaining parameter types -/
  params : List Ty
  /-- the remaining passed argument values -/
  passed : List Val
  /-- the cell level of this target cell -/
  next : Nat
  /-- the final values read back -/
  finals : List Val
  /-- the target cell type for the head parameter -/
  targetTy : Ty
  /-- whether the head parameter is exclusive -/
  exclusive : Bool

/-- Evidence for one by-reference parameter step of `finals_fit`. This is proof-only evidence. -/
private structure FinalsByRefPremises (s : FinalsByRefSite) : Prop where
  /-- `s.ty.isExclusive` equals `s.exclusive` -/
  eqEx : s.ty.isExclusive = s.exclusive
  /-- `s.ty` is passed by reference -/
  eqRef : s.ty.isByRef = true
  /-- the first target type equals `s.targetTy` -/
  headTy : (targetTys (s.ty :: s.params) (s.val :: s.passed))[0]? = some s.targetTy
  /-- every target cell from `s.next` on fits its target type -/
  fit :
    ∀ k t w,
      (targetTys (s.ty :: s.params) (s.val :: s.passed))[k]? = some t →
        s.st.cellAt (s.next + k) = some w → Fits t w s.width
  /-- reading finals for the remaining parameters yields `FinalsFit` -/
  later :
    ∀ fs, finalValues s.st s.params (s.next + 1) = some fs → FinalsFit s.params s.passed fs s.width
  /-- `finalValues` succeeds on the head and tail with `s.finals` -/
  read :
    (if s.ty.isByRef then
        if s.ty.isExclusive then
          match s.st.cellAt s.next, finalValues s.st s.params (s.next + 1) with
          | some w, some fs => some (w :: fs)
          | _, _ => none
        else finalValues s.st s.params (s.next + 1)
      else finalValues s.st s.params s.next) =
      some s.finals
  /-- a fitting target cell value yields `FinalFits` for the head parameter -/
  mkHead : ∀ w, Fits s.targetTy w s.width → FinalFits s.ty s.val w s.width

/-- `FinalsByRefPremises` implies `FinalsFit` for a by-reference head parameter. -/
private theorem finals_fit_byRef {s : FinalsByRefSite} (pre : FinalsByRefPremises s) :
    FinalsFit (s.ty :: s.params) (s.val :: s.passed) s.finals s.width := by
  have read := pre.read
  simp only [pre.eqEx, pre.eqRef, ↓reduceIte] at read
  cases hex : s.exclusive
  · simp only [hex, Bool.false_eq_true, ↓reduceIte] at read
    have hlat := pre.later s.finals read
    simp only [FinalsFit, pre.eqEx, hex, Bool.false_eq_true, ↓reduceIte]
    exact hlat
  · simp only [hex, ↓reduceIte] at read
    split at read
    · simp only [FinalsFit, pre.eqEx, hex, ↓reduceIte]
      exact
        ⟨_, _, Option.some.inj read.symm, pre.mkHead _ (pre.fit 0 s.targetTy _ pre.headTy ‹_›),
          pre.later _ ‹_›⟩
    · cases read

/-- The final values of the target cells, read back after the body, fit the exclusive parameters
when the target cells from level `next` fit their types. -/
private theorem finals_fit {width : Width} {st : State} :
    ∀ {params : List Ty} {passed : List Val} {next : Nat} {finals : List Val},
      Each (PassedFits · · width) params passed →
        (∀ k t v,
          (targetTys params passed)[k]? = some t → st.cellAt (next + k) = some v → Fits t v width) →
        finalValues st params next = some finals → FinalsFit params passed finals width
  | [], [], _, finals, _, _, read => by
    simp only [finalValues, Option.some.injEq] at read
    subst read
    rfl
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
    | ref exclusive
      target =>
      have headRef :
        (targetTys (.ref exclusive target :: params) (v :: passed))[0]? = some target := by
        rw [targetTys_ref]
        rfl
      have laterRef :
        ∀ fs, finalValues st params (next + 1) = some fs → FinalsFit params passed fs width :=
        fun fs =>
        later 1 fs fun k t got => by
          rw [targetTys_ref]
          simpa using got
      exact
        finals_fit_byRef (s :=
          ⟨width, st, .ref exclusive target, v, params, passed, next, finals, target, exclusive⟩)
          ⟨rfl, rfl, headRef, fit, laterRef, read, fun _ hw => hw⟩
    | slice exclusive
      elem =>
      have hslice : PassedFits (.slice exclusive elem) v width := each.1
      obtain ⟨elems, rfl, -⟩ := hslice
      have headSlice :
        (targetTys (.slice exclusive elem :: params) (.agg elems :: passed))[0]? =
          some (.arr elem elems.length) := by
        rw [targetTys_slice]
        rfl
      have laterSlice :
        ∀ fs, finalValues st params (next + 1) = some fs → FinalsFit params passed fs width :=
        fun fs =>
        later 1 fs fun k t got => by
          rw [targetTys_slice]
          simpa using got
      exact
        finals_fit_byRef (s :=
          ⟨width, st, .slice exclusive elem, .agg elems, params, passed, next, finals,
            .arr elem elems.length, exclusive⟩)
          ⟨rfl, rfl, headSlice, fit, laterSlice, read, fun _ hw => ⟨elems, rfl, hw⟩⟩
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

/-- Looking up at index `k` in `Each` produces the corresponding value and relation. -/
public theorem Each.get {rel : Ty → Val → Prop} :
    ∀ {tys : List Ty} {vs : List Val} {k : Nat} {t : Ty},
      Each rel tys vs → tys[k]? = some t → ∃ v, vs[k]? = some v ∧ rel t v
  | _ :: _, _ :: _, 0, _, each, found => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at found
    subst found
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
    | ( obtain ⟨_, -, rest⟩ := fits
        exact rest.2.refFree)

/-- A predicate implied by `rel` holds for every value in `Each rel`. -/
public theorem Each.mem {rel : Ty → Val → Prop} {p : Val → Prop} (each_ : ∀ ty v, rel ty v → p v) :
    ∀ {tys : List Ty} {vs : List Val}, Each rel tys vs → ∀ v ∈ vs, p v
  | [], [], _ => by simp
  | _ :: _, _ :: _, each => by
    simp only [List.mem_cons, forall_eq_or_imp]
    exact ⟨each_ _ _ each.1, Each.mem each_ each.2⟩
  | [], _ :: _, each | _ :: _, [], each => each.elim

/-- The checker's state at a function's body. -/
@[expose]
public def entryCheck (f : Fn) (width : Width := .w64) : Check.Ctx :=
  ⟨width, f.sig.params.reverse.map (fun ty => ⟨ty, .param⟩), f.sig.result, false, callSites f.body⟩

/-- What `Check.fn` guarantees about a function's signature and body. This is proof-only evidence. -/
public structure CheckedFn (width : Width) (f : Fn) (tyB : Option Ty) : Prop where
  /-- every parameter type is valid for a function signature -/
  paramsOk : ∀ ty ∈ f.sig.params, paramTyOk ty = true
  /-- the function's result type holds no reference -/
  resultNoRef : Lower.Ty.holdsRef f.sig.result = false
  /-- the body type-checks to `tyB` in `entryCheck f width` -/
  bodyTyped : Check.typeOf (entryCheck f width) f.body = .ok tyB
  /-- any normal body type equals `f.sig.result` -/
  resultEq : ∀ t, tyB = some t → t = f.sig.result

/-- What the checks of a function's types say: its parameter types hold references only as
`Check.fn` allows, its result type holds none, and its body has the result type, if any. -/
public theorem checked_fn {width : Width} {f : Fn}
    (checked : Check.fn width (callSites f.body) f = .ok ()) : ∃ tyB, CheckedFn width f tyB := by
  unfold Check.fn at checked
  split at checked
  · cases checked
  · obtain ⟨paramsOk, resultNoRef⟩ := Borrow.NoAlias.ofSig_ok ‹_›
    dsimp only at checked
    split at checked
    · cases checked
    · exact ⟨none, ⟨paramsOk, resultNoRef, ‹_›, by simp⟩⟩
    · split at checked
      · refine ⟨some _, ⟨paramsOk, resultNoRef, ‹_›, fun _ h' => ?_⟩⟩
        cases h'
        simpa using ‹(_ == f.sig.result) = true›
      · cases checked

/-- Entry arguments, world, and initial cell layout for calling a function. This is data. -/
public structure FnEntry where
  /-- the values passed for the function's parameters -/
  passed : List Val
  /-- the world at function entry -/
  world : World
  /-- the allocated entry cells -/
  entry : EntryCells

/-- Entry store and `Run` facts established when entering a checked function's body. This is
proof-only evidence. -/
public structure FnEntryReady (ctx : Ctx) (f : Fn) (e : FnEntry) (tyB : Option Ty) : Prop where
  /-- each target cell holds a reference-free value fitting its target type -/
  targets :
    Each (fun t v => Lower.Ty.holdsRef t = false ∧ Fits t v ctx.width)
      (targetTys f.sig.params e.passed) e.entry.targets
  /-- the function body checks to `tyB` -/
  bodyTyped : Check.typeOf (entryCheck f ctx.width) f.body = .ok tyB
  /-- any normal body type equals `f.sig.result` -/
  resultEq : ∀ t, tyB = some t → t = f.sig.result
  /-- the result type holds no reference -/
  resultNoRef : Lower.Ty.holdsRef f.sig.result = false
  /-- the body satisfies `Run` from the initial store -/
  bodyRun :
    Run ctx ⟨entryCheck f ctx.width, targetTys f.sig.params e.passed ++ f.sig.params⟩ f.body
      { cells := e.entry.params.reverse ++ e.entry.targets.reverse, world := e.world, steps := 0 }

/-- What a checked function starts from: its entry store, target cells, and run facts. -/
public theorem fn_entry_run {ctx : Ctx} {f : Fn} {e : FnEntry} (premises : FnPremises ctx f)
    (passedFit : Each (PassedFits · · ctx.width) f.sig.params e.passed)
    (entryIs : entryCells f.sig.params e.passed 0 = some e.entry) :
    ∃ tyB, FnEntryReady ctx f e tyB := by
  have free := passedFit.mem fun _ _ fits => fits.refFree
  obtain ⟨tyB, chk⟩ := checked_fn premises.checked
  obtain ⟨targets, paramsOk⟩ := entry_ok passedFit chk.paramsOk entryIs
  let tys := targetTys f.sig.params e.passed ++ f.sig.params
  have len := (Borrow.NoAlias.entrySpec free entryIs).len
  have store :
    StoreOk ⟨tys, ctx.width⟩
      { cells := e.entry.params.reverse ++ e.entry.targets.reverse, world := e.world,
        steps := 0 } := by
    refine ⟨by simp [tys, len, targets.length, Nat.add_comm], fun level t v found got => ?_⟩
    rw [Borrow.NoAlias.start_cellAt] at got
    by_cases below : level < e.entry.targets.length
    · rw [List.getElem?_append_left below] at got
      have belowTgt : level < (targetTys f.sig.params e.passed).length := by
        rw [← targets.length]
        exact below
      rw [List.getElem?_append_left belowTgt] at found
      obtain ⟨_, got', noRefFits⟩ := targets.get found
      rw [got] at got'
      cases got'
      exact .of_fits noRefFits.1 noRefFits.2
    · rw [List.getElem?_append_right (by omega)] at got
      have geTgt : (targetTys f.sig.params e.passed).length ≤ level := by
        rw [← targets.length]
        omega
      rw [List.getElem?_append_right geTgt] at found
      have leLevel : 0 + (targetTys f.sig.params e.passed).length ≤ level := by
        rw [← targets.length]
        omega
      have pEach :=
        paramsOk tys level
          (fun k t got => by
            rw [Nat.zero_add, List.getElem?_append_left (List.getElem?_eq_some_iff.mp got).1]
            exact got)
          leLevel
      obtain ⟨_, got', ok⟩ := pEach.get found
      rw [← targets.length, got] at got'
      cases got'
      exact ok
  have ok :
    Scope.Ok ⟨entryCheck f ctx.width, tys⟩
      { cells := e.entry.params.reverse ++ e.entry.targets.reverse, world := e.world,
        steps := 0 } :=
    ⟨⟨targetTys f.sig.params e.passed, by simp [tys, entryCheck, Function.comp_def]⟩, store⟩
  refine
    ⟨tyB,
      ⟨targets, chk.bodyTyped, chk.resultEq, chk.resultNoRef,
        ⟨rfl, ok, chk.resultNoRef, fun visit member =>
          Borrow.NoAlias.valueNoEscape ctx (callSites f.body) f e.passed e.world
            ⟨premises.checked, premises.borrowed, free, premises.calleesRefFree⟩ visit
            (by simp [Borrow.NoAlias.fnVisits, entryIs, member]),
          premises.calls⟩⟩⟩

/-- A checked function gives back what fits its signature when it is passed what fits it and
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
  obtain ⟨tyB, ready⟩ := fn_entry_run (e := ⟨passed, world, entry⟩) premises passedFit entryIs
  obtain ⟨storeOut, post⟩ := exp_ok ctx f.body _ _ tyB out ready.bodyRun ready.bodyTyped evalBody
  refine ⟨?_, finals_fit passedFit (fun k t v found cell => ?_) finalsIs⟩
  · rcases out with ⟨signal, st⟩
    cases signal <;> simp only [Signal.result, reduceCtorEq, Option.some.injEq] at resultIs post <;>
      subst resultIs
    · obtain ⟨t, rfl, valOk⟩ := post
      cases ready.resultEq t rfl
      exact (valOk (localTyOk_of_noRef ready.resultNoRef)).fits ready.resultNoRef
    · exact post
  · obtain ⟨_, -, noRefFits⟩ := ready.targets.get found
    have foundApp : (targetTys f.sig.params passed ++ f.sig.params)[k]? = some t := by
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp found).1]
      exact found
    exact (storeOut.cells k t v foundApp (by simpa using cell)).fits noRefFits.1

end Millipede.TypeSound

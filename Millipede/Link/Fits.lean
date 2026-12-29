module

public import Millipede.Link.CanonicalRealise
public import Millipede.Compile.TypeSoundFn

/-!
# What fits a signature is representable

A call's input that represents its arguments passes what fits the signature, `argsView_fits`, and
final values and a result that fit the signature encode at the sizes of the call's spans and
result class, because an encoding takes its type's size. So a meaning that gives back what fits
its signature, `TypeSound.MeaningFits`, gives representable results, `MeaningFits.representable`.
-/

namespace Millipede.Link

open Millipede.Lower
open Millipede.TypeSound (Each PassedFits FinalsFit FinalFits MeaningFits Fits)

/-- Inputs of a value-passed parameter for `paramView_plain`. This is data. -/
private structure PlainParam where
  /-- parameter class -/
  cls : ParamClass
  /-- parameter type -/
  ty : Core.Ty
  /-- Core argument value -/
  v : Core.Val
  /-- argument words -/
  words : List Nat

/-- A parameter passed by value that its words represent fits its type and passes no span. -/
private theorem paramView_plain {width : Core.Width} {mem : Memory} (p : PlainParam)
    (plain : p.ty.isByRef = false) (unit : p.cls = .none → p.ty = .unit)
    (represents : (paramView width mem p.cls p.ty p.v p.words).represents = true) :
    Fits p.ty p.v width ∧ (paramView width mem p.cls p.ty p.v p.words).span = none := by
  unfold paramView at represents ⊢
  split at represents
  · rename_i hCls _
    have hTy : p.ty = .unit := unit hCls
    simp only [beq_iff_eq] at represents
    rw [hTy, represents]
    exact ⟨rfl, rfl⟩
  · split at represents <;> simp_all [Fits]
  · split at represents <;> simp_all [Fits]
  · rename_i hTy _
    simp [hTy, Core.Ty.isByRef] at plain
  · rename_i hTy _
    simp [hTy, Core.Ty.isByRef] at plain
  · simp at represents

/-- A parameter with class `ParamClass.none` has type `Core.Ty.unit`. -/
private theorem paramClass_ofTy_none {width : Core.Width} {index : Nat} {ty : Core.Ty}
    (h : ParamClass.ofTy width index ty = .ok .none) : ty = .unit := by
  unfold ParamClass.ofTy at h
  dsimp only at h
  split at h
  · rfl
  all_goals (repeat' split at h)
  all_goals cases h

/-- Tail state and induction hypothesis for `argsView_fits` step lemmas. This is a mix of data
and proofs. -/
private structure ArgsFitsStep (width : Core.Width) (mem : Memory) (headTy : Core.Ty) where
  /-- parameter index of the head -/
  index : Nat
  /-- class assigned to the head parameter -/
  cls : ParamClass
  /-- classes assigned to the tail parameters -/
  classes' : List ParamClass
  /-- tail parameter types -/
  tys : List Core.Ty
  /-- head Core value -/
  v : Core.Val
  /-- tail Core values -/
  vals : List Core.Val
  /-- argument words starting at the head -/
  words : List Nat
  /-- `ParamClass.ofTy` gives `cls` for the head parameter -/
  classOk : ParamClass.ofTy width index headTy = .ok cls
  /-- the head parameter's view represents `v` -/
  here : (paramView width mem cls headTy v (words.take cls.wordCount)).represents = true
  /-- tail values fit their parameter types -/
  restFit : Each (PassedFits · · width) tys vals
  /-- tail finals encode at their spans -/
  restWrites :
    ∀ finals extra,
      FinalsFit tys vals finals width →
        ∃ writes,
          finalWrites width tys
                ((argsView width mem classes' tys vals (words.drop cls.wordCount)).spans ++ extra)
                finals =
              some writes ∧
            ∀ write ∈ writes, write.bytes.length = write.span.len

/-- Inductive step of `argsView_fits` for a reference parameter. -/
private theorem argsView_fits_ref {width : Core.Width} {mem : Memory} {exclusive : Bool}
    {target : Core.Ty} (s : ArgsFitsStep width mem (.ref exclusive target)) :
    Each (PassedFits · · width) (.ref exclusive target :: s.tys) (s.v :: s.vals) ∧
      ∀ finals extra,
        FinalsFit (.ref exclusive target :: s.tys) (s.v :: s.vals) finals width →
          ∃ writes,
            finalWrites width (.ref exclusive target :: s.tys)
                  (((paramView width mem s.cls (.ref exclusive target) s.v
                          (s.words.take s.cls.wordCount)).span.toList ++
                      (argsView width mem s.classes' s.tys s.vals
                          (s.words.drop s.cls.wordCount)).spans) ++
                    extra)
                  finals =
                some writes ∧
              ∀ write ∈ writes, write.bytes.length = write.span.len := by
  have lengthOf :
    ∀ {t : Core.Ty} {x : Core.Val} {bytes : List UInt8},
      t.encode width x = some bytes → bytes.length = t.size width :=
    fun enc => (Core.Ty.encode_roundTrip width _ _ _ enc).1
  have hCls : s.cls = .ref := by
    have classOk := s.classOk
    cases h : Ty.holdsRef target <;> simp [ParamClass.ofTy, h] at classOk
    exact classOk.symm
  have here := s.here
  have restWrites := s.restWrites
  cases hWords : s.words with
  | nil => simp [hCls, hWords, paramView, ParamClass.wordCount] at here
  | cons addr
    words' =>
    simp only [hCls, hWords, paramView, ParamClass.wordCount, List.take_succ_cons, List.take_zero,
      List.drop_succ_cons, List.drop_zero] at here restWrites ⊢
    cases enc : target.encode width s.v with
    | none => simp [enc] at here
    | some
      bytes =>
      simp only [enc, Option.toList_some, List.cons_append, List.nil_append] at here ⊢
      refine ⟨⟨by simp [PassedFits, Fits, enc], s.restFit⟩, fun finals extra fit => ?_⟩
      cases exclusive
      · simpa [finalWrites] using restWrites finals extra fit
      · obtain ⟨final, finals', hFit⟩ := fit
        obtain ⟨rfl, fits, fitTail⟩ := hFit
        obtain ⟨bytes', enc'⟩ := Option.isSome_iff_exists.mp fits
        obtain ⟨writes, made, lengths⟩ := restWrites finals' extra fitTail
        exact
          ⟨⟨⟨addr, bytes.length, true⟩, bytes'⟩ :: writes, by
            simp [finalWrites, enc', made, bind, Option.bind, pure],
            List.forall_mem_cons.mpr ⟨by simp [lengthOf enc', lengthOf enc], lengths⟩⟩

/-- Inductive step of `argsView_fits` for a slice parameter. -/
private theorem argsView_fits_slice {width : Core.Width} {mem : Memory} {exclusive : Bool}
    {elem : Core.Ty} (s : ArgsFitsStep width mem (.slice exclusive elem))
    (small : ∀ word ∈ s.words, word < 2 ^ width.bits) :
    Each (PassedFits · · width) (.slice exclusive elem :: s.tys) (s.v :: s.vals) ∧
      ∀ finals extra,
        FinalsFit (.slice exclusive elem :: s.tys) (s.v :: s.vals) finals width →
          ∃ writes,
            finalWrites width (.slice exclusive elem :: s.tys)
                  (((paramView width mem s.cls (.slice exclusive elem) s.v
                          (s.words.take s.cls.wordCount)).span.toList ++
                      (argsView width mem s.classes' s.tys s.vals
                          (s.words.drop s.cls.wordCount)).spans) ++
                    extra)
                  finals =
                some writes ∧
              ∀ write ∈ writes, write.bytes.length = write.span.len := by
  have lengthOf :
    ∀ {t : Core.Ty} {x : Core.Val} {bytes : List UInt8},
      t.encode width x = some bytes → bytes.length = t.size width :=
    fun enc => (Core.Ty.encode_roundTrip width _ _ _ enc).1
  have hCls : s.cls = .slice := by
    have classOk := s.classOk
    cases h : Ty.holdsRef elem <;> simp [ParamClass.ofTy, h] at classOk
    exact classOk.symm
  have here := s.here
  have restWrites := s.restWrites
  cases hWords : s.words with
  | nil => simp [hCls, hWords, paramView, ParamClass.wordCount] at here
  | cons addr tail =>
    cases tail with
    | nil => simp [hCls, hWords, paramView, ParamClass.wordCount] at here
    | cons len
      words' =>
      simp only [hCls, hWords, paramView, ParamClass.wordCount, List.take_succ_cons, List.take_zero,
        List.drop_succ_cons, List.drop_zero] at here restWrites ⊢
      cases hV : s.v with
      | agg elems =>
        simp only [hV] at here ⊢
        cases enc : (Core.Ty.arr elem elems.length).encode width (.agg elems) with
        | none => simp [enc] at here
        | some bytes =>
          simp only [enc, Bool.and_eq_true, beq_iff_eq] at here
          obtain ⟨⟨rfl, -⟩, -⟩ := here
          have lenSmall : elems.length < 2 ^ width.bits := small _ (by simp [hWords])
          simp only [Option.toList_some, List.cons_append, List.nil_append]
          refine
            ⟨⟨⟨elems, rfl, lenSmall, by simp [Fits, enc]⟩, s.restFit⟩, fun finals extra fit => ?_⟩
          cases exclusive
          · simpa [finalWrites] using restWrites finals extra fit
          · obtain ⟨final, finals', hFit⟩ := fit
            obtain ⟨rfl, finalInfo, fitTail⟩ := hFit
            obtain ⟨_, same, fits⟩ := finalInfo
            cases same
            obtain ⟨bytes', enc'⟩ := Option.isSome_iff_exists.mp fits
            obtain ⟨elems', hArr⟩ := TypeSound.fits_arr.mp fits
            have length := hArr.lengthEq
            have hval := hArr.valEq
            subst hval
            obtain ⟨writes, made, lengths⟩ := restWrites finals' extra fitTail
            exact
              ⟨⟨⟨addr, bytes.length, true⟩, bytes'⟩ :: writes, by
                simp [finalWrites, length, enc', made, bind, Option.bind, pure],
                List.forall_mem_cons.mpr ⟨by simp [lengthOf enc', lengthOf enc], lengths⟩⟩
      | _ => simp [hV] at here

/-- The arguments an input represents fit the parameters, and final values that fit the
exclusive parameters encode at the sizes of the spans the input passes for them. -/
theorem argsView_fits {width : Core.Width} {mem : Memory} :
    ∀ {index : Nat} {classes : List ParamClass} {tys : List Core.Ty} {vals : List Core.Val}
      {words : List Nat},
      paramClasses width index tys = .ok classes →
        (∀ word ∈ words, word < 2 ^ width.bits) →
        (argsView width mem classes tys vals words).represents = true →
        Each (PassedFits · · width) tys vals ∧
          ∀ finals extra,
            FinalsFit tys vals finals width →
              ∃ writes,
                finalWrites width tys ((argsView width mem classes tys vals words).spans ++ extra)
                      finals =
                    some writes ∧
                  ∀ write ∈ writes, write.bytes.length = write.span.len := by
  intro index classes tys vals words made small represents
  induction tys generalizing index classes vals words with
  | nil =>
    cases vals <;> cases words <;>
      simp only [paramClasses, Except.ok.injEq, argsView, Bool.false_eq_true] at made represents
    subst made
    refine ⟨trivial, fun finals extra fit => ?_⟩
    cases fit
    exact ⟨[], by simp [finalWrites], by simp⟩
  | cons ty tys ih =>
    obtain ⟨cls, classes', consOk⟩ := paramClasses_cons made
    have classOk := consOk.headOk
    have restOk := consOk.tailOk
    have hEq := consOk.eq
    subst hEq
    rcases vals with _ | ⟨v, vals⟩
    · simp [argsView] at represents
    simp only [argsView, Bool.and_eq_true] at represents ⊢
    obtain ⟨here, rest⟩ := represents
    obtain ⟨restFit, restWrites⟩ :=
      ih restOk (fun word member => small word (List.mem_of_mem_drop member)) rest
    cases ty
    case ref exclusive target =>
      exact
        argsView_fits_ref
          ⟨index, cls, classes', tys, v, vals, words, classOk, here, restFit, restWrites⟩
    case slice exclusive elem =>
      exact
        argsView_fits_slice
          ⟨index, cls, classes', tys, v, vals, words, classOk, here, restFit, restWrites⟩ small
    all_goals
      obtain ⟨fits, noSpan⟩ :=
        paramView_plain ⟨cls, _, v, words.take cls.wordCount⟩ rfl
          (fun isNone =>
            paramClass_ofTy_none
              (by
                rw [← isNone]
                exact classOk))
          here
      simp only [noSpan, Option.toList_none, List.nil_append]
      refine ⟨⟨fits, restFit⟩, fun finals extra fit => ?_⟩
      simpa [finalWrites] using restWrites finals extra fit

/-- **What fits a signature is representable.** A meaning that gives back what fits its signature
when passed what fits it gives representable results: the input of a well-formed call passes what
fits, by `argsView_fits`, and what the meaning gives back encodes at the sizes of the call's spans
and result class. -/
public theorem _root_.Millipede.TypeSound.MeaningFits.representable (width : Core.Width := .w64)
    {sig : Core.Sig} {meaning : Core.FnMeaning} (fits : MeaningFits sig meaning width) :
    MeaningRepresentable sig meaning width := by
  intro call same ok world r called
  subst same
  obtain ⟨-, argsRep, -⟩ := CallSite.view_facts ok.represents
  obtain ⟨classes, resultClass⟩ := Convention.ofSig_ok ok.conv
  have small : ∀ word ∈ paramWords call.conv call.words, word < 2 ^ width.bits := by
    unfold paramWords
    split <;> intro word member
    · exact ok.words word (List.mem_of_mem_drop member)
    · exact ok.words word member
  obtain ⟨passedFit, finalsOk⟩ := argsView_fits classes small argsRep
  obtain ⟨resultFits, finalsFit⟩ := fits call.vals world r passedFit called
  refine ⟨?_, ?_⟩
  · rw [CallSite.view_spans call width]
    exact finalsOk r.finals _ finalsFit
  -- the result encodes, at the size its class asks
  obtain ⟨bytes, enc⟩ := Option.isSome_iff_exists.mp resultFits
  have len := (Core.Ty.encode_roundTrip width _ _ _ enc).1
  generalize hTy : call.sig.result = resTy at resultClass len enc resultFits
  generalize hRc : call.conv.result = rc at resultClass ⊢
  unfold ResultClass.ofTy at resultClass
  dsimp only at resultClass
  split at resultClass
  · cases resultClass
  split at resultClass
  · cases resultClass
    obtain rfl : bytes = [] := List.eq_nil_of_length_eq_zero len
    exact enc
  · split at resultClass
    · cases resultClass
      obtain rfl : bytes = [] := List.eq_nil_of_length_eq_zero (by omega)
      exact enc
    · split at resultClass
      · cases resultClass
        exact resultFits
      · split at resultClass <;> cases resultClass
        · exact resultFits
        · exact ⟨bytes, enc, len⟩

/-- A meaning that gives fewer results than one that gives back what fits its signature, from
arguments without references, gives back what fits it too. -/
public theorem _root_.Millipede.TypeSound.MeaningFits.mono {width : Core.Width} {sig : Core.Sig}
    {smaller larger : Core.FnMeaning}
    (sub :
      ∀ vals world r,
        (∀ v ∈ vals, Borrow.NoAlias.refFree v = true) →
          smaller vals world = some r → larger vals world = some r)
    (fits : MeaningFits sig larger width) : MeaningFits sig smaller width :=
  fun passed world r each called =>
  fits passed world r each (sub _ _ _ (each.mem fun _ _ fit => fit.refFree) called)

end Millipede.Link

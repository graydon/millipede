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

@[expose] public section

namespace Millipede.Link

open Millipede.Lower
open Millipede.TypeSound (Each PassedFits FinalsFit FinalFits MeaningFits Fits)

/-- A parameter passed by value that its words represent fits its type and passes no span. -/
theorem paramView_plain {mem : Memory} {cls : ParamClass} {ty : Core.Ty} {v : Core.Val}
    {words : List Nat} (plain : ty.isByRef = false) (unit : cls = .none → ty = .unit)
    (represents : (paramView .w64 mem cls ty v words).represents = true) :
    Fits ty v ∧ (paramView .w64 mem cls ty v words).span = none := by
  unfold paramView at represents ⊢
  split at represents
  · obtain rfl := unit rfl
    simp only [beq_iff_eq] at represents; subst represents
    exact ⟨rfl, rfl⟩
  all_goals first
    | (simp [Core.Ty.isByRef] at plain; done)
    | (split at represents <;> simp_all [Fits]; done)
    | simp at represents

/-- The arguments an input represents fit the parameters, and final values that fit the
exclusive parameters encode at the sizes of the spans the input passes for them. -/
theorem argsView_fits {mem : Memory} : ∀ {index : Nat} {classes : List ParamClass}
    {tys : List Core.Ty} {vals : List Core.Val} {words : List Nat},
    paramClasses .w64 index tys = .ok classes → (∀ word ∈ words, word < 2 ^ 64) →
    (argsView .w64 mem classes tys vals words).represents = true →
    Each PassedFits tys vals ∧ ∀ finals extra, FinalsFit tys vals finals →
      ∃ writes, finalWrites .w64 tys ((argsView .w64 mem classes tys vals words).spans ++ extra)
        finals = some writes ∧ ∀ write ∈ writes, write.bytes.length = write.span.len
  | _, [], [], [], [], _, _, _ => ⟨trivial, fun finals extra fit => by
      cases fit; exact ⟨[], by simp [finalWrites], by simp⟩⟩
  | index, cls :: classes, ty :: tys, v :: vals, words, made, small, represents => by
    simp only [paramClasses, bind, Except.bind] at made
    split at made <;> try cases made
    rename_i cls' classOk
    split at made <;> cases made
    rename_i classes' restOk
    simp only [argsView, Bool.and_eq_true] at represents ⊢
    obtain ⟨here, rest⟩ := represents
    obtain ⟨restFit, restWrites⟩ := argsView_fits restOk
      (fun word member => small word (List.mem_of_mem_drop member)) rest
    have lengthOf : ∀ {t : Core.Ty} {x : Core.Val} {bytes : List UInt8},
        t.encode .w64 x = some bytes → bytes.length = t.size .w64 :=
      fun enc => (Core.Ty.encode_roundTrip .w64 _ _ _ enc).1
    cases ty
    case ref exclusive target =>
      obtain rfl : cls = .ref := by
        cases h : Ty.holdsRef target <;> simp [ParamClass.ofTy, h] at classOk
        exact classOk.symm
      rcases words with _ | ⟨addr, words'⟩
      · simp [paramView, ParamClass.wordCount] at here
      simp only [paramView, ParamClass.wordCount, List.take_succ_cons, List.take_zero,
        List.drop_succ_cons, List.drop_zero] at here restWrites ⊢
      cases enc : target.encode .w64 v with
      | none => simp [enc] at here
      | some bytes =>
      simp only [enc, Option.toList_some, List.cons_append] at here ⊢
      refine ⟨⟨by simp [PassedFits, Fits, enc], restFit⟩, fun finals extra fit => ?_⟩
      cases exclusive
      · simpa [finalWrites] using restWrites finals extra fit
      · obtain ⟨final, finals', rfl, fits, fit⟩ : ∃ final rest, finals = final :: rest ∧
            Fits target final ∧ FinalsFit tys vals rest := fit
        obtain ⟨bytes', enc'⟩ := Option.isSome_iff_exists.mp fits
        obtain ⟨writes, made, lengths⟩ := restWrites finals' extra fit
        refine ⟨⟨⟨addr, bytes.length, true⟩, bytes'⟩ :: writes,
          by simp [finalWrites, enc', made, bind, Option.bind, pure], ?_⟩
        simp only [List.mem_cons, forall_eq_or_imp]
        exact ⟨by simp [lengthOf enc', lengthOf enc], lengths⟩
    case slice exclusive elem =>
      obtain rfl : cls = .slice := by
        cases h : Ty.holdsRef elem <;> simp [ParamClass.ofTy, h] at classOk
        exact classOk.symm
      rcases words with _ | ⟨addr, _ | ⟨len, words'⟩⟩
      · simp [paramView, ParamClass.wordCount] at here
      · simp [paramView, ParamClass.wordCount] at here
      simp only [paramView, ParamClass.wordCount, List.take_succ_cons, List.take_zero,
        List.drop_succ_cons, List.drop_zero] at here restWrites ⊢
      rcases v with _ | _ | elems | _ | _ | _ <;> simp at here
      cases enc : (Core.Ty.arr elem elems.length).encode .w64 (.agg elems) with
      | none => simp [enc] at here
      | some bytes =>
      simp only [enc, Bool.and_eq_true, beq_iff_eq] at here
      obtain ⟨⟨rfl, -⟩, -⟩ := here
      have lenSmall : elems.length < 2 ^ 64 := small _ (by simp)
      simp only [enc, Option.toList_some, List.cons_append]
      refine ⟨⟨⟨elems, rfl, lenSmall, by simp [Fits, enc]⟩, restFit⟩, fun finals extra fit => ?_⟩
      cases exclusive
      · simpa [finalWrites] using restWrites finals extra fit
      · obtain ⟨final, finals', rfl, ⟨_, same, fits⟩, fit⟩ : ∃ final rest,
            finals = final :: rest ∧ (∃ es, Core.Val.agg elems = .agg es ∧
              Fits (.arr elem es.length) final) ∧ FinalsFit tys vals rest := fit
        cases same
        obtain ⟨bytes', enc'⟩ := Option.isSome_iff_exists.mp fits
        obtain ⟨elems', rfl, length, -⟩ := TypeSound.fits_arr.mp fits
        obtain ⟨writes, made, lengths⟩ := restWrites finals' extra fit
        refine ⟨⟨⟨addr, bytes.length, true⟩, bytes'⟩ :: writes,
          by simp [finalWrites, length, enc', made, bind, Option.bind, pure], ?_⟩
        simp only [List.mem_cons, forall_eq_or_imp]
        exact ⟨by simp [lengthOf enc', lengthOf enc], lengths⟩
    all_goals
      -- a parameter passed by value fits its type and passes no span
      obtain ⟨fits, noSpan⟩ := paramView_plain (by rfl) (fun isNone => by
        first
          | rfl
          | (subst isNone; unfold ParamClass.ofTy at classOk
             simp only at classOk; (repeat' split at classOk) <;> simp_all)) here
      simp only [noSpan, Option.toList_none, List.nil_append]
      refine ⟨⟨fits, restFit⟩, fun finals extra fit => ?_⟩
      simpa [finalWrites] using restWrites finals extra fit
  | _, [], [], [], _ :: _, _, _, represents | _, [], [], _ :: _, _, _, _, represents
  | _, [], _ :: _, _, _, _, _, represents | _, _ :: _, [], _, _, _, _, represents
  | _, _ :: _, _ :: _, [], _, _, _, represents => by simp [argsView] at represents

/-- **What fits a signature is representable.** A meaning that gives back what fits its signature
when passed what fits it gives representable results: the input of a well-formed call passes what
fits, by `argsView_fits`, and what the meaning gives back encodes at the sizes of the call's spans
and result class. -/
theorem _root_.Millipede.TypeSound.MeaningFits.representable {sig : Core.Sig}
    {meaning : Core.FnMeaning} (fits : MeaningFits sig meaning) : MeaningRepresentable sig meaning := by
  intro call same ok world r called
  subst same
  obtain ⟨-, argsRep, -⟩ := CallSite.view_facts ok.represents
  obtain ⟨classes, resultClass⟩ := Convention.ofSig_ok ok.conv
  have small : ∀ word ∈ paramWords call.conv call.words, word < 2 ^ 64 := by
    unfold paramWords; split <;> intro word member
    · exact ok.words word (List.mem_of_mem_drop member)
    · exact ok.words word member
  obtain ⟨passedFit, finalsOk⟩ := argsView_fits classes small argsRep
  obtain ⟨resultFits, finalsFit⟩ := fits call.vals world r passedFit called
  refine ⟨by rw [CallSite.view_spans]; exact finalsOk r.finals _ finalsFit, ?_⟩
  -- the result encodes, at the size its class asks
  obtain ⟨bytes, enc⟩ := Option.isSome_iff_exists.mp resultFits
  have len := (Core.Ty.encode_roundTrip .w64 _ _ _ enc).1
  unfold ResultClass.ofTy at resultClass
  simp only at resultClass
  repeat' split at resultClass
  all_goals simp only [Except.ok.injEq, reduceCtorEq] at resultClass
  all_goals rw [← resultClass]; simp_all [Core.Ty.size, Core.Ty.shape]

/-- A meaning that gives fewer results than one that gives back what fits its signature, from
arguments without references, gives back what fits it too. -/
theorem _root_.Millipede.TypeSound.MeaningFits.mono {sig : Core.Sig}
    {smaller larger : Core.FnMeaning}
    (sub : ∀ vals world r, (∀ v ∈ vals, Borrow.NoAlias.refFree v = true) →
      smaller vals world = some r → larger vals world = some r)
    (fits : MeaningFits sig larger) : MeaningFits sig smaller :=
  fun passed world r each called =>
    fits passed world r each (sub _ _ _ (each.mem fun _ _ fit => fit.refFree) called)

end Millipede.Link

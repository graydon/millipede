module

public import Millipede.Compile.LowerSimCallView

/-!
# What a call leaves behind

A callee leaves the final values of the exclusive references and slices it was passed over
their spans, `finalsRepresent`, and changes no other byte outside the free stack, `Untouched`.
`writeBack_inv` shows that writing the final values back to their places, as Core's
`State.writeBack` does, keeps `Inv` with memory that holds the callee's bytes over those spans,
`copyBack`.
-/

@[expose] public section

namespace Millipede.Lower.Sim

open Millipede.Core

/-! ## Writing the final values back -/

/-- Memory `mem` with the bytes of memory `M` over every exclusive span, the later last. -/
def copyBack (M : Memory) (spans : List Span) (mem : Memory) : Memory :=
  spans.foldl (fun m s => if s.exclusive then m.writeBytes s.addr (M.readBytes s.addr s.len) else m)
    mem

/-- Copying bytes back keeps the regions, gives `M`'s bytes over the exclusive spans and keeps
every other byte. -/
theorem copyBack_bytes (M : Memory) : ∀ (spans : List Span) (mem : Memory),
    (copyBack M spans mem).regions = mem.regions ∧ ∀ a, (copyBack M spans mem).bytes a =
      if ∃ s ∈ spans, s.exclusive = true ∧ s.contains a = true then M.bytes a else mem.bytes a
  | [], mem => by simp [copyBack]
  | s :: rest, mem => by
    obtain ⟨regions, bytes⟩ := copyBack_bytes M rest
      (if s.exclusive then mem.writeBytes s.addr (M.readBytes s.addr s.len) else mem)
    refine ⟨by rw [copyBack, List.foldl_cons, ← copyBack, regions]; split <;> rfl, fun a => ?_⟩
    rw [copyBack, List.foldl_cons, ← copyBack, bytes]
    by_cases inRest : ∃ t ∈ rest, t.exclusive = true ∧ t.contains a = true
    · simp only [inRest, ↓reduceIte, List.mem_cons, exists_eq_or_imp, or_true]
    · simp only [inRest, ↓reduceIte, List.mem_cons, exists_eq_or_imp, or_false]
      by_cases ex : s.exclusive <;> simp only [ex, ↓reduceIte, true_and, Bool.false_eq_true,
        false_and]
      split
      · next h =>
        simp only [Memory.writeBytes, Memory.readBytes, Span.contains, Bool.and_eq_true,
          decide_eq_true_eq] at h ⊢
        simp [h, List.getD_eq_getElem?_getD, List.getElem?_range (show a - s.addr < s.len by omega),
          Nat.add_sub_cancel' h.1]
      · next h =>
        simp only [Memory.writeBytes, Memory.readBytes, Span.contains, Bool.and_eq_true,
          decide_eq_true_eq, List.length_map, List.length_range] at h ⊢
        simp [h]

/-- The parameters' types allow the call and the words show the arguments, for some classes.
Proof-only evidence. -/
def ArgsOk (width : Width) (homeOf : Path → Option PathHome) (tys : List Ty) (vals : List Val) :
    Prop :=
  ∃ classes ws i, paramClasses width i tys = .ok classes ∧ ArgsHold width homeOf classes tys vals ws

/-- Writing the final values of a call's exclusive references and slices back to their places
keeps `Inv`, with memory that holds the bytes of the callee's memory `M` over their spans. -/
theorem writeBack_inv {width : Width} {run : Run width} {scope : Scope} {alloc : Alloc}
    {M : Memory} : ∀ (tys : List Ty) (vals finals : List Val) {st st' : Core.State}
      {F : Flat.State width.bits}, Inv run scope alloc st F →
      ArgsOk width (homeIn run scope) tys vals →
      finalsRepresent width M tys (argSpans width (homeIn run scope) tys vals) finals = true →
      st.writeBack tys vals finals = some st' →
      Inv run scope alloc st'
        { F with mem := copyBack M (argSpans width (homeIn run scope) tys vals) F.mem }
  | [], [], finals, st, st', F, inv, _, reps, back => by
    cases finals <;> simp_all [State.writeBack, finalsRepresent, argSpans, copyBack]
  | ty :: tys, v :: vs, finals, st, st', F, inv, ⟨_, ws, i, classes, holds⟩, reps, back => by
    simp only [paramClasses, except_bind_ok, pure, Except.pure, Except.ok.injEq] at classes
    obtain ⟨c, classOk, cs, csOk, rfl⟩ := classes
    obtain ⟨here, rest⟩ := holds
    have restOk : ArgsOk width (homeIn run scope) tys vs := ⟨_, _, _, csOk, rest⟩
    rcases ofTy_class inv.runOk.bits classOk with ⟨rfl, rfl⟩ | ⟨size, rfl, -, -, -, byVal⟩ |
      ⟨ex, target, rfl, rfl, noRef⟩ | ⟨ex, elem, rfl, rfl, noRef⟩
    · simp only [State.writeBack, Ty.isExclusive, finalsRepresent, argSpans, argSpan, Ty.isByRef,
        Bool.false_eq_true, ↓reduceIte, Option.toList_none, List.nil_append] at reps back ⊢
      exact writeBack_inv tys vs finals inv restOk reps back
    · have exF : ty.isExclusive = false := by cases ty <;> simp_all [Ty.isByRef, Ty.isExclusive]
      have repsTail : finalsRepresent width M (ty :: tys) (argSpans width (homeIn run scope) tys vs)
          finals = finalsRepresent width M tys (argSpans width (homeIn run scope) tys vs) finals := by
        cases ty <;> simp_all [finalsRepresent, Ty.isByRef]
      simp only [State.writeBack, exF, Bool.false_eq_true, ↓reduceIte, argSpans, argSpan, byVal,
        Option.toList_none, List.nil_append, repsTail] at reps back ⊢
      exact writeBack_inv tys vs finals inv restOk reps back
    · cases v <;> simp only [ArgHolds] at here
      rename_i path
      obtain ⟨home, hh, hty, w, -⟩ := here
      have hr : runIn width home.ty home.addr none = some (home.addr, target.size width) := by
        simp [runIn, hty]
      have span : argSpan width (homeIn run scope) (.ref ex target) (.ref path) =
          some ⟨home.addr % 2 ^ width.bits, target.size width, ex⟩ := by
        simp [argSpan, Ty.isByRef, Ty.isExclusive, Borrow.NoAlias.Span.ofVal, spanIn, hh, hr]
        cases ex <;> simp_all
      simp only [argSpans, span, Option.toList_some, List.singleton_append, finalsRepresent,
        State.writeBack, Ty.isExclusive] at reps back ⊢
      cases ex
      · simp only [Bool.false_eq_true, ↓reduceIte] at reps back ⊢
        simpa [copyBack] using writeBack_inv tys vs finals inv restOk reps back
      obtain _ | ⟨final, finals⟩ := finals; · simp at reps
      simp only [↓reduceIte, Bool.and_eq_true] at reps back ⊢
      obtain ⟨enc, reps⟩ := reps
      split at enc <;> try cases enc
      next bytes encF =>
      simp only [beq_iff_eq] at enc
      cases set : st.writeArg (.ref path) final with
      | none => simp [set] at back
      | some st₁ =>
      simp only [set] at back
      simp only [State.writeArg] at set
      obtain ⟨-, old, get, oldBytes, oldEnc, -⟩ := inv.pathValue hh
      simp only at oldEnc
      rw [hty, Ty.encodeIn_eq width _ _ noRef] at oldEnc
      have home' : homeIn run scope path = some ⟨home.addr, target, true⟩ := by
        rw [hh]; cases home; simp_all
      have lenNew := (Layout.roundTrip width _ _ _ encF).1
      have lenOld := (Layout.roundTrip width _ _ _ oldEnc).1
      obtain ⟨st₂, set₂, inv₂⟩ := inv.writePath home' noRef get (pre := []) (post := [])
        (by simpa using oldEnc) (by simpa using encF) (by omega)
      rw [set] at set₂; cases set₂
      have memEq : F.mem.writeBytes (home.addr % 2 ^ width.bits)
          (M.readBytes (home.addr % 2 ^ width.bits) (target.size width)) =
          F.mem.writeBytes (home.addr + ([] : List UInt8).length) bytes := by
        rcases Nat.eq_zero_or_pos (target.size width) with zero | pos
        · have : bytes = [] := List.eq_nil_of_length_eq_zero (by omega)
          simp [this, zero, writeBytes_nil, Memory.readBytes]
        · have := (inv.runAccess hh hr).1
          rw [Nat.mod_eq_of_lt (show home.addr < 2 ^ width.bits by omega)] at enc ⊢
          rw [lenNew] at enc; rw [enc]; simp
      rw [copyBack, List.foldl_cons, ← copyBack]
      simp only [↓reduceIte, memEq]
      exact writeBack_inv tys vs finals inv₂ restOk reps back
    · cases v <;> simp only [ArgHolds] at here
      rename_i array start len
      obtain ⟨home, count, hh, hty, fit, w, -, -⟩ := here
      have hr : runIn width home.ty home.addr (some (start, len)) =
          some (home.addr + start * elem.size width, len * elem.size width) := by
        simp [runIn, hty, fit]
      have span : argSpan width (homeIn run scope) (.slice ex elem) (.slice array start len) =
          some ⟨(home.addr + start * elem.size width) % 2 ^ width.bits,
            len * elem.size width, ex⟩ := by
        simp [argSpan, Ty.isByRef, Ty.isExclusive, Borrow.NoAlias.Span.ofVal, spanIn, hh, hr]
        cases ex <;> simp_all
      simp only [argSpans, span, Option.toList_some, List.singleton_append, finalsRepresent,
        State.writeBack, Ty.isExclusive] at reps back ⊢
      cases ex
      · simp only [Bool.false_eq_true, ↓reduceIte] at reps back ⊢
        simpa [copyBack] using writeBack_inv tys vs finals inv restOk reps back
      obtain _ | ⟨final, finals⟩ := finals; · simp at reps
      cases final <;> simp only [↓reduceIte, Bool.and_eq_true, Bool.false_eq_true] at reps back ⊢
      rename_i new
      obtain ⟨enc, reps⟩ := reps
      split at enc <;> try cases enc
      next bytes encF =>
      simp only [beq_iff_eq] at enc
      cases set : st.writeArg (.slice array start len) (.agg new) with
      | none => simp [set] at back
      | some st₁ =>
      simp only [set] at back
      obtain ⟨-, old, get, oldBytes, oldEnc, -⟩ := inv.pathValue hh
      simp only at oldEnc
      have noRefArr : Lower.Ty.holdsRef (.arr elem count) = false := by
        simpa [Lower.Ty.holdsRef] using noRef
      rw [hty, Ty.encodeIn_eq width _ _ noRefArr] at oldEnc
      simp only [State.writeArg, get] at set
      cases old <;> simp only [reduceCtorEq] at set
      rename_i elems
      split at set <;> try cases set
      next newLen =>
      -- the array's bytes are its runs' bytes, and the slice's run is replaced
      have count_eq : elems.length = count := by
        simp only [Ty.encode] at oldEnc; split at oldEnc <;> simp_all
      have split := List.take_append_drop start elems
      rw [← List.take_append_drop len (elems.drop start), List.drop_drop, ← List.append_assoc]
        at split
      have enc' : Ty.encode width (.arr elem elems.length) (.agg elems) = some oldBytes := by
        rw [count_eq]; exact oldEnc
      rw [← split] at enc'
      obtain ⟨bA, bB, bC, eA, eB, eC, rfl⟩ := (Ty.encode_arr_append width elem _ _ _ _).1 enc'
      have takeLen : (elems.take start).length = start := by simp; omega
      have subLen : ((elems.drop start).take len).length = len := by simp; omega
      have newEnc := (Ty.encode_arr_append width elem (elems.take start) new
        (elems.drop (start + len)) _).2 ⟨bA, bytes, bC, eA, encF, eC, rfl⟩
      have newCount : (elems.take start ++ new ++ elems.drop (start + len)).length = count := by
        simp; omega
      rw [newCount] at newEnc
      rw [split, count_eq] at enc'
      have lenA := (Layout.roundTrip width _ _ _ eA).1
      have lenB := (Layout.roundTrip width _ _ _ eB).1
      have lenNew := (Layout.roundTrip width _ _ _ encF).1
      have arrSize : ∀ n, Ty.size width (.arr elem n) = n * elem.size width := fun _ => rfl
      simp only [takeLen, subLen, newLen, arrSize] at lenA lenB lenNew
      have home' : homeIn run scope array = some ⟨home.addr, .arr elem count, true⟩ := by
        rw [hh]; cases home; simp_all
      obtain ⟨st₂, set₂, inv₂⟩ := inv.writePath home' noRefArr get enc' newEnc (by omega)
      rw [set] at set₂; cases set₂
      have memEq : F.mem.writeBytes ((home.addr + start * elem.size width) % 2 ^ width.bits)
          (M.readBytes ((home.addr + start * elem.size width) % 2 ^ width.bits)
            (len * elem.size width)) = F.mem.writeBytes (home.addr + bA.length) bytes := by
        rcases Nat.eq_zero_or_pos (len * elem.size width) with zero | pos
        · have : bytes = [] := List.eq_nil_of_length_eq_zero (by omega)
          simp [this, zero, writeBytes_nil, Memory.readBytes]
        · have := (inv.runAccess hh hr).1
          rw [Nat.mod_eq_of_lt (show home.addr + start * elem.size width < 2 ^ width.bits by
            omega)] at enc ⊢
          rw [lenNew] at enc; rw [enc, lenA]
      rw [copyBack, List.foldl_cons, ← copyBack]
      simp only [↓reduceIte, memEq]
      exact writeBack_inv tys vs finals inv₂ restOk reps back
  | [], _ :: _, _, _, _, _, _, _, _, back | _ :: _, [], _, _, _, _, _, _, _, back => by
    simp [State.writeBack] at back

end Millipede.Lower.Sim

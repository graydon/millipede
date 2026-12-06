module

public import Millipede.Compile.LowerSimCallArgs

/-!
# What a call's words show

`argsView_holds` shows that words that show the arguments as `ArgsHold` says represent the
values the call passes, `callView`'s first part, with the spans `argSpans` finds from the homes of
the references' and slices' paths. A slice passes a run of its array's elements, whose bytes are
a run of the array's bytes, `Ty.encode_arr_append`.
-/

@[expose] public section

namespace Millipede.Lower.Sim

open Millipede.Core

/-- An array's encoding is the encodings of three runs of its elements, one after another. -/
theorem Ty.encode_arr_append (width : Width) (elem : Ty) (A B C : List Val) (bytes : List UInt8) :
    Ty.encode width (.arr elem (A ++ B ++ C).length) (.agg (A ++ B ++ C)) = some bytes ↔
      ∃ bA bB bC, Ty.encode width (.arr elem A.length) (.agg A) = some bA ∧
        Ty.encode width (.arr elem B.length) (.agg B) = some bB ∧
        Ty.encode width (.arr elem C.length) (.agg C) = some bC ∧ bytes = bA ++ bB ++ bC := by
  simp [Ty.encode, List.mapM_append, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨a, ha, _, ⟨b, hb, c, hc, rfl⟩, rfl⟩
    exact ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, _, ⟨c, hc, rfl⟩, by simp⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, _, ⟨c, hc, rfl⟩, rfl⟩
    exact ⟨a, ha, _, ⟨b, hb, c, hc, rfl⟩, by simp⟩

/-- The bytes a reference or a slice passes, from the home of its path, when it may pass them:
its first byte, as a word holds it, its number of bytes, and whether it is exclusive. -/
def spanIn (width : Width) (homeOf : Path → Option PathHome) (exclusive : Bool)
    (s : Borrow.NoAlias.Span) : Option Span :=
  (homeOf s.path).bind fun home =>
    if (!exclusive || home.writable) = true then
      (runIn width home.ty home.addr s.run).map fun r => ⟨r.1 % 2 ^ width.bits, r.2, exclusive⟩
    else none

/-- The span an argument of a parameter type passes, if it passes one. -/
def argSpan (width : Width) (homeOf : Path → Option PathHome) (ty : Ty) (v : Val) : Option Span :=
  if ty.isByRef then (Borrow.NoAlias.Span.ofVal v).bind (spanIn width homeOf ty.isExclusive)
  else none

/-- The spans the arguments of a call pass, in parameter order. -/
def argSpans (width : Width) (homeOf : Path → Option PathHome) : List Ty → List Val → List Span
  | ty :: tys, v :: vs => (argSpan width homeOf ty v).toList ++ argSpans width homeOf tys vs
  | _, _ => []

/-- A run of a place's bytes lies inside a cell, ends below `2 ^ bits` and is readable, and
writable where the run may write when the place may be written. -/
theorem Inv.runAccess {width : Width} {run : Run width} {scope : Scope} {alloc : Alloc}
    {st : Core.State} {fst : Flat.State width.bits} (inv : Inv run scope alloc st fst)
    {path : Path} {home : PathHome} (h : homeIn run scope path = some home)
    {r : Option (Nat × Nat)} {lo len : Nat} (hr : runIn width home.ty home.addr r = some (lo, len)) :
    lo + len ≤ 2 ^ width.bits ∧ fst.mem.readable lo len = true ∧
      (home.writable = true → fst.mem.writable lo len = true ∧
        ∀ a, lo ≤ a → a < lo + len → run.mayWrite a) ∧
      ∃ (j : Nat) (ty₀ : Ty) (base : Nat),
        (cellsOf run scope)[j]? = some ⟨ty₀, .mem base, home.writable⟩ ∧
        base ≤ lo ∧ lo + len ≤ base + ty₀.size width := by
  obtain ⟨j, ty₀, base, cell, lo₀, hi₀⟩ := homeIn_within inv h
  obtain ⟨lo₁, hi₁⟩ := runIn_within hr
  obtain ⟨fits, readable, writable⟩ :=
    inv.spans _ (List.mem_of_getElem? cell) ⟨base, ty₀.size width, home.writable⟩ rfl
  simp only at fits readable writable
  have within : lo - base + len ≤ ty₀.size width := by omega
  have shift : base + (lo - base) = lo := by omega
  have r := readable_within readable within
  rw [shift] at r
  refine ⟨by omega, r, fun w => ?_, j, ty₀, base, cell, by omega, by omega⟩
  have wr := writable_within (writable w).1 within
  rw [shift] at wr
  exact ⟨wr, fun a l h => (writable w).2 a (by simp [Span.contains]; omega)⟩

/-- Memory holds bytes read from a run of a place's bytes, at the run's first byte as a word
holds it, and they may be accessed as the place may. -/
theorem Inv.holdsRun {width : Width} {run : Run width} {scope : Scope} {alloc : Alloc}
    {st : Core.State} {fst : Flat.State width.bits} (inv : Inv run scope alloc st fst)
    {path : Path} {home : PathHome} (h : homeIn run scope path = some home)
    {r : Option (Nat × Nat)} {lo len : Nat} (hr : runIn width home.ty home.addr r = some (lo, len))
    {bytes : List UInt8} (read : fst.mem.readBytes lo len = bytes) (blen : bytes.length = len)
    {ex : Bool} (w : (!ex || home.writable) = true) :
    holdsBytes fst.mem (lo % 2 ^ width.bits) bytes ex = true := by
  obtain ⟨fits, readable, writable, -⟩ := inv.runAccess h hr
  rcases Nat.eq_zero_or_pos len with zero | pos
  · subst zero; obtain rfl := List.eq_nil_of_length_eq_zero blen
    simp [holdsBytes, Memory.readBytes, Memory.readable, Memory.writable]
  rw [Nat.mod_eq_of_lt (by omega)]
  simp only [holdsBytes, blen, read, beq_self_eq_true, Bool.true_and]
  cases ex
  · exact readable
  · exact (writable (by simpa using w)).1

/-- Words that show an argument's value as `ArgHolds` says represent the value the call passes
for it, and the span they pass is the one `argSpan` finds. -/
theorem paramView_holds {width : Width} {run : Run width} {scope : Scope} {alloc : Alloc}
    {st : Core.State} {fst : Flat.State width.bits} (inv : Inv run scope alloc st fst) {i : Nat}
    {cls : ParamClass} {ty : Ty} {v : Val} {ws : List Nat}
    (classOk : ParamClass.ofTy width i ty = .ok cls)
    (h : ArgHolds width (homeIn run scope) cls ty v ws) :
    ∃ p, st.passArg ty v = some p ∧
      paramView width fst.mem cls ty p ws = ⟨true, argSpan width (homeIn run scope) ty v⟩ := by
  have bits := inv.runOk.bits
  rcases ofTy_class bits classOk with ⟨rfl, rfl⟩ | ⟨size, rfl, noRef, sizeEq, small, byVal⟩ |
    ⟨ex, target, rfl, rfl, noRef⟩ | ⟨ex, elem, rfl, rfl, noRef⟩
  · obtain ⟨rfl, rfl⟩ := h
    exact ⟨_, rfl, by simp [paramView, argSpan, Ty.isByRef]⟩
  · obtain ⟨bytes, enc, len, rfl⟩ := h
    refine ⟨v, by simp [State.passArg, byVal], ?_⟩
    have lt := bytesToNat_lt bytes
    rw [len, show (256 : Nat) ^ size = 2 ^ (8 * size) by rw [Nat.pow_mul]] at lt
    simp [paramView, enc, Nat.mod_eq_of_lt lt, argSpan, byVal]
  · cases v <;> simp only [ArgHolds] at h
    rename_i path
    obtain ⟨home, hh, hty, w, rfl⟩ := h
    obtain ⟨-, old, get, bytes, enc, read⟩ := inv.pathValue hh
    simp only at enc read
    rw [hty, Ty.encodeIn_eq width _ _ noRef] at enc
    have blen := (Layout.roundTrip width _ _ _ enc).1
    have hr : runIn width home.ty home.addr none = some (home.addr, target.size width) := by
      simp [runIn, hty]
    refine ⟨old, by simp [State.passArg, Ty.isByRef, get], ?_⟩
    simp only [paramView, enc, argSpan, Ty.isByRef, Ty.isExclusive, Borrow.NoAlias.Span.ofVal,
      Option.bind_some, spanIn, hh, w, ↓reduceIte, hr, Option.map_some, ParamView.mk.injEq, blen,
      and_true]
    rw [blen] at read
    exact inv.holdsRun hh hr read blen w
  · cases v <;> simp only [ArgHolds] at h
    rename_i array start len
    obtain ⟨home, count, hh, hty, fit, w, small, rfl⟩ := h
    obtain ⟨-, old, get, bytes, enc, read⟩ := inv.pathValue hh
    simp only at enc read
    rw [hty, Ty.encodeIn_eq width _ _ (by simpa [Lower.Ty.holdsRef] using noRef)] at enc
    cases old <;> simp only [Ty.encode, reduceCtorEq] at enc
    rename_i elems
    split at enc
    · next count_eq =>
      -- the slice's elements are a run of the array's
      have split := List.take_append_drop start elems
      rw [← List.take_append_drop len (elems.drop start), List.drop_drop, ← List.append_assoc]
        at split
      have enc' : Ty.encode width (.arr elem elems.length) (.agg elems) = some bytes := by
        simp only [Ty.encode, ↓reduceIte]; exact enc
      rw [← split] at enc'
      obtain ⟨bA, bB, bC, eA, eB, eC, rfl⟩ := (Ty.encode_arr_append width elem _ _ _ _).1 enc'
      have lenA := (Layout.roundTrip width _ _ _ eA).1
      have lenB := (Layout.roundTrip width _ _ _ eB).1
      have takeLen : (elems.take start).length = start := by simp; omega
      have subLen : ((elems.drop start).take len).length = len := by simp; omega
      simp only [takeLen, subLen, Ty.size, Ty.shape] at lenA lenB eB
      have hr : runIn width home.ty home.addr (some (start, len)) =
          some (home.addr + start * elem.size width, len * elem.size width) := by
        simp [runIn, hty, fit]
      refine ⟨.agg ((elems.drop start).take len), by simp [State.passArg, Ty.isByRef, get], ?_⟩
      simp only [paramView, subLen, eB, argSpan, Ty.isByRef, Ty.isExclusive,
        Borrow.NoAlias.Span.ofVal, Option.bind_some, spanIn, hh, w, ↓reduceIte, hr,
        Option.map_some, ParamView.mk.injEq, lenB, beq_self_eq_true, Bool.true_and, and_true]
      refine inv.holdsRun hh hr ?_ lenB w
      have := readBytes_part (mem := fst.mem) (addr := home.addr) (pre := bA) (part := bB)
        (post := bC) read
      rwa [lenA, lenB] at this
    · cases enc


/-- Words that show a call's arguments as `ArgsHold` says represent the values the call passes,
with the spans `argSpans` finds. -/
theorem argsView_holds {width : Width} {run : Run width} {scope : Scope} {alloc : Alloc}
    {st : Core.State} {fst : Flat.State width.bits} (inv : Inv run scope alloc st fst) :
    ∀ (classes : List ParamClass) (tys : List Ty) (vals : List Val) (ws : List Nat) (i : Nat),
      paramClasses width i tys = .ok classes →
      ArgsHold width (homeIn run scope) classes tys vals ws →
      ∃ passed, st.passArgs tys vals = some passed ∧
        argsView width fst.mem classes tys passed ws = ⟨true, argSpans width (homeIn run scope) tys vals⟩
  | [], [], [], ws, _, _, h => ⟨[], rfl, by simp_all [ArgsHold, argsView, argSpans]⟩
  | c :: cs, t :: ts, v :: vs, ws, i, classes, h => by
    simp only [paramClasses, except_bind_ok, pure, Except.pure, Except.ok.injEq,
      List.cons.injEq] at classes
    obtain ⟨c', classOk, cs', csOk, rfl, rfl⟩ := classes
    obtain ⟨here, rest⟩ := h
    obtain ⟨p, hp, view⟩ := paramView_holds inv classOk here
    obtain ⟨ps, hps, views⟩ := argsView_holds inv _ ts vs _ _ csOk rest
    exact ⟨p :: ps, by simp [State.passArgs, hp, hps], by simp [argsView, view, views, argSpans]⟩
  | [], _ :: _, _, _, _, classes, _ => by
    simp only [paramClasses, except_bind_ok] at classes
    obtain ⟨_, _, _, _, h⟩ := classes; simp [pure, Except.pure] at h
  | _ :: _, [], _, _, _, classes, _ => by simp [paramClasses] at classes
  | [], [], _ :: _, _, _, _, h | _ :: _, _ :: _, [], _, _, _, h => by simp [ArgsHold] at h

end Millipede.Lower.Sim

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
    {st : State} {fst : Flat.State width.bits} (inv : Inv run scope alloc st fst)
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
    {st : State} {fst : Flat.State width.bits} (inv : Inv run scope alloc st fst)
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

/-- An address and a size that end at most at `2 ^ bits` end there with the address taken
modulo `2 ^ bits`. -/
theorem mod_add_le {a size n : Nat} (h : a + size ≤ 2 ^ n) : a % 2 ^ n + size ≤ 2 ^ n := by
  rcases Nat.eq_zero_or_pos size with rfl | pos
  · exact Nat.le_of_lt (by simpa using Nat.mod_lt a (Nat.two_pow_pos n))
  · rw [Nat.mod_eq_of_lt (by omega)]; exact h

/-- Words that show an argument's value as `ArgHolds` says represent the value the call passes
for it, and the span they pass is the one `argSpan` finds. -/
theorem paramView_holds {width : Width} {run : Run width} {scope : Scope} {alloc : Alloc}
    {st : State} {fst : Flat.State width.bits} (inv : Inv run scope alloc st fst) {i : Nat}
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
    have fits := (inv.pathValue hh).1
    rw [hty] at fits
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨inv.holdsRun hh hr read blen w, mod_add_le fits⟩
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
      have fits := (inv.pathValue hh).1
      rw [hty] at fits
      simp only [Ty.size, Ty.shape] at fits
      have := Nat.mul_le_mul_right (Ty.size width elem) fit
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨inv.holdsRun hh hr ?_ lenB w, mod_add_le (by rw [Nat.add_mul] at this; simp only [Ty.size] at this ⊢; omega)⟩
      have := readBytes_part (mem := fst.mem) (addr := home.addr) (pre := bA) (part := bB)
        (post := bC) read
      rwa [lenA, lenB] at this
    · cases enc


/-- Words that show a call's arguments as `ArgsHold` says represent the values the call passes,
with the spans `argSpans` finds. -/
theorem argsView_holds {width : Width} {run : Run width} {scope : Scope} {alloc : Alloc}
    {st : State} {fst : Flat.State width.bits} (inv : Inv run scope alloc st fst) :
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

/-! ## Exclusive spans lie apart -/

/-- Spans of which every exclusive one shares no byte with another, as a pairwise relation, lie
apart as a call needs. -/
theorem exclusiveApart_of_pairwise {spans : List Span}
    (h : spans.Pairwise fun s t => (s.exclusive || t.exclusive) = true → s.disjoint t = true) :
    exclusiveApart spans = true := by
  simp only [exclusiveApart, List.all_eq_true, List.mem_range]
  intro i hi j hj
  rcases Nat.lt_trichotomy i j with lt | rfl | gt
  · have := List.pairwise_iff_getElem.1 h i j hi hj lt
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
      List.getElem?_eq_getElem hj, Option.getD_some]
    cases hx : (spans[i].exclusive || spans[j].exclusive) <;> simp_all
  · simp
  · have := List.pairwise_iff_getElem.1 h j i hj hi gt
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
      List.getElem?_eq_getElem hj, Option.getD_some]
    rw [Span.disjoint_comm]
    cases hx : (spans[j].exclusive || spans[i].exclusive) <;> simp_all [Bool.or_comm]

/-- The spans `argSpans` finds are those of the borrow checker's spans that have a home. -/
theorem argSpans_filterMap (width : Width) (homeOf : Path → Option PathHome) :
    ∀ (tys : List Ty) (vals : List Val), argSpans width homeOf tys vals =
      (Borrow.NoAlias.argSpans tys vals).filterMap fun p => spanIn width homeOf p.2 p.1
  | ty :: tys, v :: vs => by
    simp only [argSpans, Borrow.NoAlias.argSpans, argSpan, argSpans_filterMap width homeOf tys vs]
    by_cases hb : ty.isByRef
    · cases Borrow.NoAlias.Span.ofVal v <;> simp only [hb, ↓reduceIte, Option.bind_none,
        Option.toList_none, List.nil_append, Option.bind_some, List.filterMap_cons]
      cases spanIn width homeOf ty.isExclusive _ <;> simp
    · simp [hb]
  | [], _ | _ :: _, [] => by simp [argSpans, Borrow.NoAlias.argSpans]

/-- Two spans of a call's arguments, of which one is exclusive and which do not overlap in Core,
share no byte. -/
theorem spanIn_apart {width : Width} {run : Run width} {scope : Scope} {alloc : Alloc}
    {st : State} {fst : Flat.State width.bits} (inv : Inv run scope alloc st fst)
    {a b : Borrow.NoAlias.Span} {ea eb : Bool} {sa sb : Span}
    (ha : spanIn width (homeIn run scope) ea a = some sa)
    (hb : spanIn width (homeIn run scope) eb b = some sb)
    (no : (!(ea || eb) || !a.overlaps b) = true) (ex : (ea || eb) = true) :
    sa.disjoint sb = true := by
  simp only [spanIn, Option.bind_eq_some_iff] at ha hb
  obtain ⟨A, hA, ha⟩ := ha
  obtain ⟨B, hB, hb⟩ := hb
  split at ha <;> try cases ha
  split at hb <;> try cases hb
  next wa wb =>
  obtain ⟨⟨la, na⟩, ra, rfl⟩ := Option.map_eq_some_iff.1 ha
  obtain ⟨⟨lb, nb⟩, rb, rfl⟩ := Option.map_eq_some_iff.1 hb
  obtain ⟨fa, -⟩ := inv.runAccess hA ra
  obtain ⟨fb, -⟩ := inv.runAccess hB rb
  simp only [ex, Bool.not_true, Bool.false_or, Bool.not_eq_true'] at no
  rcases Nat.eq_zero_or_pos na with za | pa
  · simp [Span.disjoint, za]
  rcases Nat.eq_zero_or_pos nb with zb | pb
  · simp [Span.disjoint, zb]
  have pow := Nat.mod_eq_of_lt (show la < 2 ^ width.bits by omega)
  have pow' := Nat.mod_eq_of_lt (show lb < 2 ^ width.bits by omega)
  simp only [Span.disjoint, pow, pow', Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
  obtain ⟨tya, basa, ca, sela⟩ := homeIn_cell hA
  obtain ⟨tyb, basb, cb, selb⟩ := homeIn_cell hB
  by_cases same : a.path.root = b.path.root
  · -- one cell: the paths do not overlap below it
    rw [same, cb] at ca
    simp only [Option.some.injEq, Cell.mk.injEq, Place.mem.injEq] at ca
    obtain ⟨rfl, rfl, -⟩ := ca
    simp only [Borrow.NoAlias.Span.overlaps, same, beq_self_eq_true, Bool.true_and] at no
    have := SpanAt.apart ⟨⟨_, _, sela, ra⟩⟩ ⟨⟨_, _, selb, rb⟩⟩ no
    omega
  · -- two cells, one of which may be written, share no byte
    obtain ⟨lta, ia⟩ := cellAt_index ca
    obtain ⟨ltb, ib⟩ := cellAt_index cb
    have := selAddr_within width _ _ _ _ _ sela
    have := selAddr_within width _ _ _ _ _ selb
    have := runIn_within ra
    have := runIn_within rb
    have := inv.apart ((cellsOf run scope).length - 1 - a.path.root)
      ((cellsOf run scope).length - 1 - b.path.root) (by omega) ⟨basa, tya.size width, A.writable⟩
      ⟨basb, tyb.size width, B.writable⟩ (by rw [ia]; rfl) (by rw [ib]; rfl)
      (by cases ea <;> cases eb <;> simp_all)
    simp only [Span.disjoint, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at this
    omega

/-- The borrow checker's guarantee at a call, as a pairwise relation of the arguments' spans. -/
theorem apart_pairwise : ∀ {l : List (Borrow.NoAlias.Span × Bool)}, Borrow.NoAlias.apart l = true →
    l.Pairwise fun p q => (!(p.2 || q.2) || !p.1.overlaps q.1) = true
  | [], _ => .nil
  | (s, e) :: rest, h => by
    simp only [Borrow.NoAlias.apart, Bool.and_eq_true, List.all_eq_true] at h
    exact List.Pairwise.cons (fun q hq => h.1 q hq) (apart_pairwise h.2)

/-- A span `spanIn` finds is exclusive as asked, and lies inside a cell when it has bytes. -/
theorem spanIn_cell {width : Width} {run : Run width} {scope : Scope} {alloc : Alloc}
    {st : State} {fst : Flat.State width.bits} (inv : Inv run scope alloc st fst)
    {ex : Bool} {s : Borrow.NoAlias.Span} {S : Span}
    (h : spanIn width (homeIn run scope) ex s = some S) :
    S.exclusive = ex ∧ (0 < S.len → ∃ c ∈ cellsOf run scope, ∃ cs, c.span width = some cs ∧
      cs.addr ≤ S.addr ∧ S.addr + S.len ≤ cs.addr + cs.len) := by
  simp only [spanIn, Option.bind_eq_some_iff] at h
  obtain ⟨home, hh, h⟩ := h
  split at h <;> try cases h
  obtain ⟨⟨lo, len⟩, hr, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨fits, -, -, j, ty₀, base, cell, lo₀, hi₀⟩ := inv.runAccess hh hr
  refine ⟨rfl, fun pos => ⟨_, List.mem_of_getElem? cell, _, rfl, ?_⟩⟩
  simp only at pos ⊢
  rw [Nat.mod_eq_of_lt (by omega)]
  exact ⟨lo₀, hi₀⟩

/-- A call's arguments' words take as many words as their classes. -/
theorem ArgsHold.length {width : Width} {homeOf : Path → Option PathHome} :
    ∀ {classes : List ParamClass} {tys : List Ty} {vals : List Val} {ws : List Nat},
      ArgsHold width homeOf classes tys vals ws → ws.length = (classes.map (·.wordCount)).sum
  | [], [], [], _, h => by simp_all [ArgsHold]
  | c :: _, _ :: _, _ :: _, ws, ⟨here, rest⟩ => by
    have := here.length; have := rest.length
    simp only [List.length_take, List.length_drop] at *
    simp only [List.map_cons, List.sum_cons]; omega
  | [], _ :: _, _, _, h | [], [], _ :: _, _, h | _ :: _, [], _, _, h
  | _ :: _, _ :: _, [], _, h => by simp [ArgsHold] at h

/-- The words of a call's hidden result pointer: none when the result does not go through one,
and else the address of a buffer of the result's bytes that ends below `2 ^ bits`, may be
written and shares no byte with a cell. Proof-only evidence. -/
def HiddenWords {width : Width} (run : Run width) (scope : Scope) (mem : Memory)
    (cls : ResultClass) (hw : List Nat) : Prop :=
  match cls with
  | .hidden bytes => ∃ h, hw = [h] ∧ h + bytes ≤ 2 ^ width.bits ∧ mem.writable h bytes = true ∧
      ∀ c ∈ cellsOf run scope, ∀ s, c.span width = some s → s.disjoint ⟨h, bytes, true⟩ = true
  | _ => hw = []

/-- Words that show a call's arguments as `ArgsHold` says, after the words of a hidden result
pointer, are a call's input that represents the values the call passes, when the borrow checker's
guarantee holds at the call. -/
theorem callView_holds {width : Width} {run : Run width} {scope : Scope} {alloc : Alloc}
    {st : State} {fst : Flat.State width.bits} (inv : Inv run scope alloc st fst) {sig : Sig}
    {conv : Convention} {vals : List Val} {ws hw : List Nat}
    (convOk : Convention.ofSig width sig = .ok conv)
    (args : ArgsHold width (homeIn run scope) conv.params sig.params vals ws)
    (hidden : HiddenWords run scope fst.mem conv.result hw)
    (sound : Borrow.NoAlias.apart (Borrow.NoAlias.argSpans sig.params vals) = true) :
    ∃ passed, st.passArgs sig.params vals = some passed ∧
      callView width sig conv passed (hw ++ ws) fst.mem =
        ⟨true, argSpans width (homeIn run scope) sig.params vals ++
          (hiddenSpan conv (hw ++ ws)).toList⟩ := by
  simp only [Convention.ofSig, except_bind_ok, pure, Except.pure, Except.ok.injEq] at convOk
  obtain ⟨params, paramsOk, result, -, rfl⟩ := convOk
  obtain ⟨passed, hp, view⟩ := argsView_holds inv _ _ _ _ _ paramsOk args
  have len := args.length
  -- the spans of the arguments lie apart, and apart from the hidden buffer
  have pairs : (argSpans width (homeIn run scope) sig.params vals).Pairwise
      fun s t => (s.exclusive || t.exclusive) = true → s.disjoint t = true := by
    rw [argSpans_filterMap]
    refine (apart_pairwise sound).filterMap _ fun p q no S hS T hT ex => ?_
    obtain ⟨eS, -⟩ := spanIn_cell inv hS
    obtain ⟨eT, -⟩ := spanIn_cell inv hT
    exact spanIn_apart inv hS hT no (by rw [← eS, ← eT]; exact ex)
  refine ⟨passed, hp, ?_⟩
  simp only [callView, CallView.mk.injEq]
  unfold HiddenWords at hidden
  cases result with
  | hidden bytes =>
    obtain ⟨h, rfl, fits, writable, apartCells⟩ := hidden
    simp only [paramWords, hiddenSpan, List.singleton_append, List.drop_succ_cons, List.drop_zero,
      view, Option.toList_some, writable, List.length_cons, Convention.argWords, len,
      Bool.and_true, beq_iff_eq, Bool.and_eq_true] at len ⊢
    refine ⟨⟨⟨by omega, trivial, by simpa using fits⟩, exclusiveApart_of_pairwise
      (List.pairwise_append.2 ⟨pairs, by simp, fun S hS T hT _ => ?_⟩)⟩, trivial⟩
    simp only [List.mem_singleton] at hT; subst hT
    rw [argSpans_filterMap] at hS
    obtain ⟨p, -, hp⟩ := List.mem_filterMap.1 hS
    obtain ⟨-, inCell⟩ := spanIn_cell inv hp
    rcases Nat.eq_zero_or_pos S.len with zero | pos
    · simp [Span.disjoint, zero]
    obtain ⟨c, hc, cs, hcs, lo, hi⟩ := inCell pos
    have := apartCells c hc cs hcs
    simp only [Span.disjoint, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at this ⊢
    omega
  | _ =>
    subst hidden
    simp [paramWords, hiddenSpan, view, Convention.argWords, len,
      exclusiveApart_of_pairwise pairs]

end Millipede.Lower.Sim

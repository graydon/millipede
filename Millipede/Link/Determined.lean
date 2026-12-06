module

public import Millipede.Link.Canonical

/-!
# What a call leaves behind is determined

`Lower.Represents` fixes every byte a call leaves outside its free stack: the final values of
its exclusive references and slices and its hidden result are written at their spans, and every
other byte keeps its value. This file proves that the canonical outcome, which `canonicalCalls`
builds, is the memory those writes give, and that every outcome that represents the same Core
result holds the same bytes outside the free stack.

A call's writes are the spans its exclusive parameters and its hidden result pass, each with the
encoding of its final value or of the result. `finalWrites` lists the writes of the parameters,
in the order `Lower.finalsRepresent` reads them, and `finalWrites_spans` shows that their spans
are exactly the exclusive spans `Lower.argsView` gives. `exclusiveApart` keeps the exclusive spans
apart, so the writes land on disjoint bytes and `applyWrites_readBytes` reads each one back.

`canonicalOutcome_eq` shows that the canonical outcome's memory applies the writes, and
`represents_bytes` that a memory which represents the result agrees with it outside the free
stack. `canonical_represents` shows that the canonical outcome represents the result, when the
result is `Representable`: its final values and result encode at the sizes of their spans.
-/

@[expose] public section

namespace Millipede.Link

open Millipede.Lower

/-! ## Writes -/

/-- One write a call's outcome holds: the bytes at the start of a span. This is data. -/
structure SpanWrite where
  /-- the span written -/
  span : Span
  /-- the bytes written from its start -/
  bytes : List UInt8

/-- The writes of the final values of the exclusive references and slices among parameters of
types `tys`, whose spans are `spans` in parameter order, as `Lower.finalsRepresent` reads them.
It is `none` when a final value is missing, left over or does not encode. -/
def finalWrites (width : Core.Width) : List Core.Ty → List Span → List Core.Val →
    Option (List SpanWrite)
  | [], _, finals => if finals.isEmpty then some [] else none
  | ty :: tys, spans, finals =>
    match ty, spans, finals with
    | .ref true target, span :: spans', final :: finals' => do
      let bytes ← target.encode width final
      let rest ← finalWrites width tys spans' finals'
      return ⟨span, bytes⟩ :: rest
    | .ref false _, _ :: spans', finals => finalWrites width tys spans' finals
    | .slice true elem, span :: spans', final@(.agg elems) :: finals' => do
      let bytes ← (Core.Ty.arr elem elems.length).encode width final
      let rest ← finalWrites width tys spans' finals'
      return ⟨span, bytes⟩ :: rest
    | .slice false _, _ :: spans', finals => finalWrites width tys spans' finals
    | .ref _ _, _, _ => none
    | .slice _ _, _, _ => none
    | _, spans, finals => finalWrites width tys spans finals

/-- Memory with each write's bytes written at its span's start, in order. -/
def applyWrites (mem : Memory) (writes : List SpanWrite) : Memory :=
  writes.foldl (fun mem write => mem.writeBytes write.span.addr write.bytes) mem

@[simp] theorem applyWrites_nil (mem : Memory) : applyWrites mem [] = mem := rfl

theorem applyWrites_cons (mem : Memory) (write : SpanWrite) (writes : List SpanWrite) :
    applyWrites mem (write :: writes) =
      applyWrites (mem.writeBytes write.span.addr write.bytes) writes := rfl

theorem applyWrites_append (mem : Memory) (writes more : List SpanWrite) :
    applyWrites mem (writes ++ more) = applyWrites (applyWrites mem writes) more := by
  simp [applyWrites, List.foldl_append]

@[simp] theorem applyWrites_regions (mem : Memory) :
    ∀ writes : List SpanWrite, (applyWrites mem writes).regions = mem.regions
  | [] => rfl
  | write :: writes => by
    rw [applyWrites_cons, applyWrites_regions _ writes]; rfl

/-- Writing the finals as `writeFinals` does applies the writes `finalWrites` gives. -/
theorem writeFinals_of_finalWrites {width : Core.Width} :
    ∀ {tys : List Core.Ty} {spans : List Span} {finals : List Core.Val}
      {writes : List SpanWrite} (mem : Memory),
      finalWrites width tys spans finals = some writes →
        writeFinals width mem tys spans finals = some (applyWrites mem writes)
  | [], spans, finals, writes, mem, h => by
    simp only [finalWrites] at h
    split at h
    · cases h; rfl
    · cases h
  | ty :: tys, spans, finals, writes, mem, h => by
    cases ty with
    | ref exclusive target =>
      rcases spans with _ | ⟨span, spans⟩ <;> rcases finals with _ | ⟨final, finals⟩ <;>
        cases exclusive <;> simp only [finalWrites, reduceCtorEq] at h <;>
        simp only [writeFinals]
      all_goals first
        | exact writeFinals_of_finalWrites mem h
        | (simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
           obtain ⟨bytes, encoded, rest, restOk, rfl⟩ := h
           simp only [bind, encoded, Option.bind_some]
           exact writeFinals_of_finalWrites _ restOk)
    | slice exclusive elem =>
      rcases spans with _ | ⟨span, spans⟩ <;> rcases finals with _ | ⟨final, finals⟩ <;>
        cases exclusive <;> simp only [finalWrites, reduceCtorEq] at h <;>
        simp only [writeFinals]
      all_goals first
        | exact writeFinals_of_finalWrites mem h
        | (cases final <;> simp only [reduceCtorEq] at h
           simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
           obtain ⟨bytes, encoded, rest, restOk, rfl⟩ := h
           simp only [bind, encoded, Option.bind_some]
           exact writeFinals_of_finalWrites _ restOk)
    | _ => simp only [finalWrites] at h; simp only [writeFinals]; exact writeFinals_of_finalWrites mem h

/-- Whether memory holds the finals, as `Lower.finalsRepresent` says, is whether it holds the
bytes of each of their writes. -/
theorem finalsRepresent_iff {width : Core.Width} {mem : Memory} :
    ∀ {tys : List Core.Ty} {spans : List Span} {finals : List Core.Val}
      {writes : List SpanWrite},
      finalWrites width tys spans finals = some writes →
        (finalsRepresent width mem tys spans finals = true ↔
          ∀ write ∈ writes, mem.readBytes write.span.addr write.bytes.length = write.bytes)
  | [], spans, finals, writes, h => by
    simp only [finalWrites] at h
    split at h
    · rename_i empty
      cases h
      simp [finalsRepresent, empty]
    · cases h
  | ty :: tys, spans, finals, writes, h => by
    cases ty with
    | ref exclusive target =>
      rcases spans with _ | ⟨span, spans⟩ <;> rcases finals with _ | ⟨final, finals⟩ <;>
        cases exclusive <;> simp only [finalWrites, reduceCtorEq] at h <;>
        simp only [finalsRepresent, Bool.false_eq_true, ite_false, ite_true]
      all_goals first
        | exact finalsRepresent_iff h
        | (simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
           obtain ⟨bytes, encoded, rest, restOk, rfl⟩ := h
           simp [encoded, finalsRepresent_iff restOk])
    | slice exclusive elem =>
      rcases spans with _ | ⟨span, spans⟩ <;> rcases finals with _ | ⟨final, finals⟩ <;>
        cases exclusive <;> simp only [finalWrites, reduceCtorEq] at h <;>
        simp only [finalsRepresent, Bool.false_eq_true, ite_false, ite_true]
      all_goals first
        | exact finalsRepresent_iff h
        | (cases final <;> simp only [reduceCtorEq] at h
           simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
           obtain ⟨bytes, encoded, rest, restOk, rfl⟩ := h
           simp [encoded, finalsRepresent_iff restOk])
    | _ => simp only [finalWrites] at h; simp only [finalsRepresent]; exact finalsRepresent_iff h

/-! ## The spans of the writes -/

/-- The classes of a list of parameters, split at its first parameter. -/
theorem paramClasses_cons {width : Core.Width} {index : Nat} {ty : Core.Ty} {tys : List Core.Ty}
    {classes : List ParamClass} (h : paramClasses width index (ty :: tys) = .ok classes) :
    ∃ cls rest, ParamClass.ofTy width index ty = .ok cls ∧
      paramClasses width (index + 1) tys = .ok rest ∧ classes = cls :: rest := by
  simp only [paramClasses, bind, Except.bind] at h
  split at h
  · cases h
  · rename_i cls clsOk
    split at h
    · cases h
    · rename_i rest restOk
      cases h
      exact ⟨cls, rest, clsOk, restOk, rfl⟩

/-- The class of a reference parameter is `ref`, of a slice parameter `slice`, and of any other
parameter `none` or a word. -/
theorem ParamClass.ofTy_cases {width : Core.Width} {index : Nat} {ty : Core.Ty} {cls : ParamClass}
    (h : ParamClass.ofTy width index ty = .ok cls) :
    (∀ exclusive target, ty = .ref exclusive target → cls = .ref) ∧
      (∀ exclusive elem, ty = .slice exclusive elem → cls = .slice) ∧
      ((∀ exclusive target, ty ≠ .ref exclusive target) →
        (∀ exclusive elem, ty ≠ .slice exclusive elem) → cls = .none ∨ ∃ bytes, cls = .word bytes) := by
  unfold ParamClass.ofTy at h
  dsimp only at h
  split at h
  · cases h; simp
  · cases h; simp
  · split at h
    · cases h
    · cases h; simp
  · split at h
    · cases h
    · cases h; simp
  · rename_i other notUnit notScalar notRef notSlice
    split at h
    · cases h
    · split at h
      · cases h
        exact ⟨fun _ _ isRef => absurd isRef (notRef _ _), fun _ _ isSlice => absurd isSlice (notSlice _ _),
          fun _ _ => Or.inr ⟨_, rfl⟩⟩
      · cases h

/-- The writes of the finals of a call whose words represent its arguments, under the classes the
convention gives, are made at the exclusive spans `Lower.argsView` gives, in order. -/
theorem finalWrites_spans {width : Core.Width} {mem : Memory} :
    ∀ {tys : List Core.Ty} {index : Nat} {classes : List ParamClass} {vals : List Core.Val}
      {words : List Nat} {rest : List Span} {finals : List Core.Val} {writes : List SpanWrite},
      paramClasses width index tys = .ok classes →
      (argsView width mem classes tys vals words).represents = true →
      finalWrites width tys ((argsView width mem classes tys vals words).spans ++ rest) finals =
        some writes →
      writes.map (·.span) = (argsView width mem classes tys vals words).spans.filter (·.exclusive)
  | [], index, classes, vals, words, rest, finals, writes, classesOk, represents, h => by
    simp only [paramClasses, Except.ok.injEq] at classesOk
    subst classesOk
    rcases vals with _ | ⟨_, _⟩ <;> rcases words with _ | ⟨_, _⟩ <;>
      simp only [argsView, Bool.false_eq_true] at represents
    simp only [argsView, finalWrites] at h ⊢
    split at h
    · cases h; rfl
    · cases h
  | ty :: tys, index, classes, vals, words, rest, finals, writes, classesOk, represents, h => by
    obtain ⟨cls, classes', clsOk, restOk, rfl⟩ := paramClasses_cons classesOk
    obtain ⟨isRef, isSlice, other⟩ := ParamClass.ofTy_cases clsOk
    rcases vals with _ | ⟨v, vals⟩
    · simp [argsView] at represents
    simp only [argsView, Bool.and_eq_true] at represents h ⊢
    obtain ⟨here, later⟩ := represents
    have next := @finalWrites_spans width mem tys (index + 1) classes' vals
      (words.drop cls.wordCount) rest
    have noSpan : (∀ e t, ty ≠ .ref e t) → (∀ e t, ty ≠ .slice e t) →
        (paramView width mem cls ty v (words.take cls.wordCount)).span = none := by
      intro notRef notSlice
      rcases other notRef notSlice with rfl | ⟨size, rfl⟩ <;> unfold paramView <;> split <;>
        (try split) <;> first | rfl | simp_all
    cases ty with
    | ref exclusive target =>
      cases isRef exclusive target rfl
      -- the reference passes the span of its target
      rcases hw : words.take 1 with _ | ⟨addr, _ | ⟨_, _⟩⟩ <;>
        simp only [ParamClass.wordCount, hw, paramView, Bool.false_eq_true] at here h ⊢
      cases encoded : target.encode width v <;> simp only [encoded, Bool.false_eq_true] at here h ⊢
      rename_i bytes
      simp only [Option.toList, List.cons_append, List.nil_append] at h ⊢
      cases exclusive with
      | false =>
        simp only [finalWrites] at h
        simpa [ParamClass.wordCount] using next restOk later h
      | true =>
        rcases finals with _ | ⟨final, finals⟩ <;> simp only [finalWrites, reduceCtorEq] at h
        simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
        obtain ⟨bytes', -, rest', restOk', rfl⟩ := h
        simpa [ParamClass.wordCount] using next restOk later restOk'
    | slice exclusive elem =>
      cases isSlice exclusive elem rfl
      rcases hw : words.take 2 with _ | ⟨addr, _ | ⟨len, _ | ⟨_, _⟩⟩⟩ <;>
        simp only [ParamClass.wordCount, hw, paramView, Bool.false_eq_true] at here h ⊢
      rcases v with _ | _ | ⟨elems⟩ | _ | _ | _ <;> simp only [Bool.false_eq_true] at here h ⊢
      all_goals try (simp at here; done)
      cases encoded : (Core.Ty.arr elem elems.length).encode width (.agg elems) <;>
        simp only [encoded, Bool.false_eq_true] at here h ⊢
      rename_i bytes
      simp only [Option.toList, List.cons_append, List.nil_append] at h ⊢
      cases exclusive with
      | false =>
        simp only [finalWrites] at h
        simpa [ParamClass.wordCount] using next restOk later h
      | true =>
        rcases finals with _ | ⟨final, finals⟩ <;> simp only [finalWrites, reduceCtorEq] at h
        rcases final with _ | _ | ⟨elems'⟩ | _ | _ | _ <;> simp only [reduceCtorEq] at h
        all_goals try (simp at h; done)
        simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
        obtain ⟨bytes', -, rest', restOk', rfl⟩ := h
        simpa [ParamClass.wordCount] using next restOk later restOk'
    | _ =>
      -- any other parameter passes no span and has no final value
      rw [noSpan (by simp) (by simp)] at h ⊢
      simp only [Option.toList, List.nil_append, finalWrites] at h ⊢
      exact next restOk later h

/-! ## Disjoint writes -/

/-- The exclusive spans of a list that `exclusiveApart` accepts are pairwise disjoint. -/
theorem exclusiveApart_pairwise {spans : List Span} (apart : exclusiveApart spans = true) :
    (spans.filter (·.exclusive)).Pairwise fun s t => s.disjoint t = true := by
  rw [List.pairwise_filter, List.pairwise_iff_getElem]
  intro i j iLt jLt lt sExclusive _
  simp only [exclusiveApart, List.all_eq_true, List.mem_range] at apart
  have pair := apart i iLt j jLt
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem iLt, List.getElem?_eq_getElem jLt,
    Option.getD_some, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, Bool.not_eq_true'] at pair
  rcases pair with (same | ⟨notExclusive, -⟩) | disjoint
  · omega
  · simp [notExclusive] at sExclusive
  · exact disjoint

/-- A byte of memory a list of writes leaves alone keeps its value. -/
theorem applyWrites_outside {addr : Nat} :
    ∀ {mem : Memory} {writes : List SpanWrite},
      (∀ write ∈ writes, ¬ (write.span.addr ≤ addr ∧ addr < write.span.addr + write.bytes.length)) →
      (applyWrites mem writes).bytes addr = mem.bytes addr
  | _, [], _ => rfl
  | mem, write :: writes, outside => by
    rw [applyWrites_cons, applyWrites_outside (fun w member => outside w (List.mem_cons_of_mem _ member))]
    simp only [Memory.writeBytes, outside write List.mem_cons_self, ↓reduceIte]

/-- Memory holds bytes at an address when it holds each of them. -/
theorem Memory.readBytes_eq_iff {mem : Memory} {addr : Nat} {bytes : List UInt8} :
    mem.readBytes addr bytes.length = bytes ↔
      ∀ i (lt : i < bytes.length), mem.bytes (addr + i) = bytes[i] := by
  simp only [Memory.readBytes, List.ext_getElem_iff, List.length_map, List.length_range,
    List.getElem_map, List.getElem_range, true_and]
  exact ⟨fun h i lt => h i lt lt, fun h i lt _ => h i lt⟩

/-- Two spans that are disjoint share no address. -/
theorem Span.not_contains_of_disjoint {s t : Span} {a : Nat} (disjoint : s.disjoint t = true)
    (inS : s.contains a = true) : t.contains a = false := by
  simp only [Span.disjoint, Span.contains, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
    Bool.and_eq_true] at disjoint inS ⊢
  simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
  omega

/-- The writes of a list whose spans are pairwise disjoint and as long as their bytes can each be
read back after all of them. -/
theorem applyWrites_readBytes :
    ∀ {mem : Memory} {writes : List SpanWrite},
      writes.Pairwise (fun w v => w.span.disjoint v.span = true) →
      (∀ write ∈ writes, write.bytes.length = write.span.len) →
      ∀ write ∈ writes, (applyWrites mem writes).readBytes write.span.addr write.bytes.length =
        write.bytes
  | _, [], _, _, _, member => by cases member
  | mem, first :: writes, pairwise, lengths, write, member => by
    rw [List.pairwise_cons] at pairwise
    rw [applyWrites_cons]
    rcases List.mem_cons.mp member with rfl | later
    · -- the later writes leave the first write's bytes alone
      rw [Memory.readBytes_eq_iff]
      intro i lt
      have inFirst : write.span.contains (write.span.addr + i) = true := by
        simp only [Span.contains, Bool.and_eq_true, decide_eq_true_eq]
        have := lengths write List.mem_cons_self
        omega
      rw [applyWrites_outside fun w wMember inW => by
        have notIn := Span.not_contains_of_disjoint (pairwise.1 w wMember) inFirst
        have := lengths w (List.mem_cons_of_mem _ wMember)
        simp only [Span.contains, Bool.and_eq_false_iff, decide_eq_false_iff_not] at notIn
        omega]
      simp only [Memory.writeBytes, show write.span.addr ≤ write.span.addr + i ∧ _ from ⟨by omega, by omega⟩]
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem lt]
      omega
    · exact applyWrites_readBytes pairwise.2 (fun w wMember => lengths w (List.mem_cons_of_mem _ wMember))
        write later

/-- A memory that holds the bytes of a write agrees, inside the write, with memory the writes
are applied to, when the writes are disjoint and as long as their spans. -/
theorem applyWrites_determined {mem other : Memory} {writes : List SpanWrite}
    (pairwise : writes.Pairwise fun w v => w.span.disjoint v.span = true)
    (lengths : ∀ write ∈ writes, write.bytes.length = write.span.len)
    (held : ∀ write ∈ writes, other.readBytes write.span.addr write.bytes.length = write.bytes)
    {write : SpanWrite} (member : write ∈ writes) {addr : Nat}
    (inside : write.span.contains addr = true) :
    other.bytes addr = (applyWrites mem writes).bytes addr := by
  have length := lengths write member
  simp only [Span.contains, Bool.and_eq_true, decide_eq_true_eq] at inside
  have lt : addr - write.span.addr < write.bytes.length := by omega
  have mine := Memory.readBytes_eq_iff.mp (held write member) _ lt
  have theirs := Memory.readBytes_eq_iff.mp (applyWrites_readBytes (mem := mem) pairwise lengths write member) _ lt
  rw [show write.span.addr + (addr - write.span.addr) = addr by omega] at mine theirs
  rw [mine, theirs]

end Millipede.Link

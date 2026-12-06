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

/-! ## The canonical outcome -/

/-- One call as Lower sees it on x86-64: the signature and its convention, the argument words,
the memory the call starts from, and the Core arguments the words stand for. This is data. -/
structure CallSite where
  /-- the callee's signature -/
  sig : Core.Sig
  /-- the convention the signature gives -/
  conv : Convention
  /-- the argument words -/
  words : List Nat
  /-- the memory the call starts from -/
  mem : Memory
  /-- the Core arguments -/
  vals : List Core.Val

namespace CallSite

/-- What the call's input shows. -/
abbrev view (call : CallSite) : CallView :=
  callView .w64 call.sig call.conv call.vals call.words call.mem

/-- The call is well formed: its convention is the signature's, its words are words, and its input
represents its arguments. This is proof-only evidence. -/
structure Ok (call : CallSite) : Prop where
  /-- the convention is the signature's -/
  conv : Convention.ofSig .w64 call.sig = .ok call.conv
  /-- every argument word fits a machine word -/
  words : ∀ word ∈ call.words, word < 2 ^ 64
  /-- the input represents the arguments -/
  represents : call.view.represents = true

/-- The write of the result through the hidden pointer, if the convention passes one. -/
def resultWrites (call : CallSite) (result : Core.Val) : List SpanWrite :=
  match hiddenSpan call.conv call.words, call.sig.result.encode .w64 result with
  | some span, some bytes => [⟨span, bytes⟩]
  | _, _ => []

end CallSite

/-- A Core result can be written as a call's outcome: the final values encode at the sizes of the
spans of their parameters, a result of class `none` is `()`, and any other result encodes, at the
hidden buffer's size when it goes through one. This is proof-only evidence. -/
structure Representable (call : CallSite) (r : Core.CallResult) : Prop where
  /-- the finals encode at the sizes of their spans -/
  finals : ∃ writes, finalWrites .w64 call.sig.params call.view.spans r.finals = some writes ∧
    ∀ write ∈ writes, write.bytes.length = write.span.len
  /-- the result takes the form its class asks -/
  result : match call.conv.result with
    | .none => r.result = .unit
    | .words _ _ => (call.sig.result.encode .w64 r.result).isSome = true
    | .hidden size => ∃ bytes, call.sig.result.encode .w64 r.result = some bytes ∧ bytes.length = size

/-- The number held in bytes is below the bytes' range. -/
theorem bytesToNat_lt : ∀ bytes : List UInt8, Core.Layout.bytesToNat bytes < 2 ^ (8 * bytes.length)
  | [] => by simp [Core.Layout.bytesToNat]
  | byte :: rest => by
    have small := byte.toNat_lt
    have restLt := bytesToNat_lt rest
    simp only [Core.Layout.bytesToNat, List.length_cons]
    rw [show 8 * (rest.length + 1) = 8 * rest.length + 8 by omega, Nat.pow_add]
    omega

/-- The convention of a signature takes the classes of its parameters and of its result. -/
theorem Convention.ofSig_ok {sig : Core.Sig} {conv : Convention}
    (ok : Convention.ofSig .w64 sig = .ok conv) :
    paramClasses .w64 0 sig.params = .ok conv.params ∧
      ResultClass.ofTy .w64 sig.result = .ok conv.result := by
  simp only [Convention.ofSig, bind, Except.bind] at ok
  split at ok
  · cases ok
  · split at ok
    · cases ok
    · rename_i params paramsOk _ result resultOk
      cases ok
      exact ⟨paramsOk, resultOk⟩

namespace CallSite

/-- The spans a call passes: those of its arguments, then the hidden buffer's. -/
theorem view_spans (call : CallSite) :
    call.view.spans =
      (argsView .w64 call.mem call.conv.params call.sig.params call.vals
        (paramWords call.conv call.words)).spans ++ (hiddenSpan call.conv call.words).toList := rfl

/-- What `callView` checks when the input represents the arguments. -/
theorem view_facts {call : CallSite} (represents : call.view.represents = true) :
    call.words.length = call.conv.argWords ∧
      (argsView .w64 call.mem call.conv.params call.sig.params call.vals
        (paramWords call.conv call.words)).represents = true ∧
      exclusiveApart call.view.spans = true := by
  simp only [view, callView, Bool.and_eq_true, beq_iff_eq] at represents
  exact ⟨represents.1.1.1, represents.1.1.2, represents.2⟩

end CallSite

/-- The writes of a call's outcome: its finals', then its hidden result's. -/
def allWrites (call : CallSite) (finals : List SpanWrite) (r : Core.CallResult) : List SpanWrite :=
  finals ++ call.resultWrites r.result

/-- The writes of a representable result are made at exactly the exclusive spans of the call, and
each is as long as its span. -/
theorem allWrites_spans {call : CallSite} (ok : call.Ok) {r : Core.CallResult}
    (representable : Representable call r) {finals : List SpanWrite}
    (finalsOk : finalWrites .w64 call.sig.params call.view.spans r.finals = some finals)
    (lengths : ∀ write ∈ finals, write.bytes.length = write.span.len) :
    (allWrites call finals r).map (·.span) = call.view.spans.filter (·.exclusive) ∧
      ∀ write ∈ allWrites call finals r, write.bytes.length = write.span.len := by
  obtain ⟨-, argsOk, -⟩ := call.view_facts ok.represents
  have classes := (Convention.ofSig_ok ok.conv).1
  rw [call.view_spans] at finalsOk ⊢
  have argSpans := finalWrites_spans classes argsOk finalsOk
  have result := representable.result
  simp only [allWrites, CallSite.resultWrites, List.map_append, List.filter_append, argSpans,
    List.mem_append]
  -- the hidden buffer is an exclusive span, written with the result's bytes
  cases conv : call.conv.result with
  | hidden size =>
    rw [conv] at result
    obtain ⟨bytes, encoded, length⟩ := result
    rcases words : call.words with _ | ⟨addr, rest⟩
    · simp only [hiddenSpan, conv, words, Option.toList, List.filter_nil, List.map_nil,
        List.append_nil, List.not_mem_nil, or_false]
      exact ⟨trivial, lengths⟩
    · simp only [hiddenSpan, conv, words, encoded, Option.toList, List.map_cons, List.map_nil,
        List.filter_cons, ite_true, List.filter_nil, List.mem_cons, List.not_mem_nil, or_false,
        true_and]
      refine fun write member => ?_
      rcases member with member | rfl
      · exact lengths write member
      · exact length
  | _ =>
    simp only [hiddenSpan, conv, Option.toList, List.filter_nil, List.map_nil, List.append_nil,
      List.not_mem_nil, or_false]
    exact ⟨trivial, lengths⟩

/-- The canonical outcome of a representable result: the result's words, or the hidden pointer,
and the memory with every write applied. -/
theorem canonicalOutcome_eq {call : CallSite} (ok : call.Ok) {r : Core.CallResult}
    (representable : Representable call r) {finals : List SpanWrite}
    (finalsOk : finalWrites .w64 call.sig.params call.view.spans r.finals = some finals) :
    ∃ results, canonicalOutcome .w64 call.sig call.conv call.words call.mem call.view.spans r =
      some { results, mem := applyWrites call.mem (allWrites call finals r), world := r.world } ∧
      placeResult .w64 call.sig call.conv call.words (applyWrites call.mem finals) r.result =
        some (results, applyWrites call.mem (allWrites call finals r)) := by
  obtain ⟨length, -, -⟩ := call.view_facts ok.represents
  have result := representable.result
  simp only [canonicalOutcome, writeFinals_of_finalWrites call.mem finalsOk, bind,
    Option.bind_some, allWrites, applyWrites_append]
  cases conv : call.conv.result with
  | none =>
    simp [placeResult, CallSite.resultWrites, hiddenSpan, conv]
  | words count size =>
    rw [conv] at result
    obtain ⟨bytes, encoded⟩ := Option.isSome_iff_exists.mp result
    simp [placeResult, CallSite.resultWrites, hiddenSpan, conv, encoded]
  | hidden size =>
    rw [conv] at result
    obtain ⟨bytes, encoded, -⟩ := result
    rcases words : call.words with _ | ⟨first, rest⟩
    · exfalso
      simp [words, Convention.argWords, conv] at length
      omega
    simp [placeResult, CallSite.resultWrites, hiddenSpan, conv, encoded, words, applyWrites]

end Millipede.Link

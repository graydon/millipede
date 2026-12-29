module

public import Millipede.Link.Canonical
public import Millipede.Compile.CCallProof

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

namespace Millipede.Link

open Millipede.Lower

/-! ## Writes -/

/-- One write a call's outcome holds: the bytes at the start of a span. This is data. -/
public structure SpanWrite where
  /-- the span written -/
  span : Span
  /-- the bytes written from its start -/
  bytes : List UInt8

/-- The writes of the final values of the exclusive references and slices among parameters of
types `tys`, whose spans are `spans` in parameter order, as `Lower.finalsRepresent` reads them.
It is `none` when a final value is missing, left over or does not encode. -/
@[expose]
public def finalWrites (width : Core.Width) :
    List Core.Ty → List Span → List Core.Val → Option (List SpanWrite)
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
@[expose]
public def applyWrites (mem : Memory) (writes : List SpanWrite) : Memory :=
  writes.foldl (fun mem write => mem.writeBytes write.span.addr write.bytes) mem

/-- Applying no writes leaves memory unchanged. -/
@[simp]
theorem applyWrites_nil (mem : Memory) : applyWrites mem [] = mem :=
  rfl

/-- Applying a write followed by more writes applies the first write and then the rest. -/
theorem applyWrites_cons (mem : Memory) (write : SpanWrite) (writes : List SpanWrite) :
    applyWrites mem (write :: writes) =
      applyWrites (mem.writeBytes write.span.addr write.bytes) writes :=
  rfl

/-- Applying concatenated write lists applies the first list and then the second. -/
theorem applyWrites_append (mem : Memory) (writes more : List SpanWrite) :
    applyWrites mem (writes ++ more) = applyWrites (applyWrites mem writes) more := by
  simp [applyWrites, List.foldl_append]

/-- Applying writes preserves the memory's regions. -/
@[simp]
theorem applyWrites_regions (mem : Memory) :
    ∀ writes : List SpanWrite, (applyWrites mem writes).regions = mem.regions
  | [] => rfl
  | write :: writes => by
    rw [applyWrites_cons, applyWrites_regions _ writes]
    rfl

/-- Writing the finals as `writeFinals` does applies the writes `finalWrites` gives. -/
theorem writeFinals_of_finalWrites {width : Core.Width} :
    ∀ {tys : List Core.Ty} {spans : List Span} {finals : List Core.Val} {writes : List SpanWrite}
      (mem : Memory),
      finalWrites width tys spans finals = some writes →
        writeFinals width mem tys spans finals = some (applyWrites mem writes) := by
  intro tys spans finals writes mem h
  induction tys generalizing spans finals writes mem with
  | nil =>
    simp only [finalWrites] at h
    split at h <;> cases h
    rfl
  | cons ty tys ih =>
    cases ty with
    | ref exclusive
      _ =>
      rcases spans with _ | ⟨_, _⟩ <;> rcases finals with _ | ⟨_, _⟩ <;> cases exclusive <;>
        simp only [finalWrites, writeFinals, reduceCtorEq] at h ⊢
      all_goals
        first
        | exact ih mem h
        | ( obtain ⟨_, enc, hBind⟩ := by simpa [bind, Option.bind_eq_some_iff] using h
            obtain ⟨_, restOk, rfl⟩ := hBind
            simp only [bind, enc, Option.bind_some]
            exact ih _ restOk)
    | slice exclusive
      _ =>
      rcases spans with _ | ⟨_, _⟩ <;> rcases finals with _ | ⟨final, _⟩ <;> cases exclusive <;>
        simp only [finalWrites, writeFinals, reduceCtorEq] at h ⊢
      all_goals
        first
        | exact ih mem h
        | ( cases final <;> simp only [reduceCtorEq] at h
            obtain ⟨_, enc, hBind⟩ := by simpa [bind, Option.bind_eq_some_iff] using h
            obtain ⟨_, restOk, rfl⟩ := hBind
            simp only [bind, enc, Option.bind_some]
            exact ih _ restOk)
    | _ => exact ih mem h

/-- Whether memory holds the finals, as `Lower.finalsRepresent` says, is whether it holds the
bytes of each of their writes. -/
theorem finalsRepresent_iff {width : Core.Width} {mem : Memory} :
    ∀ {tys : List Core.Ty} {spans : List Span} {finals : List Core.Val} {writes : List SpanWrite},
      finalWrites width tys spans finals = some writes →
        (finalsRepresent width mem tys spans finals = true ↔
          ∀ write ∈ writes, mem.readBytes write.span.addr write.bytes.length = write.bytes) := by
  intro tys spans finals writes h
  induction tys generalizing spans finals writes with
  | nil =>
    simp only [finalWrites] at h
    split at h <;> cases h
    simp [finalsRepresent, ‹_›]
  | cons ty tys ih =>
    cases ty with
    | ref exclusive
      _ =>
      rcases spans with _ | ⟨_, _⟩ <;> rcases finals with _ | ⟨_, _⟩ <;> cases exclusive <;>
        simp only [finalWrites, finalsRepresent, Bool.false_eq_true, ite_false, reduceCtorEq] at h ⊢
      all_goals
        first
        | exact ih h
        | ( obtain ⟨_, enc, hBind⟩ := by simpa [bind, Option.bind_eq_some_iff] using h
            obtain ⟨_, restOk, rfl⟩ := hBind
            simp only [enc, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, List.mem_cons,
              forall_eq_or_imp, ih restOk])
    | slice exclusive
      _ =>
      rcases spans with _ | ⟨_, _⟩ <;> rcases finals with _ | ⟨final, _⟩ <;> cases exclusive <;>
        simp only [finalWrites, finalsRepresent, Bool.false_eq_true, ite_false, reduceCtorEq] at h ⊢
      all_goals
        first
        | exact ih h
        | ( cases final <;> simp only [reduceCtorEq] at h
            obtain ⟨_, enc, hBind⟩ := by simpa [bind, Option.bind_eq_some_iff] using h
            obtain ⟨_, restOk, rfl⟩ := hBind
            simp only [enc, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, List.mem_cons,
              forall_eq_or_imp, ih restOk])
    | _ => exact ih h

/-! ## The spans of the writes -/

/-- Proof-only evidence splitting `paramClasses` on a non-empty parameter list into head class and
tail classes. -/
public structure ParamClassesCons (width : Core.Width) (index : Nat) (ty : Core.Ty)
    (tys : List Core.Ty) (classes : List ParamClass) (cls : ParamClass) (rest : List ParamClass) :
    Prop where
  /-- the head parameter's class -/
  headOk : ParamClass.ofTy width index ty = .ok cls
  /-- the tail parameter classes -/
  tailOk : paramClasses width (index + 1) tys = .ok rest
  /-- `classes` equals `cls :: rest` -/
  eq : classes = cls :: rest

/-- The classes of a list of parameters, split at its first parameter. -/
public theorem paramClasses_cons {width : Core.Width} {index : Nat} {ty : Core.Ty}
    {tys : List Core.Ty} {classes : List ParamClass}
    (h : paramClasses width index (ty :: tys) = .ok classes) :
    ∃ cls rest, ParamClassesCons width index ty tys classes cls rest := by
  simp only [paramClasses, bind, Except.bind] at h
  split at h
  · cases h
  · rename_i cls clsOk
    split at h
    · cases h
    · rename_i rest restOk
      cases h
      exact ⟨cls, rest, ⟨clsOk, restOk, rfl⟩⟩

/-- The class of a reference parameter is `ref`, of a slice parameter `slice`, and of any other
parameter `none`, `wide` or a word. -/
theorem ParamClass.ofTy_cases {width : Core.Width} {index : Nat} {ty : Core.Ty} {cls : ParamClass}
    (h : ParamClass.ofTy width index ty = .ok cls) :
    (∀ exclusive target, ty = .ref exclusive target → cls = .ref) ∧
      (∀ exclusive elem, ty = .slice exclusive elem → cls = .slice) ∧
      ((∀ exclusive target, ty ≠ .ref exclusive target) →
        (∀ exclusive elem, ty ≠ .slice exclusive elem) →
        cls = .none ∨ cls = .wide ∨ ∃ bytes, cls = .word bytes) := by
  unfold ParamClass.ofTy at h
  dsimp only at h
  split at h
  · cases h
    simp
  · cases h
    split <;> simp
  · split at h <;> cases h
    simp
  · split at h <;> cases h
    simp
  · rename_i other notUnit notScalar notRef notSlice
    split at h
    · cases h
    split at h <;> cases h
    exact
      ⟨fun _ _ isRef => absurd isRef (notRef _ _), fun _ _ isSlice => absurd isSlice (notSlice _ _),
        fun _ _ => .inr (.inr ⟨_, rfl⟩)⟩

/-- A non-reference, non-slice parameter class passes no span in `paramView`. -/
private theorem paramView_span_none {width : Core.Width} {mem : Memory} {cls : ParamClass}
    {ty : Core.Ty} {vw : Core.Val × List Nat}
    (hNonByRef :
      (∀ e t, ty ≠ .ref e t) ∧
        (∀ e t, ty ≠ .slice e t) ∧ (cls = .none ∨ cls = .wide ∨ ∃ bytes, cls = .word bytes)) :
    (paramView width mem cls ty vw.1 vw.2).span = none := by
  rcases hNonByRef with ⟨notRef, notSlice, other⟩
  rcases other with rfl | rfl | ⟨bytes, rfl⟩ <;> unfold paramView <;> split <;> (try split) <;>
    first
    | rfl
    | simp_all

/-- The writes of the finals of a call whose words represent its arguments, under the classes the
convention gives, are made at the exclusive spans `Lower.argsView` gives, in order. -/
theorem finalWrites_spans {width : Core.Width} {mem : Memory} :
    ∀ {tys : List Core.Ty} {index : Nat} {classes : List ParamClass} {vals : List Core.Val}
      {words : List Nat} {rest : List Span} {finals : List Core.Val} {writes : List SpanWrite},
      paramClasses width index tys = .ok classes →
        (argsView width mem classes tys vals words).represents = true →
        finalWrites width tys ((argsView width mem classes tys vals words).spans ++ rest) finals =
          some writes →
        writes.map (·.span) =
          (argsView width mem classes tys vals words).spans.filter (·.exclusive) := by
  intro tys index classes vals words rest finals writes classesOk represents h
  induction tys generalizing index classes vals words rest finals writes with
  | nil =>
    simp only [paramClasses, Except.ok.injEq] at classesOk
    subst classesOk
    rcases vals with _ | ⟨_, _⟩ <;> rcases words with _ | ⟨_, _⟩ <;>
      simp only [argsView, Bool.false_eq_true] at represents
    simp only [argsView, finalWrites] at h ⊢
    split at h <;> cases h
    rfl
  | cons ty tys ih =>
    obtain ⟨cls, classes', consOk⟩ := paramClasses_cons classesOk
    have clsOk := consOk.headOk
    have restOk := consOk.tailOk
    have hEq := consOk.eq
    subst hEq
    obtain ⟨isRef, isSlice, other⟩ := ParamClass.ofTy_cases clsOk
    rcases vals with _ | ⟨v, vals⟩
    · simp [argsView] at represents
    simp only [argsView, Bool.and_eq_true] at represents h ⊢
    obtain ⟨here, later⟩ := represents
    cases ty with
    | ref exclusive target =>
      cases isRef exclusive target rfl
      rcases hw : words.take 1 with _ | ⟨addr, _ | ⟨_, _⟩⟩ <;>
        simp only [ParamClass.wordCount, hw, paramView, Bool.false_eq_true] at here h ⊢
      cases encoded : target.encode width v <;> simp only [encoded, Bool.false_eq_true] at here h ⊢
      simp only [Option.toList, List.cons_append, List.nil_append] at h ⊢
      cases exclusive
      · simpa [ParamClass.wordCount] using ih restOk later h
      · rcases finals with _ | ⟨_, _⟩ <;> simp only [finalWrites, reduceCtorEq] at h
        simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
        obtain ⟨_, -, hBind⟩ := h
        obtain ⟨_, restOk', rfl⟩ := hBind
        simpa [ParamClass.wordCount] using ih restOk later restOk'
    | slice exclusive elem =>
      cases isSlice exclusive elem rfl
      rcases hw : words.take 2 with _ | ⟨addr, _ | ⟨len, _ | ⟨_, _⟩⟩⟩ <;>
        simp only [ParamClass.wordCount, hw, paramView, Bool.false_eq_true] at here h ⊢
      cases v with
      | agg
        elems =>
        cases encoded : (Core.Ty.arr elem elems.length).encode width (.agg elems) <;>
          simp only [encoded, Bool.false_eq_true] at here h ⊢
        simp only [Option.toList, List.cons_append, List.nil_append] at h ⊢
        cases exclusive
        · simpa [ParamClass.wordCount] using ih restOk later h
        · rcases finals with _ | ⟨final, _⟩ <;> simp only [finalWrites, reduceCtorEq] at h
          cases final <;> simp only [reduceCtorEq] at h
          obtain ⟨_, -, hBind⟩ := by simpa [bind, Option.bind_eq_some_iff] using h
          obtain ⟨_, restOk', rfl⟩ := hBind
          simpa [ParamClass.wordCount] using ih restOk later restOk'
      | _ => simp at here
    | _ =>
      rw [paramView_span_none (vw := (v, words.take cls.wordCount))
          ⟨by simp, by simp, other (by simp) (by simp)⟩] at h ⊢
      exact ih restOk later h

/-! ## Disjoint writes -/

/-- A byte of memory a list of writes leaves alone keeps its value. -/
theorem applyWrites_outside {addr : Nat} :
    ∀ {mem : Memory} {writes : List SpanWrite},
      (∀ write ∈ writes, ¬(write.span.addr ≤ addr ∧ addr < write.span.addr + write.bytes.length)) →
        (applyWrites mem writes).bytes addr = mem.bytes addr
  | _, [], _ => rfl
  | mem, write :: writes, outside => by
    rw [applyWrites_cons,
      applyWrites_outside (fun w member => outside w (List.mem_cons_of_mem _ member))]
    simp only [Memory.writeBytes, outside write List.mem_cons_self, ↓reduceIte]

/-- Memory holds bytes at an address when it holds each of them. -/
public theorem Memory.readBytes_eq_iff {mem : Memory} {addr : Nat} {bytes : List UInt8} :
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
        ∀ write ∈ writes,
          (applyWrites mem writes).readBytes write.span.addr write.bytes.length = write.bytes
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
      simp only [Memory.writeBytes,
        show
            (write.span.addr ≤ write.span.addr + i ∧
                write.span.addr + i < write.span.addr + write.bytes.length) =
              True
            from eq_true ⟨by omega, by omega⟩,
        ite_true, Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem lt,
        Option.getD_some]
    · exact
        applyWrites_readBytes pairwise.2
          (fun w wMember => lengths w (List.mem_cons_of_mem _ wMember)) write later

/-- Proof-only hypothesis bundle for `applyWrites_determined`. -/
private structure WritesHeld (other : Memory) where
  /-- the list of span writes -/
  writes : List SpanWrite
  /-- writes are pairwise disjoint -/
  pairwise : writes.Pairwise fun w v => w.span.disjoint v.span = true
  /-- each write's byte list matches its span length -/
  lengths : ∀ write ∈ writes, write.bytes.length = write.span.len
  /-- `other` holds the bytes of every write -/
  held : ∀ write ∈ writes, other.readBytes write.span.addr write.bytes.length = write.bytes

/-- A memory that holds the bytes of a write agrees, inside the write, with memory the writes
are applied to, when the writes are disjoint and as long as their spans. -/
private theorem applyWrites_determined {mem other : Memory} (hw : WritesHeld other)
    {write : SpanWrite} (member : write ∈ hw.writes) {addr : Nat}
    (inside : write.span.contains addr = true) :
    other.bytes addr = (applyWrites mem hw.writes).bytes addr := by
  have length := hw.lengths write member
  simp only [Span.contains, Bool.and_eq_true, decide_eq_true_eq] at inside
  have lt : addr - write.span.addr < write.bytes.length := by omega
  have mine := Memory.readBytes_eq_iff.mp (hw.held write member) _ lt
  have theirs :=
    Memory.readBytes_eq_iff.mp
      (applyWrites_readBytes (mem := mem) hw.pairwise hw.lengths write member) _ lt
  rw [show write.span.addr + (addr - write.span.addr) = addr by omega] at mine theirs
  rw [mine, theirs]

/-! ## The canonical outcome -/

/-- One call as Lower sees it on x86-64: the signature and its convention, the argument words,
the memory the call starts from, and the Core arguments the words stand for. This is data. -/
public structure CallSite where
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
public abbrev view (call : CallSite) (width : Core.Width := .w64) : CallView :=
  callView width call.sig call.conv call.vals call.words call.mem

/-- The call is well formed: its convention is the signature's, its words are words, and its input
represents its arguments. This is proof-only evidence. -/
public structure Ok (call : CallSite) (width : Core.Width := .w64) : Prop where
  /-- the convention is the signature's -/
  conv : Convention.ofSig width call.sig = .ok call.conv
  /-- every argument word fits a machine word -/
  words : ∀ word ∈ call.words, word < 2 ^ width.bits
  /-- the input represents the arguments -/
  represents : (call.view width).represents = true

/-- The write of the result through the hidden pointer, if the convention passes one. -/
@[expose]
public def resultWrites (call : CallSite) (result : Core.Val) (width : Core.Width := .w64) :
    List SpanWrite :=
  match hiddenSpan call.conv call.words, call.sig.result.encode width result with
  | some span, some bytes => [⟨span, bytes⟩]
  | _, _ => []

end CallSite

/-- A Core result can be written as a call's outcome: the final values encode at the sizes of the
spans of their parameters, a result of class `none` encodes to no bytes, and any other result
encodes, at the hidden buffer's size when it goes through one. This is proof-only evidence. -/
public structure Representable (call : CallSite) (r : Core.CallResult)
    (width : Core.Width := .w64) : Prop where
  /-- the finals encode at the sizes of their spans -/
  finals :
    ∃ writes,
      finalWrites width call.sig.params (call.view width).spans r.finals = some writes ∧
        ∀ write ∈ writes, write.bytes.length = write.span.len
  /-- the result takes the form its class asks -/
  result :
    match call.conv.result with
    | .none => call.sig.result.encode width r.result = some []
    | .words _ _ => (call.sig.result.encode width r.result).isSome = true
    | .hidden size =>
      ∃ bytes, call.sig.result.encode width r.result = some bytes ∧ bytes.length = size

/-- The number held in bytes is below the bytes' range. -/
public theorem bytesToNat_lt (bytes : List UInt8) :
    Core.Layout.bytesToNat bytes < 2 ^ (8 * bytes.length) := by
  have h := Lower.Sim.bytesToNat_lt bytes
  rwa [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul] at h

/-- The convention of a signature takes the classes of its parameters and of its result. -/
public theorem Convention.ofSig_ok {width : Core.Width} {sig : Core.Sig} {conv : Convention}
    (ok : Convention.ofSig width sig = .ok conv) :
    paramClasses width 0 sig.params = .ok conv.params ∧
      ResultClass.ofTy width sig.result = .ok conv.result := by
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
public theorem view_spans (call : CallSite) (width : Core.Width := .w64) :
    (call.view width).spans =
      (argsView width call.mem call.conv.params call.sig.params call.vals
            (paramWords call.conv call.words)).spans ++
        (hiddenSpan call.conv call.words).toList :=
  rfl

/-- What `callView` checks when the input represents the arguments. -/
public theorem view_facts {width : Core.Width} {call : CallSite}
    (represents : (call.view width).represents = true) :
    call.words.length = call.conv.argWords ∧
      (argsView width call.mem call.conv.params call.sig.params call.vals
            (paramWords call.conv call.words)).represents =
        true ∧
      exclusiveApart (call.view width).spans = true := by
  simp only [view, callView, Bool.and_eq_true, beq_iff_eq] at represents
  exact ⟨represents.1.1.1, represents.1.1.2, represents.2⟩

end CallSite

/-- The writes of a call's outcome: its finals', then its hidden result's. -/
@[expose]
public def allWrites (call : CallSite) (finals : List SpanWrite) (r : Core.CallResult)
    (width : Core.Width := .w64) : List SpanWrite :=
  finals ++ call.resultWrites r.result width

/-- A well-formed call together with a representable Core result. This is a mix of data and
proof-only evidence. -/
public structure RepCall (width : Core.Width) where
  /-- the call site -/
  call : CallSite
  /-- the Core call result -/
  r : Core.CallResult
  /-- the call is well formed -/
  ok : call.Ok width
  /-- the result is representable -/
  repr : Representable call r width

/-- The writes of a representable result are made at exactly the exclusive spans of the call, and
each is as long as its span. -/
private theorem allWrites_spans {width : Core.Width} (rc : RepCall width) {finals : List SpanWrite}
    (hFinals :
      finalWrites width rc.call.sig.params (rc.call.view width).spans rc.r.finals = some finals ∧
        ∀ write ∈ finals, write.bytes.length = write.span.len) :
    (allWrites rc.call finals rc.r width).map (·.span) =
        (rc.call.view width).spans.filter (·.exclusive) ∧
      ∀ write ∈ allWrites rc.call finals rc.r width, write.bytes.length = write.span.len := by
  obtain ⟨finalsOk, lengths⟩ := hFinals
  obtain ⟨-, argsOk, -⟩ := rc.call.view_facts rc.ok.represents
  have classes := (Convention.ofSig_ok rc.ok.conv).1
  rw [rc.call.view_spans width] at finalsOk ⊢
  have argSpans := finalWrites_spans classes argsOk finalsOk
  have result := rc.repr.result
  simp only [allWrites, CallSite.resultWrites, List.map_append, List.filter_append, argSpans,
    List.mem_append]
  cases conv : rc.call.conv.result with
  | hidden size =>
    rw [conv] at result
    obtain ⟨bytes, encoded, length⟩ := result
    rcases words : rc.call.words with _ | ⟨addr, tail⟩
    · simp [hiddenSpan, conv]
      exact lengths
    · simp only [hiddenSpan, conv, encoded, Option.toList, List.map_cons, List.map_nil,
        List.filter_cons, ite_true, List.filter_nil, List.mem_cons, List.not_mem_nil, or_false,
        true_and]
      intro write member
      rcases member with inFinals | rfl
      · exact lengths write inFinals
      · exact length
  | _ =>
    simp [hiddenSpan, conv]
    exact lengths

/-- The canonical outcome of a representable result: the result's words, or the hidden pointer,
and the memory with every write applied. -/
public theorem canonicalOutcome_eq {width : Core.Width} (rc : RepCall width)
    {finals : List SpanWrite}
    (finalsOk :
      finalWrites width rc.call.sig.params (rc.call.view width).spans rc.r.finals = some finals) :
    ∃ results,
      canonicalOutcome width rc.call.sig rc.call.conv rc.call.words rc.call.mem
            (rc.call.view width).spans rc.r =
          some
            { results, mem := applyWrites rc.call.mem (allWrites rc.call finals rc.r width),
              world := rc.r.world } ∧
        placeResult width rc.call.sig rc.call.conv rc.call.words (applyWrites rc.call.mem finals)
            rc.r.result =
          some (results, applyWrites rc.call.mem (allWrites rc.call finals rc.r width)) := by
  obtain ⟨length, -, -⟩ := rc.call.view_facts rc.ok.represents
  have result := rc.repr.result
  simp only [canonicalOutcome, writeFinals_of_finalWrites rc.call.mem finalsOk, bind,
    Option.bind_some, allWrites, applyWrites_append]
  cases conv : rc.call.conv.result with
  | none => simp [placeResult, CallSite.resultWrites, hiddenSpan, conv]
  | words count size =>
    rw [conv] at result
    obtain ⟨bytes, encoded⟩ := Option.isSome_iff_exists.mp result
    simp [placeResult, CallSite.resultWrites, hiddenSpan, conv, encoded]
  | hidden size =>
    rw [conv] at result
    obtain ⟨bytes, encoded, -⟩ := result
    rcases words : rc.call.words with _ | ⟨first, tail⟩
    · simp [words, Convention.argWords, conv] at length
      omega
    · simp [placeResult, CallSite.resultWrites, hiddenSpan, conv, encoded, words, applyWrites]

/-- Lists of machine words with the same numbers are equal. -/
theorem map_toNat_inj {wordBits : Nat} :
    ∀ {mine theirs : List (BitVec wordBits)},
      mine.map BitVec.toNat = theirs.map BitVec.toNat → mine = theirs
  | [], [], _ => rfl
  | a :: mine, b :: theirs, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [BitVec.eq_of_toNat_eq h.1, map_toNat_inj h.2]

/-- Two lists of result words representing the same Core result under the same result class.
This is a mix of data and proof-only evidence. -/
private structure ResultPair (width : Core.Width) where
  /-- result class under which both word lists represent `val` -/
  cls : ResultClass
  /-- Core result type -/
  ty : Core.Ty
  /-- Core result value -/
  val : Core.Val
  /-- argument words passed to the call -/
  words : List Nat
  /-- first result word list -/
  mine : List (BitVec width.bits)
  /-- second result word list -/
  theirs : List (BitVec width.bits)
  /-- memory for the first representation -/
  mem : Memory
  /-- memory for the second representation -/
  mem' : Memory
  /-- `mine` represents `val` in `mem` -/
  represents : resultRepresents width cls ty val words (mine.map BitVec.toNat) mem = true
  /-- `theirs` represents `val` in `mem'` -/
  represents' : resultRepresents width cls ty val words (theirs.map BitVec.toNat) mem' = true

/-- Two lists of result words that represent the same result under the same class are equal. -/
private theorem results_agree {width : Core.Width} (p : ResultPair width) : p.mine = p.theirs := by
  apply map_toNat_inj
  have h1 := p.represents
  have h2 := p.represents'
  cases hCls : p.cls with
  | none =>
    simp only [hCls, resultRepresents, Bool.and_eq_true, List.isEmpty_iff,
      List.map_eq_nil_iff] at h1 h2
    rw [h1.1, h2.1]
  | words count
    size =>
    cases encoded : p.ty.encode width p.val <;>
      simp only [hCls, resultRepresents, encoded, beq_iff_eq, Bool.false_eq_true] at h1 h2
    rw [h1, h2]
  | hidden size =>
    cases encoded : p.ty.encode width p.val with
    | none =>
      cases hWords : p.words <;>
        simp only [hCls, hWords, resultRepresents, encoded, Bool.false_eq_true] at h1
    | some bytes =>
      cases hWords : p.words with
      | nil => simp only [hCls, hWords, resultRepresents, encoded, Bool.false_eq_true] at h1
      | cons addr
        rest =>
        simp only [hCls, hWords, resultRepresents, encoded, Bool.and_eq_true, beq_iff_eq] at h1 h2
        rw [h1.1, h2.1]

/-- The writes of a call's outcome, with the facts the proofs below read off them: they are made at
exactly the call's exclusive spans, which keeps them apart, and each is as long as its span. This
is a mix: `finals` is data, the other fields proofs. -/
public structure OutcomeWrites (call : CallSite) (r : Core.CallResult)
    (width : Core.Width := .w64) where
  /-- the writes of the finals -/
  finals : List SpanWrite
  /-- `finalWrites` gives them -/
  finalsOk : finalWrites width call.sig.params (call.view width).spans r.finals = some finals
  /-- the writes are made at the exclusive spans -/
  spans :
    (allWrites call finals r width).map (·.span) = (call.view width).spans.filter (·.exclusive)
  /-- each is as long as its span -/
  lengths : ∀ write ∈ allWrites call finals r width, write.bytes.length = write.span.len
  /-- they are pairwise apart -/
  pairwise : (allWrites call finals r width).Pairwise fun w v => w.span.disjoint v.span = true

/-- The writes of a representable result. -/
public theorem Representable.writes {width : Core.Width} {call : CallSite} (ok : call.Ok width)
    {r : Core.CallResult} (representable : Representable call r width) :
    Nonempty (OutcomeWrites call r width) := by
  obtain ⟨finals, finalsOk, lengths⟩ := representable.finals
  obtain ⟨spans, allLengths⟩ := allWrites_spans ⟨call, r, ok, representable⟩ ⟨finalsOk, lengths⟩
  have apart := exclusiveApart_pairwise (call.view_facts ok.represents).2.2
  rw [← spans, List.pairwise_map] at apart
  exact ⟨⟨finals, finalsOk, spans, allLengths, apart⟩⟩

/-- An address inside no exclusive span of a call is inside no write of its outcome. -/
theorem OutcomeWrites.outside {width : Core.Width} {call : CallSite} {r : Core.CallResult}
    (writes : OutcomeWrites call r width) {addr : Nat}
    (apart : ∀ span ∈ (call.view width).spans, span.exclusive → span.contains addr = false) :
    ∀ write ∈ allWrites call writes.finals r width,
      ¬(write.span.addr ≤ addr ∧ addr < write.span.addr + write.bytes.length) := by
  intro write member inside
  have spanIn : write.span ∈ (call.view width).spans.filter (·.exclusive) := by
    rw [← writes.spans]
    exact List.mem_map_of_mem member
  rw [List.mem_filter] at spanIn
  have notIn := apart write.span spanIn.1 spanIn.2
  have length := writes.lengths write member
  simp only [Span.contains, Bool.and_eq_false_iff, decide_eq_false_iff_not] at notIn
  omega

/-- The hidden write of a result that goes through the hidden pointer is held by a memory that
holds the result there, as `Lower.resultRepresents` asks. -/
theorem resultWrites_held {width : Core.Width} {call : CallSite} {result : Core.Val}
    {results : List Nat} {mem : Memory}
    (represents :
      resultRepresents width call.conv.result call.sig.result result call.words results mem =
        true) :
    ∀ write ∈ call.resultWrites result width,
      mem.readBytes write.span.addr write.bytes.length = write.bytes := by
  intro write member
  unfold CallSite.resultWrites hiddenSpan at member
  cases conv : call.conv.result <;> simp only [conv] at member
  case hidden
    size =>
    rcases words : call.words with _ | ⟨addr, rest⟩ <;> simp only [words] at member
    · cases member
    cases encoded : call.sig.result.encode width result <;> simp only [encoded] at member
    · cases member
    simp only [List.mem_singleton] at member
    subst member
    simp only [resultRepresents, conv, encoded, words, Bool.and_eq_true, beq_iff_eq] at represents
    exact represents.2
  all_goals cases member

/-- The machine words of the canonical result are the result words Lower states. -/
private theorem toNat_resultWords {width : Core.Width} {ty : Core.Ty} {bytes : List UInt8}
    (count : Nat) (len : bytes.length = ty.size width) :
    ((resultWordsFor width ty bytes count).map (BitVec.ofNat width.bits)).map BitVec.toNat =
      resultWordsFor width ty bytes count := by
  unfold resultWordsFor
  split
  · next
      h =>
      have sz4 : bytes.length = 4 := by
        rcases h.2.2 with rfl | rfl <;>
          simpa [Core.Ty.size, Core.Ty.shape, Core.Scalar.bytes] using len
      have lt32 : Core.Layout.bytesToNat bytes < 2 ^ 32 := by
        simpa [sz4, show (256 : Nat) ^ 4 = 2 ^ 32 by decide] using bytesToNat_lt bytes
      have ltW : Core.Scalar.word width .i32 (Core.Layout.bytesToNat bytes) < 2 ^ width.bits := by
        rcases width.valid with hw | hw
        · simp [Core.Scalar.word, hw, lt32]
        · have hw' : width = .w64 := by
            cases width
            simp at hw
            subst hw
            rfl
          simp only [hw', Core.Scalar.word, Core.Width.w64] at *
          split <;> omega
      simp only [List.map_cons, List.map_nil, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ltW]
  · simp only [List.map_map, resultWords]
    refine List.map_congr_left fun k _ => ?_
    have small := bytesToNat_lt (Core.Layout.window bytes (width.bytes * k) width.bytes)
    have short : (Core.Layout.window bytes (width.bytes * k) width.bytes).length ≤ width.bytes := by
      simp only [Core.Layout.window, List.length_take, List.length_drop]
      omega
    have fits :
      2 ^ (8 * (Core.Layout.window bytes (width.bytes * k) width.bytes).length) ≤ 2 ^ width.bits :=
      Nat.pow_le_pow_right (by omega)
        (by rcases width.valid with hw | hw <;> simp [Core.Width.bytes, hw] at short ⊢ <;> omega)
    simp only [Function.comp_apply, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)

/-- **The canonical outcome represents the Core result.** For a well-formed call whose Core
result is representable, the outcome `canonicalOutcome` builds has the result's world, its words
or its bytes through the hidden pointer, the finals at their spans, and every other byte as it
was, so it represents the result for every free stack. -/
public theorem canonical_represents {width : Core.Width} (rc : RepCall width) (free : Nat → Bool)
    {out : CallOutcome width.bits}
    (canonical :
      canonicalOutcome width rc.call.sig rc.call.conv rc.call.words rc.call.mem
          (rc.call.view width).spans rc.r =
        some out) :
    Lower.Represents width free rc.call.sig rc.call.conv rc.call.words rc.call.mem
      (rc.call.view width).spans rc.r out := by
  obtain ⟨writes⟩ := rc.repr.writes rc.ok
  obtain ⟨results, outIs, placed⟩ := canonicalOutcome_eq rc writes.finalsOk
  rw [outIs, Option.some.injEq] at canonical
  subst canonical
  have readBack := applyWrites_readBytes (mem := rc.call.mem) writes.pairwise writes.lengths
  refine
    ⟨rfl, ?_,
      (finalsRepresent_iff writes.finalsOk).mpr fun w m => readBack w (List.mem_append_left _ m),
      ⟨applyWrites_regions _ _, fun _ _ apart => applyWrites_outside (writes.outside apart)⟩⟩
  have result := rc.repr.result
  have length := (rc.call.view_facts rc.ok.represents).1
  unfold placeResult at placed
  cases conv : rc.call.conv.result <;> rw [conv] at result placed
  · obtain ⟨rfl, -⟩ := by simpa using placed
    simp [resultRepresents, result]
  · obtain ⟨bytes, encoded⟩ := Option.isSome_iff_exists.mp result
    simp only [encoded, Option.some.injEq, Prod.mk.injEq] at placed
    simp only [resultRepresents, encoded, ← placed.1, beq_iff_eq]
    exact toNat_resultWords _ (Core.Layout.roundTrip width _ _ _ encoded).1
  · obtain ⟨bytes, encoded, rfl⟩ := result
    rcases words : rc.call.words with _ | ⟨addr, tail⟩
    · simp [words, Convention.argWords, conv] at length
      omega
    simp only [encoded, words, List.head?_cons, Option.some.injEq, Prod.mk.injEq] at placed
    have addrSmall : addr < 2 ^ width.bits := rc.ok.words addr (by simp [words])
    have held :=
      readBack ⟨⟨addr, bytes.length, true⟩, bytes⟩
        (by simp [allWrites, CallSite.resultWrites, hiddenSpan, conv, words, encoded])
    simp only [resultRepresents, encoded, ← placed.1, Bool.and_eq_true, beq_iff_eq]
    refine ⟨?_, held⟩
    show [(BitVec.ofNat width.bits addr).toNat] = [addr]
    simp [Nat.mod_eq_of_lt addrSmall]

/-- Pair of canonical and represented outcomes for `represents_agree`. This is proof-only
evidence. -/
public structure AgreePair {width : Core.Width} (call : CallSite) (r : Core.CallResult)
    (free : Nat → Bool) (out out' : CallOutcome width.bits) : Prop where
  /-- the call is well formed -/
  ok : call.Ok width
  /-- the result is representable -/
  repr : Representable call r width
  /-- `out` is the canonical outcome -/
  canonical :
    canonicalOutcome width call.sig call.conv call.words call.mem (call.view width).spans r =
      some out
  /-- `out'` represents `r` -/
  represents :
    Lower.Represents width free call.sig call.conv call.words call.mem (call.view width).spans r
      out'

/-- **A represented outcome agrees with the canonical one.** An outcome that represents a
representable Core result of a well-formed call has the canonical outcome's world, regions and
result words, and its bytes outside the free stack: inside a write both hold the write's bytes,
and outside every exclusive span both keep the call's bytes. -/
public theorem represents_agree {width : Core.Width} {call : CallSite} {r : Core.CallResult}
    {free : Nat → Bool} {out out' : CallOutcome width.bits}
    (pair : AgreePair call r free out out') :
    out'.world = out.world ∧
      out'.results = out.results ∧
      out'.mem.regions = out.mem.regions ∧
      ∀ addr, free addr = false → out'.mem.bytes addr = out.mem.bytes addr := by
  have mine := canonical_represents ⟨call, r, pair.ok, pair.repr⟩ free pair.canonical
  obtain ⟨writes⟩ := pair.repr.writes pair.ok
  obtain ⟨results, outIs, -⟩ := canonicalOutcome_eq ⟨call, r, pair.ok, pair.repr⟩ writes.finalsOk
  dsimp only at mine outIs
  have hCan := pair.canonical
  rw [outIs, Option.some.injEq] at hCan
  rw [← hCan] at mine ⊢
  refine
    ⟨pair.represents.world,
      results_agree ⟨_, _, _, _, _, _, _, _, pair.represents.result, mine.result⟩, by
      simp [pair.represents.untouched.1], fun addr notFree => ?_⟩
  have held :
    ∀ write ∈ allWrites call writes.finals r width,
      out'.mem.readBytes write.span.addr write.bytes.length = write.bytes :=
    fun write member =>
    (List.mem_append.mp member).elim
      ((finalsRepresent_iff writes.finalsOk).mp pair.represents.finals write)
      (resultWrites_held pair.represents.result write)
  by_cases inside : ∃ write ∈ allWrites call writes.finals r width, write.span.contains addr = true
  · obtain ⟨write, member, contains⟩ := inside
    exact applyWrites_determined ⟨_, writes.pairwise, writes.lengths, held⟩ member contains
  · have apart : ∀ span ∈ (call.view width).spans, span.exclusive → span.contains addr = false := by
      intro span member exclusive
      have inFilter : span ∈ (call.view width).spans.filter (·.exclusive) :=
        List.mem_filter.mpr ⟨member, exclusive⟩
      rw [← writes.spans] at inFilter
      obtain ⟨write, writeMember, rfl⟩ := List.mem_map.mp inFilter
      cases h : write.span.contains addr
      · rfl
      · exact absurd ⟨write, writeMember, h⟩ inside
    rw [pair.represents.untouched.2 addr notFree apart, applyWrites_outside (writes.outside apart)]

end Millipede.Link

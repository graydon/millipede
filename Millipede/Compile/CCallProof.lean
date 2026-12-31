module

public import Millipede.Compile.CCall
public import Millipede.Compile.LowerSimSyscall

/-!
# What a call of C gives back

`cCallMeaning_realises` proves that a machine's call of the C entry `CEntry.ofSig` builds from a
signature realises Core's extern call of that function, `Lower.RealisesC`, when both answer from
the same oracle.

This module also provides the shared disjoint byte-span write algebra built on `LowerSimBytes`'s
`Memory.WritesOnly` and `Bytes.overlay`:
- `Memory.WritesOnlySpans`, `applySpanWrites`, `applySpanWrites_writesOnly`, and
  `applySpanWrites_readBytes` establish byte-level framing and readback for any list of
  pairwise-disjoint span writes, reused by both `Memory.writeBuffers` here and `Link.applyWrites`
  in `Millipede/Link/Determined.lean`.
- `CArgCursor` and `CArgCursor.Agree` walk parameters in lockstep between `paramBuffers`,
  `argsView`, and `externParams`.
- `result_words` and `cCallMeaning_realises` combine parameter agreement with the result-passing
  convention across direct words and hidden result pointers.
-/

namespace Millipede.Lower.Sim

open Millipede.Core

/-! ## Disjoint byte-span overlay algebra -/

/-- Memory `after` keeps the regions of `before` and changes at most bytes inside `spans`. This is
proof-only evidence. -/
public structure _root_.Millipede.Memory.WritesOnlySpans (spans : List Span)
    (before after : Memory) : Prop where
  /-- memory regions are unchanged -/
  regions : after.regions = before.regions
  /-- every byte outside all spans in `spans` keeps its prior value -/
  outside : ∀ a, (∀ span ∈ spans, span.contains a = false) → after.bytes a = before.bytes a

private theorem _root_.Millipede.Memory.WritesOnly.of_le (mem : Memory) {span : Span}
    {data : List UInt8} (le : data.length ≤ span.len) :
    Memory.WritesOnly span mem (mem.writeBytes span.addr data)
    where
  regions := rfl
  outside a h := by
    apply (Memory.WritesOnly.writeBytes mem span.addr data).outside a
    simp only [Span.contains, Bool.and_eq_false_iff, decide_eq_false_iff_not] at h ⊢
    omega

private theorem _root_.Millipede.Memory.WritesOnlySpans.readBytes_disjoint {spans : List Span}
    {m₀ m₁ : Memory} (writes : Memory.WritesOnlySpans spans m₀ m₁) {addr count : Nat}
    (apart : ∀ span ∈ spans, Span.disjoint ⟨addr, count, true⟩ span = true) :
    m₁.readBytes addr count = m₀.readBytes addr count :=
  List.map_congr_left fun i hi =>
    writes.outside (addr + i) fun span hm => by
      have hLt := List.mem_range.1 hi
      have hDisj := apart span hm
      simp only [Span.disjoint, Span.contains, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
        Bool.and_eq_false_iff, decide_eq_false_iff_not] at hDisj ⊢
      omega

/-- Memory after applying a list of `(span, data)` writes in order. -/
@[expose]
public def applySpanWrites (mem : Memory) (writes : List (Span × List UInt8)) : Memory :=
  writes.foldl (fun m w => m.writeBytes w.1.addr w.2) mem

/-- Applying a list of span writes where each byte list fits its span modifies only those spans,
by induction on `writes` using `Memory.WritesOnly.of_le`. -/
public theorem applySpanWrites_writesOnly :
    ∀ {mem : Memory} {writes : List (Span × List UInt8)},
      (∀ w ∈ writes, w.2.length ≤ w.1.len) →
        Memory.WritesOnlySpans (writes.map Prod.fst) mem (applySpanWrites mem writes)
  | _, [], _ => ⟨rfl, fun _ _ => rfl⟩
  | mem, (span, data) :: rest, fits => by
    have headW := Memory.WritesOnly.of_le mem (fits _ List.mem_cons_self)
    have tailW :=
      applySpanWrites_writesOnly (mem := mem.writeBytes span.addr data) fun w hm =>
        fits w (List.mem_cons_of_mem _ hm)
    exact
      ⟨tailW.regions.trans headW.regions, fun a out =>
        (tailW.outside a fun s hm => out s (List.mem_cons_of_mem _ hm)).trans
          (headW.outside a (out span List.mem_cons_self))⟩

/-- Reading back any span written by a pairwise-disjoint list of span writes yields its written
bytes overlaid at offset `0`, by induction on `writes` using `applySpanWrites_writesOnly`. -/
public theorem applySpanWrites_readBytes :
    ∀ {mem : Memory} {writes : List (Span × List UInt8)},
      writes.Pairwise (fun a b => a.1.disjoint b.1 = true) →
        (∀ w ∈ writes, w.2.length ≤ w.1.len) →
        ∀ w ∈ writes,
          (applySpanWrites mem writes).readBytes w.1.addr w.1.len =
            Bytes.overlay (mem.readBytes w.1.addr w.1.len) 0 w.2
  | _, [], _, _, _, hm => by cases hm
  | mem, (span, data) :: rest, pair, fits, w, hm => by
    rw [List.pairwise_cons] at pair
    have headLe : data.length ≤ span.len := fits _ List.mem_cons_self
    have restFits : ∀ u ∈ rest, u.2.length ≤ u.1.len := fun u h => fits u (List.mem_cons_of_mem _ h)
    have tailW := applySpanWrites_writesOnly (mem := mem.writeBytes span.addr data) restFits
    rcases List.mem_cons.mp hm with rfl | later
    · rw [applySpanWrites, List.foldl_cons, ← applySpanWrites,
        tailW.readBytes_disjoint fun s hs => by
          obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hs
          simpa [Span.disjoint] using pair.1 u hu,
        readBytes_writeBytes_prefix mem span.addr span.len data headLe]
      simp [Bytes.overlay]
    · have ih :=
        applySpanWrites_readBytes (mem := mem.writeBytes span.addr data) pair.2 restFits w later
      have headWO : Memory.WritesOnlySpans [span] mem (mem.writeBytes span.addr data) :=
        ⟨rfl, fun a out =>
          (Memory.WritesOnly.of_le mem headLe).outside a (out span List.mem_cons_self)⟩
      have hSame :=
        headWO.readBytes_disjoint (addr := w.1.addr) (count := w.1.len) fun s hs => by
          rw [List.mem_singleton.mp hs]
          have h := pair.1 w later
          rw [Span.disjoint_comm] at h
          simpa [Span.disjoint] using h
      simpa [applySpanWrites, hSame] using ih

/-- The exclusive spans of a list that `exclusiveApart` accepts are pairwise disjoint, by
unpacking the `List.all` check at each pair of indices. -/
public theorem _root_.Millipede.Lower.exclusiveApart_pairwise {spans : List Span}
    (apart : exclusiveApart spans = true) :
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

/-! ## Buffer writes as span writes -/

private def bufSpan (buf : Buffer) (words : List Nat) : Span :=
  ⟨buf.addr words, buf.len, true⟩

private def bufferWrites (words : List Nat) : List Buffer → List UInt8 → List (Span × List UInt8)
  | [], _ => []
  | buf :: bufs, out =>
    (bufSpan buf words, out.take buf.len) :: bufferWrites words bufs (out.drop buf.len)

private theorem bufferWrites_spans (words : List Nat) :
    ∀ (bufs : List Buffer) (out : List UInt8),
      (bufferWrites words bufs out).map Prod.fst = bufs.map (bufSpan · words)
  | [], _ => rfl
  | _ :: bufs, _ => by simp [bufferWrites, bufferWrites_spans words bufs]

private theorem bufferWrites_fits {words : List Nat} :
    ∀ (bufs : List Buffer) (out : List UInt8),
      ∀ w ∈ bufferWrites words bufs out, w.2.length ≤ w.1.len
  | [], _, _, h => by cases h
  | buf :: bufs, out, w, h => by
    rcases List.mem_cons.mp h with rfl | hm
    · simp only [bufSpan, List.length_take]
      exact Nat.min_le_left _ _
    · exact bufferWrites_fits bufs (out.drop buf.len) w hm

private theorem bufferWrites_append (words : List Nat) :
    ∀ (a b : List Buffer) (out : List UInt8),
      bufferWrites words (a ++ b) out =
        bufferWrites words a out ++ bufferWrites words b (out.drop (a.map (·.len)).sum)
  | [], _, _ => by simp [bufferWrites]
  | buf :: a, b, out => by
    simp [bufferWrites, bufferWrites_append words a b (out.drop buf.len), List.drop_drop]

private theorem writeBuffers_eq_applySpanWrites (words : List Nat) :
    ∀ (bufs : List Buffer) (out : List UInt8) (mem : Memory),
      mem.writeBuffers words bufs out = applySpanWrites mem (bufferWrites words bufs out)
  | [], _, _ => rfl
  | buf :: bufs, out, _ => writeBuffers_eq_applySpanWrites words bufs (out.drop buf.len) _

private def Laid (mem' mem : Memory) (words : List Nat) (bufs : List Buffer) (out : List UInt8) :
    Prop :=
  ∀ entry ∈ bufferWrites words bufs out,
    mem'.readBytes entry.1.addr entry.1.len =
      Bytes.overlay (mem.readBytes entry.1.addr entry.1.len) 0 entry.2

private theorem writeBuffers_facts {mem : Memory} {words : List Nat} {writes : List Buffer}
    {spans : List Span} (hW : writes.map (bufSpan · words) = spans.filter (·.exclusive))
    (apart : exclusiveApart spans = true) :
    ∀ out : List UInt8,
      Laid (mem.writeBuffers words writes out) mem words writes out ∧
        Memory.WritesOnlySpans (spans.filter (·.exclusive)) mem
          (mem.writeBuffers words writes out) := by
  intro out
  have pair : (bufferWrites words writes out).Pairwise fun a b => a.1.disjoint b.1 = true := by
    have p := exclusiveApart_pairwise apart
    rw [← hW, ← bufferWrites_spans words writes out, List.pairwise_map] at p
    exact p
  rw [writeBuffers_eq_applySpanWrites]
  have hWO :=
    applySpanWrites_writesOnly (mem := mem) (bufferWrites_fits (words := words) writes out)
  rw [bufferWrites_spans, hW] at hWO
  exact
    ⟨fun entry hm =>
      applySpanWrites_readBytes pair (bufferWrites_fits (words := words) writes out) entry hm, hWO⟩

/-! ## Parameter buffers and word-list utilities -/

@[simp]
private theorem paramBuffers_output {width : Width} {words : List Nat} :
    ∀ (index : Nat) (classes : List ParamClass) (tys : List Ty),
      (paramBuffers width words index classes tys).output = none
  | index, cls :: classes, ty :: tys => by
    have ih :=
      paramBuffers_output (width := width) (words := words) (index + cls.wordCount) classes tys
    cases cls <;> cases ty <;> simp [paramBuffers, ih]
  | _, [], _ | _, _ :: _, [] => rfl

private theorem paramBuffers_outputs_sub {width : Width} {words : List Nat} :
    ∀ (index : Nat) (classes : List ParamClass) (tys : List Ty),
      ∀ b ∈ (paramBuffers width words index classes tys).outputs,
        b ∈ (paramBuffers width words index classes tys).inputs
  | index, cls :: classes, ty :: tys, b, hb => by
    have ih :=
      paramBuffers_outputs_sub (width := width) (words := words) (index + cls.wordCount) classes tys
        b
    cases cls <;> cases ty <;> simp only [paramBuffers] at hb ⊢
    case ref.ref ex _ | slice.slice ex
      _ =>
      cases ex <;> simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hb ⊢
      · exact Or.inr (ih hb)
      · exact hb.imp id ih
    all_goals exact ih hb
  | _, [], _, _, hb | _, _ :: _, [], _, hb => by simp [paramBuffers] at hb

private theorem paramBuffers_addr_ge {width : Width} {words : List Nat} :
    ∀ (index : Nat) (classes : List ParamClass) (tys : List Ty),
      ∀ b ∈ (paramBuffers width words index classes tys).inputs, index ≤ b.addrArg
  | index, cls :: classes, ty :: tys, b, hb => by
    have ih :=
      paramBuffers_addr_ge (width := width) (words := words) (index + cls.wordCount) classes tys b
    cases cls <;> cases ty <;> simp only [paramBuffers] at hb
    case ref.ref | slice.slice =>
      rcases List.mem_cons.mp hb with rfl | hm
      · exact Nat.le_refl _
      · have := ih hm
        omega
    all_goals
      have := ih hb
      omega
  | _, [], _, _, hb | _, _ :: _, [], _, hb => by simp [paramBuffers] at hb

private theorem width_bits_eq (width : Width) : 8 * width.bytes = width.bits := by
  rcases width.valid with h | h <;> simp [Width.bytes, h]

private theorem paramBytes_cons (width : Width) (cls : ParamClass) (classes : List ParamClass) :
    Convention.paramBytes width (cls :: classes) =
      Convention.paramBytes width [cls] ++ Convention.paramBytes width classes := by
  cases cls <;> simp [Convention.paramBytes]

private theorem paramBytes_singleton_len (width : Width) (cls : ParamClass) :
    (Convention.paramBytes width [cls]).length = cls.wordCount := by
  cases cls <;> simp [Convention.paramBytes, ParamClass.wordCount]

private theorem maskWords_append :
    ∀ {bs bs' ws ws' : List Nat},
      bs.length = ws.length →
        maskWords (bs ++ bs') (ws ++ ws') = maskWords bs ws ++ maskWords bs' ws'
  | [], _, [], _, _ => rfl
  | _ :: _, _, _ :: _, _, h => by
    simp only [List.cons_append, maskWords, List.cons.injEq, true_and]
    exact maskWords_append (Nat.succ.inj h)

private theorem keepWords_append (dropped : List Nat) :
    ∀ (index : Nat) (xs ys : List Nat),
      keepWords dropped index (xs ++ ys) =
        keepWords dropped index xs ++ keepWords dropped (index + xs.length) ys
  | _, [], _ => by simp [keepWords]
  | index, _ :: xs, ys => by
    simp only [List.cons_append, keepWords]
    split <;> simpa [Nat.add_assoc, Nat.add_comm 1] using keepWords_append dropped (index + 1) xs ys

private theorem maskWords_length :
    ∀ {bs ws : List Nat}, bs.length = ws.length → (maskWords bs ws).length = bs.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => congrArg (· + 1) (maskWords_length (Nat.succ.inj h))

private theorem keepWords_mask_step {width : Width} {dropped words : List Nat} {index : Nat}
    {cls : ParamClass} {classes : List ParamClass}
    (hlen : cls.wordCount ≤ (words.drop index).length) :
    keepWords dropped index
        (maskWords (Convention.paramBytes width (cls :: classes)) (words.drop index)) =
      keepWords dropped index
          (maskWords (Convention.paramBytes width [cls]) ((words.drop index).take cls.wordCount)) ++
        keepWords dropped (index + cls.wordCount)
          (maskWords (Convention.paramBytes width classes)
            (words.drop (index + cls.wordCount))) := by
  have hEqLen :
    (Convention.paramBytes width [cls]).length = ((words.drop index).take cls.wordCount).length :=
    (paramBytes_singleton_len width cls).trans (List.length_take_of_le hlen).symm
  have hSplit :
    words.drop index =
      (words.drop index).take cls.wordCount ++ words.drop (index + cls.wordCount) := by
    simpa only [List.drop_drop, Nat.add_comm] using
      (List.take_append_drop cls.wordCount (words.drop index)).symm
  rw [paramBytes_cons, hSplit, maskWords_append hEqLen, keepWords_append, maskWords_length hEqLen,
    paramBytes_singleton_len, ← hSplit]

private theorem drop_cons {words : List Nat} {index w : Nat} {rest : List Nat}
    (hws : words.drop index = w :: rest) : words.drop (index + 1) = rest ∧ words.getD index 0 = w :=
  ⟨by simpa [List.drop_drop, Nat.add_comm] using congrArg (List.drop 1) hws, by
    have := congrArg (·[0]?) hws
    simp only [List.getElem?_drop, List.getElem?_cons_zero, Nat.add_zero] at this
    rw [List.getD_eq_getElem?_getD, this]
    rfl⟩

private theorem finalsRepresent_append {width : Width} {mem : Memory} :
    ∀ (tys : List Ty) (spans extra : List Span) (finals : List Val),
      finalsRepresent width mem tys spans finals = true →
        finalsRepresent width mem tys (spans ++ extra) finals = true
  | [], _, _, _, h => h
  | ty :: tys, spans, extra, finals, h => by
    cases ty with
    | ref ex _
    | slice ex _ =>
      cases spans with
      | nil => simp [finalsRepresent] at h
      | cons span spans =>
        simp only [finalsRepresent, List.cons_append] at h ⊢
        cases ex
        · exact finalsRepresent_append tys spans extra finals h
        · cases finals with
          | nil => simp at h
          | cons final finals =>
            cases final <;> simp only [↓reduceIte, Bool.and_eq_true, Bool.false_eq_true] at h ⊢ <;>
              exact ⟨h.1, finalsRepresent_append tys spans extra finals h.2⟩
    | _ =>
      simpa [finalsRepresent] using
        finalsRepresent_append tys spans extra finals (by simpa [finalsRepresent] using h)

/-! ## Parametric C argument cursor -/

/-- Cursor walking a C call's remaining parameters from argument word `index`, holding the
call-site width, entry memory, argument words, and current parameter suffix. This is data. -/
private structure CArgCursor where
  /-- the target word width -/
  width : Width
  /-- the memory at call entry -/
  mem : Memory
  /-- the argument words passed to the C function -/
  words : List Nat
  /-- the starting index in `words` for the remaining parameters -/
  index : Nat
  /-- the remaining Core parameter types -/
  tys : List Ty
  /-- the remaining ABI parameter classes -/
  classes : List ParamClass
  /-- the remaining Core argument values -/
  vals : List Val
  /-- the remaining encoded extern parameters -/
  params : List ExternParam

/-- One head parameter item prepended onto a `CArgCursor`. This is data. -/
private structure ParamItem where
  /-- the parameter's Core type -/
  ty : Ty
  /-- the parameter's ABI class -/
  cls : ParamClass
  /-- the parameter's Core value -/
  val : Val
  /-- the parameter's encoded extern parameter -/
  param : ExternParam

private abbrev CArgCursor.bufs (cur : CArgCursor) : SyscallBuffers :=
  paramBuffers cur.width cur.words cur.index cur.classes cur.tys

private abbrev CArgCursor.view (cur : CArgCursor) : ArgsView :=
  argsView cur.width cur.mem cur.classes cur.tys cur.vals (cur.words.drop cur.index)

private abbrev CArgCursor.cons (cur : CArgCursor) (hd : ParamItem) : CArgCursor :=
  { cur with
    tys := hd.ty :: cur.tys, classes := hd.cls :: cur.classes, vals := hd.val :: cur.vals,
    params := hd.param :: cur.params }

private abbrev CArgCursor.advance (cur : CArgCursor) (n : Nat) : CArgCursor :=
  { cur with index := cur.index + n }

/-- Parameter agreement invariant at cursor `cur`, linking masked event words, input buffer bytes,
buffer accessibility, exclusive span alignment, and final-value decoding under `Laid`. This is
proof-only evidence. -/
private structure CArgCursor.Agree (cur : CArgCursor) : Prop where
  /-- the masked event words with buffer addresses dropped match Core's extern words -/
  events :
    ∀ dropped : List Nat,
      (∀ x, cur.index ≤ x → (x ∈ dropped ↔ ∃ b ∈ cur.bufs.inputs, b.addrArg = x)) →
        keepWords dropped cur.index
            (maskWords (Convention.paramBytes cur.width cur.classes) (cur.words.drop cur.index)) =
          cur.params.flatMap (·.words)
  /-- the bytes read from input buffers match Core's extern input bytes -/
  bytesIn :
    cur.bufs.inputs.flatMap (fun buf => cur.mem.readBytes (buf.addr cur.words) buf.len) =
      cur.params.flatMap (·.bytes)
  /-- every parameter buffer is accessible in entry memory -/
  access : cur.bufs.accessible cur.words cur.mem = true
  /-- the buffers written by the call are the exclusive argument spans -/
  spans : cur.bufs.outputs.map (bufSpan · cur.words) = cur.view.spans.filter (·.exclusive)
  /-- laying the answer's bytes over the output buffers represents Core's final values -/
  finalsRep :
    ∀ (out : List UInt8) (written : ExternFinals) (mem' : Memory),
      externFinals cur.width cur.params out = some written →
        Laid mem' cur.mem cur.words cur.bufs.outputs out →
        finalsRepresent cur.width mem' cur.tys cur.view.spans written.finals = true
  /-- decoding `externFinals` consumes exactly the output buffers' byte lengths -/
  finalsRest :
    ∀ (out : List UInt8) (written : ExternFinals),
      externFinals cur.width cur.params out = some written →
        written.rest = out.drop (cur.bufs.outputs.map (·.len)).sum

/-- Evidence for prepending a by-value parameter item `hd` onto cursor `cur`. This is proof-only
evidence. -/
private structure PureStepOk (cur : CArgCursor) (hd : ParamItem) : Prop where
  /-- the parameter is passed by value -/
  notByRef : hd.ty.isByRef = false
  /-- the extern parameter carries no input/output buffer -/
  paramShape : hd.param = ⟨hd.param.words, none, [], false⟩
  /-- the parameter view emits no memory span -/
  noSpan :
    (paramView cur.width cur.mem hd.cls hd.ty hd.val
          ((cur.words.drop cur.index).take hd.cls.wordCount)).span =
      none
  /-- enough argument words remain for `hd.cls` -/
  wordsLen : hd.cls.wordCount ≤ (cur.words.drop cur.index).length
  /-- keeping non-dropped masked words yields `hd.param.words` -/
  events :
    ∀ dropped : List Nat,
      (∀ k, cur.index ≤ k → k < cur.index + hd.cls.wordCount → k ∉ dropped) →
        keepWords dropped cur.index
            (maskWords (Convention.paramBytes cur.width [hd.cls])
              ((cur.words.drop cur.index).take hd.cls.wordCount)) =
          hd.param.words

private theorem CArgCursor.step_pure {cur : CArgCursor} {hd : ParamItem}
    (ih : (cur.advance hd.cls.wordCount).Agree) (ok : PureStepOk cur hd) : (cur.cons hd).Agree := by
  have noBuf : (cur.cons hd).bufs = (cur.advance hd.cls.wordCount).bufs := by
    have hnb := ok.notByRef
    cases hcls : hd.cls <;> cases hty : hd.ty <;>
      simp only [CArgCursor.bufs, hcls, hty, paramBuffers, ParamClass.wordCount,
        Ty.isByRef] at hnb ⊢
    all_goals try cases hnb
  have spansEq : (cur.cons hd).view.spans = (cur.advance hd.cls.wordCount).view.spans := by
    simp [CArgCursor.view, argsView, ok.noSpan, List.drop_drop]
  have finSkip :
    ∀ mem' spans fs,
      finalsRepresent cur.width mem' (hd.ty :: cur.tys) spans fs =
        finalsRepresent cur.width mem' cur.tys spans fs :=
    fun mem' spans fs => by
    have hnb := ok.notByRef
    cases hty : hd.ty <;> simp only [hty, Ty.isByRef, finalsRepresent] at hnb ⊢
    all_goals try cases hnb
  refine
    ⟨fun dropped hd' => ?_, ?_, by simpa only [noBuf] using ih.access, by
      simpa only [noBuf, spansEq] using ih.spans, fun out written mem' h laid => ?_,
      fun out written h => ?_⟩
  · have hHead : ∀ k, cur.index ≤ k → k < cur.index + hd.cls.wordCount → k ∉ dropped :=
      fun k hlo hhi hmem => by
      obtain ⟨b, hb, rfl⟩ := (hd' k hlo).1 hmem
      rw [noBuf] at hb
      have := paramBuffers_addr_ge _ cur.classes cur.tys b hb
      dsimp only at this
      omega
    have hTail :=
      ih.events dropped fun x hx => by
        have hx' : cur.index + hd.cls.wordCount ≤ x := hx
        have hdx := hd' x (show cur.index ≤ x by omega)
        rwa [noBuf] at hdx
    dsimp only [CArgCursor.cons]
    rw [keepWords_mask_step ok.wordsLen, ok.events dropped hHead, hTail]
    rfl
  · rw [noBuf]
    dsimp only [CArgCursor.cons]
    rw [ok.paramShape]
    simpa using ih.bytesIn
  · rw [noBuf] at laid
    rw [spansEq]
    dsimp only [CArgCursor.cons] at h ⊢
    rw [finSkip]
    rw [ok.paramShape] at h
    exact ih.finalsRep out written mem' h laid
  · rw [noBuf]
    dsimp only [CArgCursor.cons] at h
    rw [ok.paramShape] at h
    exact ih.finalsRest out written h

/-- Data and evidence for prepending a buffer-backed parameter item `hd` onto cursor `cur`. This
is a mix of data and proof. -/
private structure BufStepOk (cur : CArgCursor) (hd : ParamItem) where
  /-- buffer base address read from the argument word -/
  addr : Nat
  /-- whether the buffer parameter is exclusive -/
  ex : Bool
  /-- decoded target type of the buffer contents -/
  targetTy : Ty
  /-- entry bytes read from the buffer -/
  bytes : List UInt8
  /-- prepending `hd` prepends its buffer onto `inputs` and conditionally onto `outputs` -/
  bufsEq :
    (cur.cons hd).bufs =
      { (cur.advance hd.cls.wordCount).bufs with
        inputs := ⟨cur.index, bytes.length⟩ :: (cur.advance hd.cls.wordCount).bufs.inputs,
        outputs :=
          if ex then ⟨cur.index, bytes.length⟩ :: (cur.advance hd.cls.wordCount).bufs.outputs
          else (cur.advance hd.cls.wordCount).bufs.outputs }
  /-- prepending `hd` prepends its span onto `view.spans` -/
  spansEq :
    (cur.cons hd).view.spans = ⟨addr, bytes.length, ex⟩ :: (cur.advance hd.cls.wordCount).view.spans
  /-- `hd.param` carries `targetTy`, `bytes`, and `ex` -/
  paramShape : hd.param = ⟨hd.param.words, some targetTy, bytes, ex⟩
  /-- argument word at `cur.index` equals `addr` -/
  addrEq : cur.words.getD cur.index 0 = addr
  /-- entry memory at `addr` holds `bytes` -/
  readBytes : cur.mem.readBytes addr bytes.length = bytes
  /-- entry memory permits reading the buffer, or writing when exclusive -/
  accessible :
    (if ex then cur.mem.writable addr bytes.length else cur.mem.readable addr bytes.length) = true
  /-- a buffer parameter occupies at least one word -/
  posWords : 1 ≤ hd.cls.wordCount
  /-- enough argument words remain for `hd.cls` -/
  wordsLen : hd.cls.wordCount ≤ (cur.words.drop cur.index).length
  /-- dropping the address word yields `hd.param.words` -/
  events :
    ∀ dropped : List Nat,
      (∀ k, cur.index ≤ k → k < cur.index + hd.cls.wordCount → (k ∈ dropped ↔ k = cur.index)) →
        keepWords dropped cur.index
            (maskWords (Convention.paramBytes cur.width [hd.cls])
              ((cur.words.drop cur.index).take hd.cls.wordCount)) =
          hd.param.words
  /-- shared buffer parameters skip their head span in `finalsRepresent` -/
  finalsShared :
    ex = false →
      ∀ mem' spans fs,
        finalsRepresent cur.width mem' (hd.ty :: cur.tys) (⟨addr, bytes.length, false⟩ :: spans)
            fs =
          finalsRepresent cur.width mem' cur.tys spans fs
  /-- exclusive buffer parameters match their encoded final value against memory -/
  finalsExcl :
    ex = true →
      ∀ mem' spans final fs encoded,
        targetTy.encode cur.width final = some encoded →
          encoded.length = bytes.length →
          mem'.readBytes addr bytes.length = encoded →
          finalsRepresent cur.width mem' (hd.ty :: cur.tys) (⟨addr, bytes.length, true⟩ :: spans)
              (final :: fs) =
            finalsRepresent cur.width mem' cur.tys spans fs

private theorem overlay_prefix_len (a b : List UInt8) :
    (a.take b.length ++ b.drop (a.take b.length).length).length = b.length := by
  simp only [List.length_append, List.length_take, List.length_drop]
  omega

private theorem CArgCursor.step_buf_events {cur : CArgCursor} {hd : ParamItem}
    (ih : (cur.advance hd.cls.wordCount).Agree) (step : BufStepOk cur hd) (dropped : List Nat)
    (hd' : ∀ x, cur.index ≤ x → (x ∈ dropped ↔ ∃ b ∈ (cur.cons hd).bufs.inputs, b.addrArg = x)) :
    keepWords dropped cur.index
        (maskWords (Convention.paramBytes cur.width (cur.cons hd).classes)
          (cur.words.drop cur.index)) =
      (cur.cons hd).params.flatMap (·.words) := by
  have hHead :
    ∀ k, cur.index ≤ k → k < cur.index + hd.cls.wordCount → (k ∈ dropped ↔ k = cur.index) := by
    intro k hlo hhi
    rw [hd' k hlo, congrArg SyscallBuffers.inputs step.bufsEq]
    simp only [List.mem_cons]
    exact
      ⟨fun ⟨u, hu, he⟩ =>
        hu.elim (fun h => by simpa [h] using he.symm) fun hm => by
          have := paramBuffers_addr_ge _ cur.classes cur.tys u hm
          dsimp only at this
          omega,
        fun hk => ⟨⟨cur.index, step.bytes.length⟩, Or.inl rfl, hk.symm⟩⟩
  have hTail :
    ∀ x,
      cur.index + hd.cls.wordCount ≤ x →
        (x ∈ dropped ↔ ∃ u ∈ (cur.advance hd.cls.wordCount).bufs.inputs, u.addrArg = x) := by
    intro x hx
    have hpos := step.posWords
    rw [hd' x (show cur.index ≤ x by omega), congrArg SyscallBuffers.inputs step.bufsEq]
    simp only [List.mem_cons]
    exact
      ⟨fun ⟨u, hu, he⟩ =>
        hu.elim
          (fun h => by
            have : cur.index = x := by simpa [h] using he
            omega)
          fun hm => ⟨u, hm, he⟩,
        fun ⟨u, hm, he⟩ => ⟨u, Or.inr hm, he⟩⟩
  dsimp only [CArgCursor.cons]
  rw [keepWords_mask_step step.wordsLen, step.events dropped hHead, ih.events dropped hTail]
  rfl

private theorem CArgCursor.step_buf {cur : CArgCursor} {hd : ParamItem}
    (ih : (cur.advance hd.cls.wordCount).Agree) (step : BufStepOk cur hd) :
    (cur.cons hd).Agree := by
  refine
    ⟨cur.step_buf_events ih step, ?_, ?_, ?_, fun out written mem' h laid => ?_,
      fun out written h => ?_⟩
  · rw [step.bufsEq]
    dsimp only [CArgCursor.cons]
    rw [step.paramShape]
    simpa only [List.flatMap_cons, Buffer.addr, step.addrEq, step.readBytes] using
      congrArg (step.bytes ++ ·) ih.bytesIn
  · have iha := ih.access
    have hAcc := step.accessible
    simp only [SyscallBuffers.accessible, SyscallBuffers.writes, paramBuffers_output,
      Option.toList_none, List.nil_append, Bool.and_eq_true] at iha
    rw [step.bufsEq]
    simp only [SyscallBuffers.accessible, SyscallBuffers.writes, paramBuffers_output,
      Option.toList_none, List.nil_append, List.all_cons, Bool.and_eq_true, Buffer.addr,
      step.addrEq]
    cases hex : step.ex <;>
      simp only [hex, Bool.false_eq_true, ↓reduceIte, List.all_cons, Bool.and_eq_true,
        step.addrEq] at hAcc ⊢
    · exact ⟨⟨hAcc, iha.1⟩, iha.2⟩
    · exact ⟨⟨Memory.readable_of_writable hAcc, iha.1⟩, ⟨hAcc, iha.2⟩⟩
  · rw [step.bufsEq, step.spansEq]
    have b0 :
      bufSpan ⟨cur.index, step.bytes.length⟩ cur.words = ⟨step.addr, step.bytes.length, true⟩ := by
      simp only [bufSpan, Buffer.addr, step.addrEq]
    cases step.ex <;> simpa [b0, List.filter_cons] using ih.spans
  · rw [step.bufsEq] at laid
    rw [step.spansEq]
    dsimp only [CArgCursor.cons] at h ⊢
    rw [step.paramShape] at h
    cases hex : step.ex <;>
      simp only [externFinals, hex, Bool.false_eq_true, ↓reduceIte] at h laid ⊢
    · rw [step.finalsShared hex]
      exact ih.finalsRep out written mem' h laid
    · split at h <;> try cases h
      rename_i final later' finalOk laterOk
      have lb0 := laid _ List.mem_cons_self
      simp only [bufSpan, Buffer.addr, step.addrEq, step.readBytes, Bytes.overlay, List.take_zero,
        List.nil_append, Nat.zero_add] at lb0
      rw [step.finalsExcl hex mem' _ final later'.finals _ (ofBytes_encode finalOk)
          (overlay_prefix_len out step.bytes) lb0]
      exact
        ih.finalsRep (out.drop step.bytes.length) later' mem' laterOk fun entry hm =>
          laid entry (List.mem_cons_of_mem _ hm)
  · rw [step.bufsEq]
    dsimp only [CArgCursor.cons] at h
    rw [step.paramShape] at h
    cases hex : step.ex <;> simp only [externFinals, hex, Bool.false_eq_true, ↓reduceIte] at h ⊢
    · exact ih.finalsRest out written h
    · split at h <;> try cases h
      rename_i _ later' _ laterOk
      simpa [List.drop_drop] using ih.finalsRest (out.drop step.bytes.length) later' laterOk

/-- Head-parameter classification and representation evidence shared across all parameter classes
in `cAgree`. This is proof-only evidence. -/
private structure CAgreeHeadOk (cur : CArgCursor) (pos : Nat) (hd : ParamItem) (cls : ParamClass) :
    Prop where
  /-- the head item has ABI class `cls` -/
  clsEq : hd.cls = cls
  /-- `ParamClass.ofTy` classifies `hd.ty` as `cls` -/
  clsOk : ParamClass.ofTy cur.width pos hd.ty = .ok cls
  /-- `externParam` encodes `hd.val` to `hd.param` -/
  externOk : externParam cur.width hd.ty hd.val = some hd.param
  /-- the head parameter view represents `hd.val` -/
  viewOk :
    (paramView cur.width cur.mem cls hd.ty hd.val
          ((cur.words.drop cur.index).take cls.wordCount)).represents =
      true

private theorem cAgree_word {cur : CArgCursor} {pos size : Nat} {hd : ParamItem}
    (ih : (cur.advance 1).Agree) (ok : CAgreeHeadOk cur pos hd (.word size)) :
    (cur.cons hd).Agree := by
  have hereOk := ok.externOk
  have viewOk := ok.viewOk
  simp only [ParamClass.wordCount] at viewOk
  obtain ⟨notByRef, sizeEq, fitsWord⟩ :
    hd.ty.isByRef = false ∧ hd.ty.size cur.width = size ∧ size ≤ cur.width.bytes := by
    rcases ofTy_class ok.clsOk with ⟨c, _⟩ | ⟨_, c, -, sz, sm, byRef⟩ | ⟨c, _⟩ | ⟨_, _, c, _⟩ |
      ⟨_, _, c, _⟩
    case inr.inl =>
      cases c
      exact ⟨byRef, sz, sm⟩
    all_goals cases c
  obtain ⟨bytes, enc, hparam⟩ :
    ∃ bytes,
      hd.ty.encode cur.width hd.val = some bytes ∧
        hd.param = ⟨[Layout.bytesToNat bytes], none, [], false⟩ :=
    by
    cases hty : hd.ty with
    | unit =>
      have hCls := ok.clsOk
      rw [hty] at hCls
      cases hCls
    | ref _ _
    | slice _ _ => simp [hty, Ty.isByRef] at notByRef
    | scalar s =>
      rw [hty] at hereOk sizeEq
      obtain ⟨bytes, enc, eq⟩ := Option.map_eq_some_iff.1 hereOk
      have len := (Layout.roundTrip cur.width (.scalar s) hd.val bytes enc).1.trans sizeEq
      exact ⟨bytes, enc, by simp [← eq, scalarWords, len, fitsWord]⟩
    | _ =>
      rw [hty] at hereOk
      simp only [externParam] at hereOk
      (repeat' split at hereOk) <;> try cases hereOk
      exact ⟨_, ‹_›, (Option.some.inj hereOk).symm⟩
  obtain ⟨w, rest, hws⟩ : ∃ w rest, cur.words.drop cur.index = w :: rest := by
    cases hw : cur.words.drop cur.index with
    | nil => simp [paramView, hw] at viewOk
    | cons w rest => exact ⟨w, rest, rfl⟩
  have pvWord :
    paramView cur.width cur.mem (.word size) hd.ty hd.val [w] =
      ⟨w % 2 ^ (8 * size) == Layout.bytesToNat bytes, none⟩ := by
    cases hty : hd.ty with
    | ref _ _
    | slice _ _ => simp [hty, Ty.isByRef] at notByRef
    | _ => simp only [paramView, ← hty, enc]
  simp only [hws, List.take_succ_cons, List.take_zero, pvWord, beq_iff_eq] at viewOk
  exact
    cur.step_pure (hd := hd) (by simpa [ok.clsEq, ParamClass.wordCount] using ih)
      ⟨notByRef, by simp [hparam], by simp [ok.clsEq, ParamClass.wordCount, hws, pvWord], by
        simp [ok.clsEq, ParamClass.wordCount, hws], fun dropped hd' => by
        have f0 : cur.index ∉ dropped :=
          hd' cur.index (Nat.le_refl _) (by simp [ok.clsEq, ParamClass.wordCount])
        simp [ok.clsEq, Convention.paramBytes, ParamClass.wordCount, hws, maskWords, keepWords, f0,
          viewOk, hparam]⟩

private theorem drop_two_words {cur : CArgCursor} {hd : ParamItem}
    (hNil : paramView cur.width cur.mem hd.cls hd.ty hd.val [] = ⟨false, none⟩)
    (hOne : ∀ w, paramView cur.width cur.mem hd.cls hd.ty hd.val [w] = ⟨false, none⟩)
    (viewOk :
      (paramView cur.width cur.mem hd.cls hd.ty hd.val
            ((cur.words.drop cur.index).take 2)).represents =
        true) :
    ∃ w0 w1, ∃ rest, cur.words.drop cur.index = w0 :: w1 :: rest := by
  cases hw : cur.words.drop cur.index with
  | nil => simp [hw, hNil] at viewOk
  | cons w0 r0 =>
    cases r0 with
    | nil => simp [hw, hOne w0] at viewOk
    | cons w1 rest => exact ⟨w0, w1, rest, rfl⟩

private theorem cAgree_wide {cur : CArgCursor} {pos : Nat} {hd : ParamItem}
    (ih : (cur.advance 2).Agree) (ok : CAgreeHeadOk cur pos hd .wide) : (cur.cons hd).Agree := by
  have clsEq := ok.clsEq
  have clsOk := ok.clsOk
  have hereOk := ok.externOk
  have viewOk := ok.viewOk
  simp only [ParamClass.wordCount] at viewOk
  obtain ⟨s, hty, hsz⟩ : ∃ s, hd.ty = .scalar s ∧ hd.ty.size cur.width = 2 * cur.width.bytes := by
    cases hty : hd.ty <;> rw [hty] at clsOk <;> simp only [ParamClass.ofTy] at clsOk
    case scalar s =>
      split at clsOk <;> cases clsOk
      rename_i hlt
      refine ⟨s, rfl, ?_⟩
      rcases cur.width.valid with hw | hw <;> cases s <;>
        simp [Width.bytes, Scalar.bytes, Ty.size, Ty.shape, hw] at hlt ⊢
    all_goals (repeat' split at clsOk) <;> cases clsOk
  rw [hty] at hereOk hsz viewOk
  obtain ⟨bytes, enc, hparam⟩ := Option.map_eq_some_iff.1 hereOk
  have len : bytes.length = 2 * cur.width.bytes :=
    (Layout.roundTrip cur.width (.scalar s) hd.val bytes enc).1.trans hsz
  have notSmall : ¬bytes.length ≤ cur.width.bytes := by
    rcases cur.width.valid with hw | hw <;> simp [Width.bytes, hw] at len ⊢ <;> omega
  obtain ⟨w0, w1, hRest⟩ :=
    drop_two_words (cur := cur) (hd := hd) (by simp [clsEq, hty, paramView])
      (fun _ => by simp [clsEq, hty, paramView]) (by simpa [clsEq, hty] using viewOk)
  obtain ⟨rest, hws⟩ := hRest
  simp only [hws, List.take_succ_cons, List.take_zero, paramView, enc, Bool.and_eq_true,
    beq_iff_eq] at viewOk
  exact
    cur.step_pure (hd := hd) (by simpa [clsEq, ParamClass.wordCount] using ih)
      ⟨by simp [hty, Ty.isByRef], by simp [← hparam, scalarWords, notSmall], by
        simp [clsEq, hty, ParamClass.wordCount, hws, paramView, enc], by
        simp [clsEq, ParamClass.wordCount, hws], fun dropped hd' => by
        have f0 : cur.index ∉ dropped :=
          hd' cur.index (Nat.le_refl _) (by simp [clsEq, ParamClass.wordCount])
        have f1 : cur.index + 1 ∉ dropped :=
          hd' (cur.index + 1) (Nat.le_succ _) (by simp [clsEq, ParamClass.wordCount])
        simp [clsEq, Convention.paramBytes, ParamClass.wordCount, hws, maskWords, keepWords, f0, f1,
          viewOk.1.2, viewOk.2, ← hparam, scalarWords, notSmall]⟩

private theorem cAgree_ref {cur : CArgCursor} {pos : Nat} {hd : ParamItem}
    (ih : (cur.advance 1).Agree) (ok : CAgreeHeadOk cur pos hd .ref) : (cur.cons hd).Agree := by
  have clsEq := ok.clsEq
  have clsOk := ok.clsOk
  have hereOk := ok.externOk
  have viewOk := ok.viewOk
  simp only [ParamClass.wordCount] at viewOk
  obtain ⟨ex, t, hty⟩ : ∃ ex t, hd.ty = .ref ex t := by
    rcases ofTy_class clsOk with ⟨c, _⟩ | ⟨_, c, _⟩ | ⟨c, _⟩ | ⟨_, _, -, hEq, -⟩ | ⟨_, _, c, _⟩
    case inr.inr.inr.inl => exact ⟨_, _, hEq⟩
    all_goals cases c
  rw [hty] at hereOk viewOk
  obtain ⟨bytes, enc, hparam⟩ := Option.map_eq_some_iff.1 hereOk
  have blen := (Layout.roundTrip cur.width t hd.val bytes enc).1
  obtain ⟨w, rest, hws⟩ : ∃ w rest, cur.words.drop cur.index = w :: rest := by
    cases hw : cur.words.drop cur.index with
    | nil => simp [paramView, hw] at viewOk
    | cons w rest => exact ⟨w, rest, rfl⟩
  obtain ⟨hdrop, hget⟩ := drop_cons hws
  simp only [hws, List.take_succ_cons, List.take_zero, paramView, enc, Bool.and_eq_true,
    decide_eq_true_eq] at viewOk
  have hBufs :
    (cur.cons hd).bufs =
      { (cur.advance hd.cls.wordCount).bufs with
        inputs := ⟨cur.index, bytes.length⟩ :: (cur.advance hd.cls.wordCount).bufs.inputs,
        outputs :=
          if ex then ⟨cur.index, bytes.length⟩ :: (cur.advance hd.cls.wordCount).bufs.outputs
          else (cur.advance hd.cls.wordCount).bufs.outputs } := by
    simp only [CArgCursor.bufs]
    rw [clsEq, hty]
    cases ex <;> simp [paramBuffers, ParamClass.wordCount, blen]
  have hBytes :
    cur.mem.readBytes w bytes.length = bytes ∧
      (if ex then cur.mem.writable w bytes.length else cur.mem.readable w bytes.length) = true := by
    simpa [holdsBytes] using viewOk.1
  exact
    cur.step_buf (hd := hd) (by simpa [clsEq, ParamClass.wordCount] using ih)
      ⟨w, ex, t, bytes, hBufs, by
        simp [CArgCursor.view, clsEq, hty, argsView, paramView, hws, hdrop, enc,
          ParamClass.wordCount],
        by simp [← hparam], hget, hBytes.1, hBytes.2, by simp [clsEq, ParamClass.wordCount], by
        simp [clsEq, ParamClass.wordCount, hws], fun dropped hd' => by
        have inD : cur.index ∈ dropped :=
          (hd' cur.index (Nat.le_refl _) (by simp [clsEq, ParamClass.wordCount])).2 rfl
        simp [clsEq, Convention.paramBytes, ParamClass.wordCount, hws, maskWords, keepWords, inD,
          ← hparam],
        fun hex m s fs => by simp [hty, hex, finalsRepresent],
        fun hex m s f fs enc' henc hlen hread => by
        simp [hty, hex, finalsRepresent, henc, hlen, hread]⟩

private theorem cAgree_slice_events {cur : CArgCursor} {elems : List Val} {dropped : List Nat}
    (bounded : ∀ w ∈ cur.words, w < 2 ^ cur.width.bits)
    (hDrop : ∃ w0 rest, cur.words.drop cur.index = w0 :: elems.length :: rest)
    (hd' : ∀ k, cur.index ≤ k → k < cur.index + 2 → (k ∈ dropped ↔ k = cur.index)) :
    keepWords dropped cur.index
        (maskWords (Convention.paramBytes cur.width [.slice]) ((cur.words.drop cur.index).take 2)) =
      [elems.length] := by
  obtain ⟨w0, rest, hws⟩ := hDrop
  have inD : cur.index ∈ dropped := (hd' cur.index (Nat.le_refl _) (by omega)).2 rfl
  have notD : cur.index + 1 ∉ dropped := fun hm => by
    have := (hd' (cur.index + 1) (Nat.le_succ _) (by omega)).1 hm
    omega
  have lt : elems.length < 2 ^ cur.width.bits :=
    bounded elems.length
      (List.mem_of_mem_drop
        (by
          rw [hws]
          simp))
  simp [Convention.paramBytes, hws, maskWords, keepWords, inD, notD, width_bits_eq,
    Nat.mod_eq_of_lt lt]

private theorem cAgree_slice {cur : CArgCursor} {pos : Nat} {hd : ParamItem}
    (bounded : ∀ w ∈ cur.words, w < 2 ^ cur.width.bits) (ih : (cur.advance 2).Agree)
    (ok : CAgreeHeadOk cur pos hd .slice) : (cur.cons hd).Agree := by
  have clsEq := ok.clsEq
  have clsOk := ok.clsOk
  have hereOk := ok.externOk
  have viewOk := ok.viewOk
  simp only [ParamClass.wordCount] at viewOk
  obtain ⟨ex, elem, hty⟩ : ∃ ex e, hd.ty = .slice ex e := by
    rcases ofTy_class clsOk with ⟨c, _⟩ | ⟨_, c, _⟩ | ⟨c, _⟩ | ⟨_, _, c, _⟩ | ⟨_, _, -, hEq, -⟩
    case inr.inr.inr.inr => exact ⟨_, _, hEq⟩
    all_goals cases c
  rw [hty] at hereOk viewOk
  cases hval : hd.val <;> rw [hval] at hereOk <;> try simp [externParam] at hereOk
  rename_i elems
  obtain ⟨bytes, enc, hparam⟩ := hereOk
  have blen : bytes.length = elems.length * elem.size cur.width :=
    (Layout.roundTrip cur.width (.arr elem elems.length) (.agg elems) bytes enc).1
  obtain ⟨w0, w1, hRest⟩ :=
    drop_two_words (cur := cur) (hd := hd) (by simp [clsEq, hty, paramView])
      (fun _ => by simp [clsEq, hty, paramView]) (by simpa [clsEq, hty] using viewOk)
  obtain ⟨rest, hws⟩ := hRest
  obtain ⟨hdrop1, hget0⟩ := drop_cons hws
  obtain ⟨hdrop2, hget1⟩ := drop_cons hdrop1
  rw [hval] at viewOk
  simp only [hws, List.take_succ_cons, List.take_zero, paramView, enc, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq] at viewOk
  have lenEq : w1 = elems.length := viewOk.1.1
  have hBufs :
    (cur.cons hd).bufs =
      { (cur.advance hd.cls.wordCount).bufs with
        inputs := ⟨cur.index, bytes.length⟩ :: (cur.advance hd.cls.wordCount).bufs.inputs,
        outputs :=
          if ex then ⟨cur.index, bytes.length⟩ :: (cur.advance hd.cls.wordCount).bufs.outputs
          else (cur.advance hd.cls.wordCount).bufs.outputs } := by
    simp only [CArgCursor.bufs]
    rw [clsEq, hty]
    cases ex <;>
      simp only [paramBuffers, ParamClass.wordCount, hget1, lenEq, blen, Bool.false_eq_true,
        ↓reduceIte]
  have hBytes :
    cur.mem.readBytes w0 bytes.length = bytes ∧
      (if ex then cur.mem.writable w0 bytes.length else cur.mem.readable w0 bytes.length) =
        true := by
    simpa [holdsBytes] using viewOk.1.2
  exact
    cur.step_buf (hd := hd) (by simpa [clsEq, ParamClass.wordCount] using ih)
      ⟨w0, ex, .arr elem elems.length, bytes, hBufs, by
        simp [CArgCursor.view, clsEq, hty, hval, argsView, paramView, hws, hdrop2, enc,
          ParamClass.wordCount],
        by simp [← hparam], hget0, hBytes.1, hBytes.2, by simp [clsEq, ParamClass.wordCount], by
        simp [clsEq, ParamClass.wordCount, hws], fun dropped hd' => by
        rw [clsEq, ← hparam]
        exact
          cAgree_slice_events bounded ⟨w0, rest, by rwa [← lenEq]⟩
            (by simpa [clsEq, ParamClass.wordCount] using hd'),
        fun hex _ _ _ => by simp [hty, hex, finalsRepresent],
        fun hex _ _ final _ _ henc hlen hread => by
        obtain ⟨fe, rfl, feLen⟩ : ∃ fe, final = .agg fe ∧ fe.length = elems.length := by
          cases final <;> simp_all [Ty.encode]
        simp [hty, hex, finalsRepresent, feLen, henc, hlen, hread]⟩

private theorem cAgree_unit {cur : CArgCursor} {pos : Nat} {hd : ParamItem}
    (ih : (cur.advance 0).Agree) (ok : CAgreeHeadOk cur pos hd .none) : (cur.cons hd).Agree := by
  have hereOk := ok.externOk
  have hty : hd.ty = .unit := by
    rcases ofTy_class ok.clsOk with ⟨-, h⟩ | ⟨_, c, _⟩ | ⟨c, _⟩ | ⟨_, _, c, _⟩ | ⟨_, _, c, _⟩
    · exact h
    all_goals cases c
  have hparam : hd.param = ⟨[], none, [], false⟩ := by
    rw [hty] at hereOk
    simp only [externParam] at hereOk
    split at hereOk <;> simp_all
  exact
    cur.step_pure (hd := hd) (by simpa [ok.clsEq, ParamClass.wordCount] using ih)
      ⟨by simp [hty, Ty.isByRef], by simp [hparam], by
        simp [ok.clsEq, hty, paramView, ParamClass.wordCount], by
        simp [ok.clsEq, ParamClass.wordCount], fun _ _ => by
        simp [ok.clsEq, Convention.paramBytes, ParamClass.wordCount, hparam, maskWords, keepWords]⟩

/-- Premises establishing `CArgCursor.Agree` at cursor `cur` starting from parameter index `k`.
This is proof-only evidence. -/
private structure CAgreePrem (cur : CArgCursor) (k : Nat) : Prop where
  /-- every argument word fits in `cur.width.bits` bits -/
  bounded : ∀ w ∈ cur.words, w < 2 ^ cur.width.bits
  /-- `paramClasses` classifies `cur.tys` into `cur.classes` -/
  classesOk : paramClasses cur.width k cur.tys = .ok cur.classes
  /-- `cur.view.represents` holds at `cur.index` -/
  viewOk : cur.view.represents = true
  /-- `externParams` encodes `cur.vals` to `cur.params` -/
  externOk : externParams cur.width cur.tys cur.vals = some cur.params

private theorem cAgree_nil {cur : CArgCursor} {k : Nat} (hTys : cur.tys = [])
    (pre : CAgreePrem cur k) : cur.Agree := by
  have classesOk := pre.classesOk
  have view := pre.viewOk
  have extern := pre.externOk
  rw [hTys] at classesOk extern
  simp only [paramClasses, Except.ok.injEq] at classesOk
  have hCls : cur.classes = [] := classesOk.symm
  cases hVals : cur.vals with
  | cons => simp [CArgCursor.view, argsView, hTys, hCls, hVals] at view
  | nil =>
    rw [hVals] at extern
    simp only [externParams, Option.some.injEq] at extern
    have hParams : cur.params = [] := extern.symm
    cases hw : cur.words.drop cur.index with
    | cons => simp [CArgCursor.view, argsView, hTys, hCls, hVals, hw] at view
    | nil =>
      refine
        ⟨fun _ _ => by simp [Convention.paramBytes, maskWords, keepWords, hCls, hParams, hw], by
          simp [CArgCursor.bufs, paramBuffers, hTys, hCls, hParams], by
          simp [CArgCursor.bufs, paramBuffers, SyscallBuffers.accessible, SyscallBuffers.writes,
            hTys, hCls],
          by simp [CArgCursor.bufs, CArgCursor.view, paramBuffers, argsView, hTys, hCls, hVals, hw],
          fun _ _ _ h _ => by
          rw [hParams] at h
          simp only [externFinals, Option.some.injEq] at h
          subst h
          simp [finalsRepresent, hTys], fun _ _ h => by
          rw [hParams] at h
          simp only [externFinals, Option.some.injEq] at h
          subst h
          simp [CArgCursor.bufs, paramBuffers, hTys, hCls]⟩

/-- Well-typed, represented argument words at cursor `cur` satisfy `CArgCursor.Agree`. -/
private theorem cAgree :
    (tys : List Ty) → ∀ {cur : CArgCursor} {k : Nat}, cur.tys = tys → CAgreePrem cur k → cur.Agree
  | [], _, _, hTys, pre => cAgree_nil hTys pre
  | ty :: tys, cur, k, hTys, pre => by
    have classesOk := pre.classesOk
    have view := pre.viewOk
    have extern := pre.externOk
    rw [hTys] at classesOk extern
    simp only [paramClasses, except_bind_ok, pure, Except.pure, Except.ok.injEq] at classesOk
    obtain ⟨cls, headOk, hRest⟩ := classesOk
    obtain ⟨rest, tailOk, hCls⟩ := hRest
    have hCls' : cur.classes = cls :: rest := hCls.symm
    cases hVals : cur.vals with
    | nil => simp [CArgCursor.view, argsView, hTys, hCls', hVals] at view
    | cons v
      vals =>
      simp only [CArgCursor.view, argsView, hTys, hCls', hVals, Bool.and_eq_true] at view
      rw [hVals] at extern
      simp only [externParams] at extern
      split at extern
      · next here later hereOk
          laterOk =>
          have hParams : cur.params = here :: later := (Option.some.inj extern).symm
          let tail : CArgCursor :=
            { cur with
              tys := tys, classes := rest, vals := vals, params := later }
          have hCur : tail.cons ⟨ty, cls, v, here⟩ = cur := by
            cases cur
            simp only [CArgCursor.cons, tail, CArgCursor.mk.injEq, true_and]
            exact ⟨hTys.symm, hCls'.symm, hVals.symm, hParams.symm⟩
          have ih' : (tail.advance cls.wordCount).Agree :=
            cAgree tys (cur := tail.advance cls.wordCount) (k := k + 1) rfl
              ⟨pre.bounded, tailOk, by simpa [CArgCursor.view, tail, List.drop_drop] using view.2,
                laterOk⟩
          rw [← hCur]
          cases cls with
          | none =>
            exact
              cAgree_unit (cur := tail) (hd := ⟨ty, .none, v, here⟩) ih'
                ⟨rfl, headOk, hereOk, view.1⟩
          | word size =>
            exact
              cAgree_word (cur := tail) (hd := ⟨ty, .word size, v, here⟩) ih'
                ⟨rfl, headOk, hereOk, view.1⟩
          | wide =>
            exact
              cAgree_wide (cur := tail) (hd := ⟨ty, .wide, v, here⟩) ih'
                ⟨rfl, headOk, hereOk, view.1⟩
          | ref =>
            exact
              cAgree_ref (cur := tail) (hd := ⟨ty, .ref, v, here⟩) ih' ⟨rfl, headOk, hereOk, view.1⟩
          | slice =>
            exact
              cAgree_slice (cur := tail) (hd := ⟨ty, .slice, v, here⟩) pre.bounded ih'
                ⟨rfl, headOk, hereOk, view.1⟩
      · cases extern

/-! ## Result representation -/

private theorem mod_mod_lt_bits (width : Width) (x : Nat) {k : Nat} (hk : k ≤ width.bytes) :
    x % 2 ^ width.bits % 2 ^ (8 * k) % 2 ^ width.bits = x % 2 ^ (8 * k) := by
  have hkbits : 8 * k ≤ width.bits := by
    rcases width.valid with hw | hw <;> simp [Width.bytes, hw] at hk ⊢ <;> omega
  rw [Nat.mod_mod_of_dvd x (Nat.pow_dvd_pow 2 hkbits),
    Nat.mod_eq_of_lt
      (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.pow_pos (by omega)))
        (Nat.pow_le_pow_right (by omega) hkbits))]

private theorem resultWords_one (width : Width) (n size : Nat) (h : size ≤ width.bytes) :
    resultWords width (Memory.natBytes n size) 1 = [n % 256 ^ size] := by
  simp only [resultWords, List.range_one, List.map_cons, List.map_nil, Nat.mul_zero, Layout.window,
    List.drop_zero]
  rw [List.take_of_length_le (by simpa using h), Layout.bytesToNat_natBytes]

private theorem resultWords_two (width : Width) (n s : Nat) (h : s ≤ width.bytes) :
    resultWords width (Memory.natBytes n (width.bytes + s)) 2 =
      [n % 256 ^ width.bytes, n / 256 ^ width.bytes % 256 ^ s] := by
  have lw := Memory.natBytes_length n width.bytes
  have e0 :
    Layout.window (Memory.natBytes n width.bytes ++ Memory.natBytes (n / 256 ^ width.bytes) s) 0
        width.bytes =
      Memory.natBytes n width.bytes := by
    simp only [Layout.window, List.drop_zero]
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have e1 :
    Layout.window (Memory.natBytes n width.bytes ++ Memory.natBytes (n / 256 ^ width.bytes) s)
        width.bytes width.bytes =
      Memory.natBytes (n / 256 ^ width.bytes) s := by
    simp only [Layout.window]
    rw [List.drop_left' lw, List.take_of_length_le (by simpa using h)]
  have two : List.range 2 = [0, 1] := rfl
  simp only [resultWords, two, List.map_cons, List.map_nil, natBytes_add, Nat.mul_zero, Nat.mul_one,
    e0, e1, Layout.bytesToNat_natBytes]

private theorem not_w32_of_gt {width : Width} {ty : Ty} (hgt : width.bytes < ty.size width) :
    ¬(ty = .scalar .i32 ∨ ty = .scalar .u32) := by
  rintro (rfl | rfl) <;> rcases width.valid with hw | hw <;>
    simp [Ty.size, Ty.shape, Scalar.bytes, Width.bytes, hw] at hgt

private theorem result_words_one_w32 {width : Width} {sig : Sig} {raw bytes : Nat}
    (hsize : sig.result.size width = bytes) (small : bytes ≤ width.bytes)
    (w32 : sig.result = .scalar .i32 ∨ sig.result = .scalar .u32) :
    resultWordsFor width sig.result (Memory.natBytes raw bytes) 1 =
      (cutResults width sig [BitVec.ofNat width.bits raw]).map (·.toNat) := by
  have hsz : bytes = 4 := by
    rcases w32 with h | h <;> rw [h] at hsize <;>
      simpa [Ty.size, Ty.shape, Scalar.bytes] using hsize.symm
  rw [hsz] at hsize small ⊢
  have lt32 : raw % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  rcases width.valid with hw | hw
  · simp only [resultWordsFor, hw, w32, true_and, resultWords_one width raw 4 small, cutResults,
      hsize, List.mapIdx_cons, List.mapIdx_nil, List.map_cons, List.map_nil, BitVec.toNat_ofNat,
      Nat.mul_zero, Nat.sub_zero, show min width.bytes 4 = 4 by omega,
      show (256 : Nat) ^ 4 = 2 ^ 32 by decide]
    simp [Nat.mod_eq_of_lt lt32]
  · have hw' : width = .w64 := by
      cases width
      simp at hw
      subst hw
      rfl
    have lt64 : Scalar.word .w64 .i32 (raw % 2 ^ 32) < 2 ^ 64 := by
      dsimp only [Scalar.word]
      rw [show Width.w64.bits = 64 from rfl]
      split <;> omega
    rw [hw'] at hsize ⊢
    simp only [resultWordsFor, cutResults, hsize, show Width.w64.bits = 64 from rfl,
      show Width.w64.bytes = 8 from rfl, w32, Layout.bytesToNat_natBytes,
      show (256 : Nat) ^ 4 = 2 ^ 32 by decide, List.mapIdx_cons, List.mapIdx_nil, List.map_cons,
      List.map_nil, BitVec.toNat_ofNat, Nat.mul_zero, Nat.sub_zero, show min 8 4 = 4 by decide,
      true_and, ↓reduceIte, List.cons.injEq, and_true]
    rw [Nat.mod_mod_of_dvd _ (by decide : 2 ^ 32 ∣ 2 ^ 64), Nat.mod_eq_of_lt lt64]

private theorem result_words {width : Width} {sig : Sig} {val : Val} {raw count bytes : Nat}
    (cls : ResultClass.ofTy width sig.result = .ok (.words count bytes))
    (enc : sig.result.encode width val = some (Memory.natBytes raw bytes)) :
    ∀ (words : List Nat) (mem : Memory),
      resultRepresents width (.words count bytes) sig.result val words
          ((cutResults width sig
                (if count = 2 then
                  [BitVec.ofNat width.bits raw, BitVec.ofNat width.bits (raw / 2 ^ width.bits)]
                else [BitVec.ofNat width.bits raw].take count)).map
            (·.toNat))
          mem =
        true := by
  intro words mem
  have ⟨hsize, hc⟩ :
    sig.result.size width = bytes ∧
      (count = 1 ∧ bytes ≤ width.bytes ∨
        count = 2 ∧ width.bytes < bytes ∧ bytes ≤ 2 * width.bytes) :=
    by
    rcases (ofTy_ok cls).2 with ⟨c, _⟩ | ⟨c, _, le⟩ | ⟨c, gt, le⟩ | ⟨c, _⟩
    · cases c
    · injection c with h1 h2
      exact ⟨h2.symm, .inl ⟨h1, by omega⟩⟩
    · injection c with h1 h2
      exact ⟨h2.symm, .inr ⟨h1, by omega, by omega⟩⟩
    · cases c
  have hpow : (256 : Nat) ^ width.bytes = 2 ^ width.bits := by
    rcases width.valid with hw | hw <;> simp [Width.bytes, hw] <;> decide
  simp only [resultRepresents, enc, beq_iff_eq]
  rcases hc with ⟨hcount, small⟩ | ⟨hcount, big, le⟩
  · rw [hcount]
    by_cases w32 : sig.result = .scalar .i32 ∨ sig.result = .scalar .u32
    · simpa [show (1 : Nat) ≠ 2 by omega] using (result_words_one_w32 hsize small w32).symm
    · simp only [resultWordsFor, w32, and_false, ↓reduceIte, resultWords_one width raw bytes small,
        cutResults, hsize, List.take_succ_cons, List.take_zero, List.mapIdx_cons, List.mapIdx_nil,
        List.map_cons, List.map_nil, BitVec.toNat_ofNat, Nat.mul_zero, Nat.sub_zero,
        show (1 : Nat) ≠ 2 by omega, List.cons.injEq, and_true,
        show min width.bytes bytes = bytes by omega, Nat.pow_mul]
      simpa [Nat.pow_mul] using mod_mod_lt_bits width raw small
  · rw [hcount]
    obtain ⟨s, hs⟩ : ∃ s, bytes = width.bytes + s := ⟨bytes - width.bytes, by omega⟩
    rw [hs] at hsize big le ⊢
    have nw32 := not_w32_of_gt (by omega : width.bytes < sig.result.size width)
    simp only [resultWordsFor, show (2 : Nat) ≠ 1 by omega, ↓reduceIte,
      resultWords_two width raw s (by omega), cutResults, hsize, nw32, and_false, List.mapIdx_cons,
      List.mapIdx_nil, List.map_cons, List.map_nil, BitVec.toNat_ofNat, Nat.mul_zero, Nat.sub_zero,
      List.cons.injEq, and_true, show width.bytes + s - width.bytes * (0 + 1) = s by omega,
      show min width.bytes (width.bytes + s) = width.bytes by omega,
      show min width.bytes s = s by omega, hpow,
      show (256 : Nat) ^ s = 2 ^ (8 * s) by rw [Nat.pow_mul]]
    exact ⟨by simp [width_bits_eq], mod_mod_lt_bits width (raw / 2 ^ width.bits) (by omega)⟩

/-! ## Unified C-call realisation -/

/-- Context, C entry metadata, and free-stack predicate for `cCallMeaning_realises`. This is
data. -/
public structure CCallSpec where
  /-- Core evaluation context supplying width, environment, and oracle -/
  ctx : Ctx
  /-- target address of the C entry -/
  addr : Nat
  /-- external symbol name of the C function -/
  sym : String
  /-- Core signature of the C function -/
  sig : Sig
  /-- compiled C entry descriptor -/
  entry : CEntry
  /-- free-stack address predicate -/
  free : Nat → Bool

/-- Inputs and proof obligations for one C call realisation step. This is a mix of data and
proof. -/
private structure CCallSetup where
  /-- the call-site specification holding context, symbol, and signature -/
  spec : CCallSpec
  /-- the ABI convention computed for `spec.sig` -/
  conv : Convention
  /-- the world at call entry -/
  world : World
  /-- the argument words passed at the machine boundary -/
  words : List Nat
  /-- the memory at call entry -/
  mem : Memory
  /-- the Core argument values -/
  vals : List Val
  /-- the encoded Core extern parameters -/
  ps : List ExternParam
  /-- the oracle's extern outcome -/
  outc : ExternOutcome
  /-- the decoded exclusive parameter final values -/
  written : ExternFinals
  /-- the decoded Core result value -/
  result : Val
  /-- `Convention.ofSig` produces `conv` -/
  convOk : Convention.ofSig spec.ctx.width spec.sig = .ok conv
  /-- `callView.represents` holds at call entry -/
  viewOk : (callView spec.ctx.width spec.sig conv vals words mem).represents = true
  /-- every argument word fits in `spec.ctx.width.bits` bits -/
  bounded : ∀ w ∈ words, w < 2 ^ spec.ctx.width.bits
  /-- `externParams` produces `ps` -/
  hps : externParams spec.ctx.width spec.sig.params vals = some ps
  /-- `externFinals` produces `written` -/
  hwr : externFinals spec.ctx.width ps outc.answer.bytesOut = some written
  /-- `externResult` produces `result` -/
  hres : externResult spec.ctx.width spec.sig.result outc.answer written.rest = some result
  /-- the oracle produces `outc` for the encoded call -/
  hout :
    World.callExtern spec.ctx.oracle world
        ⟨.cfn spec.sym, ps.flatMap (·.words), ps.flatMap (·.bytes)⟩ =
      outc

private abbrev CCallSetup.width (S : CCallSetup) : Width :=
  S.spec.ctx.width

private abbrev CCallSetup.sig (S : CCallSetup) : Sig :=
  S.spec.sig

private def CCallSetup.entry (S : CCallSetup) : CEntry :=
  { addr := S.spec.addr, symbol := S.spec.sym, arity := S.conv.argWords,
    buffers := cBuffers S.width S.sig S.conv, resultWords := S.conv.resultWords,
    argBytes := S.conv.argBytes S.width, hiddenResult := S.conv.result.isHidden }

private abbrev CCallSetup.startIdx (S : CCallSetup) : Nat :=
  if S.conv.result.isHidden then 1 else 0

private abbrev CCallSetup.extraBufs (S : CCallSetup) : List Buffer :=
  match S.conv.result with
  | .hidden b => [⟨0, b⟩]
  | _ => []

private abbrev CCallSetup.cursor (S : CCallSetup) : CArgCursor :=
  ⟨S.width, S.mem, S.words, S.startIdx, S.sig.params, S.conv.params, S.vals, S.ps⟩

private theorem CCallSetup.paramWords_eq (S : CCallSetup) :
    paramWords S.conv S.words = S.words.drop S.startIdx := by
  cases hr : S.conv.result <;> simp [paramWords, CCallSetup.startIdx, ResultClass.isHidden, hr]

private theorem CCallSetup.lenOk (S : CCallSetup) : S.words.length = S.conv.argWords := by
  have hv := S.viewOk
  simp only [callView, Bool.and_eq_true, beq_iff_eq] at hv
  obtain ⟨hLeft, _⟩ := hv
  obtain ⟨hCore, _⟩ := hLeft
  exact hCore.1

private theorem CCallSetup.argsRep (S : CCallSetup) : S.cursor.view.represents = true := by
  have hv := S.viewOk
  simp only [callView, Bool.and_eq_true, S.paramWords_eq] at hv
  obtain ⟨hLeft, _⟩ := hv
  obtain ⟨hCore, _⟩ := hLeft
  exact hCore.2

private theorem CCallSetup.apart (S : CCallSetup) :
    exclusiveApart (callView S.width S.sig S.conv S.vals S.words S.mem).spans = true := by
  have hv := S.viewOk
  simp only [callView, Bool.and_eq_true] at hv
  exact hv.2

private theorem CCallSetup.cBuffers_eq (S : CCallSetup) :
    cBuffers S.width S.sig S.conv S.words =
      { S.cursor.bufs with outputs := S.cursor.bufs.outputs ++ S.extraBufs } := by
  cases hr : S.conv.result with
  | hidden b =>
    simp [cBuffers, CCallSetup.cursor, CCallSetup.startIdx, CCallSetup.extraBufs,
      ResultClass.isHidden, hr]
  | none
  | words _ _ =>
    simp only [cBuffers, CCallSetup.startIdx, CCallSetup.extraBufs, ResultClass.isHidden, hr,
      Bool.false_eq_true, ↓reduceIte, CArgCursor.bufs, List.append_nil]

private theorem CCallSetup.addrArgs_iff (S : CCallSetup) :
    ∀ x,
      S.startIdx ≤ x →
        (x ∈ (cBuffers S.width S.sig S.conv S.words).addrArgs ↔
          ∃ u ∈ S.cursor.bufs.inputs, u.addrArg = x) := by
  intro x hx
  rw [S.cBuffers_eq]
  simp only [SyscallBuffers.addrArgs, SyscallBuffers.writes, paramBuffers_output,
    Option.toList_none, List.nil_append, List.mem_append, List.map_append, List.mem_map]
  refine
    ⟨fun h =>
      h.elim id fun h' =>
        h'.elim (fun ⟨a, m, e⟩ => ⟨a, paramBuffers_outputs_sub _ _ _ a m, e⟩) fun ⟨a, m, e⟩ => ?_,
      Or.inl⟩
  cases hr : S.conv.result <;>
    simp [CCallSetup.extraBufs, CCallSetup.startIdx, ResultClass.isHidden, hr] at hx m
  subst m
  dsimp only at e
  omega

/-- Buffer accessibility, masked event words, and exclusive write-span alignment for `S`. This is
proof-only evidence. -/
private structure CCallBuffersOk (S : CCallSetup) : Prop where
  /-- all parameter and hidden-result buffers are accessible in entry memory -/
  accessible : (cBuffers S.width S.sig S.conv S.words).accessible S.words S.mem = true
  /-- keeping non-address masked words recovers Core's extern words -/
  events :
    keepWords (cBuffers S.width S.sig S.conv S.words).addrArgs 0
        (maskWords (S.conv.argBytes S.width) S.words) =
      S.ps.flatMap (·.words)
  /-- written buffers align with exclusive spans of `callView` -/
  writes :
    (cBuffers S.width S.sig S.conv S.words).writes.map (bufSpan · S.words) =
      (callView S.width S.sig S.conv S.vals S.words S.mem).spans.filter (·.exclusive)

private theorem CCallSetup.buffers_ok (S : CCallSetup) (cA : S.cursor.Agree) :
    CCallBuffersOk S := by
  have hDrop := S.addrArgs_iff
  cases hr : S.conv.result with
  | none
  | words _
    _ =>
    have hStart : S.startIdx = 0 := by simp [CCallSetup.startIdx, ResultClass.isHidden, hr]
    rw [CCallSetup.cursor, hStart] at cA hDrop
    exact
      ⟨by simpa [CArgCursor.bufs, cBuffers, hr] using cA.access, by
        simpa [CArgCursor.bufs, cBuffers, Convention.argBytes, hr] using cA.events _ hDrop, by
        simpa [CArgCursor.bufs, CArgCursor.view, cBuffers, SyscallBuffers.writes, callView,
          paramWords, hiddenSpan, hr] using cA.spans⟩
  | hidden b =>
    have lenOk := S.lenOk
    have hiddenOk :
      (match (hiddenSpan S.conv S.words).toList with
        | [span] =>
          S.mem.writable span.addr span.len && decide (span.addr + span.len ≤ 2 ^ S.width.bits)
        | _ => true) =
        true := by
      have hv := S.viewOk
      simp only [callView, Bool.and_eq_true] at hv
      exact hv.1.2
    rcases hw : S.words with _ | ⟨h0, ws⟩
    · simp only [hw, Convention.argWords, hr, List.length_nil] at lenOk
      omega
    have hAcc := cA.access
    have hStart : S.startIdx = 1 := by simp [CCallSetup.startIdx, ResultClass.isHidden, hr]
    rw [CCallSetup.cursor, hStart, hw] at cA hAcc hDrop
    simp only [SyscallBuffers.accessible, SyscallBuffers.writes, paramBuffers_output,
      Option.toList_none, List.nil_append, Bool.and_eq_true] at hAcc
    simp only [hiddenSpan, hr, hw, Option.toList_some, Bool.and_eq_true] at hiddenOk
    have h0In : 0 ∈ (cBuffers S.width S.sig S.conv (h0 :: ws)).addrArgs := by
      rw [← hw, S.cBuffers_eq]
      simp [CCallSetup.extraBufs, hr, SyscallBuffers.addrArgs, SyscallBuffers.writes]
    refine
      ⟨?_, by
        simpa [hw, Convention.argBytes, hr, maskWords, keepWords, h0In] using cA.events _ hDrop, ?_⟩
    · rw [S.cBuffers_eq]
      simp only [CCallSetup.extraBufs, CCallSetup.cursor, hStart, hr, hw, SyscallBuffers.accessible,
        SyscallBuffers.writes, paramBuffers_output, Option.toList_none, List.nil_append,
        Bool.and_eq_true, List.all_append, List.all_cons, List.all_nil, Bool.and_true, Buffer.addr,
        List.getD_cons_zero]
      exact ⟨hAcc.1, hAcc.2, hiddenOk.1⟩
    · rw [S.cBuffers_eq]
      simp only [CCallSetup.extraBufs, CCallSetup.cursor, hStart, hr, hw, SyscallBuffers.writes,
        paramBuffers_output, Option.toList_none, List.nil_append, callView, paramWords, hiddenSpan,
        Option.toList_some, List.map_append, List.filter_append, List.map_cons, List.map_nil,
        List.filter_cons, List.filter_nil, List.drop_succ_cons, List.drop_zero]
      simpa [CArgCursor.bufs, CArgCursor.view, bufSpan, Buffer.addr] using cA.spans

private theorem CCallSetup.result_rep_hidden (S : CCallSetup) {b : Nat}
    (hr : S.conv.result = .hidden b)
    (laid :
      Laid
        (S.mem.writeBuffers S.words (S.cursor.bufs.outputs ++ S.extraBufs) S.outc.answer.bytesOut)
        S.mem S.words (S.cursor.bufs.outputs ++ S.extraBufs) S.outc.answer.bytesOut)
    (restEq :
      S.written.rest = S.outc.answer.bytesOut.drop (S.cursor.bufs.outputs.map (·.len)).sum) :
    resultRepresents S.width S.conv.result S.sig.result S.result S.words
        ((cutResults S.width S.sig (cResults S.entry S.words S.outc.answer.result S.width.bits)).map
          (·.toNat))
        (S.mem.writeBuffers S.words (S.cursor.bufs.outputs ++ S.extraBufs) S.outc.answer.bytesOut) =
      true := by
  have resultOk := (ofSig_parts S.convOk).2
  have lenOk := S.lenOk
  rw [hr] at resultOk
  have ⟨sz, big⟩ : S.sig.result.size S.width = b ∧ 2 * S.width.bytes < b := by
    rcases (ofTy_ok resultOk).2 with ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, gt⟩ <;> cases c
    exact ⟨rfl, gt⟩
  rcases hw : S.words with _ | ⟨h0, ws⟩
  · simp only [hw, Convention.argWords, hr, List.length_nil] at lenOk
    omega
  have hres := S.hres
  have hbig : ¬S.sig.result.size S.width ≤ 2 * S.width.bytes := by omega
  simp only [externResult, hbig, ↓reduceIte] at hres
  have enc := ofBytes_encode hres
  have len : (S.written.rest.take b).length = b := by
    simpa [sz] using (Layout.roundTrip S.width S.sig.result S.result _ enc).1
  have lh :=
    laid ⟨⟨h0, b, true⟩, S.written.rest.take b⟩
      (by
        rw [bufferWrites_append, List.mem_append]
        exact
          Or.inr
            (by simp [CCallSetup.extraBufs, hr, bufferWrites, bufSpan, Buffer.addr, hw, restEq]))
  have dropNil : (S.mem.readBytes h0 b).drop b = [] :=
    List.drop_eq_nil_of_le (Nat.le_of_eq (readBytes_length S.mem h0 b))
  simp only [Bytes.overlay, List.take_zero, List.nil_append, Nat.zero_add, len, dropNil,
    List.append_nil] at lh
  have nw32 := not_w32_of_gt (by omega : S.width.bytes < S.sig.result.size S.width)
  have h0Lt : h0 < 2 ^ S.width.bits := S.bounded h0 (by simp [hw])
  simp only [hr, resultRepresents, sz, enc, Bool.and_eq_true, beq_iff_eq, len]
  exact
    ⟨by
      simp [cResults, CCallSetup.entry, ResultClass.isHidden, Convention.resultWords,
        ResultClass.wordCount, hr, cutResults, nw32, Nat.mod_eq_of_lt h0Lt, sz,
        show min S.width.bytes b = S.width.bytes by omega, width_bits_eq],
      by simpa [hw] using lh⟩

private theorem CCallSetup.result_rep (S : CCallSetup)
    (laid :
      Laid
        (S.mem.writeBuffers S.words (S.cursor.bufs.outputs ++ S.extraBufs) S.outc.answer.bytesOut)
        S.mem S.words (S.cursor.bufs.outputs ++ S.extraBufs) S.outc.answer.bytesOut)
    (restEq :
      S.written.rest = S.outc.answer.bytesOut.drop (S.cursor.bufs.outputs.map (·.len)).sum) :
    resultRepresents S.width S.conv.result S.sig.result S.result S.words
        ((cutResults S.width S.sig (cResults S.entry S.words S.outc.answer.result S.width.bits)).map
          (·.toNat))
        (S.mem.writeBuffers S.words (S.cursor.bufs.outputs ++ S.extraBufs) S.outc.answer.bytesOut) =
      true := by
  have resultOk := (ofSig_parts S.convOk).2
  cases hr : S.conv.result with
  | hidden b =>
    rw [← hr]
    exact S.result_rep_hidden hr laid restEq
  | none =>
    rw [hr] at resultOk
    have sz : S.sig.result.size S.width = 0 := by
      rcases (ofTy_ok resultOk).2 with ⟨-, sz⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩
      · exact sz
      all_goals cases c
    have hres := S.hres
    simp only [externResult, sz, Nat.zero_le, ↓reduceIte] at hres
    have enc := ofBytes_encode hres
    simp only [Memory.natBytes, List.range_zero, List.map_nil] at enc
    simp [resultRepresents, cResults, CCallSetup.entry, ResultClass.isHidden,
      Convention.resultWords, ResultClass.wordCount, hr, cutResults, enc]
  | words count b =>
    rw [hr] at resultOk
    have small : S.sig.result.size S.width = b ∧ b ≤ 2 * S.width.bytes := by
      rcases (ofTy_ok resultOk).2 with ⟨c, _⟩ | ⟨c, _, le⟩ | ⟨c, _, le⟩ | ⟨c, _⟩ <;> cases c
      · exact
          ⟨rfl, by
            dsimp only [CCallSetup.width, CCallSetup.sig] at le ⊢
            omega⟩
      · exact ⟨rfl, le⟩
    have hres := S.hres
    simp only [externResult, small.1, small.2, ↓reduceIte] at hres
    simpa [cResults, CCallSetup.entry, ResultClass.isHidden, Convention.resultWords,
      ResultClass.wordCount, hr] using result_words resultOk (ofBytes_encode hres) S.words _

private theorem CCallSetup.realises (S : CCallSetup) :
    ∃ out,
      (∃ raw,
          cCallMeaning S.spec.ctx.oracle S.entry S.world (S.words.map (BitVec.ofNat S.width.bits))
                S.mem =
              some raw ∧
            out =
              { results := cutResults S.width S.sig raw.results, mem := raw.mem,
                world := raw.world }) ∧
        Represents S.width S.spec.free S.sig S.conv S.words S.mem
          (callView S.width S.sig S.conv S.vals S.words S.mem).spans
          ⟨S.result, S.written.finals, S.outc.world⟩ out := by
  have cA :=
    cAgree S.sig.params (cur := S.cursor) (k := 0) rfl
      ⟨S.bounded, (ofSig_parts S.convOk).1, S.argsRep, S.hps⟩
  have hBufs := S.buffers_ok cA
  have hWrites :
    (cBuffers S.width S.sig S.conv S.words).writes = S.cursor.bufs.outputs ++ S.extraBufs := by
    simp [S.cBuffers_eq, SyscallBuffers.writes, CArgCursor.bufs]
  have hIn : (cBuffers S.width S.sig S.conv S.words).inputs = S.cursor.bufs.inputs := by
    simp [S.cBuffers_eq]
  have wf :=
    writeBuffers_facts (mem := S.mem) (words := S.words) (writes :=
      S.cursor.bufs.outputs ++ S.extraBufs) (by simpa only [← hWrites] using hBufs.writes) S.apart
      S.outc.answer.bytesOut
  have paramFinRep :=
    cA.finalsRep S.outc.answer.bytesOut S.written _ S.hwr fun entry hm =>
      wf.1 entry (by simpa only [bufferWrites_append] using List.mem_append_left _ hm)
  have paramFinRest := cA.finalsRest S.outc.answer.bytesOut S.written S.hwr
  have argNats : (S.words.map (BitVec.ofNat S.width.bits)).map (·.toNat) = S.words :=
    List.ext_getElem (by simp) fun _ _ _ => by
      simp [Nat.mod_eq_of_lt (S.bounded _ (List.getElem_mem _))]
  have meaning :
    cCallMeaning S.spec.ctx.oracle S.entry S.world (S.words.map (BitVec.ofNat S.width.bits)) S.mem =
      some
        { results := cResults S.entry S.words S.outc.answer.result S.width.bits,
          mem :=
            S.mem.writeBuffers S.words (S.cursor.bufs.outputs ++ S.extraBufs)
              S.outc.answer.bytesOut,
          world := S.outc.world } := by
    unfold cCallMeaning CCallSetup.entry
    simp only [argNats, List.length_map, S.lenOk, hBufs.accessible, and_self, ↓reduceIte,
      hBufs.events, hIn, cA.bytesIn, S.hout, hWrites]
  refine
    ⟨_, ⟨_, meaning, rfl⟩, rfl, S.result_rep wf.1 paramFinRest, by
      simpa only [callView, S.paramWords_eq] using
        finalsRepresent_append S.sig.params _ _ _ paramFinRep,
      wf.2.regions, fun a _ outside => wf.2.outside a fun span hs => ?_⟩
  obtain ⟨inSpans, ex⟩ := List.mem_filter.mp hs
  exact outside span inSpans ex

/-- A machine's call of the C entry that `CEntry.ofSig` makes from a signature realises Core's
extern call of the function, proved via `CArgCursor.Agree` and `CCallSetup.realises`. -/
public theorem cCallMeaning_realises (spec : CCallSpec)
    (made : CEntry.ofSig spec.addr spec.sym spec.sig spec.ctx.width = .ok spec.entry) :
    RealisesC spec.ctx.width spec.free spec.sig (spec.ctx.callExtern (.cfn spec.sym) spec.sig)
      fun world words mem out =>
      cCallMeaning spec.ctx.oracle spec.entry world (words.map (BitVec.ofNat spec.ctx.width.bits))
          mem =
        some out := by
  intro conv convOk vals world r words mem bounded represents _ called
  simp only [CEntry.ofSig, convOk, except_bind_ok, pure, Except.pure, Except.ok.injEq] at made
  obtain ⟨_, rfl, hEntry⟩ := made
  simp only [Ctx.callExtern, Bool.true_or, ↓reduceIte, Bool.not_true, Bool.and_false,
    Bool.false_eq_true] at called
  split at called <;> try cases called
  next ps
    hps =>
    generalize hout :
      World.callExtern spec.ctx.oracle world
        ⟨.cfn spec.sym, ps.flatMap (·.words), ps.flatMap (·.bytes)⟩ =
      outc at called
    split at called <;> try cases called
    next written hwr =>
      split at called <;> try cases called
      next result
        hres =>
        let S : CCallSetup :=
          ⟨spec, conv, world, words, mem, vals, ps, outc, written, result, convOk, represents,
            bounded, hps, hwr, hres, hout⟩
        rw [← hEntry]
        exact S.realises

end Millipede.Lower.Sim

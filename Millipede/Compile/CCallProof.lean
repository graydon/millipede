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
- `cAgree` walks parameters in lockstep between `paramBuffers`, `argsView`, and `externParams`.
- `result_words` and `cCallMeaning_realises` combine parameter agreement with the result-passing
  convention (direct words or hidden result pointer) in one unified proof.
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

/-- Writing `data` of length at most `span.len` at `span.addr` modifies only bytes inside `span`. -/
private theorem _root_.Millipede.Memory.WritesOnly.of_le (mem : Memory) {span : Span}
    {data : List UInt8} (le : data.length ≤ span.len) :
    Memory.WritesOnly span mem (mem.writeBytes span.addr data)
    where
  regions := rfl
  outside a h := by
    apply (Memory.WritesOnly.writeBytes mem span.addr data).outside a
    simp only [Span.contains, Bool.and_eq_false_iff, decide_eq_false_iff_not] at h ⊢
    omega

/-- Reading bytes inside a span disjoint from every span in `spans` returns the prior bytes. -/
private theorem _root_.Millipede.Memory.WritesOnlySpans.readBytes_disjoint {spans : List Span}
    {m₀ m₁ : Memory} (writes : Memory.WritesOnlySpans spans m₀ m₁) {addr count : Nat}
    (apart : ∀ span ∈ spans, Span.disjoint ⟨addr, count, true⟩ span = true) :
    m₁.readBytes addr count = m₀.readBytes addr count := by
  simp only [Memory.readBytes]
  refine List.map_congr_left fun i hi => writes.outside (addr + i) fun span hm => ?_
  have hLt := List.mem_range.1 hi
  have hDisj := apart span hm
  simp only [Span.disjoint, Span.contains, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
    Bool.and_eq_false_iff, decide_eq_false_iff_not] at hDisj ⊢
  omega

/-- Memory after applying a list of `(span, data)` writes in order. -/
@[expose]
public def applySpanWrites (mem : Memory) (writes : List (Span × List UInt8)) : Memory :=
  writes.foldl (fun m w => m.writeBytes w.1.addr w.2) mem

/-- Applying a list of span writes where each byte list fits its span modifies only those spans. -/
public theorem applySpanWrites_writesOnly :
    ∀ {mem : Memory} {writes : List (Span × List UInt8)},
      (∀ w ∈ writes, w.2.length ≤ w.1.len) →
        Memory.WritesOnlySpans (writes.map Prod.fst) mem (applySpanWrites mem writes)
  | _, [], _ => ⟨rfl, fun _ _ => rfl⟩
  | mem, (span, data) :: rest, fits => by
    have headLe : data.length ≤ span.len := fits _ List.mem_cons_self
    have headW := Memory.WritesOnly.of_le mem headLe
    have tailW :=
      applySpanWrites_writesOnly (mem := mem.writeBytes span.addr data) fun w hm =>
        fits w (List.mem_cons_of_mem _ hm)
    refine ⟨tailW.regions.trans headW.regions, fun a out => ?_⟩
    have outRest : ∀ s ∈ rest.map Prod.fst, s.contains a = false := fun s hm =>
      out s (List.mem_cons_of_mem _ hm)
    exact (tailW.outside a outRest).trans (headW.outside a (out span List.mem_cons_self))

/-- Reading back any span written by a pairwise-disjoint list of span writes yields its written
bytes overlaid at offset `0` over the original bytes in that span. -/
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
    · have disjTail :
        ∀ s ∈ rest.map Prod.fst, Span.disjoint ⟨span.addr, span.len, true⟩ s = true := by
        intro s hs
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hs
        simpa [Span.disjoint] using pair.1 u hu
      rw [applySpanWrites, List.foldl_cons, ← applySpanWrites, tailW.readBytes_disjoint disjTail,
        readBytes_writeBytes_prefix mem span.addr span.len data headLe]
      simp [Bytes.overlay]
    · have ih :=
        applySpanWrites_readBytes (mem := mem.writeBytes span.addr data) pair.2 restFits w later
      have disjHead : ∀ s ∈ [span], Span.disjoint ⟨w.1.addr, w.1.len, true⟩ s = true := by
        intro s hs
        rw [List.mem_singleton.mp hs]
        have h := pair.1 w later
        rw [Span.disjoint_comm] at h
        simpa [Span.disjoint] using h
      have headWO : Memory.WritesOnlySpans [span] mem (mem.writeBytes span.addr data) :=
        ⟨rfl, fun a out =>
          (Memory.WritesOnly.of_le mem headLe).outside a (out span List.mem_cons_self)⟩
      have hSame := headWO.readBytes_disjoint disjHead
      simpa [applySpanWrites, hSame] using ih

/-- The exclusive spans of a list that `exclusiveApart` accepts are pairwise disjoint. -/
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

/-- The call-site environment shared while walking parameter buffers and argument words. This is
data. -/
private structure ArgCtx where
  /-- the target word width -/
  width : Width
  /-- the memory at call entry -/
  mem : Memory
  /-- the argument words passed to the C function -/
  words : List Nat

/-- The span of a buffer that a call writes, given the call's argument words. -/
private def bufSpan (buf : Buffer) (words : List Nat) : Span :=
  ⟨buf.addr words, buf.len, true⟩

/-- The list of `(span, data)` writes performed by `Memory.writeBuffers`. -/
private def bufferWrites (words : List Nat) : List Buffer → List UInt8 → List (Span × List UInt8)
  | [], _ => []
  | buf :: bufs, out =>
    (bufSpan buf words, out.take buf.len) :: bufferWrites words bufs (out.drop buf.len)

/-- `bufferWrites` preserves the list of buffer spans. -/
private theorem bufferWrites_spans (words : List Nat) :
    ∀ (bufs : List Buffer) (out : List UInt8),
      (bufferWrites words bufs out).map Prod.fst = bufs.map (bufSpan · words)
  | [], _ => rfl
  | buf :: bufs, out => by simp [bufferWrites, bufferWrites_spans words bufs]

/-- Each write in `bufferWrites` has byte length at most its buffer's length. -/
private theorem bufferWrites_fits (words : List Nat) :
    ∀ (bufs : List Buffer) (out : List UInt8) (w : Span × List UInt8),
      w ∈ bufferWrites words bufs out → w.2.length ≤ w.1.len
  | [], _, _, h => by cases h
  | buf :: bufs, out, w, h => by
    rcases List.mem_cons.mp h with rfl | hm
    · simp only [bufSpan, List.length_take]
      exact Nat.min_le_left _ _
    · exact bufferWrites_fits words bufs (out.drop buf.len) w hm

/-- `bufferWrites` splits across list concatenation by dropping the prefix's total length. -/
private theorem bufferWrites_append (words : List Nat) :
    ∀ (a b : List Buffer) (out : List UInt8),
      bufferWrites words (a ++ b) out =
        bufferWrites words a out ++ bufferWrites words b (out.drop (a.map (·.len)).sum)
  | [], _, _ => by simp [bufferWrites]
  | buf :: a, b, out => by
    simp only [List.cons_append, bufferWrites, List.map_cons, List.sum_cons,
      bufferWrites_append words a b (out.drop buf.len), List.drop_drop]

/-- `Memory.writeBuffers` is `applySpanWrites` over `bufferWrites`. -/
private theorem writeBuffers_eq_applySpanWrites (words : List Nat) :
    ∀ (bufs : List Buffer) (out : List UInt8) (mem : Memory),
      mem.writeBuffers words bufs out = applySpanWrites mem (bufferWrites words bufs out)
  | [], _, _ => rfl
  | buf :: bufs, out, _ => writeBuffers_eq_applySpanWrites words bufs (out.drop buf.len) _

/-- Memory `mem'` holds, over each buffer in `bufs`, the corresponding slice of `out` overlaid at
offset `0` over `mem`'s prior bytes. -/
private def Laid (mem' mem : Memory) (words : List Nat) (bufs : List Buffer) (out : List UInt8) :
    Prop :=
  ∀ entry ∈ bufferWrites words bufs out,
    mem'.readBytes entry.1.addr entry.1.len =
      Bytes.overlay (mem.readBytes entry.1.addr entry.1.len) 0 entry.2

/-- Writing `out` over buffers matching the exclusive spans of an accepted span list lays `out`
over each buffer and leaves every byte outside the exclusive spans unchanged. -/
private theorem writeBuffers_facts (ctx : ArgCtx) {writes : List Buffer} {spans : List Span}
    {out : List UInt8} (hW : writes.map (bufSpan · ctx.words) = spans.filter (·.exclusive))
    (apart : exclusiveApart spans = true) :
    Laid (ctx.mem.writeBuffers ctx.words writes out) ctx.mem ctx.words writes out ∧
      Memory.WritesOnlySpans (spans.filter (·.exclusive)) ctx.mem
        (ctx.mem.writeBuffers ctx.words writes out) := by
  have pair : (bufferWrites ctx.words writes out).Pairwise fun a b => a.1.disjoint b.1 = true := by
    have p := exclusiveApart_pairwise apart
    rw [← hW, ← bufferWrites_spans ctx.words writes out, List.pairwise_map] at p
    exact p
  rw [writeBuffers_eq_applySpanWrites]
  refine
    ⟨fun entry hm =>
      applySpanWrites_readBytes pair (bufferWrites_fits ctx.words writes out) entry hm, ?_⟩
  have hWO := applySpanWrites_writesOnly (mem := ctx.mem) (bufferWrites_fits ctx.words writes out)
  rwa [bufferWrites_spans, hW] at hWO

/-! ## Parameter buffers and word-list utilities -/

/-- A suffix of parameters starting at argument word `index`. This is data. -/
private structure ParamTail where
  /-- the starting index in the argument word list -/
  index : Nat
  /-- the remaining Core parameter types -/
  tys : List Ty
  /-- the remaining ABI parameter classes -/
  classes : List ParamClass
  /-- the remaining Core argument values -/
  vals : List Val
  /-- the remaining encoded extern parameters -/
  params : List ExternParam

/-- Structural invariants of `paramBuffers` from `index` on. This is proof-only evidence. -/
private structure ParamBuffersShape (bufs : SyscallBuffers) (index : Nat) : Prop where
  /-- no separate single-output buffer is used -/
  noOutput : bufs.output = none
  /-- every output buffer is among the input buffers -/
  outputsSub : ∀ b ∈ bufs.outputs, b ∈ bufs.inputs
  /-- every input buffer's address word is at or after `index` -/
  addrGe : ∀ b ∈ bufs.inputs, index ≤ b.addrArg

/-- Prepending a buffer at `index` preserves `ParamBuffersShape`. -/
private theorem paramBuffers_shape_step {later : SyscallBuffers} {index len wc : Nat} (hwc : 1 ≤ wc)
    (shape : ParamBuffersShape later (index + wc)) (ex : Bool) :
    ParamBuffersShape
      { later with
        inputs := ⟨index, len⟩ :: later.inputs,
        outputs := if ex then ⟨index, len⟩ :: later.outputs else later.outputs }
      index := by
  refine ⟨shape.noOutput, fun b hb => ?_, fun b hb => ?_⟩
  · cases ex <;> simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hb
    · exact List.mem_cons_of_mem _ (shape.outputsSub b hb)
    · rcases hb with rfl | hm
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (shape.outputsSub b hm)
  · rcases List.mem_cons.1 hb with rfl | hm
    · exact Nat.le_refl _
    · have hge := shape.addrGe b hm
      omega

/-- The buffers of parameters from `index` on satisfy `ParamBuffersShape`. -/
private theorem paramBuffers_shape (width : Width) (words : List Nat) :
    ∀ (index : Nat) (classes : List ParamClass) (tys : List Ty),
      ParamBuffersShape (paramBuffers width words index classes tys) index
  | index, cls :: classes, ty :: tys => by
    have ih := paramBuffers_shape width words (index + cls.wordCount) classes tys
    cases cls <;> cases ty <;>
      first
      | exact paramBuffers_shape_step (by decide) ih _
      |
        exact
          ⟨ih.noOutput, ih.outputsSub, fun b h =>
            Nat.le_trans (Nat.le_add_right _ _) (ih.addrGe b h)⟩
  | _, [], _ | _, _ :: _, [] => ⟨rfl, by simp [paramBuffers], by simp [paramBuffers]⟩

/-- Eight times a target width's byte count equals its bit width. -/
private theorem width_bits_eq (width : Width) : 8 * width.bytes = width.bits := by
  rcases width.valid with h | h <;> simp [Width.bytes, h]

/-- Masking concatenated byte-width and word lists of matching prefix length splits across append. -/
private theorem maskWords_append :
    ∀ {bs bs' ws ws' : List Nat},
      bs.length = ws.length →
        maskWords (bs ++ bs') (ws ++ ws') = maskWords bs ws ++ maskWords bs' ws'
  | [], _, [], _, _ => rfl
  | _ :: _, _, _ :: _, _, h => by
    simp only [List.cons_append, maskWords, List.cons.injEq, true_and]
    exact maskWords_append (Nat.succ.inj h)

/-- Dropping address words across a concatenation of masked word lists splits at `index + xs.length`. -/
private theorem keepWords_append (dropped : List Nat) :
    ∀ (index : Nat) (xs ys : List Nat),
      keepWords dropped index (xs ++ ys) =
        keepWords dropped index xs ++ keepWords dropped (index + xs.length) ys
  | _, [], _ => by simp [keepWords]
  | index, _ :: xs, ys => by
    simp only [List.cons_append, keepWords]
    split <;> simpa [Nat.add_assoc, Nat.add_comm 1] using keepWords_append dropped (index + 1) xs ys

/-- Masking equal-length byte-width and word lists preserves the list length. -/
private theorem maskWords_length :
    ∀ {bs ws : List Nat}, bs.length = ws.length → (maskWords bs ws).length = bs.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => congrArg (· + 1) (maskWords_length (Nat.succ.inj h))

/-- Splitting `words.drop index = w :: rest` yields `words.drop (index + 1) = rest` and word `w`. -/
private theorem drop_cons {words : List Nat} {index w : Nat} {rest : List Nat}
    (hws : words.drop index = w :: rest) : words.drop (index + 1) = rest ∧ words.getD index 0 = w :=
  ⟨by simpa [List.drop_drop, Nat.add_comm] using congrArg (List.drop 1) hws, by
    have := congrArg (·[0]?) hws
    simp only [List.getElem?_drop, List.getElem?_cons_zero, Nat.add_zero] at this
    rw [List.getD_eq_getElem?_getD, this]
    rfl⟩

/-- Spans after those of the parameters change nothing about `finalsRepresent`. -/
private theorem finalsRepresent_append (width : Width) (mem : Memory) :
    ∀ (tys : List Ty) (spans extra : List Span) (finals : List Val),
      finalsRepresent width mem tys spans finals = true →
        finalsRepresent width mem tys (spans ++ extra) finals = true
  | [], _, _, _, h => h
  | ty :: tys, spans, extra, finals, h => by
    cases ty <;>
      first
      |
        simpa [finalsRepresent] using
          finalsRepresent_append width mem tys spans extra finals
            (by simpa [finalsRepresent] using h)
      |
        (cases spans with
          | nil => simp [finalsRepresent] at h
          | cons span spans =>
            simp only [finalsRepresent, List.cons_append] at h ⊢
            rename_i ex _
            cases ex
            · exact finalsRepresent_append width mem tys spans extra finals h
            · cases finals with
              | nil => simp at h
              | cons final finals =>
                first
                | ( simp only [↓reduceIte, Bool.and_eq_true] at h ⊢
                    exact ⟨h.1, finalsRepresent_append width mem tys spans extra finals h.2⟩)
                | ( cases final <;>
                      simp only [↓reduceIte, Bool.and_eq_true, Bool.false_eq_true] at h ⊢
                    exact ⟨h.1, finalsRepresent_append width mem tys spans extra finals h.2⟩))

/-! ## Agreement across parameters -/

/-- What the parameters of a call of C show, from word `tail.index` of `ctx.words`. This is
proof-only evidence. -/
private structure CAgree (ctx : ArgCtx) (tail : ParamTail) : Prop where
  /-- the masked event words with buffer addresses dropped match Core's extern words -/
  events :
    ∀ dropped : List Nat,
      (∀ x,
          tail.index ≤ x →
            (x ∈ dropped ↔
              ∃ b ∈ (paramBuffers ctx.width ctx.words tail.index tail.classes tail.tys).inputs,
                b.addrArg = x)) →
        keepWords dropped tail.index
            (maskWords (Convention.paramBytes ctx.width tail.classes) (ctx.words.drop tail.index)) =
          tail.params.flatMap (·.words)
  /-- the bytes read from input buffers match Core's extern input bytes -/
  bytesIn :
    (paramBuffers ctx.width ctx.words tail.index tail.classes tail.tys).inputs.flatMap
        (fun buf => ctx.mem.readBytes (buf.addr ctx.words) buf.len) =
      tail.params.flatMap (·.bytes)
  /-- every parameter buffer is accessible in entry memory -/
  access :
    (paramBuffers ctx.width ctx.words tail.index tail.classes tail.tys).accessible ctx.words
        ctx.mem =
      true
  /-- the buffers written by the call are the exclusive argument spans -/
  spans :
    (paramBuffers ctx.width ctx.words tail.index tail.classes tail.tys).outputs.map
        (bufSpan · ctx.words) =
      (argsView ctx.width ctx.mem tail.classes tail.tys tail.vals
            (ctx.words.drop tail.index)).spans.filter
        (·.exclusive)
  /-- laying the answer's bytes over the output buffers represents Core's final values -/
  finals :
    ∀ (out : List UInt8) (written : ExternFinals) (mem' : Memory),
      externFinals ctx.width tail.params out = some written →
        Laid mem' ctx.mem ctx.words
          (paramBuffers ctx.width ctx.words tail.index tail.classes tail.tys).outputs out →
        finalsRepresent ctx.width mem' tail.tys
              (argsView ctx.width ctx.mem tail.classes tail.tys tail.vals
                  (ctx.words.drop tail.index)).spans
              written.finals =
            true ∧
          written.rest =
            out.drop
              ((paramBuffers ctx.width ctx.words tail.index tail.classes tail.tys).outputs.map
                  (·.len)).sum

/-- One parameter added at the front of `tail` at argument word `index`, together with the
head words and byte widths it consumes. This is data. -/
private structure StepInput where
  /-- the call-site environment -/
  ctx : ArgCtx
  /-- the starting argument word index -/
  index : Nat
  /-- the head parameter's Core type -/
  ty : Ty
  /-- the head parameter's ABI class -/
  cls : ParamClass
  /-- the head parameter's Core value -/
  val : Val
  /-- the head parameter's encoded extern parameter -/
  param : ExternParam
  /-- the argument words consumed by this parameter -/
  headWords : List Nat
  /-- the event byte widths for this parameter's words -/
  byteWidths : List Nat
  /-- the remaining parameter tail -/
  tail : ParamTail

/-- Prepending `s`'s head parameter onto `s.tail` at `s.index`. -/
private def StepInput.cons (s : StepInput) : ParamTail :=
  ⟨s.index, s.ty :: s.tail.tys, s.cls :: s.tail.classes, s.val :: s.tail.vals,
    s.param :: s.tail.params⟩

/-- Evidence for stepping `CAgree` across a value-passed (non-buffer) parameter. This is proof-only
evidence. -/
private structure PureStepOk (s : StepInput) : Prop where
  /-- the tail index advances by `s.cls.wordCount` -/
  tailIdx : s.tail.index = s.index + s.cls.wordCount
  /-- the parameter is neither a reference nor a slice -/
  notByRef : s.ty.isByRef = false
  /-- the argument words split into `s.headWords` and the tail words -/
  wordsSplit : s.ctx.words.drop s.index = s.headWords ++ s.ctx.words.drop s.tail.index
  /-- `s.headWords` and `s.byteWidths` both have length `s.cls.wordCount` -/
  lens : s.headWords.length = s.cls.wordCount ∧ s.byteWidths.length = s.cls.wordCount
  /-- `Convention.paramBytes` prepends `s.byteWidths` -/
  paramBytesEq :
    Convention.paramBytes s.ctx.width (s.cls :: s.tail.classes) =
      s.byteWidths ++ Convention.paramBytes s.ctx.width s.tail.classes
  /-- `paramView` produces no span for this parameter -/
  noSpan :
    (paramView s.ctx.width s.ctx.mem s.cls s.ty s.val
          ((s.ctx.words.drop s.index).take s.cls.wordCount)).span =
      none
  /-- the extern parameter carries no buffer -/
  paramEq : s.param = ⟨s.param.words, none, [], false⟩
  /-- masking `s.headWords` gives `s.param.words` when none of `[s.index, s.tail.index)` are dropped -/
  headEvents :
    ∀ dropped : List Nat,
      (∀ k, s.index ≤ k → k < s.tail.index → k ∉ dropped) →
        keepWords dropped s.index (maskWords s.byteWidths s.headWords) = s.param.words
  /-- the remaining parameters satisfy `CAgree` -/
  ih : CAgree s.ctx s.tail

/-- Prepending any value-passed parameter preserves `CAgree`. -/
private theorem cAgree_pure {s : StepInput} (ok : PureStepOk s) : CAgree s.ctx s.cons := by
  have noBuf :
    paramBuffers s.ctx.width s.ctx.words s.index (s.cls :: s.tail.classes) (s.ty :: s.tail.tys) =
      paramBuffers s.ctx.width s.ctx.words s.tail.index s.tail.classes s.tail.tys := by
    rw [ok.tailIdx]
    have hnb := ok.notByRef
    cases hcls : s.cls <;> cases hty : s.ty <;> simp only [hty, paramBuffers, Ty.isByRef] at hnb ⊢
    all_goals try cases hnb
  have spansEq :
    (argsView s.ctx.width s.ctx.mem (s.cls :: s.tail.classes) (s.ty :: s.tail.tys)
          (s.val :: s.tail.vals) (s.ctx.words.drop s.index)).spans =
      (argsView s.ctx.width s.ctx.mem s.tail.classes s.tail.tys s.tail.vals
          (s.ctx.words.drop s.tail.index)).spans := by
    simp [argsView, ok.noSpan, ok.tailIdx, List.drop_drop]
  have finSkip :
    ∀ mem' spans fs,
      finalsRepresent s.ctx.width mem' (s.ty :: s.tail.tys) spans fs =
        finalsRepresent s.ctx.width mem' s.tail.tys spans fs := by
    intro mem' spans fs
    have hnb := ok.notByRef
    cases hty : s.ty <;> simp only [hty, Ty.isByRef, finalsRepresent] at hnb ⊢
    all_goals try cases hnb
  have shape := paramBuffers_shape s.ctx.width s.ctx.words s.tail.index s.tail.classes s.tail.tys
  refine ⟨fun dropped hd => ?_, ?_, ?_, ?_, fun out written mem' h laid => ?_⟩
  · dsimp only [StepInput.cons] at hd ⊢
    have hti := ok.tailIdx
    have hlen : s.byteWidths.length = s.headWords.length := ok.lens.2.trans ok.lens.1.symm
    have hmlen : (maskWords s.byteWidths s.headWords).length = s.cls.wordCount :=
      (maskWords_length hlen).trans ok.lens.2
    have hHead : ∀ k, s.index ≤ k → k < s.tail.index → k ∉ dropped := by
      intro k hlo hhi hmem
      obtain ⟨b, hb, rfl⟩ := (hd k hlo).1 hmem
      rw [noBuf] at hb
      have := shape.addrGe b hb
      omega
    rw [ok.paramBytesEq, ok.wordsSplit, maskWords_append hlen, keepWords_append, hmlen, ← hti,
      ok.headEvents dropped hHead,
      ok.ih.events dropped
        (fun x hx => by
          have hdx := hd x (by omega)
          rwa [noBuf] at hdx)]
    rfl
  · dsimp only [StepInput.cons]
    rw [noBuf, ok.paramEq]
    simpa using ok.ih.bytesIn
  · simp [StepInput.cons, noBuf, ok.ih.access]
  · simp [StepInput.cons, noBuf, spansEq, ok.ih.spans]
  · dsimp only [StepInput.cons] at h laid ⊢
    rw [noBuf] at laid ⊢
    rw [spansEq, finSkip]
    rw [ok.paramEq] at h
    exact ok.ih.finals out written mem' h laid

/-- Buffer details for a reference or slice parameter step. This is data. -/
private structure BufInfo where
  /-- the buffer base address -/
  addr : Nat
  /-- whether the buffer is exclusive -/
  exclusive : Bool
  /-- the Core type encoded in the buffer -/
  targetTy : Ty
  /-- the entry bytes held in the buffer -/
  bytes : List UInt8

/-- Evidence for stepping `CAgree` across a reference or slice parameter. This is proof-only
evidence. -/
private structure BufStepOk (s : StepInput) (b : BufInfo) : Prop where
  /-- the tail index advances by `s.cls.wordCount` (which is at least 1) -/
  tailIdx : s.tail.index = s.index + s.cls.wordCount ∧ 1 ≤ s.cls.wordCount
  /-- the argument words split into `s.headWords` and the tail words, with `b.addr` at `s.index` -/
  wordsSplit :
    s.ctx.words.drop s.index = s.headWords ++ s.ctx.words.drop s.tail.index ∧
      s.ctx.words.getD s.index 0 = b.addr
  /-- `s.headWords` and `s.byteWidths` both have length `s.cls.wordCount` -/
  lens : s.headWords.length = s.cls.wordCount ∧ s.byteWidths.length = s.cls.wordCount
  /-- `Convention.paramBytes` prepends `s.byteWidths` -/
  paramBytesEq :
    Convention.paramBytes s.ctx.width (s.cls :: s.tail.classes) =
      s.byteWidths ++ Convention.paramBytes s.ctx.width s.tail.classes
  /-- `paramBuffers` prepends `⟨s.index, b.bytes.length⟩` -/
  bufsEq :
    paramBuffers s.ctx.width s.ctx.words s.index (s.cls :: s.tail.classes) (s.ty :: s.tail.tys) =
      let later := paramBuffers s.ctx.width s.ctx.words s.tail.index s.tail.classes s.tail.tys
      { later with
        inputs := ⟨s.index, b.bytes.length⟩ :: later.inputs,
        outputs :=
          if b.exclusive then ⟨s.index, b.bytes.length⟩ :: later.outputs else later.outputs }
  /-- `argsView.spans` prepends `⟨b.addr, b.bytes.length, b.exclusive⟩` -/
  spansEq :
    (argsView s.ctx.width s.ctx.mem (s.cls :: s.tail.classes) (s.ty :: s.tail.tys)
          (s.val :: s.tail.vals) (s.ctx.words.drop s.index)).spans =
      ⟨b.addr, b.bytes.length, b.exclusive⟩ ::
        (argsView s.ctx.width s.ctx.mem s.tail.classes s.tail.tys s.tail.vals
            (s.ctx.words.drop s.tail.index)).spans
  /-- the extern parameter carries `b`'s buffer -/
  paramEq : s.param = ⟨s.param.words, some b.targetTy, b.bytes, b.exclusive⟩
  /-- entry memory holds `b.bytes` and has the required access permission -/
  memOk :
    s.ctx.mem.readBytes b.addr b.bytes.length = b.bytes ∧
      (if b.exclusive then s.ctx.mem.writable b.addr b.bytes.length
        else s.ctx.mem.readable b.addr b.bytes.length) =
        true
  /-- masking and filtering `s.headWords` produces `s.param.words` -/
  headEvents :
    ∀ dropped : List Nat,
      (∀ k, s.index ≤ k → k < s.tail.index → (k ∈ dropped ↔ k = s.index)) →
        keepWords dropped s.index (maskWords s.byteWidths s.headWords) = s.param.words
  /-- `finalsRepresent` reduces cleanly on this parameter -/
  finalsStep :
    (b.exclusive = false →
        ∀ mem' spans fs,
          finalsRepresent s.ctx.width mem' (s.ty :: s.tail.tys)
              (⟨b.addr, b.bytes.length, false⟩ :: spans) fs =
            finalsRepresent s.ctx.width mem' s.tail.tys spans fs) ∧
      (b.exclusive = true →
        ∀ mem' spans final fs encoded,
          b.targetTy.encode s.ctx.width final = some encoded →
            encoded.length = b.bytes.length →
            mem'.readBytes b.addr b.bytes.length = encoded →
            finalsRepresent s.ctx.width mem' (s.ty :: s.tail.tys)
                (⟨b.addr, b.bytes.length, true⟩ :: spans) (final :: fs) =
              finalsRepresent s.ctx.width mem' s.tail.tys spans fs)
  /-- the remaining parameters satisfy `CAgree` -/
  ih : CAgree s.ctx s.tail

/-- Event-word preservation for a buffer parameter step. -/
private theorem cAgree_buf_events {s : StepInput} {b : BufInfo} (ok : BufStepOk s b) :
    ∀ dropped : List Nat,
      (∀ x,
          s.index ≤ x →
            (x ∈ dropped ↔
              ∃
                buf ∈
                  (paramBuffers s.ctx.width s.ctx.words s.index (s.cls :: s.tail.classes)
                      (s.ty :: s.tail.tys)).inputs,
                buf.addrArg = x)) →
        keepWords dropped s.index
            (maskWords (Convention.paramBytes s.ctx.width (s.cls :: s.tail.classes))
              (s.ctx.words.drop s.index)) =
          s.cons.params.flatMap (·.words) := by
  intro dropped hd
  have shape := paramBuffers_shape s.ctx.width s.ctx.words s.tail.index s.tail.classes s.tail.tys
  have ⟨hti, hpos⟩ := ok.tailIdx
  have hHead : ∀ k, s.index ≤ k → k < s.tail.index → (k ∈ dropped ↔ k = s.index) := by
    intro k hlo hhi
    rw [hd k hlo, ok.bufsEq]
    simp only [List.mem_cons]
    refine
      ⟨fun ⟨u, hu, he⟩ =>
        hu.elim (fun h => by simpa [h] using he.symm) fun hm => by
          have := shape.addrGe u hm
          omega,
        fun hk => ⟨⟨s.index, b.bytes.length⟩, Or.inl rfl, hk.symm⟩⟩
  have hTail :
    ∀ x,
      s.tail.index ≤ x →
        (x ∈ dropped ↔
          ∃
            u ∈
              (paramBuffers s.ctx.width s.ctx.words s.tail.index s.tail.classes s.tail.tys).inputs,
            u.addrArg = x) := by
    intro x hx
    rw [hd x (by omega), ok.bufsEq]
    simp only [List.mem_cons]
    refine
      ⟨fun ⟨u, hu, he⟩ =>
        hu.elim
          (fun h => by
            have : s.index = x := by simpa [h] using he
            omega)
          fun hm => ⟨u, hm, he⟩,
        fun ⟨u, hm, he⟩ => ⟨u, Or.inr hm, he⟩⟩
  have hlen : s.byteWidths.length = s.headWords.length := ok.lens.2.trans ok.lens.1.symm
  have hmlen : (maskWords s.byteWidths s.headWords).length = s.cls.wordCount :=
    (maskWords_length hlen).trans ok.lens.2
  rw [ok.paramBytesEq, ok.wordsSplit.1, maskWords_append hlen, keepWords_append, hmlen, ← hti,
    ok.headEvents dropped hHead, ok.ih.events dropped hTail]
  rfl

/-- Prepending a reference or slice parameter preserves `CAgree`. -/
private theorem cAgree_buf {s : StepInput} {b : BufInfo} (ok : BufStepOk s b) :
    CAgree s.ctx s.cons := by
  have shape := paramBuffers_shape s.ctx.width s.ctx.words s.tail.index s.tail.classes s.tail.tys
  refine ⟨cAgree_buf_events ok, ?_, ?_, ?_, fun out written mem' h laid => ?_⟩
  · rw [StepInput.cons]
    dsimp only
    rw [ok.bufsEq, ok.paramEq]
    simp only [List.flatMap_cons, Buffer.addr, ok.wordsSplit.2, ok.memOk.1]
    exact congrArg (b.bytes ++ ·) ok.ih.bytesIn
  · have iha := ok.ih.access
    have hacc := ok.memOk.2
    simp only [SyscallBuffers.accessible, SyscallBuffers.writes, shape.noOutput, Option.toList_none,
      List.nil_append, Bool.and_eq_true] at iha
    rw [StepInput.cons]
    dsimp only
    rw [ok.bufsEq]
    simp only [SyscallBuffers.accessible, SyscallBuffers.writes, shape.noOutput, Option.toList_none,
      List.nil_append, List.all_cons, Bool.and_eq_true, Buffer.addr, ok.wordsSplit.2]
    cases hex : b.exclusive
    · simp only [hex, Bool.false_eq_true, ↓reduceIte] at hacc ⊢
      exact ⟨⟨hacc, iha.1⟩, iha.2⟩
    · simp only [hex, ↓reduceIte, List.all_cons, Bool.and_eq_true, ok.wordsSplit.2] at hacc ⊢
      exact ⟨⟨Memory.readable_of_writable hacc, iha.1⟩, ⟨hacc, iha.2⟩⟩
  · have b0 : bufSpan ⟨s.index, b.bytes.length⟩ s.ctx.words = ⟨b.addr, b.bytes.length, true⟩ := by
      simp only [bufSpan, Buffer.addr, ok.wordsSplit.2]
    rw [StepInput.cons]
    dsimp only
    rw [ok.bufsEq, ok.spansEq]
    cases hex : b.exclusive <;> simpa [hex, b0, List.filter_cons] using ok.ih.spans
  · rw [StepInput.cons] at h laid ⊢
    dsimp only at h laid ⊢
    rw [ok.bufsEq] at laid ⊢
    rw [ok.spansEq]
    rw [ok.paramEq] at h
    simp only [externFinals] at h
    cases hex : b.exclusive
    · simp only [hex, Bool.false_eq_true, ↓reduceIte] at h laid ⊢
      rw [ok.finalsStep.1 hex]
      exact ok.ih.finals out written mem' h laid
    · simp only [hex, ↓reduceIte] at h laid ⊢
      split at h <;> try cases h
      rename_i final later' finalOk laterOk
      have lb0 := laid _ List.mem_cons_self
      simp only [bufSpan, Buffer.addr, ok.wordsSplit.2, ok.memOk.1, Bytes.overlay, List.take_zero,
        List.nil_append, Nat.zero_add] at lb0
      have lenE :
        (out.take b.bytes.length ++ b.bytes.drop (out.take b.bytes.length).length).length =
          b.bytes.length := by
        simp only [List.length_append, List.length_take, List.length_drop]
        omega
      have ih' :=
        ok.ih.finals (out.drop b.bytes.length) later' mem' laterOk fun entry hm =>
          laid entry (List.mem_cons_of_mem _ hm)
      refine ⟨?_, by simp [ih'.2, List.drop_drop]⟩
      rw [ok.finalsStep.2 hex mem' _ final later'.finals _ (ofBytes_encode finalOk) lenE lb0]
      exact ih'.1

/-- Data for one parameter induction step in `cAgree`. This is data. -/
private structure CAgreeHead where
  /-- the call-site environment -/
  ctx : ArgCtx
  /-- the starting argument word index -/
  index : Nat
  /-- the parameter position in the signature -/
  pos : Nat
  /-- the head parameter's Core type -/
  ty : Ty
  /-- the head parameter's ABI class -/
  cls : ParamClass
  /-- the head parameter's Core value -/
  val : Val
  /-- the head parameter's encoded extern parameter -/
  param : ExternParam
  /-- the remaining parameter tail -/
  tail : ParamTail

/-- Prepending `h`'s head parameter onto `h.tail`. -/
private def CAgreeHead.cons (h : CAgreeHead) : ParamTail :=
  ⟨h.index, h.ty :: h.tail.tys, h.cls :: h.tail.classes, h.val :: h.tail.vals,
    h.param :: h.tail.params⟩

/-- Hypotheses for one parameter induction step in `cAgree`. This is proof-only evidence. -/
private structure CAgreeHeadOk (h : CAgreeHead) : Prop where
  /-- the tail index advances by `h.cls.wordCount` -/
  tailIdx : h.tail.index = h.index + h.cls.wordCount
  /-- `ParamClass.ofTy` classifies `h.ty` as `h.cls` -/
  clsOk : ParamClass.ofTy h.ctx.width h.pos h.ty = .ok h.cls
  /-- `externParam` encodes `h.val` as `h.param` -/
  hereOk : externParam h.ctx.width h.ty h.val = some h.param
  /-- `paramView` accepts the head argument words -/
  viewOk :
    (paramView h.ctx.width h.ctx.mem h.cls h.ty h.val
          ((h.ctx.words.drop h.index).take h.cls.wordCount)).represents =
      true
  /-- the remaining parameters satisfy `CAgree` -/
  ih : CAgree h.ctx h.tail

/-- Word-class parameter facts derived from `ParamClass.ofTy`. This is proof-only evidence. -/
private structure WordParamFacts (width : Width) (size : Nat) (ty : Ty) : Prop where
  /-- the parameter type is not `.unit` -/
  neUnit : ty ≠ .unit
  /-- the parameter is passed by value, not by reference -/
  notByRef : ty.isByRef = false
  /-- the parameter's encoded size equals `size` -/
  sizeEq : ty.size width = size
  /-- the parameter's size fits within one machine word -/
  fitsWord : size ≤ width.bytes

/-- Word-class parameter facts derived from `ParamClass.ofTy`. -/
private theorem ofTy_word_facts {width : Width} {k size : Nat} {ty : Ty}
    (clsOk : ParamClass.ofTy width k ty = .ok (.word size)) : WordParamFacts width size ty := by
  rcases ofTy_class clsOk with ⟨c, _⟩ | ⟨_, c, -, sz, sm, byRef⟩ | ⟨c, _⟩ | ⟨_, _, c, _⟩ |
    ⟨_, _, c, _⟩
  · cases c
  · cases c
    refine ⟨?_, byRef, sz, sm⟩
    intro eq
    rw [eq] at clsOk
    cases clsOk
  all_goals cases c

/-- Word-passed parameter step for `cAgree`. -/
private theorem cAgree_word {h : CAgreeHead} {size : Nat} (hCls : h.cls = .word size)
    (ok : CAgreeHeadOk h) : CAgree h.ctx h.cons := by
  have tailIdx : h.tail.index = h.index + 1 := by
    simpa [hCls, ParamClass.wordCount] using ok.tailIdx
  have clsOk : ParamClass.ofTy h.ctx.width h.pos h.ty = .ok (.word size) := by
    rw [← hCls]
    exact ok.clsOk
  have wf := ofTy_word_facts clsOk
  obtain ⟨bytes, enc, hparam⟩ :
    ∃ bytes,
      h.ty.encode h.ctx.width h.val = some bytes ∧
        h.param = ⟨[Layout.bytesToNat bytes], none, [], false⟩ :=
    by
    have hereOk := ok.hereOk
    have sized := wf.sizeEq
    cases hty : h.ty with
    | unit => exact absurd hty wf.neUnit
    | ref _ _
    | slice _ _ =>
      have hnb := wf.notByRef
      simp [hty, Ty.isByRef] at hnb
    | scalar s =>
      rw [hty] at hereOk sized
      obtain ⟨bytes, enc, eq⟩ := Option.map_eq_some_iff.1 hereOk
      have len := (Layout.roundTrip h.ctx.width (.scalar s) h.val bytes enc).1.trans sized
      exact ⟨bytes, enc, by simp [← eq, scalarWords, len, wf.fitsWord]⟩
    | _ =>
      rw [hty] at hereOk
      simp only [externParam] at hereOk
      split at hereOk
      · split at hereOk <;> try cases hereOk
        exact ⟨_, ‹_›, (Option.some.inj hereOk).symm⟩
      · cases hereOk
  have view := ok.viewOk
  rw [hCls] at view
  obtain ⟨w, rest, hws⟩ : ∃ w rest, h.ctx.words.drop h.index = w :: rest := by
    cases hw : h.ctx.words.drop h.index with
    | nil => simp [paramView, ParamClass.wordCount, hw] at view
    | cons w rest => exact ⟨w, rest, rfl⟩
  obtain ⟨hdrop, -⟩ := drop_cons hws
  have pvWord :
    paramView h.ctx.width h.ctx.mem (.word size) h.ty h.val [w] =
      ⟨w % 2 ^ (8 * size) == Layout.bytesToNat bytes, none⟩ := by
    cases hty : h.ty with
    | ref _ _
    | slice _ _ =>
      have hnb := wf.notByRef
      simp [hty, Ty.isByRef] at hnb
    | _ => simp only [paramView, ← hty, enc]
  simp only [ParamClass.wordCount, hws, List.take_succ_cons, List.take_zero, pvWord,
    beq_iff_eq] at view
  exact
    cAgree_pure (s := ⟨h.ctx, h.index, h.ty, h.cls, h.val, h.param, [w], [size], h.tail⟩)
      ⟨ok.tailIdx, wf.notByRef, by simp [hws, tailIdx, hdrop], by simp [hCls, ParamClass.wordCount],
        by simp [hCls, Convention.paramBytes], by simp [hCls, ParamClass.wordCount, hws, pvWord], by
        simp [hparam], fun dropped hd => by
        dsimp only at hd
        have f0 : h.index ∉ dropped := hd h.index (Nat.le_refl _) (by omega)
        simp [maskWords, keepWords, f0, view, hparam], ok.ih⟩

/-- Two consecutive argument words and the remaining suffix after them. This is data. -/
private structure TwoWords where
  /-- the first extracted word -/
  w0 : Nat
  /-- the second extracted word -/
  w1 : Nat
  /-- the remaining argument words -/
  rest : List Nat

/-- Extracting two consecutive words from `h.ctx.words.drop h.index` when `paramView` accepts `take 2`. -/
private theorem drop_two_of_view (h : CAgreeHead)
    (hNone :
      paramView h.ctx.width h.ctx.mem h.cls h.ty h.val [] = ⟨false, none⟩ ∧
        ∀ w, paramView h.ctx.width h.ctx.mem h.cls h.ty h.val [w] = ⟨false, none⟩)
    (view :
      (paramView h.ctx.width h.ctx.mem h.cls h.ty h.val
            ((h.ctx.words.drop h.index).take 2)).represents =
        true) :
    ∃ tw : TwoWords, h.ctx.words.drop h.index = tw.w0 :: tw.w1 :: tw.rest := by
  cases hw : h.ctx.words.drop h.index with
  | nil => simp [hw, hNone.1] at view
  | cons w0 r0 =>
    cases r0 with
    | nil => simp [hw, hNone.2 w0] at view
    | cons w1 rest => exact ⟨⟨w0, w1, rest⟩, rfl⟩

/-- A `.wide` parameter classification implies `ty` is a scalar of size `2 * width.bytes`. -/
private theorem ofTy_wide {width : Width} {k : Nat} {ty : Ty}
    (h : ParamClass.ofTy width k ty = .ok .wide) :
    ∃ s, ty = .scalar s ∧ ty.size width = 2 * width.bytes := by
  cases ty with
  | scalar s =>
    simp only [ParamClass.ofTy] at h
    split at h <;> cases h
    rename_i hlt
    have sz : (Ty.scalar s).size width = 2 * width.bytes := by
      rcases width.valid with hw | hw <;> cases s <;>
        simp [Width.bytes, Scalar.bytes, Ty.size, Ty.shape, hw] at hlt ⊢
    exact ⟨s, rfl, sz⟩
  | _ =>
    simp only [ParamClass.ofTy] at h
    (repeat' split at h) <;> cases h

/-- Wide-scalar parameter step for `cAgree`. -/
private theorem cAgree_wide {h : CAgreeHead} (hCls : h.cls = .wide) (ok : CAgreeHeadOk h) :
    CAgree h.ctx h.cons := by
  have tailIdx : h.tail.index = h.index + 2 := by
    simpa [hCls, ParamClass.wordCount] using ok.tailIdx
  obtain ⟨s, hty, hsz⟩ :=
    ofTy_wide
      (by
        rw [← hCls]
        exact ok.clsOk)
  have hereOk := ok.hereOk
  rw [hty] at hereOk
  obtain ⟨bytes, enc, hparam⟩ := Option.map_eq_some_iff.1 hereOk
  have len : bytes.length = 2 * h.ctx.width.bytes := by
    rw [hty] at hsz
    exact (Layout.roundTrip h.ctx.width (.scalar s) h.val bytes enc).1.trans hsz
  have notSmall : ¬bytes.length ≤ h.ctx.width.bytes := by
    rcases h.ctx.width.valid with hw | hw <;> simp [Width.bytes, hw] at len ⊢ <;> omega
  have view := ok.viewOk
  obtain ⟨tw, hws⟩ :=
    drop_two_of_view h ⟨by simp [hCls, hty, paramView], fun _ => by simp [hCls, hty, paramView]⟩
      (by simpa [hCls, ParamClass.wordCount] using view)
  obtain ⟨hdrop1, -⟩ := drop_cons hws
  obtain ⟨hdrop2, -⟩ := drop_cons hdrop1
  rw [hCls, hty, ParamClass.wordCount] at view
  simp only [hws, List.take_succ_cons, List.take_zero, paramView, enc, Bool.and_eq_true,
    beq_iff_eq] at view
  obtain ⟨⟨-, hw0⟩, hw1⟩ := view
  exact
    cAgree_pure (s :=
      ⟨h.ctx, h.index, h.ty, h.cls, h.val, h.param, [tw.w0, tw.w1],
        [h.ctx.width.bytes, h.ctx.width.bytes], h.tail⟩)
      ⟨ok.tailIdx, by simp [hty, Ty.isByRef], by simp [hws, tailIdx, hdrop2], by
        simp [hCls, ParamClass.wordCount], by simp [hCls, Convention.paramBytes], by
        simp [hCls, hty, ParamClass.wordCount, hws, paramView, enc], by
        simp [← hparam, scalarWords, notSmall], fun dropped hd => by
        dsimp only at hd
        have f0 : h.index ∉ dropped := hd h.index (Nat.le_refl _) (by omega)
        have f1 : h.index + 1 ∉ dropped := hd (h.index + 1) (Nat.le_succ _) (by omega)
        simp [maskWords, keepWords, f0, f1, hw0, hw1, ← hparam, scalarWords, notSmall], ok.ih⟩

/-- Reference parameter step for `cAgree`. -/
private theorem cAgree_ref {h : CAgreeHead} (hCls : h.cls = .ref) (ok : CAgreeHeadOk h) :
    CAgree h.ctx h.cons := by
  have tailIdx : h.tail.index = h.index + 1 := by
    simpa [hCls, ParamClass.wordCount] using ok.tailIdx
  have clsOk : ParamClass.ofTy h.ctx.width h.pos h.ty = .ok .ref := by
    rw [← hCls]
    exact ok.clsOk
  obtain ⟨ex, t, hty⟩ : ∃ ex t, h.ty = .ref ex t := by
    rcases ofTy_class clsOk with ⟨c, _⟩ | ⟨_, c, _⟩ | ⟨c, _⟩ | ⟨_, _, -, hEq, -⟩ | ⟨_, _, c, _⟩ <;>
      first
      | cases c
      | exact ⟨_, _, hEq⟩
  have hereOk := ok.hereOk
  rw [hty] at hereOk
  obtain ⟨bytes, enc, hparam⟩ := Option.map_eq_some_iff.1 hereOk
  have blen : bytes.length = t.size h.ctx.width :=
    (Layout.roundTrip h.ctx.width t h.val bytes enc).1
  have view := ok.viewOk
  rw [hCls, hty] at view
  obtain ⟨w, rest, hws⟩ : ∃ w rest, h.ctx.words.drop h.index = w :: rest := by
    cases hw : h.ctx.words.drop h.index with
    | nil => simp [paramView, ParamClass.wordCount, hw] at view
    | cons w rest => exact ⟨w, rest, rfl⟩
  obtain ⟨hdrop, hget⟩ := drop_cons hws
  simp only [ParamClass.wordCount, hws, List.take_succ_cons, List.take_zero, paramView, enc,
    Bool.and_eq_true, decide_eq_true_eq] at view
  have held :
    h.ctx.mem.readBytes w bytes.length = bytes ∧
      (if ex then h.ctx.mem.writable w bytes.length else h.ctx.mem.readable w bytes.length) =
        true := by
    simpa [holdsBytes] using view.1
  have hBufs :
    paramBuffers h.ctx.width h.ctx.words h.index (h.cls :: h.tail.classes) (h.ty :: h.tail.tys) =
        let later := paramBuffers h.ctx.width h.ctx.words h.tail.index h.tail.classes h.tail.tys
        { later with
        inputs := ⟨h.index, bytes.length⟩ :: later.inputs,
        outputs := if ex then ⟨h.index, bytes.length⟩ :: later.outputs else later.outputs } := by
    rw [hCls, hty]
    cases ex <;> simp [paramBuffers, ParamClass.wordCount, tailIdx, blen]
  exact
    cAgree_buf (s :=
      ⟨h.ctx, h.index, h.ty, h.cls, h.val, h.param, [w], [h.ctx.width.bytes], h.tail⟩) (b :=
      ⟨w, ex, t, bytes⟩)
      ⟨⟨ok.tailIdx, by simp [hCls, ParamClass.wordCount]⟩, ⟨by simp [hws, tailIdx, hdrop], hget⟩, by
        simp [hCls, ParamClass.wordCount], by simp [hCls, Convention.paramBytes], hBufs, by
        simp [hCls, hty, argsView, paramView, hws, hdrop, tailIdx, enc, ParamClass.wordCount], by
        simp [← hparam], held, fun dropped hd => by
        dsimp only at hd
        have inD : h.index ∈ dropped := (hd h.index (Nat.le_refl _) (by omega)).2 rfl
        simp [maskWords, keepWords, inD, ← hparam],
        ⟨fun hex _ _ _ => by
          dsimp only at hex
          simp [hty, hex, finalsRepresent], fun hex mem' spans final fs encoded henc hlen hread =>
          by
          dsimp only at hex henc hlen hread
          simp [hty, hex, finalsRepresent, henc, hlen, hread]⟩,
        ok.ih⟩

/-- Slice `finalsRepresent` reduction for `cAgree_slice`. -/
private theorem slice_finals_step (h : CAgreeHead) {ex : Bool} {elem : Ty} {elems : List Val}
    (hty : h.ty = .slice ex elem) :
    ∀ (addr : Nat) (bytes : List UInt8),
      (ex = false →
          ∀ mem' spans fs,
            finalsRepresent h.ctx.width mem' (h.ty :: h.tail.tys)
                (⟨addr, bytes.length, false⟩ :: spans) fs =
              finalsRepresent h.ctx.width mem' h.tail.tys spans fs) ∧
        (ex = true →
          ∀ mem' spans final fs encoded,
            (Ty.arr elem elems.length).encode h.ctx.width final = some encoded →
              encoded.length = bytes.length →
              mem'.readBytes addr bytes.length = encoded →
              finalsRepresent h.ctx.width mem' (h.ty :: h.tail.tys)
                  (⟨addr, bytes.length, true⟩ :: spans) (final :: fs) =
                finalsRepresent h.ctx.width mem' h.tail.tys spans fs) :=
  fun _ _ =>
  ⟨fun hex _ _ _ => by simp [hty, hex, finalsRepresent], fun hex _ _ final _ _ henc hlen hread => by
    obtain ⟨fe, rfl, feLen⟩ : ∃ fe, final = .agg fe ∧ fe.length = elems.length := by
      cases final <;> simp_all [Ty.encode]
    simp [hty, hex, finalsRepresent, feLen, henc, hlen, hread]⟩

/-- A `.slice` parameter classification implies `ty` is a slice type. -/
private theorem ofTy_slice {width : Width} {k : Nat} {ty : Ty}
    (h : ParamClass.ofTy width k ty = .ok .slice) : ∃ ex e, ty = .slice ex e := by
  rcases ofTy_class h with ⟨c, _⟩ | ⟨_, c, _⟩ | ⟨c, _⟩ | ⟨_, _, c, _⟩ | ⟨_, _, -, hEq, -⟩ <;>
    first
    | cases c
    | exact ⟨_, _, hEq⟩

/-- Slice parameter step for `cAgree`. -/
private theorem cAgree_slice {h : CAgreeHead}
    (bounded : ∀ w ∈ h.ctx.words, w < 2 ^ h.ctx.width.bits) (hCls : h.cls = .slice)
    (ok : CAgreeHeadOk h) : CAgree h.ctx h.cons := by
  have tailIdx : h.tail.index = h.index + 2 := by
    simpa [hCls, ParamClass.wordCount] using ok.tailIdx
  obtain ⟨ex, elem, hty⟩ :=
    ofTy_slice
      (by
        rw [← hCls]
        exact ok.clsOk)
  have hereOk := ok.hereOk
  rw [hty] at hereOk
  cases hval : h.val <;> rw [hval] at hereOk <;> try simp [externParam] at hereOk
  rename_i elems
  obtain ⟨bytes, enc, hparam⟩ := hereOk
  have blen : bytes.length = elems.length * elem.size h.ctx.width :=
    (Layout.roundTrip h.ctx.width (.arr elem elems.length) (.agg elems) bytes enc).1
  have view := ok.viewOk
  obtain ⟨tw, hws⟩ :=
    drop_two_of_view h ⟨by simp [hCls, hty, paramView], fun _ => by simp [hCls, hty, paramView]⟩
      (by simpa [hCls, ParamClass.wordCount] using view)
  obtain ⟨hdrop1, hget0⟩ := drop_cons hws
  obtain ⟨hdrop2, hget1⟩ := drop_cons hdrop1
  have lMem : tw.w1 ∈ h.ctx.words :=
    List.mem_of_mem_drop
      (by
        rw [hws]
        simp)
  rw [hCls, hty, hval, ParamClass.wordCount] at view
  simp only [hws, List.take_succ_cons, List.take_zero, paramView, enc, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq] at view
  have lenEq : tw.w1 = elems.length := view.1.1
  exact
    cAgree_buf (s :=
      ⟨h.ctx, h.index, h.ty, h.cls, h.val, h.param, [tw.w0, tw.w1],
        [h.ctx.width.bytes, h.ctx.width.bytes], h.tail⟩)
      (b := ⟨tw.w0, ex, .arr elem elems.length, bytes⟩)
      ⟨⟨ok.tailIdx, by simp [hCls, ParamClass.wordCount]⟩, ⟨by simp [hws, tailIdx, hdrop2], hget0⟩,
        by simp [hCls, ParamClass.wordCount], by simp [hCls, Convention.paramBytes], by
        rw [hCls, hty]
        cases ex <;>
          simp only [paramBuffers, ParamClass.wordCount, tailIdx, hget1, lenEq, blen,
            Bool.false_eq_true, ↓reduceIte],
        by
        simp [hCls, hty, hval, argsView, paramView, hws, hdrop2, tailIdx, enc,
          ParamClass.wordCount],
        by simp [← hparam], by simpa [holdsBytes] using view.1.2, fun dropped hd => by
        dsimp only at hd
        have inD : h.index ∈ dropped := (hd h.index (Nat.le_refl _) (by omega)).2 rfl
        have notD : h.index + 1 ∉ dropped := fun hm => by
          have := (hd (h.index + 1) (Nat.le_succ _) (by omega)).1 hm
          omega
        have lt : elems.length < 2 ^ h.ctx.width.bits := by
          rw [← lenEq]
          exact bounded tw.w1 lMem
        simp [maskWords, keepWords, inD, notD, lenEq, width_bits_eq, Nat.mod_eq_of_lt lt, ← hparam],
        slice_finals_step h hty tw.w0 bytes, ok.ih⟩

/-- Well-typed, represented argument words for a parameter list satisfy `CAgree`. -/
private theorem cAgree (ctx : ArgCtx) (bounded : ∀ w ∈ ctx.words, w < 2 ^ ctx.width.bits) :
    ∀ (tys : List Ty) (k index : Nat) (classes : List ParamClass) (vals : List Val)
      (ps : List ExternParam),
      paramClasses ctx.width k tys = .ok classes →
        (argsView ctx.width ctx.mem classes tys vals (ctx.words.drop index)).represents = true →
        externParams ctx.width tys vals = some ps → CAgree ctx ⟨index, tys, classes, vals, ps⟩
  | [], _, index, classes, vals, ps, classesOk, view, extern => by
    simp only [paramClasses, Except.ok.injEq] at classesOk
    subst classesOk
    cases vals with
    | cons => simp [argsView] at view
    | nil =>
      simp only [externParams, Option.some.injEq] at extern
      subst extern
      cases hw : ctx.words.drop index with
      | cons => simp [argsView, hw] at view
      | nil =>
        refine
          ⟨fun _ _ => by simp [Convention.paramBytes, maskWords, keepWords, hw], by
            simp [paramBuffers], by
            simp [paramBuffers, SyscallBuffers.accessible, SyscallBuffers.writes], by
            simp [paramBuffers, argsView, hw], fun _ _ _ h _ => ?_⟩
        simp only [externFinals, Option.some.injEq] at h
        subst h
        simp [finalsRepresent, paramBuffers]
  | ty :: tys, k, index, classes, vals, ps, classesOk, view, extern => by
    simp only [paramClasses, except_bind_ok, pure, Except.pure, Except.ok.injEq] at classesOk
    obtain ⟨cls, headOk, hRest⟩ := classesOk
    obtain ⟨rest, tailOk, rfl⟩ := hRest
    cases vals with
    | nil => simp [argsView] at view
    | cons v vals =>
      simp only [argsView, Bool.and_eq_true] at view
      simp only [externParams] at extern
      split at extern <;> cases extern
      next here later hereOk
        laterOk =>
        have ih :=
          cAgree ctx bounded tys (k + 1) (index + cls.wordCount) rest vals later tailOk
            (by simpa [List.drop_drop, Nat.add_comm] using view.2) laterOk
        let hd : CAgreeHead :=
          ⟨ctx, index, k, ty, cls, v, here, ⟨index + cls.wordCount, tys, rest, vals, later⟩⟩
        have hOk : CAgreeHeadOk hd := ⟨rfl, headOk, hereOk, view.1, ih⟩
        cases cls with
        | none =>
          have hty : ty = .unit := by
            rcases ofTy_class headOk with ⟨-, rfl⟩ | ⟨_, c, _⟩ | ⟨c, _⟩ | ⟨_, _, c, _⟩ |
                ⟨_, _, c, _⟩ <;>
              first
              | cases c
              | rfl
          subst hty
          have hparam : here = ⟨[], none, [], false⟩ := by
            simp only [externParam] at hereOk
            split at hereOk <;> simp_all
          exact
            cAgree_pure (s := ⟨ctx, index, .unit, .none, v, here, [], [], _⟩)
              ⟨rfl, rfl, by simp [ParamClass.wordCount], ⟨rfl, rfl⟩, by
                simp [Convention.paramBytes], by simp [paramView, ParamClass.wordCount], by
                simp [hparam], fun _ _ => by simp [hparam, maskWords, keepWords], ih⟩
        | word size => exact cAgree_word (h := hd) rfl hOk
        | wide => exact cAgree_wide (h := hd) rfl hOk
        | ref => exact cAgree_ref (h := hd) rfl hOk
        | slice => exact cAgree_slice (h := hd) bounded rfl hOk

/-! ## Result representation -/

/-- Reducing a word modulo `2 ^ width.bits` before and after taking `k` low bytes leaves those low
bytes unchanged when `k ≤ width.bytes`. -/
private theorem mod_mod_lt_bits (width : Width) (x : Nat) {k : Nat} (hk : k ≤ width.bytes) :
    x % 2 ^ width.bits % 2 ^ (8 * k) % 2 ^ width.bits = x % 2 ^ (8 * k) := by
  have hkbits : 8 * k ≤ width.bits := by
    rcases width.valid with hw | hw <;> simp [Width.bytes, hw] at hk ⊢ <;> omega
  have h1 := Nat.mod_mod_of_dvd x (Nat.pow_dvd_pow 2 hkbits)
  have h2 : x % 2 ^ (8 * k) < 2 ^ width.bits :=
    Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.pow_pos (by omega)))
      (Nat.pow_le_pow_right (by omega) hkbits)
  rw [h1, Nat.mod_eq_of_lt h2]

/-- The result words of a value of at most one word. -/
private theorem resultWords_one (width : Width) (n size : Nat) (h : size ≤ width.bytes) :
    resultWords width (Memory.natBytes n size) 1 = [n % 256 ^ size] := by
  simp only [resultWords, List.range_one, List.map_cons, List.map_nil, Nat.mul_zero, Layout.window,
    List.drop_zero]
  rw [List.take_of_length_le (by simpa using h), Layout.bytesToNat_natBytes]

/-- The result words of a value of more than one and at most two words. -/
private theorem resultWords_two (width : Width) (n s : Nat) (h : s ≤ width.bytes) :
    resultWords width (Memory.natBytes n (width.bytes + s)) 2 =
      [n % 256 ^ width.bytes, n / 256 ^ width.bytes % 256 ^ s] := by
  have lw : (Memory.natBytes n width.bytes).length = width.bytes := Memory.natBytes_length _ _
  have lS : (Memory.natBytes (n / 256 ^ width.bytes) s).length ≤ width.bytes := by simpa using h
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
    rw [List.drop_left' lw, List.take_of_length_le (by omega)]
  have two : List.range 2 = [0, 1] := rfl
  simp only [resultWords, two, List.map_cons, List.map_nil, natBytes_add, Nat.mul_zero, Nat.mul_one,
    e0, e1, Layout.bytesToNat_natBytes]

/-- Inputs for proving that cut register result words represent a one- or two-word Core result.
This is data. -/
private structure WordResultSite where
  /-- the target word width -/
  width : Width
  /-- the Core function signature -/
  sig : Sig
  /-- the Core result value -/
  val : Val
  /-- the raw answer integer returned by the oracle -/
  raw : Nat
  /-- the number of result words, either one or two -/
  count : Nat
  /-- the byte size of the result -/
  bytes : Nat
  /-- the argument words of the call -/
  words : List Nat
  /-- the memory after the call -/
  mem : Memory

/-- One-word case of `result_words` when the result is a 32-bit scalar. -/
private theorem result_words_one_w32 (site : WordResultSite)
    (hsize : site.sig.result.size site.width = site.bytes) (small : site.bytes ≤ site.width.bytes)
    (w32 : site.sig.result = .scalar .i32 ∨ site.sig.result = .scalar .u32) :
    resultWordsFor site.width site.sig.result (Memory.natBytes site.raw site.bytes) 1 =
      (cutResults site.width site.sig [BitVec.ofNat site.width.bits site.raw]).map (·.toNat) := by
  have hsz : site.bytes = 4 := by
    rcases w32 with h | h <;> rw [h] at hsize <;>
      simpa [Ty.size, Ty.shape, Scalar.bytes] using hsize.symm
  rw [hsz] at hsize small ⊢
  have lt32 : site.raw % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  rcases site.width.valid with hw | hw
  · simp only [resultWordsFor, hw, w32, true_and, resultWords_one site.width site.raw 4 small,
      cutResults, hsize, List.mapIdx_cons, List.mapIdx_nil, List.map_cons, List.map_nil,
      BitVec.toNat_ofNat, Nat.mul_zero, Nat.sub_zero, show min site.width.bytes 4 = 4 by omega,
      show (256 : Nat) ^ 4 = 2 ^ 32 by decide]
    simp [Nat.mod_eq_of_lt lt32]
  · have hw' : site.width = .w64 := by
      cases hwidth : site.width
      simp [hwidth] at hw
      subst hw
      rfl
    have w64b : Width.w64.bits = 64 := rfl
    have lt64 : Scalar.word .w64 .i32 (site.raw % 2 ^ 32) < 2 ^ 64 := by
      dsimp only [Scalar.word]
      rw [w64b]
      split <;> omega
    rw [hw'] at hsize ⊢
    simp only [resultWordsFor, cutResults, hsize, show Width.w64.bits = 64 from rfl,
      show Width.w64.bytes = 8 from rfl, w32, Layout.bytesToNat_natBytes,
      show (256 : Nat) ^ 4 = 2 ^ 32 by decide, List.mapIdx_cons, List.mapIdx_nil, List.map_cons,
      List.map_nil, BitVec.toNat_ofNat, Nat.mul_zero, Nat.sub_zero, show min 8 4 = 4 by decide,
      true_and, ↓reduceIte, List.cons.injEq, and_true]
    rw [Nat.mod_mod_of_dvd _ (by decide : 2 ^ 32 ∣ 2 ^ 64), Nat.mod_eq_of_lt lt64]

/-- A result of one or two words cut to the result's bytes is read back as the result's encoding. -/
private theorem result_words (site : WordResultSite)
    (cls : ResultClass.ofTy site.width site.sig.result = .ok (.words site.count site.bytes))
    (enc :
      site.sig.result.encode site.width site.val = some (Memory.natBytes site.raw site.bytes)) :
    resultRepresents site.width (.words site.count site.bytes) site.sig.result site.val site.words
        ((cutResults site.width site.sig
              (if site.count = 2 then
                [BitVec.ofNat site.width.bits site.raw,
                  BitVec.ofNat site.width.bits (site.raw / 2 ^ site.width.bits)]
              else [BitVec.ofNat site.width.bits site.raw].take site.count)).map
          (·.toNat))
        site.mem =
      true := by
  have ⟨hsize, hc⟩ :
    site.sig.result.size site.width = site.bytes ∧
      (site.count = 1 ∧ site.bytes ≤ site.width.bytes ∨
        site.count = 2 ∧ site.width.bytes < site.bytes ∧ site.bytes ≤ 2 * site.width.bytes) :=
    by
    rcases (ofTy_ok cls).2 with ⟨c, _⟩ | ⟨c, _, le⟩ | ⟨c, gt, le⟩ | ⟨c, _⟩
    · cases c
    · injection c with h1 h2
      exact ⟨h2.symm, .inl ⟨h1, by omega⟩⟩
    · injection c with h1 h2
      exact ⟨h2.symm, .inr ⟨h1, by omega, by omega⟩⟩
    · cases c
  have hpow : (256 : Nat) ^ site.width.bytes = 2 ^ site.width.bits := by
    rcases site.width.valid with hw | hw <;> simp [Width.bytes, hw] <;> decide
  simp only [resultRepresents, enc, beq_iff_eq]
  rcases hc with ⟨hcount, small⟩ | ⟨hcount, big, le⟩
  · rw [hcount]
    by_cases w32 : site.sig.result = .scalar .i32 ∨ site.sig.result = .scalar .u32
    · simpa [show (1 : Nat) ≠ 2 by omega] using (result_words_one_w32 site hsize small w32).symm
    · simp only [resultWordsFor, w32, and_false, ↓reduceIte,
        resultWords_one site.width site.raw site.bytes small, cutResults, hsize,
        List.take_succ_cons, List.take_zero, List.mapIdx_cons, List.mapIdx_nil, List.map_cons,
        List.map_nil, BitVec.toNat_ofNat, Nat.mul_zero, Nat.sub_zero, show (1 : Nat) ≠ 2 by omega,
        ↓reduceIte, List.cons.injEq, and_true,
        show min site.width.bytes site.bytes = site.bytes by omega, Nat.pow_mul]
      simpa [Nat.pow_mul] using mod_mod_lt_bits site.width site.raw small
  · rw [hcount]
    obtain ⟨s, hs⟩ : ∃ s, site.bytes = site.width.bytes + s :=
      ⟨site.bytes - site.width.bytes, by omega⟩
    rw [hs] at hsize big le ⊢
    have nw32 : ¬(site.sig.result = .scalar .i32 ∨ site.sig.result = .scalar .u32) := by
      rintro (h | h) <;> rw [h] at hsize <;> simp [Ty.size, Ty.shape, Scalar.bytes] at hsize <;>
        rcases site.width.valid with hw | hw <;>
        simp [Width.bytes, hw] at big hsize <;>
        omega
    simp only [resultWordsFor, show (2 : Nat) ≠ 1 by omega, ↓reduceIte,
      resultWords_two site.width site.raw s (by omega), cutResults, hsize, nw32, and_false,
      List.mapIdx_cons, List.mapIdx_nil, List.map_cons, List.map_nil, BitVec.toNat_ofNat,
      Nat.mul_zero, Nat.sub_zero, List.cons.injEq, and_true,
      show site.width.bytes + s - site.width.bytes * (0 + 1) = s by omega,
      show min site.width.bytes (site.width.bytes + s) = site.width.bytes by omega,
      show min site.width.bytes s = s by omega, hpow,
      show (256 : Nat) ^ s = 2 ^ (8 * s) by rw [Nat.pow_mul]]
    refine ⟨?_, mod_mod_lt_bits site.width (site.raw / 2 ^ site.width.bits) (by omega)⟩
    rw [width_bits_eq]
    simp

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

/-- Inputs and proof obligations for one C call realisation step. This is a mix of data fields
describing the call and proof-only fields recording the Core call's preconditions and result. -/
private structure CCallSetup where
  /-- the target word width -/
  width : Width
  /-- the oracle answering the extern call -/
  oracle : Oracle
  /-- the entry address of the C function -/
  addr : Nat
  /-- the symbol name of the C function -/
  sym : String
  /-- the Core signature of the C function -/
  sig : Sig
  /-- the ABI convention computed for `sig` -/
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
  convOk : Convention.ofSig width sig = .ok conv
  /-- `callView.represents` holds at call entry -/
  viewOk : (callView width sig conv vals words mem).represents = true
  /-- every argument word fits in `width.bits` bits -/
  bounded : ∀ w ∈ words, w < 2 ^ width.bits
  /-- `externParams` produces `ps` -/
  hps : externParams width sig.params vals = some ps
  /-- `externFinals` produces `written` -/
  hwr : externFinals width ps outc.answer.bytesOut = some written
  /-- `externResult` produces `result` -/
  hres : externResult width sig.result outc.answer written.rest = some result
  /-- the oracle produces `outc` for the encoded call -/
  hout : World.callExtern oracle world ⟨.cfn sym, ps.flatMap (·.words), ps.flatMap (·.bytes)⟩ = outc

/-- The `CEntry` constructed from a `CCallSetup`. -/
private def CCallSetup.entry (S : CCallSetup) : CEntry :=
  { addr := S.addr, symbol := S.sym, arity := S.conv.argWords,
    buffers := cBuffers S.width S.sig S.conv, resultWords := S.conv.resultWords,
    argBytes := S.conv.argBytes S.width, hiddenResult := S.conv.result.isHidden }

/-- Starting argument word index of the parameters: `1` with a hidden pointer, `0` otherwise. -/
private def CCallSetup.startIdx (S : CCallSetup) : Nat :=
  if S.conv.result.isHidden then 1 else 0

/-- Trailing hidden result buffer, if the convention uses one. -/
private def CCallSetup.extraBufs (S : CCallSetup) : List Buffer :=
  match S.conv.result with
  | .hidden b => [⟨0, b⟩]
  | _ => []

/-- The parameter buffers of `S`, starting at `S.startIdx`. -/
private def CCallSetup.paramBufs (S : CCallSetup) : SyscallBuffers :=
  paramBuffers S.width S.words S.startIdx S.conv.params S.sig.params

/-- Unpacked view invariants of a `CCallSetup`. This is proof-only evidence. -/
private structure CCallViewParts (S : CCallSetup) : Prop where
  /-- the argument word count matches `S.conv.argWords` -/
  lenOk : S.words.length = S.conv.argWords
  /-- the parameter argument view represents `S.vals` -/
  argsRep :
    (argsView S.width S.mem S.conv.params S.sig.params S.vals
          (S.words.drop S.startIdx)).represents =
      true
  /-- any hidden-result buffer span is writable and fits in the address space -/
  hiddenOk :
    (match (hiddenSpan S.conv S.words).toList with
      | [span] =>
        S.mem.writable span.addr span.len && decide (span.addr + span.len ≤ 2 ^ S.width.bits)
      | _ => true) =
      true
  /-- exclusive spans in the call view are pairwise apart -/
  apart : exclusiveApart (callView S.width S.sig S.conv S.vals S.words S.mem).spans = true

/-- Unpacked parts of `S.viewOk`: argument count, `argsView`, hidden-span writability, and
`exclusiveApart`. -/
private theorem CCallSetup.view_parts (S : CCallSetup) : CCallViewParts S := by
  have hpw : paramWords S.conv S.words = S.words.drop S.startIdx := by
    cases hr : S.conv.result <;> simp [paramWords, CCallSetup.startIdx, ResultClass.isHidden, hr]
  have hv := S.viewOk
  simp only [callView, Bool.and_eq_true, beq_iff_eq, hpw] at hv
  obtain ⟨hLeft, hApart⟩ := hv
  obtain ⟨hCore, hHidden⟩ := hLeft
  obtain ⟨hLen, hArgs⟩ := hCore
  exact ⟨hLen, hArgs, hHidden, by simpa [callView, hpw] using hApart⟩

/-- Buffer accessibility, masked event words, and exclusive output-span alignment for `S`. This is
proof-only evidence. -/
private structure CCallBuffersOk (S : CCallSetup) : Prop where
  /-- all input and output buffers are accessible in `S.mem` -/
  accessible : (cBuffers S.width S.sig S.conv S.words).accessible S.words S.mem = true
  /-- masking and dropping buffer-address words yields the extern event words -/
  events :
    keepWords (cBuffers S.width S.sig S.conv S.words).addrArgs 0
        (maskWords (S.conv.argBytes S.width) S.words) =
      S.ps.flatMap (·.words)
  /-- output buffers map to the exclusive spans of `callView` -/
  writes :
    (cBuffers S.width S.sig S.conv S.words).writes.map (bufSpan · S.words) =
      (callView S.width S.sig S.conv S.vals S.words S.mem).spans.filter (·.exclusive)

/-- Buffer accessibility, event words, and output-span alignment in the hidden-result case. -/
private theorem CCallSetup.buffers_and_events_hidden (S : CCallSetup) {b : Nat}
    (hr : S.conv.result = .hidden b)
    (cA :
      CAgree ⟨S.width, S.mem, S.words⟩ ⟨S.startIdx, S.sig.params, S.conv.params, S.vals, S.ps⟩) :
    CCallBuffersOk S := by
  have vp := S.view_parts
  have lenOk := vp.lenOk
  have hiddenOk := vp.hiddenOk
  have shape := paramBuffers_shape S.width S.words S.startIdx S.conv.params S.sig.params
  have hAcc := cA.access
  simp only [SyscallBuffers.accessible, SyscallBuffers.writes, shape.noOutput, Option.toList_none,
    List.nil_append, Bool.and_eq_true] at hAcc
  rcases hw : S.words with _ | ⟨h0, ws⟩
  · simp only [hw, Convention.argWords, hr, List.length_nil] at lenOk
    omega
  have hStart : S.startIdx = 1 := by simp [CCallSetup.startIdx, ResultClass.isHidden, hr]
  rw [hStart, hw] at cA shape hAcc
  simp only [hiddenSpan, hr, hw, Option.toList_some, Bool.and_eq_true] at hiddenOk
  have hbuf :
    cBuffers S.width S.sig S.conv (h0 :: ws) =
      { paramBuffers S.width (h0 :: ws) 1 S.conv.params S.sig.params with
        outputs :=
          (paramBuffers S.width (h0 :: ws) 1 S.conv.params S.sig.params).outputs ++ [⟨0, b⟩] } := by
    simp [cBuffers, hr]
  have hDrop :
    ∀ x,
      1 ≤ x →
        (x ∈ (cBuffers S.width S.sig S.conv (h0 :: ws)).addrArgs ↔
          ∃ u ∈ (paramBuffers S.width (h0 :: ws) 1 S.conv.params S.sig.params).inputs,
            u.addrArg = x) := by
    intro x hx
    simp only [hbuf, SyscallBuffers.addrArgs, SyscallBuffers.writes, shape.noOutput,
      Option.toList_none, List.nil_append, List.mem_append, List.map_append, List.mem_map,
      List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
    refine ⟨?_, Or.inl⟩
    rintro (h | ⟨a, m, rfl⟩ | rfl)
    · exact h
    · exact ⟨a, shape.outputsSub a m, rfl⟩
    · omega
  have h0In : 0 ∈ (cBuffers S.width S.sig S.conv (h0 :: ws)).addrArgs := by
    rw [hbuf]
    simp [SyscallBuffers.addrArgs, SyscallBuffers.writes, shape.noOutput]
  refine
    ⟨?_, by simpa [hw, Convention.argBytes, hr, maskWords, keepWords, h0In] using cA.events _ hDrop,
      ?_⟩
  · simp only [hw, hbuf, SyscallBuffers.accessible, SyscallBuffers.writes, shape.noOutput,
      Option.toList_none, List.nil_append, Bool.and_eq_true, List.all_append, List.all_cons,
      List.all_nil, Bool.and_true, Buffer.addr, List.getD_cons_zero]
    exact ⟨hAcc.1, hAcc.2, hiddenOk.1⟩
  simp only [hw, hbuf, SyscallBuffers.writes, shape.noOutput, Option.toList_none, List.nil_append,
    callView, paramWords, hiddenSpan, hr, Option.toList_some, List.map_append, List.filter_append,
    List.map_cons, List.map_nil, List.filter_cons, List.filter_nil, List.drop_succ_cons,
    List.drop_zero]
  simpa [bufSpan, Buffer.addr] using cA.spans

/-- Unified buffer accessibility, event words, and output-span alignment for `S` (covering both
direct and hidden-pointer results). -/
private theorem CCallSetup.buffers_and_events (S : CCallSetup)
    (cA :
      CAgree ⟨S.width, S.mem, S.words⟩ ⟨S.startIdx, S.sig.params, S.conv.params, S.vals, S.ps⟩) :
    CCallBuffersOk S := by
  cases hr : S.conv.result with
  | hidden b => exact S.buffers_and_events_hidden hr cA
  | none
  | words _
    _ =>
    have shape := paramBuffers_shape S.width S.words S.startIdx S.conv.params S.sig.params
    have hAcc := cA.access
    have hStart : S.startIdx = 0 := by simp [CCallSetup.startIdx, ResultClass.isHidden, hr]
    rw [hStart] at cA shape hAcc
    have hDrop :
      ∀ x,
        0 ≤ x →
          (x ∈ (paramBuffers S.width S.words 0 S.conv.params S.sig.params).addrArgs ↔
            ∃ b ∈ (paramBuffers S.width S.words 0 S.conv.params S.sig.params).inputs,
              b.addrArg = x) := by
      intro x _
      simp only [SyscallBuffers.addrArgs, SyscallBuffers.writes, shape.noOutput, Option.toList_none,
        List.nil_append, List.mem_append, List.mem_map]
      exact ⟨fun h => h.elim id fun ⟨b, m, e⟩ => ⟨b, shape.outputsSub b m, e⟩, Or.inl⟩
    refine
      ⟨by
        simpa [cBuffers, hr, SyscallBuffers.accessible, SyscallBuffers.writes, shape.noOutput] using
          hAcc,
        by simpa [cBuffers, Convention.argBytes, hr] using cA.events _ hDrop, by
        simpa [cBuffers, SyscallBuffers.writes, shape.noOutput, callView, paramWords, hiddenSpan,
          hr] using cA.spans⟩

/-- Result-representation proof for `S` in the `.hidden b` result case. -/
private theorem CCallSetup.result_rep_hidden (S : CCallSetup) {b : Nat}
    (hr : S.conv.result = .hidden b)
    (laid :
      Laid (S.mem.writeBuffers S.words (S.paramBufs.outputs ++ S.extraBufs) S.outc.answer.bytesOut)
        S.mem S.words (S.paramBufs.outputs ++ S.extraBufs) S.outc.answer.bytesOut)
    (restEq : S.written.rest = S.outc.answer.bytesOut.drop (S.paramBufs.outputs.map (·.len)).sum) :
    resultRepresents S.width S.conv.result S.sig.result S.result S.words
        ((cutResults S.width S.sig (cResults S.entry S.words S.outc.answer.result S.width.bits)).map
          (·.toNat))
        (S.mem.writeBuffers S.words (S.paramBufs.outputs ++ S.extraBufs) S.outc.answer.bytesOut) =
      true := by
  have resultOk := (ofSig_parts S.convOk).2
  have lenOk := S.view_parts.lenOk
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
    List.drop_eq_nil_of_le
      (by
        rw [readBytes_length]
        exact Nat.le_refl _)
  simp only [Bytes.overlay, List.take_zero, List.nil_append, Nat.zero_add, len, dropNil,
    List.append_nil] at lh
  have nw32 : ¬(S.sig.result = .scalar .i32 ∨ S.sig.result = .scalar .u32) := by
    rintro (h | h) <;> rw [h] at hbig <;> simp [Ty.size, Ty.shape, Scalar.bytes] at hbig <;>
      rcases S.width.valid with hwv | hwv <;>
      simp [Width.bytes, hwv] at hbig
  have h0Lt : h0 < 2 ^ S.width.bits := S.bounded h0 (by simp [hw])
  simp only [hr, resultRepresents, sz, enc, Bool.and_eq_true, beq_iff_eq, len]
  refine ⟨?_, by simpa [hw] using lh⟩
  simp [cResults, CCallSetup.entry, ResultClass.isHidden, Convention.resultWords,
    ResultClass.wordCount, hr, cutResults, nw32, Nat.mod_eq_of_lt h0Lt, sz,
    show min S.width.bytes b = S.width.bytes by omega, width_bits_eq]

/-- Unified result-representation proof for `S` across `.none`, `.words`, and `.hidden`. -/
private theorem CCallSetup.result_rep (S : CCallSetup)
    (laid :
      Laid (S.mem.writeBuffers S.words (S.paramBufs.outputs ++ S.extraBufs) S.outc.answer.bytesOut)
        S.mem S.words (S.paramBufs.outputs ++ S.extraBufs) S.outc.answer.bytesOut)
    (restEq : S.written.rest = S.outc.answer.bytesOut.drop (S.paramBufs.outputs.map (·.len)).sum) :
    resultRepresents S.width S.conv.result S.sig.result S.result S.words
        ((cutResults S.width S.sig (cResults S.entry S.words S.outc.answer.result S.width.bits)).map
          (·.toNat))
        (S.mem.writeBuffers S.words (S.paramBufs.outputs ++ S.extraBufs) S.outc.answer.bytesOut) =
      true := by
  have resultOk := (ofSig_parts S.convOk).2
  cases hr : S.conv.result with
  | hidden b =>
    rw [← hr]
    exact S.result_rep_hidden hr laid restEq
  | none =>
    rw [hr] at resultOk
    have sz : S.sig.result.size S.width = 0 := by
      rcases (ofTy_ok resultOk).2 with ⟨-, sz⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ <;>
        first
        | cases c
        | exact sz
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
      · exact ⟨rfl, by omega⟩
      · exact ⟨rfl, le⟩
    have hres := S.hres
    simp only [externResult, small.1, small.2, ↓reduceIte] at hres
    have enc := ofBytes_encode hres
    simpa [cResults, CCallSetup.entry, ResultClass.isHidden, Convention.resultWords,
      ResultClass.wordCount, hr] using
      result_words ⟨S.width, S.sig, S.result, S.outc.answer.result, count, b, S.words, _⟩ resultOk
        enc

/-- Unified realisation step for a `CCallSetup`. -/
private theorem CCallSetup.realises (S : CCallSetup) (free : Nat → Bool) :
    ∃ out,
      (∃ raw,
          cCallMeaning S.oracle S.entry S.world (S.words.map (BitVec.ofNat S.width.bits)) S.mem =
              some raw ∧
            out =
              { results := cutResults S.width S.sig raw.results, mem := raw.mem,
                world := raw.world }) ∧
        Represents S.width free S.sig S.conv S.words S.mem
          (callView S.width S.sig S.conv S.vals S.words S.mem).spans
          ⟨S.result, S.written.finals, S.outc.world⟩ out := by
  have vp := S.view_parts
  have cA :=
    cAgree ⟨S.width, S.mem, S.words⟩ S.bounded S.sig.params 0 S.startIdx S.conv.params S.vals S.ps
      (ofSig_parts S.convOk).1 vp.argsRep S.hps
  have ba := S.buffers_and_events cA
  have shape := paramBuffers_shape S.width S.words S.startIdx S.conv.params S.sig.params
  have hWrites :
    (cBuffers S.width S.sig S.conv S.words).writes = S.paramBufs.outputs ++ S.extraBufs := by
    cases hr : S.conv.result <;>
      simp [cBuffers, CCallSetup.paramBufs, CCallSetup.extraBufs, CCallSetup.startIdx,
        ResultClass.isHidden, SyscallBuffers.writes, hr] at shape ⊢
    all_goals simp [shape.noOutput]
  have hIn : (cBuffers S.width S.sig S.conv S.words).inputs = S.paramBufs.inputs := by
    cases hr : S.conv.result <;>
      simp [cBuffers, CCallSetup.paramBufs, CCallSetup.startIdx, ResultClass.isHidden, hr]
  have wf :=
    writeBuffers_facts ⟨S.width, S.mem, S.words⟩ (writes := S.paramBufs.outputs ++ S.extraBufs)
      (out := S.outc.answer.bytesOut)
      (by
        rw [← hWrites]
        exact ba.writes)
      vp.apart
  have paramFin :=
    cA.finals S.outc.answer.bytesOut S.written _ S.hwr fun entry hm =>
      wf.1 entry
        (by
          rw [bufferWrites_append]
          exact List.mem_append_left _ hm)
  have argNats : (S.words.map (BitVec.ofNat S.width.bits)).map (·.toNat) = S.words :=
    List.ext_getElem (by simp) fun _ _ _ => by
      simp [Nat.mod_eq_of_lt (S.bounded _ (List.getElem_mem _))]
  have meaning :
    cCallMeaning S.oracle S.entry S.world (S.words.map (BitVec.ofNat S.width.bits)) S.mem =
      some
        { results := cResults S.entry S.words S.outc.answer.result S.width.bits,
          mem :=
            S.mem.writeBuffers S.words (S.paramBufs.outputs ++ S.extraBufs) S.outc.answer.bytesOut,
          world := S.outc.world } := by
    unfold cCallMeaning CCallSetup.entry
    simp only [argNats, List.length_map, vp.lenOk, ba.accessible, and_self, ↓reduceIte, ba.events,
      hIn, CCallSetup.paramBufs, cA.bytesIn, S.hout, hWrites]
  have hpw : paramWords S.conv S.words = S.words.drop S.startIdx := by
    cases hr : S.conv.result <;> simp [paramWords, CCallSetup.startIdx, ResultClass.isHidden, hr]
  refine
    ⟨_, ⟨_, meaning, rfl⟩, rfl, S.result_rep wf.1 paramFin.2, by
      simpa only [callView, hpw] using
        finalsRepresent_append S.width _ S.sig.params _ _ _ paramFin.1,
      wf.2.regions, fun a _ outside => wf.2.outside a fun span hs => ?_⟩
  obtain ⟨inSpans, ex⟩ := List.mem_filter.mp hs
  exact outside span inSpans ex

/-- A machine's call of the C entry that `CEntry.ofSig` makes from a signature realises Core's
extern call of the function. Both answer from the oracle, and the machine's outcome, with its
result words cut to the bytes of the result, represents Core's. -/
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
          ⟨spec.ctx.width, spec.ctx.oracle, spec.addr, spec.sym, spec.sig, conv, world, words, mem,
            vals, ps, outc, written, result, convOk, represents, bounded, hps, hwr, hres, hout⟩
        rw [← hEntry]
        exact S.realises spec.free

end Millipede.Lower.Sim

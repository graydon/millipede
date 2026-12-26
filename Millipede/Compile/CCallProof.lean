module

public import Millipede.Compile.CCall
public import Millipede.Compile.LowerSimSyscall

/-!
# What a call of C gives back

`cCallMeaning_realises` shows that a machine's call of the C entry that `CEntry.ofSig` makes from a
signature realises Core's extern call of that function, as `Lower.RealisesC` says, when both answer
from the same oracle. It is the proof of `Millipede.Link.Pending.CCall.Statement` for every target
whose C step means `cCallMeaning`.
-/

namespace Millipede.Lower.Sim

open Millipede.Core

/-! ## Writing the answer over the buffers -/

/-- The span of a buffer that a call writes, given the call's argument words. -/
public def _root_.Millipede.Buffer.span (buf : Buffer) (words : List Nat) : Span :=
  ⟨buf.addr words, buf.len, true⟩

/-- Memory `mem'` holds, over each buffer in order, the answer's bytes taken in turn laid over the
bytes `mem` held there. -/
@[expose] public def Laid (mem' mem : Memory) (words : List Nat) : List Buffer → List UInt8 → Prop
  | [], _ => True
  | buf :: bufs, out =>
    mem'.readBytes (buf.addr words) buf.len =
        out.take buf.len ++
          (mem.readBytes (buf.addr words) buf.len).drop (out.take buf.len).length ∧
      Laid mem' mem words bufs (out.drop buf.len)

/-- The start of a list of laid buffers is laid. -/
private theorem Laid.append_left {mem' mem : Memory} {words : List Nat} :
    ∀ {bufs bufs' : List Buffer} {out : List UInt8},
      Laid mem' mem words (bufs ++ bufs') out → Laid mem' mem words bufs out
  | [], _, _, _ => trivial
  | _ :: _, _, _, h => ⟨h.1, Laid.append_left h.2⟩

/-- The end of a list of laid buffers is laid over the rest of the answer. -/
private theorem Laid.append_right {mem' mem : Memory} {words : List Nat} :
    ∀ {bufs bufs' : List Buffer} {out : List UInt8},
      Laid mem' mem words (bufs ++ bufs') out →
        Laid mem' mem words bufs' (out.drop (bufs.map (·.len)).sum)
  | [], _, out, h => by simpa using h
  | buf :: bufs, _, out, h => by
    have := Laid.append_right h.2
    simpa [List.drop_drop, Nat.add_comm] using this

/-- Buffers laid over memory that agrees with another on them are laid over the other. -/
public theorem Laid.congr {mem' mem mem₁ : Memory} {words : List Nat} :
    ∀ {bufs : List Buffer} {out : List UInt8},
      (∀ buf ∈ bufs,
          mem₁.readBytes (buf.addr words) buf.len = mem.readBytes (buf.addr words) buf.len) →
        Laid mem' mem₁ words bufs out → Laid mem' mem words bufs out
  | [], _, _, _ => trivial
  | _ :: _, _, same, h =>
    ⟨by rw [h.1, same _ (List.mem_cons_self ..)],
      Laid.congr (fun b m => same b (List.mem_cons_of_mem _ m)) h.2⟩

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

/-- Writing at most `n` bytes at `at_` leaves the bytes of a span disjoint from `at_`'s `n` bytes. -/
private theorem readBytes_writeBytes_disjoint (mem : Memory) (addr count at_ n : Nat) (data : List UInt8)
    (le : data.length ≤ n) (apart : (Span.disjoint ⟨addr, count, true⟩ ⟨at_, n, true⟩) = true) :
    (mem.writeBytes at_ data).readBytes addr count = mem.readBytes addr count := by
  simp only [Span.disjoint, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at apart
  rcases apart with ((c | c) | c) | c
  · subst c; rfl
  · subst c; rw [show data = [] from List.eq_nil_of_length_eq_zero (by omega), writeBytes_nil]
  · exact readBytes_writeBytes_apart mem data (Or.inl c)
  · exact readBytes_writeBytes_apart mem data (Or.inr (by omega))

/-- Writing the answer over buffers that are apart from a span leaves its bytes as they were. -/
private theorem readBytes_writeBuffers_apart (words : List Nat) (addr count : Nat) :
    ∀ (bufs : List Buffer) (out : List UInt8) (mem : Memory),
      (∀ buf ∈ bufs, (Span.disjoint ⟨addr, count, true⟩ (buf.span words)) = true) →
        (mem.writeBuffers words bufs out).readBytes addr count = mem.readBytes addr count
  | [], _, _, _ => rfl
  | buf :: bufs, out, mem, apart => by
    simp only [Memory.writeBuffers]
    rw [readBytes_writeBuffers_apart words addr count bufs _ _ fun b m =>
        apart b (List.mem_cons_of_mem _ m)]
    exact
      readBytes_writeBytes_disjoint mem addr count _ buf.len _
        (by
          rw [List.length_take]; omega)
        (apart buf (List.mem_cons_self ..))

/-- Writing the answer over buffers changes no byte outside them. -/
private theorem writeBuffers_bytes (words : List Nat) (a : Nat) :
    ∀ (bufs : List Buffer) (out : List UInt8) (mem : Memory),
      (∀ buf ∈ bufs, (buf.span words).contains a = false) →
        (mem.writeBuffers words bufs out).bytes a = mem.bytes a
  | bufs, out, mem, outside =>
    (Millipede.writeBuffers_bytes words a bufs mem mem out).2.1 fun buf m ⟨h1, h2⟩ => by
      have := outside buf m
      simp [Buffer.span, Span.contains, h1, h2] at this

/-- Writing the answer over buffers that are apart lays it over each in turn. -/
private theorem laid_writeBuffers (words : List Nat) :
    ∀ (bufs : List Buffer) (out : List UInt8) (mem : Memory),
      bufs.Pairwise (fun b c => (b.span words).disjoint (c.span words) = true) →
        Laid (mem.writeBuffers words bufs out) mem words bufs out
  | [], _, _, _ => trivial
  | buf :: bufs, out, mem, apart => by
    rw [List.pairwise_cons] at apart
    simp only [Memory.writeBuffers]
    refine ⟨?_, Laid.congr (fun b m => ?_) (laid_writeBuffers words bufs _ _ apart.2)⟩
    · rw [readBytes_writeBuffers_apart words _ _ bufs _ _ apart.1]
      exact
        readBytes_writeBytes_prefix _ _ _ _
          (by
            rw [List.length_take]; omega)
    · exact
        readBytes_writeBytes_disjoint mem _ _ _ buf.len _
          (by
            rw [List.length_take]; omega)
          (by
            rw [Span.disjoint_comm]; exact apart.1 b m)

/-! ## The parameters one at a time -/

section Buffers

variable (words : List Nat) (index : Nat) (classes : List ParamClass) (tys : List Ty)

private theorem paramBuffers_none :
    paramBuffers .w64 words index (.none :: classes) (.unit :: tys) =
      paramBuffers .w64 words index classes tys :=
  rfl

private theorem paramBuffers_word (size : Nat) (ty : Ty) (noRef : ∀ ex t, ty ≠ .ref ex t)
    (noSlice : ∀ ex t, ty ≠ .slice ex t) :
    paramBuffers .w64 words index (.word size :: classes) (ty :: tys) =
      paramBuffers .w64 words (index + 1) classes tys := by
  cases ty with
  | ref => exact absurd rfl (noRef _ _)
  | slice => exact absurd rfl (noSlice _ _)
  | _ => rfl

private theorem paramBuffers_ref (ex : Bool) (target : Ty) :
    paramBuffers .w64 words index (.ref :: classes) (.ref ex target :: tys) =
      let later := paramBuffers .w64 words (index + 1) classes tys
      { later with
        inputs := ⟨index, target.size .w64⟩ :: later.inputs,
        outputs := if ex then ⟨index, target.size .w64⟩ :: later.outputs else later.outputs } :=
  rfl

private theorem paramBuffers_slice (ex : Bool) (elem : Ty) :
    paramBuffers .w64 words index (.slice :: classes) (.slice ex elem :: tys) =
      let later := paramBuffers .w64 words (index + 2) classes tys
      { later with
        inputs := ⟨index, words.getD (index + 1) 0 * elem.size .w64⟩ :: later.inputs,
        outputs :=
          if ex then ⟨index, words.getD (index + 1) 0 * elem.size .w64⟩ :: later.outputs
          else later.outputs } :=
  rfl

private theorem paramBuffers_shape_step {ins outs : List Buffer} {index len wc : Nat} (hwc : 1 ≤ wc)
    (sub : ∀ b ∈ outs, b ∈ ins) (ge : ∀ b ∈ ins, index + wc ≤ b.addrArg) (ex : Bool) :
    (∀ b ∈ (if ex then ⟨index, len⟩ :: outs else outs), b ∈ ⟨index, len⟩ :: ins) ∧
      ∀ b ∈ ⟨index, len⟩ :: ins, index ≤ b.addrArg :=
  ⟨fun b h => by
    cases ex <;> simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons] at h
    · exact List.mem_cons_of_mem _ (sub b h)
    · exact h.elim (· ▸ List.mem_cons_self ..) (fun hm => List.mem_cons_of_mem _ (sub b hm)),
    fun b h =>
    (List.mem_cons.1 h).elim (· ▸ Nat.le_refl _)
      (fun hm => by
        have := ge b hm; omega)⟩

/-- The buffers of parameters from `index` on: no other buffer is the call's output, the buffers it
writes are among those it reads, and the address words are at `index` or after. -/
private theorem paramBuffers_shape :
    ∀ (index : Nat) (classes : List ParamClass) (tys : List Ty),
      (paramBuffers .w64 words index classes tys).output = none ∧
        (∀ b ∈ (paramBuffers .w64 words index classes tys).outputs,
          b ∈ (paramBuffers .w64 words index classes tys).inputs) ∧
        ∀ b ∈ (paramBuffers .w64 words index classes tys).inputs, index ≤ b.addrArg
  | index, cls :: classes, ty :: tys => by
    obtain ⟨out, sub, ge⟩ := paramBuffers_shape (index + cls.wordCount) classes tys
    cases cls <;> cases ty <;>
      first
      | exact ⟨out, paramBuffers_shape_step (by decide) sub ge _⟩
      | exact ⟨out, sub, fun b h => Nat.le_trans (Nat.le_add_right _ _) (ge b h)⟩
  | _, [], _ | _, _ :: _, [] => by simp [paramBuffers]

/-- The address words of the buffers of parameters from `index` on are those of the buffers they
read, and they are at `index` or after. -/
private theorem paramBuffers_addrArgs (x : Nat) :
    x ∈ (paramBuffers .w64 words index classes tys).addrArgs ↔
      ∃ b ∈ (paramBuffers .w64 words index classes tys).inputs, b.addrArg = x := by
  obtain ⟨out, sub, -⟩ := paramBuffers_shape words index classes tys
  simp only [SyscallBuffers.addrArgs, SyscallBuffers.writes, out, Option.toList_none,
    List.nil_append, List.mem_append, List.mem_map]
  exact ⟨fun h => h.elim id fun ⟨b, h, e⟩ => ⟨b, sub b h, e⟩, Or.inl⟩

end Buffers

/-! ## The classes of parameters -/

@[simp]
public theorem w64_bits : Width.w64.bits = 64 :=
  rfl

@[simp]
public theorem w64_bytes : Width.w64.bytes = 8 :=
  rfl

/-- A parameter of class `none` is a `Unit`. -/
private theorem ofTy_none {k : Nat} {ty : Ty} (h : ParamClass.ofTy .w64 k ty = .ok .none) : ty = .unit := by
  rcases ofTy_class h with ⟨-, rfl⟩ | ⟨_, c, _⟩ | ⟨c, _⟩ | ⟨_, _, c, _⟩ | ⟨_, _, c, _⟩ <;>
    first
    | cases c
    | rfl

/-- A parameter of class `word size` is a scalar or an aggregate of `size` bytes, at most eight,
neither a unit, a reference nor a slice. -/
public theorem ofTy_word {k size : Nat} {ty : Ty} (h : ParamClass.ofTy .w64 k ty = .ok (.word size)) :
    ty ≠ .unit ∧
      (∀ ex t, ty ≠ .ref ex t) ∧ (∀ ex e, ty ≠ .slice ex e) ∧ ty.size .w64 = size ∧ size ≤ 8 := by
  rcases ofTy_class h with ⟨c, _⟩ | ⟨_, hcls, -, sz, sm, byRef⟩ | ⟨c, _⟩ | ⟨_, _, c, _⟩ | ⟨_, _, c, _⟩
  · cases c
  · cases hcls;
    exact
      ⟨fun eq =>
        (by
          rw [eq] at h; cases h),
        fun _ _ eq =>
        (by
          rw [eq] at byRef; cases byRef),
        fun _ _ eq =>
        (by
          rw [eq] at byRef; cases byRef),
        sz, sm⟩
  all_goals cases c

/-- A parameter of class `ref` is a reference. -/
private theorem ofTy_ref {k : Nat} {ty : Ty} (h : ParamClass.ofTy .w64 k ty = .ok .ref) :
    ∃ ex t, ty = .ref ex t := by
  rcases ofTy_class h with ⟨c, _⟩ | ⟨_, c, _⟩ | ⟨c, _⟩ | ⟨_, _, -, rfl, -⟩ | ⟨_, _, c, _⟩ <;>
    first
    | cases c
    | exact ⟨_, _, rfl⟩

/-- A parameter of class `slice` is a slice. -/
private theorem ofTy_slice {k : Nat} {ty : Ty} (h : ParamClass.ofTy .w64 k ty = .ok .slice) :
    ∃ ex e, ty = .slice ex e := by
  rcases ofTy_class h with ⟨c, _⟩ | ⟨_, c, _⟩ | ⟨c, _⟩ | ⟨_, _, c, _⟩ | ⟨_, _, -, rfl, -⟩ <;>
    first
    | cases c
    | exact ⟨_, _, rfl⟩

/-- No parameter has class `wide` on a 64-bit target. -/
private theorem ofTy_wide {k : Nat} {ty : Ty} (h : ParamClass.ofTy .w64 k ty = .ok .wide) : False := by
  rcases ofTy_class h with ⟨c, _⟩ | ⟨_, c, _⟩ | ⟨_, _, -, hlt, h8, _⟩ | ⟨_, _, c, _⟩ | ⟨_, _, c, _⟩
  · cases c
  · cases c
  · simp only [w64_bytes] at hlt; omega
  · cases c
  · cases c

/-! ## What the parameters of a call of C show -/

private theorem paramBytes_ref (classes : List ParamClass) :
    Convention.paramBytes .w64 (.ref :: classes) = 8 :: Convention.paramBytes .w64 classes :=
  rfl

private theorem paramBytes_slice (classes : List ParamClass) :
    Convention.paramBytes .w64 (.slice :: classes) = 8 :: 8 :: Convention.paramBytes .w64 classes :=
  rfl

/-- A `Unit` crosses an extern call in no word. -/
private theorem externParam_unit {v : Val} {here : ExternParam} (h : externParam .w64 .unit v = some here) :
    here = ⟨[], none, [], false⟩ := by
  simp only [externParam] at h; split at h <;> simp_all

/-- A scalar or an aggregate of one word crosses an extern call in the number of its bytes. -/
private theorem externParam_word {ty : Ty} {v : Val} {here : ExternParam} {size : Nat}
    (notUnit : ty ≠ .unit) (notRef : ∀ ex t, ty ≠ .ref ex t) (notSlice : ∀ ex e, ty ≠ .slice ex e)
    (sized : ty.size .w64 = size) (small : size ≤ 8) (h : externParam .w64 ty v = some here) :
    ∃ bytes,
      ty.encode .w64 v = some bytes ∧
        bytes.length = size ∧ here = ⟨[Layout.bytesToNat bytes], none, [], false⟩ := by
  have key : ∀ bytes, ty.encode .w64 v = some bytes → bytes.length = size := fun bytes enc =>
    (Layout.roundTrip _ _ _ _ enc).1.trans sized
  cases ty with
  | unit => exact absurd rfl notUnit
  | ref ex t => exact absurd rfl (notRef ex t)
  | slice ex e => exact absurd rfl (notSlice ex e)
  | scalar s =>
    obtain ⟨bytes, enc, rfl⟩ := Option.map_eq_some_iff.1 h;
    exact ⟨bytes, enc, key bytes enc, by simp [scalarWords, key bytes enc, small]⟩
  | _ =>
    simp only [externParam] at h; split at h
    · split at h <;> cases h; exact ⟨_, ‹_›, key _ ‹_›, rfl⟩
    · cases h

/-- A reference crosses an extern call as the memory of its target. -/
private theorem externParam_ref {ex : Bool} {t : Ty} {v : Val} {here : ExternParam}
    (h : externParam .w64 (.ref ex t) v = some here) :
    ∃ bytes, t.encode .w64 v = some bytes ∧ here = ⟨[], some t, bytes, ex⟩ :=
  let ⟨bytes, enc, eq⟩ := Option.map_eq_some_iff.1 h;
  ⟨bytes, enc, eq.symm⟩

/-- A slice crosses an extern call as its length and the memory of its elements. -/
private theorem externParam_slice {ex : Bool} {e : Ty} {v : Val} {here : ExternParam}
    (h : externParam .w64 (.slice ex e) v = some here) :
    ∃ elems bytes,
      v = .agg elems ∧
        (Ty.arr e elems.length).encode .w64 v = some bytes ∧
        here = ⟨[elems.length], some (.arr e elems.length), bytes, ex⟩ := by
  simp only [externParam] at h; split at h
  · obtain ⟨bytes, enc, rfl⟩ := Option.map_eq_some_iff.1 h; exact ⟨_, bytes, rfl, enc, rfl⟩
  · cases h

/-- What the parameters of a call of C show, from the word `index` of the argument words `words`:
the event's words with the addresses of the buffers dropped, the bytes the buffers hold, that every
buffer is accessible, the spans of the buffers the call writes, and the final values of the
exclusive parameters once the answer's bytes are laid over their buffers in order. Proof-only
evidence. -/
private structure CAgree (mem : Memory) (words : List Nat) (index : Nat) (tys : List Ty)
    (classes : List ParamClass) (vals : List Val) (ps : List ExternParam) : Prop where
  /-- the event's words -/
  events :
    ∀ dropped : List Nat,
      (∀ x,
          index ≤ x →
            (x ∈ dropped ↔
              ∃ b ∈ (paramBuffers .w64 words index classes tys).inputs, b.addrArg = x)) →
        keepWords dropped index
            (maskWords (Convention.paramBytes .w64 classes) (words.drop index)) =
          ps.flatMap (·.words)
  /-- the bytes the buffers hold -/
  bytesIn :
    (paramBuffers .w64 words index classes tys).inputs.flatMap
        (fun buf => mem.readBytes (buf.addr words) buf.len) =
      ps.flatMap (·.bytes)
  /-- every buffer is accessible -/
  access : (paramBuffers .w64 words index classes tys).accessible words mem = true
  /-- the buffers the call writes are the exclusive spans -/
  spans :
    (paramBuffers .w64 words index classes tys).outputs.map (·.span words) =
      (argsView .w64 mem classes tys vals (words.drop index)).spans.filter (·.exclusive)
  /-- the final values -/
  finals :
    ∀ (out : List UInt8) (written : ExternFinals) (mem' : Memory),
      externFinals .w64 ps out = some written →
        Laid mem' mem words (paramBuffers .w64 words index classes tys).outputs out →
        finalsRepresent .w64 mem' tys (argsView .w64 mem classes tys vals (words.drop index)).spans
              written.finals =
            true ∧
          written.rest =
            out.drop ((paramBuffers .w64 words index classes tys).outputs.map (·.len)).sum

/-- Spans after those of the parameters change nothing about the final values. -/
private theorem finalsRepresent_append (mem : Memory) :
    ∀ (tys : List Ty) (spans extra : List Span) (finals : List Val),
      finalsRepresent .w64 mem tys spans finals = true →
        finalsRepresent .w64 mem tys (spans ++ extra) finals = true
  | [], _, _, _, h => h
  | ty :: tys, spans, extra, finals, h => by
    cases ty <;>
      first
      |
        simpa [finalsRepresent] using
          finalsRepresent_append mem tys spans extra finals (by simpa [finalsRepresent] using h)
      |
        (cases spans with
          | nil => simp [finalsRepresent] at h
          | cons span spans =>
            simp only [finalsRepresent, List.cons_append] at h ⊢
            rename_i ex _
            cases ex
            · exact finalsRepresent_append mem tys spans extra finals h
            · cases finals with
              | nil => simp at h
              | cons final finals =>
                first
                | ( simp only [↓reduceIte, Bool.and_eq_true] at h ⊢
                    exact ⟨h.1, finalsRepresent_append mem tys spans extra finals h.2⟩)
                | ( cases final <;>
                      simp only [↓reduceIte, Bool.and_eq_true, Bool.false_eq_true] at h ⊢
                    exact ⟨h.1, finalsRepresent_append mem tys spans extra finals h.2⟩))

/-- A parameter that is neither a reference nor a slice adds no span or final value. -/
private theorem finalsRepresent_skip {ty : Ty} (notRef : ∀ ex t, ty ≠ .ref ex t)
    (notSlice : ∀ ex e, ty ≠ .slice ex e) (mem : Memory) (tys : List Ty) (spans : List Span)
    (finals : List Val) :
    finalsRepresent .w64 mem (ty :: tys) spans finals =
      finalsRepresent .w64 mem tys spans finals := by
  cases ty with
  | ref ex t => exact absurd rfl (notRef ex t)
  | slice ex e => exact absurd rfl (notSlice ex e)
  | _ => simp [finalsRepresent]

/-- A parameter that is neither a reference nor a slice, passed in one word, passes no span, and the
word represents it when its low bytes are the value's encoding. -/
private theorem paramView_word {ty : Ty} (notRef : ∀ ex t, ty ≠ .ref ex t)
    (notSlice : ∀ ex e, ty ≠ .slice ex e) (mem : Memory) (size : Nat) (v : Val) (w : Nat)
    {bytes : List UInt8} (enc : ty.encode .w64 v = some bytes) :
    paramView .w64 mem (.word size) ty v [w] =
      ⟨w % 2 ^ (8 * size) == Layout.bytesToNat bytes, none⟩ := by
  cases ty with
  | ref ex t => exact absurd rfl (notRef ex t)
  | slice ex e => exact absurd rfl (notSlice ex e)
  | _ => simp only [paramView, enc]

private theorem cAgree_access {mem : Memory} {words : List Nat} {ex : Bool} {addr n : Nat}
    {later : SyscallBuffers} {index len : Nat} (hout : later.output = none)
    (iha : later.accessible words mem = true) (haddr : words.getD index 0 = addr)
    (hacc : (if ex = true then mem.writable addr n else mem.readable addr n) = true)
    (hlen : len = n) :
    ({ later with
              inputs := ⟨index, len⟩ :: later.inputs,
              outputs := if ex then ⟨index, len⟩ :: later.outputs else later.outputs } :
            SyscallBuffers).accessible
        words mem =
      true := by
  subst hlen
  simp only [SyscallBuffers.accessible, SyscallBuffers.writes, hout, Option.toList_none,
    List.nil_append, Bool.and_eq_true] at iha
  simp only [SyscallBuffers.accessible, SyscallBuffers.writes, hout, Option.toList_none,
    List.nil_append, List.all_cons, Bool.and_eq_true, Buffer.addr, haddr]
  cases ex
  · simp only [Bool.false_eq_true, ↓reduceIte] at hacc ⊢; exact ⟨⟨hacc, iha.1⟩, iha.2⟩
  · simp only [↓reduceIte] at hacc ⊢; refine ⟨⟨Memory.readable_of_writable hacc, iha.1⟩, ?_⟩
    simp only [List.all_cons, Bool.and_eq_true, haddr]; exact ⟨hacc, iha.2⟩

private theorem cAgree_hd {index step len : Nat} {later : SyscallBuffers} {dropped : List Nat}
    (hle : 1 ≤ step)
    (hd :
      ∀ x,
        index ≤ x →
          (x ∈ dropped ↔ ∃ b ∈ (⟨index, len⟩ :: later.inputs : List Buffer), b.addrArg = x)) :
    ∀ x, index + step ≤ x → (x ∈ dropped ↔ ∃ b ∈ later.inputs, b.addrArg = x) := by
  intro x hx; rw [hd x (by omega)]; simp only [List.mem_cons]
  exact
    ⟨fun ⟨b, hm, he⟩ => by
      rcases hm with rfl | hm
      · dsimp only at he; omega
      · exact ⟨b, hm, he⟩, fun ⟨b, hm, he⟩ => ⟨b, Or.inr hm, he⟩⟩

private theorem drop_cons {words : List Nat} {index w : Nat} {rest : List Nat}
    (hws : words.drop index = w :: rest) : words.drop (index + 1) = rest ∧ words.getD index 0 = w :=
  ⟨by simpa [List.drop_drop, Nat.add_comm] using congrArg (List.drop 1) hws, by
    have := congrArg (·[0]?) hws;
    simp only [List.getElem?_drop, List.getElem?_cons_zero, Nat.add_zero] at this
    rw [List.getD_eq_getElem?_getD, this]; rfl⟩

private theorem cAgree_buf_tail {mem : Memory} {words : List Nat} {index step n addr : Nat}
    {ex : Bool} {bytes : List UInt8} {tys : List Ty} {classes : List ParamClass} {vals : List Val}
    {ps : List ExternParam} {cls : ParamClass} {ty : Ty} {v : Val}
    (ih : CAgree mem words (index + step) tys classes vals ps)
    (hbuf :
      paramBuffers .w64 words index (cls :: classes) (ty :: tys) =
        { paramBuffers .w64 words (index + step) classes tys with
          inputs := ⟨index, n⟩ :: (paramBuffers .w64 words (index + step) classes tys).inputs,
          outputs :=
            if ex then ⟨index, n⟩ :: (paramBuffers .w64 words (index + step) classes tys).outputs
            else (paramBuffers .w64 words (index + step) classes tys).outputs })
    (hout : (paramBuffers .w64 words (index + step) classes tys).output = none)
    (hget : words.getD index 0 = addr) (lenB : n = bytes.length)
    (read : mem.readBytes addr bytes.length = bytes)
    (hacc :
      (if ex = true then mem.writable addr bytes.length else mem.readable addr bytes.length) = true)
    (spansEq :
      (argsView .w64 mem (cls :: classes) (ty :: tys) (v :: vals) (words.drop index)).spans =
        ⟨addr, bytes.length, ex⟩ ::
          (argsView .w64 mem classes tys vals (words.drop (index + step))).spans) :
    (paramBuffers .w64 words index (cls :: classes) (ty :: tys)).inputs.flatMap
          (fun buf => mem.readBytes (buf.addr words) buf.len) =
        bytes ++ ps.flatMap (·.bytes) ∧
      (paramBuffers .w64 words index (cls :: classes) (ty :: tys)).accessible words mem = true ∧
      (paramBuffers .w64 words index (cls :: classes) (ty :: tys)).outputs.map (·.span words) =
        (argsView .w64 mem (cls :: classes) (ty :: tys) (v :: vals) (words.drop index)).spans.filter
          (·.exclusive) := by
  have read' :
    mem.readBytes ((⟨index, n⟩ : Buffer).addr words) (⟨index, n⟩ : Buffer).len = bytes := by
    simp only [Buffer.addr, hget, lenB]; exact read
  have buf0 : (⟨index, n⟩ : Buffer).span words = ⟨addr, bytes.length, true⟩ := by
    simp only [Buffer.span, Buffer.addr, hget, lenB]
  refine ⟨?_, ?_, ?_⟩
  · simp only [hbuf, List.flatMap_cons, read']; exact congrArg (bytes ++ ·) ih.bytesIn
  · rw [hbuf]; exact cAgree_access hout ih.access hget hacc lenB
  · cases ex
    · simpa [hbuf, spansEq] using ih.spans
    · simpa [hbuf, spansEq, buf0, List.filter_cons] using ih.spans

private theorem cAgree_finals_ex {mem mem' : Memory} {words : List Nat} {index step n addr : Nat}
    {bytes : List UInt8} {tys : List Ty} {classes : List ParamClass} {vals : List Val}
    {laterPs : List ExternParam} {out : List UInt8} {ty : Ty} {final : Val}
    {laterFinals : ExternFinals} {b : Bool}
    (ih : CAgree mem words (index + step) tys classes vals laterPs)
    (hlater : externFinals .w64 laterPs (out.drop bytes.length) = some laterFinals)
    (hget : words.getD index 0 = addr) (lenB : n = bytes.length)
    (read : mem.readBytes addr bytes.length = bytes)
    (laid :
      Laid mem' mem words
        (⟨index, n⟩ :: (paramBuffers .w64 words (index + step) classes tys).outputs) out)
    (hrep :
      finalsRepresent .w64 mem' (ty :: tys)
          (⟨addr, bytes.length, true⟩ ::
            (argsView .w64 mem classes tys vals (words.drop (index + step))).spans)
          (final :: laterFinals.finals) =
        (b &&
          finalsRepresent .w64 mem' tys
            (argsView .w64 mem classes tys vals (words.drop (index + step))).spans
            laterFinals.finals))
    (hp :
      mem'.readBytes addr bytes.length =
          out.take bytes.length ++ bytes.drop (out.take bytes.length).length →
        (out.take bytes.length ++ bytes.drop (out.take bytes.length).length).length = bytes.length →
        b = true) :
    finalsRepresent .w64 mem' (ty :: tys)
          (⟨addr, bytes.length, true⟩ ::
            (argsView .w64 mem classes tys vals (words.drop (index + step))).spans)
          (final :: laterFinals.finals) =
        true ∧
      laterFinals.rest =
        out.drop
          ((⟨index, n⟩ :: (paramBuffers .w64 words (index + step) classes tys).outputs).map
              (·.len)).sum := by
  obtain ⟨lb0, laidRest⟩ := laid
  have lenE :
    (out.take bytes.length ++ bytes.drop (out.take bytes.length).length).length = bytes.length := by
    simp only [List.length_append, List.length_take, List.length_drop]; omega
  simp only [Buffer.addr, hget, lenB, read] at lb0
  have ih' :=
    ih.finals (out.drop bytes.length) laterFinals mem' hlater (by simpa [lenB] using laidRest)
  exact
    ⟨by
      rw [hrep, Bool.and_eq_true]; exact ⟨hp lb0 lenE, ih'.1⟩, by
      simp [lenB, ih'.2, List.drop_drop]⟩

private theorem cAgree (mem : Memory) (words : List Nat) (bounded : ∀ w ∈ words, w < 2 ^ 64) :
    ∀ (tys : List Ty) (k index : Nat) (classes : List ParamClass) (vals : List Val)
      (ps : List ExternParam),
      paramClasses .w64 k tys = .ok classes →
        (argsView .w64 mem classes tys vals (words.drop index)).represents = true →
        externParams .w64 tys vals = some ps → CAgree mem words index tys classes vals ps
  | [], k, index, classes, vals, ps, classesOk, view, extern => by
    simp only [paramClasses, Except.ok.injEq] at classesOk; subst classesOk
    cases vals with
    | cons => simp [argsView] at view
    | nil =>
      simp only [externParams, Option.some.injEq] at extern; subst extern
      cases hw : words.drop index with
      | cons => simp [argsView, hw] at view
      | nil =>
        refine
          ⟨fun _ _ => by simp [Convention.paramBytes, maskWords, keepWords, hw], by
            simp [paramBuffers], by
            simp [paramBuffers, SyscallBuffers.accessible, SyscallBuffers.writes], by
            simp [paramBuffers, argsView, hw], fun _ _ _ h _ => ?_⟩
        simp only [externFinals, Option.some.injEq] at h; subst h;
        simp [finalsRepresent, paramBuffers]
  | ty :: tys, k, index, classes, vals, ps, classesOk, view, extern => by
    obtain ⟨cls, clsOk, classes, restOk, rfl⟩ := by
      simpa only [paramClasses, except_bind_ok, pure, Except.pure, Except.ok.injEq] using classesOk
    cases vals with
    | nil => simp [argsView] at view
    | cons v vals =>
      simp only [argsView, Bool.and_eq_true] at view; simp only [externParams] at extern
      (split at extern <;> cases extern);
      next here later hereOk
        laterOk =>
        have ih :=
          cAgree mem words bounded tys (k + 1) (index + cls.wordCount) classes vals later restOk
            (by simpa [List.drop_drop, Nat.add_comm] using view.2) laterOk
        cases cls with
        | wide => exact (ofTy_wide clsOk).elim
        | none =>
          obtain rfl := ofTy_none clsOk; obtain rfl := externParam_unit hereOk
          simp only [ParamClass.wordCount, Nat.add_zero] at ih
          have hb := paramBuffers_none words index classes tys
          have hv :
            (argsView .w64 mem (.none :: classes) (.unit :: tys) (v :: vals)
                  (words.drop index)).spans =
              (argsView .w64 mem classes tys vals (words.drop index)).spans := by
            simp [argsView, paramView, ParamClass.wordCount]
          refine
            ⟨fun dropped hd => by
              simpa [hb, Convention.paramBytes] using ih.events dropped (by simpa [hb] using hd), by
              simpa [hb] using ih.bytesIn, by simpa [hb] using ih.access, by
              simpa [hb, hv] using ih.spans, fun out written mem' h laid => by
              simp only [externFinals] at h;
              simpa [hb, hv, finalsRepresent] using
                ih.finals out written mem' h (by simpa [hb] using laid)⟩
        | word size =>
          obtain ⟨notUnit, notRef, notSlice, sized, small⟩ := ofTy_word clsOk
          obtain ⟨bytes, enc, blen, rfl⟩ :=
            externParam_word notUnit notRef notSlice sized small hereOk
          simp only [ParamClass.wordCount] at ih view
          have hb := paramBuffers_word words index classes tys size ty notRef notSlice
          obtain ⟨w, rest, hws⟩ : ∃ w rest, words.drop index = w :: rest := by
            cases h : words.drop index with
            | nil => simp [paramView, h] at view
            | cons w rest => exact ⟨w, rest, rfl⟩
          obtain ⟨hdrop, -⟩ := drop_cons hws
          simp only [hws, List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
            paramView_word notRef notSlice mem size v w enc, beq_iff_eq] at view
          have hspans :
            (argsView .w64 mem (.word size :: classes) (ty :: tys) (v :: vals)
                  (words.drop index)).spans =
              (argsView .w64 mem classes tys vals (words.drop (index + 1))).spans := by
            simp [argsView, paramView_word notRef notSlice mem size v w enc, hws, hdrop,
              ParamClass.wordCount]
          have fresh :
            ∀ dropped : List Nat,
              (∀ x,
                  index ≤ x →
                    (x ∈ dropped ↔
                      ∃
                        b ∈
                          (paramBuffers .w64 words index (.word size :: classes)
                              (ty :: tys)).inputs,
                        b.addrArg = x)) →
                index ∉ dropped :=
            fun dropped hd mem => by
            obtain ⟨b, hbm, hbi⟩ := (hd index (Nat.le_refl _)).1 mem; rw [hb] at hbm
            have := (paramBuffers_shape words (index + 1) classes tys).2.2 b hbm; omega
          refine
            ⟨fun dropped hd => ?_, by simpa [hb] using ih.bytesIn, by simpa [hb] using ih.access, by
              simpa [hb, hspans] using ih.spans, fun out written mem' h laid => ?_⟩
          · have := ih.events dropped (fun x hx => by simpa [hb] using hd x (by omega))
            simp only [hdrop] at this;
            simp [Convention.paramBytes, maskWords, hws, keepWords, fresh dropped hd,
              view.1] at this ⊢;
            exact this
          · simp only [externFinals] at h; rw [hspans, finalsRepresent_skip notRef notSlice]
            simpa [hb] using ih.finals out written mem' h (by simpa [hb] using laid)
        | ref =>
          obtain ⟨ex, t, rfl⟩ := ofTy_ref clsOk; obtain ⟨bytes, enc, rfl⟩ := externParam_ref hereOk
          simp only [ParamClass.wordCount] at ih view
          have blen : bytes.length = t.size .w64 := (Layout.roundTrip _ _ _ _ enc).1
          have hb := paramBuffers_ref words index classes tys ex t
          obtain ⟨w, rest, hws⟩ : ∃ w rest, words.drop index = w :: rest := by
            cases h : words.drop index with
            | nil => simp [paramView, h] at view
            | cons w rest => exact ⟨w, rest, rfl⟩
          obtain ⟨hdrop, hget⟩ := drop_cons hws
          simp only [hws, List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
            paramView, enc, Bool.and_eq_true, decide_eq_true_eq] at view
          have held2 :
            mem.readBytes w bytes.length = bytes ∧
              (if ex = true then mem.writable w bytes.length else mem.readable w bytes.length) =
                true := by
            simpa [holdsBytes] using view.1.1
          have spansEq :
            (argsView .w64 mem (.ref :: classes) (.ref ex t :: tys) (v :: vals)
                  (words.drop index)).spans =
              ⟨w, bytes.length, ex⟩ ::
                (argsView .w64 mem classes tys vals (words.drop (index + 1))).spans := by
            simp [argsView, paramView, hws, hdrop, enc, ParamClass.wordCount]
          obtain ⟨out, -, -⟩ := paramBuffers_shape words (index + 1) classes tys
          obtain ⟨hBytes, hAcc, hSpans⟩ :=
            cAgree_buf_tail ih hb out hget blen.symm held2.1 held2.2 spansEq
          refine ⟨fun dropped hd => ?_, hBytes, hAcc, hSpans, fun out written mem' h laid => ?_⟩
          · have inD : index ∈ dropped :=
              (hd index (Nat.le_refl _)).2 ⟨⟨index, t.size .w64⟩, by simp [hb], rfl⟩
            have :=
              ih.events dropped
                (cAgree_hd (Nat.le_refl 1)
                  (by
                    simp only [hb] at hd; exact hd))
            rw [hdrop] at this; simp [paramBytes_ref, maskWords, hws, keepWords, inD, this]
          · rw [spansEq]; simp only [hb] at laid ⊢
            cases ex
            · simp only [externFinals, Bool.false_eq_true, ↓reduceIte] at h laid ⊢;
              simpa [finalsRepresent] using ih.finals out written mem' h laid
            · simp only [externFinals, ↓reduceIte] at h laid
              split at h
              · rename_i final later' finalOk laterOk'; cases h
                exact
                  cAgree_finals_ex ih laterOk' hget blen.symm held2.1 laid
                    (by
                      simp only [finalsRepresent, ↓reduceIte]; rfl)
                    fun hmem hlen => by
                    simp only [ofBytes_encode finalOk, hmem, hlen, beq_self_eq_true]
              · cases h
        | slice =>
          obtain ⟨ex, elem, rfl⟩ := ofTy_slice clsOk;
          obtain ⟨elems, bytes, rfl, enc, rfl⟩ := externParam_slice hereOk
          simp only [ParamClass.wordCount] at ih view
          have blen : bytes.length = elems.length * elem.size .w64 :=
            (Layout.roundTrip _ _ _ _ enc).1
          have hb := paramBuffers_slice words index classes tys ex elem
          obtain ⟨a, l, rest, hws⟩ : ∃ a l rest, words.drop index = a :: l :: rest := by
            cases h : words.drop index with
            | nil => simp [paramView, h] at view
            | cons a r =>
              cases r with
              | nil => simp [paramView, h] at view
              | cons l rest => exact ⟨a, l, rest, rfl⟩
          obtain ⟨hdrop1, hget⟩ := drop_cons hws; obtain ⟨hdrop, hget1⟩ := drop_cons hdrop1
          have lMem : l ∈ words :=
            List.mem_of_mem_drop
              (by
                rw [hws]; simp)
          simp only [hws, List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
            paramView, enc, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at view
          obtain ⟨⟨⟨lenEq, held⟩, -⟩, -⟩ := view
          have held2 :
            mem.readBytes a bytes.length = bytes ∧
              (if ex = true then mem.writable a bytes.length else mem.readable a bytes.length) =
                true := by
            simpa [holdsBytes] using held
          have spansEq :
            (argsView .w64 mem (.slice :: classes) (.slice ex elem :: tys) (.agg elems :: vals)
                  (words.drop index)).spans =
              ⟨a, bytes.length, ex⟩ ::
                (argsView .w64 mem classes tys vals (words.drop (index + 2))).spans := by
            simp [argsView, paramView, hws, hdrop, enc, ParamClass.wordCount]
          have lenB : l * elem.size .w64 = bytes.length := by rw [blen, lenEq]
          obtain ⟨out, -, ge⟩ := paramBuffers_shape words (index + 2) classes tys;
          simp only [hget1] at hb
          obtain ⟨hBytes, hAcc, hSpans⟩ :=
            cAgree_buf_tail ih hb out hget lenB held2.1 held2.2 spansEq
          refine ⟨fun dropped hd => ?_, hBytes, hAcc, hSpans, fun out written mem' h laid => ?_⟩
          · have inD : index ∈ dropped :=
              (hd index (Nat.le_refl _)).2 ⟨⟨index, l * elem.size .w64⟩, by simp [hb], rfl⟩
            have notD : index + 1 ∉ dropped := fun mem => by
              obtain ⟨b, hbm, hbi⟩ := (hd (index + 1) (by omega)).1 mem;
              simp only [hb, List.mem_cons] at hbm
              rcases hbm with rfl | hbm
              · dsimp only at hbi; omega
              · exact absurd (ge b hbm) (by omega)
            have :=
              ih.events dropped
                (cAgree_hd (by omega)
                  (by
                    simp only [hb] at hd; exact hd));
            rw [hdrop] at this
            have lt : elems.length < 2 ^ 64 := lenEq ▸ bounded l lMem
            simp [paramBytes_slice, maskWords, hws, keepWords, inD, notD, this, Nat.mod_eq_of_lt lt,
              lenEq]
          · rw [spansEq]; simp only [hb] at laid ⊢
            cases ex
            · simp only [externFinals, Bool.false_eq_true, ↓reduceIte] at h laid ⊢;
              simpa [finalsRepresent] using ih.finals out written mem' h laid
            · simp only [externFinals, ↓reduceIte] at h laid
              split at h
              · rename_i final later' finalOk laterOk'; cases h
                have encF := ofBytes_encode finalOk
                obtain ⟨fe, rfl, feLen⟩ : ∃ fe, final = .agg fe ∧ fe.length = elems.length := by
                  cases final <;> simp_all [Ty.encode]
                exact
                  cAgree_finals_ex ih laterOk' hget lenB held2.1 laid
                    (by
                      simp only [finalsRepresent, ↓reduceIte]; rfl)
                    fun hmem hlen => by simp only [feLen, encF, hmem, hlen, beq_self_eq_true]
              · cases h

/-! ## The result -/

/-- A result of class `none` takes no bytes. -/
private theorem resultClass_none {ty : Ty} (h : ResultClass.ofTy .w64 ty = .ok .none) :
    ty.size .w64 = 0 := by
  rcases (ofTy_ok h).2 with ⟨-, sz⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ <;>
    first
    | cases c
    | exact sz

/-- A result of class `words count bytes` has that many bytes, which fit in `count` words. -/
private theorem resultClass_words {ty : Ty} {count bytes : Nat}
    (h : ResultClass.ofTy .w64 ty = .ok (.words count bytes)) :
    ty.size .w64 = bytes ∧
      0 < bytes ∧ (count = 1 ∧ bytes ≤ 8 ∨ count = 2 ∧ 8 < bytes ∧ bytes ≤ 16) := by
  rcases (ofTy_ok h).2 with ⟨c, _⟩ | ⟨c, pos, le⟩ | ⟨c, gt, le⟩ | ⟨c, _⟩
  · cases c
  · cases c; exact ⟨rfl, pos, .inl ⟨rfl, le⟩⟩
  · cases c; exact ⟨rfl, by omega, .inr ⟨rfl, gt, le⟩⟩
  · cases c

/-- A result of class `hidden bytes` has more than two words of bytes. -/
private theorem resultClass_hidden {ty : Ty} {bytes : Nat}
    (h : ResultClass.ofTy .w64 ty = .ok (.hidden bytes)) : ty.size .w64 = bytes ∧ 16 < bytes := by
  rcases (ofTy_ok h).2 with ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, gt⟩ <;> cases c
  exact
    ⟨rfl, by
      simp only [show 2 * Width.w64.bytes = 16 from rfl] at gt; exact gt⟩

private theorem mod_mod_lt_64 (x : Nat) {k : Nat} (hk : k ≤ 8) :
    x % 2 ^ 64 % 2 ^ (8 * k) % 2 ^ 64 = x % 2 ^ (8 * k) := by
  have h1 : x % 2 ^ 64 % 2 ^ (8 * k) = x % 2 ^ (8 * k) :=
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega))
  have h2 : x % 2 ^ (8 * k) < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.pow_pos (by omega)))
      (Nat.pow_le_pow_right (by omega) (by omega))
  rw [h1, Nat.mod_eq_of_lt h2]

/-- The result words of a value of at most eight bytes. -/
private theorem resultWords_one (n size : Nat) (h : size ≤ 8) :
    resultWords .w64 (Memory.natBytes n size) 1 = [n % 256 ^ size] := by
  simp only [resultWords, show Width.w64.bytes = 8 from rfl, List.range_one, List.map_cons,
    List.map_nil, Nat.mul_zero, Layout.window, List.drop_zero]
  rw [List.take_of_length_le (by simpa using h), Layout.bytesToNat_natBytes]

/-- The result words of a value of more than eight and at most sixteen bytes. -/
private theorem resultWords_two (n s : Nat) (h : s ≤ 8) :
    resultWords .w64 (Memory.natBytes n (8 + s)) 2 = [n % 256 ^ 8, n / 256 ^ 8 % 256 ^ s] := by
  have l8 : (Memory.natBytes n 8).length = 8 := Memory.natBytes_length _ _
  have lS : (Memory.natBytes (n / 256 ^ 8) s).length ≤ 8 := by simpa using h
  have e0 :
    Layout.window (Memory.natBytes n 8 ++ Memory.natBytes (n / 256 ^ 8) s) 0 8 =
      Memory.natBytes n 8 := by
    simp only [Layout.window, List.drop_zero];
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have e1 :
    Layout.window (Memory.natBytes n 8 ++ Memory.natBytes (n / 256 ^ 8) s) 8 8 =
      Memory.natBytes (n / 256 ^ 8) s := by
    simp only [Layout.window]; rw [List.drop_left' l8, List.take_of_length_le (by omega)]
  have two : List.range 2 = [0, 1] := rfl
  simp only [resultWords, show Width.w64.bytes = 8 from rfl, two, List.map_cons, List.map_nil,
    natBytes_add, Nat.mul_zero, Nat.mul_one, e0, e1, Layout.bytesToNat_natBytes]

/-- A result of one or two words, which a C function returns in the result registers with
whatever it leaves above the result's bytes, is read from them as the result's encoding. -/
private theorem result_words {sig : Sig} {v : Val} {n count bytes : Nat} {words : List Nat} {mem : Memory}
    (cls : ResultClass.ofTy .w64 sig.result = .ok (.words count bytes))
    (enc : sig.result.encode .w64 v = some (Memory.natBytes n bytes)) :
    resultRepresents .w64 (.words count bytes) sig.result v words
        ((cutResults .w64 sig
              (if count = 2 then [BitVec.ofNat 64 n, BitVec.ofNat 64 (n / 2 ^ 64)]
              else [BitVec.ofNat 64 n].take count)).map
          (·.toNat))
        mem =
      true := by
  have h64 : Width.w64.bits = 64 := rfl
  have hb : Width.w64.bytes = 8 := rfl
  obtain ⟨hsize, pos, hc⟩ := resultClass_words cls
  simp only [resultRepresents, enc, beq_iff_eq]
  rcases hc with ⟨rfl, small⟩ | ⟨rfl, big, le⟩
  · by_cases w32 : sig.result = .scalar .i32 ∨ sig.result = .scalar .u32
    · have hsz : bytes = 4 := by
        rcases w32 with h | h <;> rw [h] at hsize <;>
          simpa [Ty.size, Ty.shape, Scalar.bytes] using hsize.symm
      subst hsz; have lt32 : n % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
      have lt64 : Scalar.word .w64 .i32 (n % 2 ^ 32) < 2 ^ 64 := by
        simp only [Scalar.word, h64]; split <;> omega
      simp only [resultWordsFor, h64, w32, true_and, ↓reduceIte, Layout.bytesToNat_natBytes,
        show (256 : Nat) ^ 4 = 2 ^ 32 by decide, cutResults, hb, hsize, show (1 : Nat) ≠ 2 by omega,
        List.take_succ_cons, List.take_zero, List.mapIdx_cons, List.mapIdx_nil, List.map_cons,
        List.map_nil, BitVec.toNat_ofNat, Nat.mul_zero, Nat.sub_zero, show min 8 4 = 4 by decide,
        Nat.mod_mod_of_dvd _ (by decide : 2 ^ 32 ∣ 2 ^ 64), Nat.mod_eq_of_lt lt64]
    · simp only [resultWordsFor, h64, w32, and_false, ↓reduceIte, resultWords_one n bytes small,
        cutResults, hb, hsize, List.take_succ_cons, List.take_zero, List.mapIdx_cons,
        List.mapIdx_nil, List.map_cons, List.map_nil, BitVec.toNat_ofNat, Nat.mul_zero,
        Nat.sub_zero, show (1 : Nat) ≠ 2 by omega, ↓reduceIte, List.cons.injEq, and_true,
        show min 8 bytes = bytes by omega, Nat.pow_mul]
      simpa [Nat.pow_mul] using mod_mod_lt_64 n small
  · obtain ⟨s, rfl⟩ : ∃ s, bytes = 8 + s := ⟨bytes - 8, by omega⟩
    have nw32 : ¬(sig.result = .scalar .i32 ∨ sig.result = .scalar .u32) := by
      rintro (h | h) <;> rw [h] at hsize <;> simp [Ty.size, Ty.shape, Scalar.bytes] at hsize <;>
        omega
    simp only [resultWordsFor, h64, show (2 : Nat) ≠ 1 by omega, ↓reduceIte,
      resultWords_two n s (by omega), cutResults, hb, hsize, nw32, and_false, List.mapIdx_cons,
      List.mapIdx_nil, List.map_cons, List.map_nil, BitVec.toNat_ofNat, Nat.mul_zero, Nat.sub_zero,
      List.cons.injEq, and_true, show 8 + s - 8 * (0 + 1) = s by omega,
      show min 8 (8 + s) = 8 by omega, show min 8 s = s by omega,
      show (256 : Nat) ^ 8 = 2 ^ 64 by decide,
      show (256 : Nat) ^ s = 2 ^ (8 * s) by rw [Nat.pow_mul]]
    exact ⟨by simp, mod_mod_lt_64 (n / 2 ^ 64) (by omega)⟩

/-! ## The call -/

/-- The result of an extern call whose result has at most two words is the encoding of the low
bytes of the answer's word. -/
private theorem externResult_encode {ty : Ty} {answer : ExternAnswer} {rest : List UInt8} {result : Val}
    (small : ty.size .w64 ≤ 16) (h : externResult .w64 ty answer rest = some result) :
    ty.encode .w64 result = some (Memory.natBytes answer.result (ty.size .w64)) := by
  simp only [externResult, small, show 2 * Width.w64.bytes = 16 from rfl, ↓reduceIte] at h
  exact ofBytes_encode h

/-- The answer's bytes written over buffers that are the exclusive spans of an accepted list are
laid over each buffer in order, and no byte outside the exclusive spans changes. -/
private theorem writes_facts (words : List Nat) (mem : Memory) (writes : List Buffer) (spans : List Span)
    (out : List UInt8) (hW : writes.map (·.span words) = spans.filter (·.exclusive))
    (apart : exclusiveApart spans = true) :
    Laid (mem.writeBuffers words writes out) mem words writes out ∧
      ∀ a,
        (∀ span ∈ spans, span.exclusive = true → span.contains a = false) →
          (mem.writeBuffers words writes out).bytes a = mem.bytes a := by
  refine ⟨laid_writeBuffers words writes out mem ?_, fun a outside => ?_⟩
  · have := exclusiveApart_pairwise apart
    rw [← hW, List.pairwise_map] at this
    exact this
  · refine writeBuffers_bytes words a writes out mem fun buf m => ?_
    have : buf.span words ∈ spans.filter (·.exclusive) := by
      rw [← hW]; exact List.mem_map_of_mem m
    obtain ⟨inSpans, ex⟩ := List.mem_filter.1 this
    exact outside _ inSpans ex

private theorem cCallMeaning_eq (oracle : Oracle) {addr : Nat} {sym : String} {sig : Sig}
    {conv : Convention} {world : World} {words : List Nat} {mem : Memory} {ps : List ExternParam}
    {outc : ExternOutcome} {writes : List Buffer}
    (hwords : (words.map (BitVec.ofNat 64)).map (·.toNat) = words)
    (hlen : words.length = conv.argWords)
    (hacc : (cBuffers .w64 sig conv words).accessible words mem = true)
    (hevt :
      keepWords (cBuffers .w64 sig conv words).addrArgs 0 (maskWords (conv.argBytes .w64) words) =
        ps.flatMap (·.words))
    (hbytes :
      (cBuffers .w64 sig conv words).inputs.flatMap
          (fun buf => mem.readBytes (buf.addr words) buf.len) =
        ps.flatMap (·.bytes))
    (hwrites : (cBuffers .w64 sig conv words).writes = writes)
    (hout :
      World.callExtern oracle world ⟨.cfn sym, ps.flatMap (·.words), ps.flatMap (·.bytes)⟩ = outc) :
    cCallMeaning oracle
        { addr, symbol := sym, arity := conv.argWords, buffers := cBuffers .w64 sig conv,
          resultWords := conv.resultWords, argBytes := conv.argBytes .w64,
          hiddenResult := conv.result.isHidden }
        world (words.map (BitVec.ofNat 64)) mem =
      some
        {
          results :=
            cResults
              { addr, symbol := sym, arity := conv.argWords, buffers := cBuffers .w64 sig conv,
                resultWords := conv.resultWords, argBytes := conv.argBytes .w64,
                hiddenResult := conv.result.isHidden }
              words outc.answer.result,
          mem := mem.writeBuffers words writes outc.answer.bytesOut, world := outc.world } := by
  unfold cCallMeaning
  simp only [hwords, List.length_map, hlen, hacc, and_self, ↓reduceIte, hevt, hbytes, hout, hwrites]

/-- **A machine's call of the C entry that `CEntry.ofSig` makes from a signature realises Core's
extern call of the function.** Both answer from the oracle, and the machine's outcome, with its
result words cut to the bytes of the result, represents Core's. -/
public theorem cCallMeaning_realises (oracle : Oracle) {addr : Nat} {sym : String} {sig : Sig}
    {entry : CEntry} (made : CEntry.ofSig addr sym sig = .ok entry) (core : Env)
    (free : Nat → Bool) :
    RealisesC .w64 free sig
      (({ width := .w64, env := core, oracle } : Ctx).callExtern (.cfn sym) sig)
      fun world words mem out =>
      cCallMeaning oracle entry world (words.map (BitVec.ofNat 64)) mem = some out := by
  intro conv convOk vals world r words mem bounded represents freeOk called
  simp only [CEntry.ofSig, convOk, except_bind_ok, pure, Except.pure, Except.ok.injEq] at made
  obtain ⟨_, rfl, rfl⟩ := made; obtain ⟨paramsOk, resultOk⟩ := ofSig_parts convOk
  simp only [Ctx.callExtern, Bool.true_or, ↓reduceIte, Bool.not_true, Bool.and_false,
    Bool.false_eq_true] at called
  (split at called <;> try cases called);
  next ps
    hps =>
    generalize hout :
      World.callExtern oracle world ⟨.cfn sym, ps.flatMap (·.words), ps.flatMap (·.bytes)⟩ =
      outc at called
    (split at called <;> try cases called);
    next written hwr =>
      (split at called <;> try cases called);
      next result hres =>
        simp only [callView, Bool.and_eq_true, beq_iff_eq] at represents
        obtain ⟨⟨⟨lenOk, argsRep⟩, hiddenOk⟩, apartOk⟩ := represents
        have bounded' : ∀ w ∈ words, w < 2 ^ 64 := bounded
        have argNats : (words.map (BitVec.ofNat 64)).map (·.toNat) = words :=
          List.ext_getElem (by simp) fun _ _ _ => by
            simp [Nat.mod_eq_of_lt (bounded' _ (List.getElem_mem _))]
        by_cases nh : ∀ b, conv.result ≠ .hidden b
        · obtain ⟨pw, hs, hbuf, noHidden⟩ :
            paramWords conv words = words ∧
              hiddenSpan conv words = none ∧
              cBuffers .w64 sig conv words = paramBuffers .w64 words 0 conv.params sig.params ∧
              conv.result.isHidden = false :=
            by
            cases hr : conv.result with
            | hidden b => exact absurd hr (nh b)
            | none
            | words _ _ => simp [paramWords, hiddenSpan, cBuffers, hr, ResultClass.isHidden]
          rw [pw] at argsRep; simp only [pw, hs, Option.toList_none, List.append_nil] at apartOk
          have cA :=
            cAgree mem words bounded' sig.params 0 0 conv.params vals ps paramsOk
              (by simpa using argsRep) hps
          have wf :=
            writes_facts words mem (paramBuffers .w64 words 0 conv.params sig.params).outputs
              (argsView .w64 mem conv.params sig.params vals words).spans outc.answer.bytesOut
              (by simpa using cA.spans) apartOk
          have events :
            keepWords (cBuffers .w64 sig conv words).addrArgs 0
                (maskWords (conv.argBytes .w64) words) =
              ps.flatMap (·.words) := by
            have := cA.events _ fun x _ => paramBuffers_addrArgs words 0 conv.params sig.params x
            simpa [hbuf, Convention.argBytes, nh] using this
          have writesEq :
            (cBuffers .w64 sig conv words).writes =
              (paramBuffers .w64 words 0 conv.params sig.params).outputs := by
            rw [hbuf];
            simp [SyscallBuffers.writes, (paramBuffers_shape words 0 conv.params sig.params).1]
          have meaning :=
            cCallMeaning_eq oracle (addr := addr) (sym := sym) (sig := sig) argNats lenOk
              (by
                rw [hbuf]; exact cA.access)
              events
              (by
                rw [hbuf]; exact cA.bytesIn)
              writesEq hout
          have spansEq :
            (callView .w64 sig conv vals words mem).spans =
              (argsView .w64 mem conv.params sig.params vals words).spans := by
            simp [callView, pw, hs]
          refine
            ⟨_, ⟨_, meaning, rfl⟩, rfl, ?_, ?_, Memory.writeBuffers_regions _ _ _ _,
              fun a _ outside => wf.2 a (by simpa [spansEq] using outside)⟩
          · dsimp only
            cases hr : conv.result with
            | hidden b => exact absurd hr (nh b)
            | none =>
              have sz := resultClass_none (hr ▸ resultOk);
              have enc := externResult_encode (by omega) hres
              simp only [sz, Memory.natBytes, List.range_zero, List.map_nil] at enc
              simp [resultRepresents, cResults, ResultClass.isHidden, Convention.resultWords,
                ResultClass.wordCount, hr, cutResults, enc]
            | words count
              b =>
              have cls : ResultClass.ofTy .w64 sig.result = .ok (.words count b) := hr ▸ resultOk
              obtain ⟨sz, -, bnd⟩ := resultClass_words cls;
              have enc := externResult_encode (by omega) hres; rw [sz] at enc
              simpa [cResults, ResultClass.isHidden, Convention.resultWords, ResultClass.wordCount,
                hr] using
                result_words (words := words) (mem :=
                  mem.writeBuffers words (paramBuffers .w64 words 0 conv.params sig.params).outputs
                    outc.answer.bytesOut)
                  cls enc
          · simp only [spansEq];
            exact (cA.finals outc.answer.bytesOut written _ hwr (by simpa using wf.1)).1
        · obtain ⟨b, hr⟩ : ∃ b, conv.result = .hidden b :=
            Classical.byContradiction fun h => nh fun b hb => h ⟨b, hb⟩
          have cls : ResultClass.ofTy .w64 sig.result = .ok (.hidden b) := hr ▸ resultOk
          obtain ⟨sz, big⟩ := resultClass_hidden cls
          obtain ⟨h0, ws, rfl⟩ : ∃ h0 ws, words = h0 :: ws := by
            cases words with
            | nil =>
              simp only [Convention.argWords, hr, List.length_nil] at lenOk; omega
            | cons h0 ws => exact ⟨h0, ws, rfl⟩
          have pw : paramWords conv (h0 :: ws) = ws := by simp [paramWords, hr]
          have hs : hiddenSpan conv (h0 :: ws) = some ⟨h0, b, true⟩ := by simp [hiddenSpan, hr]
          have hbuf :
            cBuffers .w64 sig conv (h0 :: ws) =
              { paramBuffers .w64 (h0 :: ws) 1 conv.params sig.params with
                outputs :=
                  (paramBuffers .w64 (h0 :: ws) 1 conv.params sig.params).outputs ++
                    [⟨0, b⟩] } := by
            simp [cBuffers, hr]
          rw [pw] at argsRep;
          simp only [pw, hs, Option.toList_some, Bool.and_eq_true,
            decide_eq_true_eq] at apartOk hiddenOk
          have cA :=
            cAgree mem (h0 :: ws) bounded' sig.params 0 1 conv.params vals ps paramsOk
              (by simpa using argsRep) hps
          have shape := paramBuffers_shape (h0 :: ws) 1 conv.params sig.params
          have wf :=
            writes_facts (h0 :: ws) mem
              ((paramBuffers .w64 (h0 :: ws) 1 conv.params sig.params).outputs ++ [⟨0, b⟩])
              ((argsView .w64 mem conv.params sig.params vals ws).spans ++ [⟨h0, b, true⟩])
              outc.answer.bytesOut
              (by
                simp only [List.map_append, List.filter_append, List.map_cons, List.map_nil,
                  List.filter_cons, List.filter_nil, ↓reduceIte]
                simpa [Buffer.span, Buffer.addr] using cA.spans)
              apartOk
          have hd :
            ∀ x,
              1 ≤ x →
                (x ∈ (cBuffers .w64 sig conv (h0 :: ws)).addrArgs ↔
                  ∃ b' ∈ (paramBuffers .w64 (h0 :: ws) 1 conv.params sig.params).inputs,
                    b'.addrArg = x) :=
            fun x hx => by
            simp only [hbuf, SyscallBuffers.addrArgs, SyscallBuffers.writes, shape.1,
              Option.toList_none, List.nil_append, List.mem_append, List.map_append, List.mem_map,
              List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
            exact
              ⟨by
                rintro (h | ⟨a, m, rfl⟩ | rfl) <;>
                  first
                  | exact h
                  | exact ⟨a, shape.2.1 a m, rfl⟩
                  | omega,
                Or.inl⟩
          have zeroD : 0 ∈ (cBuffers .w64 sig conv (h0 :: ws)).addrArgs := by
            rw [hbuf];
            simp only [SyscallBuffers.addrArgs, SyscallBuffers.writes, shape.1, Option.toList_none,
              List.nil_append, List.mem_append, List.map_append, List.mem_map, List.map_cons,
              List.map_nil, List.mem_cons, List.not_mem_nil, or_false, or_true]
          have events :
            keepWords (cBuffers .w64 sig conv (h0 :: ws)).addrArgs 0
                (maskWords (conv.argBytes .w64) (h0 :: ws)) =
              ps.flatMap (·.words) := by
            simpa [Convention.argBytes, hr, maskWords, keepWords, zeroD] using cA.events _ hd
          have access : (cBuffers .w64 sig conv (h0 :: ws)).accessible (h0 :: ws) mem = true := by
            have iha := cA.access
            simp only [SyscallBuffers.accessible, SyscallBuffers.writes, shape.1,
              Option.toList_none, List.nil_append, Bool.and_eq_true] at iha
            simp only [hbuf, SyscallBuffers.accessible, SyscallBuffers.writes, shape.1,
              Option.toList_none, List.nil_append, Bool.and_eq_true, List.all_append, List.all_cons,
              List.all_nil, Bool.and_true]
            exact ⟨iha.1, iha.2, hiddenOk.1⟩
          have writesEq :
            (cBuffers .w64 sig conv (h0 :: ws)).writes =
              (paramBuffers .w64 (h0 :: ws) 1 conv.params sig.params).outputs ++ [⟨0, b⟩] := by
            rw [hbuf];
            simp only [SyscallBuffers.writes, shape.1, Option.toList_none, List.nil_append]
          have meaning :=
            cCallMeaning_eq oracle (addr := addr) (sym := sym) (sig := sig) argNats lenOk access
              events
              (by
                rw [hbuf]; exact cA.bytesIn)
              writesEq hout
          have spansEq :
            (callView .w64 sig conv vals (h0 :: ws) mem).spans =
              (argsView .w64 mem conv.params sig.params vals ws).spans ++ [⟨h0, b, true⟩] := by
            simp only [callView, pw, hs, Option.toList_some]
          refine
            ⟨_, ⟨_, meaning, rfl⟩, rfl, ?_, ?_, Memory.writeBuffers_regions _ _ _ _,
              fun a _ outside => wf.2 a (by simpa only [spansEq] using outside)⟩
          · dsimp only
            have hbig : ¬sig.result.size .w64 ≤ 2 * Width.w64.bytes := by
              rw [sz]; simp [Width.bytes]; omega
            simp only [externResult, hbig, ↓reduceIte] at hres
            have enc := ofBytes_encode hres
            have len : (written.rest.take (sig.result.size .w64)).length = b :=
              (Layout.roundTrip _ _ _ _ enc).1.trans sz
            have fin := (cA.finals outc.answer.bytesOut written _ hwr (Laid.append_left wf.1)).2
            have lh := (Laid.append_right wf.1).1
            simp only [Buffer.addr, ← fin] at lh; rw [sz] at enc len
            rw [len,
              List.drop_eq_nil_of_le
                (by
                  rw [readBytes_length]; exact Nat.le_refl _)] at lh
            have nw32 : ¬(sig.result = .scalar .i32 ∨ sig.result = .scalar .u32) := by
              rintro (h | h) <;> rw [h] at hbig <;>
                simp [Ty.size, Ty.shape, Scalar.bytes, Width.bytes] at hbig
            simp only [resultRepresents, hr, enc, Bool.and_eq_true, beq_iff_eq, len]
            refine ⟨?_, by simpa using lh⟩
            simp [cResults, ResultClass.isHidden, Convention.resultWords, ResultClass.wordCount, hr,
              cutResults, nw32, Nat.mod_eq_of_lt (bounded' h0 (List.mem_cons_self ..)), sz,
              show min 8 b = 8 by omega, show 8 * 8 = 64 from rfl]
          · rw [spansEq]
            simpa only [Buffer.span, Buffer.addr, List.drop_succ_cons, List.drop_zero] using
              finalsRepresent_append _ _ _ _ _
                (cA.finals outc.answer.bytesOut written _ hwr (Laid.append_left wf.1)).1

end Millipede.Lower.Sim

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

@[expose] public section

namespace Millipede.Lower.Sim

open Millipede.Core

/-! ## Writing the answer over the buffers -/

/-- The span of a buffer that a call writes, given the call's argument words. -/
def _root_.Millipede.Buffer.span (buf : Buffer) (words : List Nat) : Span := ⟨buf.addr words, buf.len, true⟩

/-- Memory `mem'` holds, over each buffer in order, the answer's bytes taken in turn laid over the
bytes `mem` held there. -/
def Laid (mem' mem : Memory) (words : List Nat) : List Buffer → List UInt8 → Prop
  | [], _ => True
  | buf :: bufs, out =>
    mem'.readBytes (buf.addr words) buf.len = out.take buf.len ++
      (mem.readBytes (buf.addr words) buf.len).drop (out.take buf.len).length ∧
    Laid mem' mem words bufs (out.drop buf.len)

/-- The start of a list of laid buffers is laid. -/
theorem Laid.append_left {mem' mem : Memory} {words : List Nat} :
    ∀ {bufs bufs' : List Buffer} {out : List UInt8}, Laid mem' mem words (bufs ++ bufs') out →
      Laid mem' mem words bufs out
  | [], _, _, _ => trivial
  | buf :: bufs, _, _, h => ⟨h.1, Laid.append_left h.2⟩

/-- The end of a list of laid buffers is laid over the rest of the answer. -/
theorem Laid.append_right {mem' mem : Memory} {words : List Nat} :
    ∀ {bufs bufs' : List Buffer} {out : List UInt8}, Laid mem' mem words (bufs ++ bufs') out →
      Laid mem' mem words bufs' (out.drop (bufs.map (·.len)).sum)
  | [], _, out, h => by simpa using h
  | buf :: bufs, _, out, h => by
    have := Laid.append_right h.2
    simpa [List.drop_drop, Nat.add_comm] using this

/-- Buffers laid over memory that agrees with another on them are laid over the other. -/
theorem Laid.congr {mem' mem mem₁ : Memory} {words : List Nat} :
    ∀ {bufs : List Buffer} {out : List UInt8},
      (∀ buf ∈ bufs, mem₁.readBytes (buf.addr words) buf.len = mem.readBytes (buf.addr words) buf.len) →
      Laid mem' mem₁ words bufs out → Laid mem' mem words bufs out
  | [], _, _, _ => trivial
  | buf :: bufs, out, same, h => by
    refine ⟨?_, Laid.congr (fun b m => same b (List.mem_cons_of_mem _ m)) h.2⟩
    rw [h.1, same buf (List.mem_cons_self ..)]

/-- The exclusive spans of a list that `exclusiveApart` accepts are pairwise disjoint. -/
theorem _root_.Millipede.Lower.exclusiveApart_pairwise {spans : List Span}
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
theorem readBytes_writeBytes_disjoint (mem : Memory) (addr count at_ n : Nat) (data : List UInt8)
    (le : data.length ≤ n) (apart : (Span.disjoint ⟨addr, count, true⟩ ⟨at_, n, true⟩) = true) :
    (mem.writeBytes at_ data).readBytes addr count = mem.readBytes addr count := by
  simp only [Span.disjoint, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at apart
  rcases apart with ((c | c) | c) | c
  · subst c; rfl
  · subst c
    have : data = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    simp only [Memory.readBytes, Memory.writeBytes, List.length_nil]
    exact List.map_congr_left fun i mem => by simp only [show ¬(at_ ≤ addr + i ∧ addr + i < at_ + 0)
      by omega, ↓reduceIte]
  · exact readBytes_writeBytes_apart mem data (Or.inl c)
  · exact readBytes_writeBytes_apart mem data (Or.inr (by omega))

/-- Writing the answer over buffers that are apart from a span leaves its bytes as they were. -/
theorem readBytes_writeBuffers_apart (words : List Nat) (addr count : Nat) :
    ∀ (bufs : List Buffer) (out : List UInt8) (mem : Memory),
      (∀ buf ∈ bufs, (Span.disjoint ⟨addr, count, true⟩ (buf.span words)) = true) →
      (mem.writeBuffers words bufs out).readBytes addr count = mem.readBytes addr count
  | [], _, _, _ => rfl
  | buf :: bufs, out, mem, apart => by
    simp only [Memory.writeBuffers]
    rw [readBytes_writeBuffers_apart words addr count bufs _ _
      fun b m => apart b (List.mem_cons_of_mem _ m)]
    exact readBytes_writeBytes_disjoint mem addr count _ buf.len _ (by rw [List.length_take]; omega)
      (apart buf (List.mem_cons_self ..))

/-- Writing the answer over buffers changes no byte outside them. -/
theorem writeBuffers_bytes (words : List Nat) (a : Nat) :
    ∀ (bufs : List Buffer) (out : List UInt8) (mem : Memory),
      (∀ buf ∈ bufs, (buf.span words).contains a = false) →
      (mem.writeBuffers words bufs out).bytes a = mem.bytes a
  | [], _, _, _ => rfl
  | buf :: bufs, out, mem, outside => by
    simp only [Memory.writeBuffers]
    rw [writeBuffers_bytes words a bufs _ _ fun b m => outside b (List.mem_cons_of_mem _ m)]
    have := outside buf (List.mem_cons_self ..)
    have this : ¬(buf.addr words ≤ a ∧ a < buf.addr words + buf.len) := fun ⟨h1, h2⟩ => by
      simp [Buffer.span, Span.contains, h1, h2] at this
    simp only [Memory.writeBytes, List.length_take]
    split
    · omega
    · rfl

/-- Writing the answer over buffers that are apart lays it over each in turn. -/
theorem laid_writeBuffers (words : List Nat) :
    ∀ (bufs : List Buffer) (out : List UInt8) (mem : Memory),
      bufs.Pairwise (fun b c => (b.span words).disjoint (c.span words) = true) →
      Laid (mem.writeBuffers words bufs out) mem words bufs out
  | [], _, _, _ => trivial
  | buf :: bufs, out, mem, apart => by
    rw [List.pairwise_cons] at apart
    simp only [Memory.writeBuffers]
    refine ⟨?_, Laid.congr (fun b m => ?_) (laid_writeBuffers words bufs _ _ apart.2)⟩
    · rw [readBytes_writeBuffers_apart words _ _ bufs _ _ fun b m => by
        exact apart.1 b m]
      exact readBytes_writeBytes_prefix _ _ _ _ (by rw [List.length_take]; omega)
    · exact readBytes_writeBytes_disjoint mem _ _ _ buf.len _ (by rw [List.length_take]; omega)
        (by rw [Span.disjoint_comm]; exact apart.1 b m)

/-! ## The parameters one at a time -/

section Buffers

variable (words : List Nat) (index : Nat) (classes : List ParamClass) (tys : List Ty)

theorem paramBuffers_none :
    paramBuffers .w64 words index (.none :: classes) (.unit :: tys) =
      paramBuffers .w64 words index classes tys := by
  simp [paramBuffers, ParamClass.wordCount]

theorem paramBuffers_word (size : Nat) (ty : Ty) (noRef : ∀ ex t, ty ≠ .ref ex t)
    (noSlice : ∀ ex t, ty ≠ .slice ex t) :
    paramBuffers .w64 words index (.word size :: classes) (ty :: tys) =
      paramBuffers .w64 words (index + 1) classes tys := by
  cases ty <;> simp_all [paramBuffers, ParamClass.wordCount]

theorem paramBuffers_ref (ex : Bool) (target : Ty) :
    paramBuffers .w64 words index (.ref :: classes) (.ref ex target :: tys) =
      let later := paramBuffers .w64 words (index + 1) classes tys
      { later with inputs := ⟨index, target.size .w64⟩ :: later.inputs,
                   outputs := if ex then ⟨index, target.size .w64⟩ :: later.outputs
                     else later.outputs } := by
  simp [paramBuffers, ParamClass.wordCount]

theorem paramBuffers_slice (ex : Bool) (elem : Ty) :
    paramBuffers .w64 words index (.slice :: classes) (.slice ex elem :: tys) =
      let later := paramBuffers .w64 words (index + 2) classes tys
      { later with inputs := ⟨index, words.getD (index + 1) 0 * elem.size .w64⟩ :: later.inputs,
                   outputs := if ex then ⟨index, words.getD (index + 1) 0 * elem.size .w64⟩ ::
                       later.outputs else later.outputs } := by
  simp [paramBuffers, ParamClass.wordCount]

/-- The buffers of parameters from `index` on: no other buffer is the call's output, the buffers it
writes are among those it reads, and the address words are at `index` or after. -/
theorem paramBuffers_shape :
    ∀ (index : Nat) (classes : List ParamClass) (tys : List Ty),
      (paramBuffers .w64 words index classes tys).output = none ∧
      (∀ b ∈ (paramBuffers .w64 words index classes tys).outputs,
        b ∈ (paramBuffers .w64 words index classes tys).inputs) ∧
      ∀ b ∈ (paramBuffers .w64 words index classes tys).inputs, index ≤ b.addrArg
  | index, cls :: classes, ty :: tys => by
    obtain ⟨out, sub, ge⟩ := paramBuffers_shape (index + cls.wordCount) classes tys
    unfold paramBuffers
    split
    · refine ⟨out, fun b h => ?_, fun b h => ?_⟩
      · dsimp only at h
        split at h
        · rcases List.mem_cons.1 h with rfl | h
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ (sub b h)
        · exact List.mem_cons_of_mem _ (sub b h)
      · rcases List.mem_cons.1 h with rfl | h
        · exact Nat.le_refl _
        · have := ge b h; simp only [ParamClass.wordCount] at this; omega
    · refine ⟨out, fun b h => ?_, fun b h => ?_⟩
      · dsimp only at h
        split at h
        · rcases List.mem_cons.1 h with rfl | h
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ (sub b h)
        · exact List.mem_cons_of_mem _ (sub b h)
      · rcases List.mem_cons.1 h with rfl | h
        · exact Nat.le_refl _
        · have := ge b h; simp only [ParamClass.wordCount] at this; omega
    · exact ⟨out, sub, fun b h => Nat.le_trans (Nat.le_add_right _ _) (ge b h)⟩
  | _, [], _ | _, _ :: _, [] => by simp [paramBuffers]

/-- The address words of the buffers of parameters from `index` on are those of the buffers they
read, and they are at `index` or after. -/
theorem paramBuffers_addrArgs (x : Nat) :
    x ∈ (paramBuffers .w64 words index classes tys).addrArgs ↔
      ∃ b ∈ (paramBuffers .w64 words index classes tys).inputs, b.addrArg = x := by
  obtain ⟨out, sub, -⟩ := paramBuffers_shape words index classes tys
  simp only [SyscallBuffers.addrArgs, SyscallBuffers.writes, out, Option.toList_none,
    List.nil_append, List.mem_append, List.mem_map]
  constructor
  · rintro (h | ⟨b, h, rfl⟩)
    · exact h
    · exact ⟨b, sub b h, rfl⟩
  · exact (Or.inl ·)

end Buffers

/-! ## The classes of parameters -/

@[simp] theorem w64_bits : Width.w64.bits = 64 := rfl
@[simp] theorem w64_bytes : Width.w64.bytes = 8 := rfl

/-- A parameter of class `none` is a `Unit`. -/
theorem ofTy_none {k : Nat} {ty : Ty} (h : ParamClass.ofTy .w64 k ty = .ok .none) : ty = .unit := by
  cases ty <;> simp only [ParamClass.ofTy] at h <;> first | rfl | skip
  all_goals (repeat' split at h) <;> simp at h

/-- A parameter of class `word size` is a scalar or an aggregate of `size` bytes, at most eight,
neither a unit, a reference nor a slice. -/
theorem ofTy_word {k size : Nat} {ty : Ty} (h : ParamClass.ofTy .w64 k ty = .ok (.word size)) :
    ty ≠ .unit ∧ (∀ ex t, ty ≠ .ref ex t) ∧ (∀ ex e, ty ≠ .slice ex e) ∧ ty.size .w64 = size ∧
      size ≤ 8 := by
  cases ty <;> simp only [ParamClass.ofTy] at h
  · cases h
  · rename_i s
    obtain ⟨-, -, small⟩ := Scalar.bytes_le (width := .w64) rfl s
    split at h
    · cases h; exact ⟨by simp, by simp, by simp, rfl, small⟩
    · cases h
  all_goals
    split at h <;> (try split at h) <;> (try simp only [reduceCtorEq, Except.ok.injEq] at h) <;>
      (try subst h) <;> simp_all [Width.bytes, Width.w64]

/-- A parameter of class `ref` is a reference. -/
theorem ofTy_ref {k : Nat} {ty : Ty} (h : ParamClass.ofTy .w64 k ty = .ok .ref) :
    ∃ ex t, ty = .ref ex t := by
  cases ty <;> simp only [ParamClass.ofTy] at h
  all_goals first | exact ⟨_, _, rfl⟩ | (repeat' split at h) <;> simp at h

/-- A parameter of class `slice` is a slice. -/
theorem ofTy_slice {k : Nat} {ty : Ty} (h : ParamClass.ofTy .w64 k ty = .ok .slice) :
    ∃ ex e, ty = .slice ex e := by
  cases ty <;> simp only [ParamClass.ofTy] at h
  all_goals first | exact ⟨_, _, rfl⟩ | (repeat' split at h) <;> simp at h

/-- No parameter has class `wide` on a 64-bit target. -/
theorem ofTy_wide {k : Nat} {ty : Ty} (h : ParamClass.ofTy .w64 k ty = .ok .wide) : False := by
  cases ty with
  | scalar s =>
    obtain ⟨-, -, small⟩ := Scalar.bytes_le (width := .w64) rfl s
    simp only [ParamClass.ofTy] at h
    split at h <;> simp_all
  | _ => simp only [ParamClass.ofTy] at h; (repeat' split at h) <;> simp at h

/-! ## What the parameters of a call of C show -/

theorem paramBytes_ref (classes : List ParamClass) :
    Convention.paramBytes .w64 (.ref :: classes) = 8 :: Convention.paramBytes .w64 classes := by
  simp [Convention.paramBytes]

theorem paramBytes_slice (classes : List ParamClass) :
    Convention.paramBytes .w64 (.slice :: classes) = 8 :: 8 :: Convention.paramBytes .w64 classes := by
  simp [Convention.paramBytes]

/-- A `Unit` crosses an extern call in no word. -/
theorem externParam_unit {v : Val} {here : ExternParam} (h : externParam .w64 .unit v = some here) :
    here = ⟨[], none, [], false⟩ := by
  simp only [externParam] at h
  split at h <;> simp_all

/-- A scalar or an aggregate of one word crosses an extern call in the number of its bytes. -/
theorem externParam_word {ty : Ty} {v : Val} {here : ExternParam} {size : Nat}
    (notUnit : ty ≠ .unit) (notRef : ∀ ex t, ty ≠ .ref ex t) (notSlice : ∀ ex e, ty ≠ .slice ex e)
    (sized : ty.size .w64 = size) (small : size ≤ 8) (h : externParam .w64 ty v = some here) :
    ∃ bytes, ty.encode .w64 v = some bytes ∧ bytes.length = size ∧
      here = ⟨[Layout.bytesToNat bytes], none, [], false⟩ := by
  have key : ∀ bytes, ty.encode .w64 v = some bytes → bytes.length = size := fun bytes enc =>
    (Layout.roundTrip _ _ _ _ enc).1.trans sized
  cases ty with
  | unit => exact absurd rfl notUnit
  | ref ex t => exact absurd rfl (notRef ex t)
  | slice ex e => exact absurd rfl (notSlice ex e)
  | scalar s =>
    simp only [externParam, Option.map_eq_some_iff] at h
    obtain ⟨bytes, enc, rfl⟩ := h
    have len := key bytes enc
    exact ⟨bytes, enc, len, by simp [scalarWords, len, small]⟩
  | _ =>
    simp only [externParam] at h
    split at h
    · rename_i bytes enc
      split at h
      · have len := key bytes enc
        cases h; exact ⟨bytes, enc, len, rfl⟩
      · cases h
    · cases h

/-- A reference crosses an extern call as the memory of its target. -/
theorem externParam_ref {ex : Bool} {t : Ty} {v : Val} {here : ExternParam}
    (h : externParam .w64 (.ref ex t) v = some here) :
    ∃ bytes, t.encode .w64 v = some bytes ∧ here = ⟨[], some t, bytes, ex⟩ := by
  simp only [externParam, Option.map_eq_some_iff] at h
  obtain ⟨bytes, enc, rfl⟩ := h
  exact ⟨bytes, enc, rfl⟩

/-- A slice crosses an extern call as its length and the memory of its elements. -/
theorem externParam_slice {ex : Bool} {e : Ty} {v : Val} {here : ExternParam}
    (h : externParam .w64 (.slice ex e) v = some here) :
    ∃ elems bytes, v = .agg elems ∧ (Ty.arr e elems.length).encode .w64 v = some bytes ∧
      here = ⟨[elems.length], some (.arr e elems.length), bytes, ex⟩ := by
  simp only [externParam] at h
  split at h
  · rename_i elems
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨bytes, enc, rfl⟩ := h
    exact ⟨elems, bytes, rfl, enc, rfl⟩
  · cases h

/-- What the parameters of a call of C show, from the word `index` of the argument words `words`:
the event's words with the addresses of the buffers dropped, the bytes the buffers hold, that every
buffer is accessible, the spans of the buffers the call writes, and the final values of the
exclusive parameters once the answer's bytes are laid over their buffers in order. Proof-only
evidence. -/
structure CAgree (mem : Memory) (words : List Nat) (index : Nat) (tys : List Ty)
    (classes : List ParamClass) (vals : List Val) (ps : List ExternParam) : Prop where
  /-- the event's words -/
  events : ∀ dropped : List Nat, (∀ x, index ≤ x → (x ∈ dropped ↔
      ∃ b ∈ (paramBuffers .w64 words index classes tys).inputs, b.addrArg = x)) →
    keepWords dropped index (maskWords (Convention.paramBytes .w64 classes) (words.drop index)) =
      ps.flatMap (·.words)
  /-- the bytes the buffers hold -/
  bytesIn : (paramBuffers .w64 words index classes tys).inputs.flatMap
      (fun buf => mem.readBytes (buf.addr words) buf.len) = ps.flatMap (·.bytes)
  /-- every buffer is accessible -/
  access : (paramBuffers .w64 words index classes tys).accessible words mem = true
  /-- the buffers the call writes are the exclusive spans -/
  spans : (paramBuffers .w64 words index classes tys).outputs.map (·.span words) =
    (argsView .w64 mem classes tys vals (words.drop index)).spans.filter (·.exclusive)
  /-- the final values -/
  finals : ∀ (out : List UInt8) (written : ExternFinals) (mem' : Memory),
    externFinals .w64 ps out = some written →
    Laid mem' mem words (paramBuffers .w64 words index classes tys).outputs out →
    finalsRepresent .w64 mem' tys (argsView .w64 mem classes tys vals (words.drop index)).spans
      written.finals = true ∧
    written.rest = out.drop ((paramBuffers .w64 words index classes tys).outputs.map (·.len)).sum

/-- Spans after those of the parameters change nothing about the final values. -/
theorem finalsRepresent_append (mem : Memory) :
    ∀ (tys : List Ty) (spans extra : List Span) (finals : List Val),
      finalsRepresent .w64 mem tys spans finals = true →
      finalsRepresent .w64 mem tys (spans ++ extra) finals = true
  | [], _, _, _, h => h
  | ty :: tys, spans, extra, finals, h => by
    cases ty with
    | ref ex t =>
      cases spans with
      | nil => simp [finalsRepresent] at h
      | cons span spans =>
        simp only [finalsRepresent, List.cons_append] at h ⊢
        cases ex
        · exact finalsRepresent_append mem tys spans extra finals h
        · cases finals with
          | nil => simp at h
          | cons final finals =>
            simp only [↓reduceIte, Bool.and_eq_true] at h ⊢
            exact ⟨h.1, finalsRepresent_append mem tys spans extra finals h.2⟩
    | slice ex e =>
      cases spans with
      | nil => simp [finalsRepresent] at h
      | cons span spans =>
        simp only [finalsRepresent, List.cons_append] at h ⊢
        cases ex
        · exact finalsRepresent_append mem tys spans extra finals h
        · cases finals with
          | nil => simp at h
          | cons final finals =>
            cases final <;> simp only [↓reduceIte, Bool.and_eq_true, Bool.false_eq_true] at h ⊢
            exact ⟨h.1, finalsRepresent_append mem tys spans extra finals h.2⟩
    | _ => simpa [finalsRepresent] using finalsRepresent_append mem tys spans extra finals (by simpa [finalsRepresent] using h)

/-- A parameter that is neither a reference nor a slice adds no span or final value. -/
theorem finalsRepresent_skip {ty : Ty} (notRef : ∀ ex t, ty ≠ .ref ex t)
    (notSlice : ∀ ex e, ty ≠ .slice ex e) (mem : Memory) (tys : List Ty) (spans : List Span)
    (finals : List Val) :
    finalsRepresent .w64 mem (ty :: tys) spans finals = finalsRepresent .w64 mem tys spans finals := by
  cases ty with
  | ref ex t => exact absurd rfl (notRef ex t)
  | slice ex e => exact absurd rfl (notSlice ex e)
  | _ => simp [finalsRepresent]

/-- A parameter that is neither a reference nor a slice, passed in one word, passes no span, and the
word represents it when its low bytes are the value's encoding. -/
theorem paramView_word {ty : Ty} (notRef : ∀ ex t, ty ≠ .ref ex t)
    (notSlice : ∀ ex e, ty ≠ .slice ex e) (mem : Memory) (size : Nat) (v : Val) (w : Nat)
    {bytes : List UInt8} (enc : ty.encode .w64 v = some bytes) :
    paramView .w64 mem (.word size) ty v [w] =
      ⟨w % 2 ^ (8 * size) == Layout.bytesToNat bytes, none⟩ := by
  cases ty with
  | ref ex t => exact absurd rfl (notRef ex t)
  | slice ex e => exact absurd rfl (notSlice ex e)
  | _ => simp only [paramView, enc]

theorem cAgree (mem : Memory) (words : List Nat) (bounded : ∀ w ∈ words, w < 2 ^ 64) :
    ∀ (tys : List Ty) (k index : Nat) (classes : List ParamClass) (vals : List Val)
      (ps : List ExternParam), paramClasses .w64 k tys = .ok classes →
      (argsView .w64 mem classes tys vals (words.drop index)).represents = true →
      externParams .w64 tys vals = some ps → CAgree mem words index tys classes vals ps
  | [], k, index, classes, vals, ps, classesOk, view, extern => by
    simp only [paramClasses, Except.ok.injEq] at classesOk
    subst classesOk
    cases vals with
    | cons v vals => simp [argsView] at view
    | nil =>
    simp only [externParams, Option.some.injEq] at extern
    subst extern
    cases hw : words.drop index with
    | cons w ws => simp [argsView, hw] at view
    | nil =>
    refine ⟨fun _ _ => by simp [Convention.paramBytes, maskWords, keepWords, hw],
      by simp [paramBuffers], by simp [paramBuffers, SyscallBuffers.accessible,
        SyscallBuffers.writes], by simp [paramBuffers, argsView, hw], fun out written mem' h _ => ?_⟩
    simp only [externFinals, Option.some.injEq] at h
    subst h
    simp [finalsRepresent, paramBuffers]
  | ty :: tys, k, index, classes, vals, ps, classesOk, view, extern => by
    simp only [paramClasses, except_bind_ok, pure, Except.pure, Except.ok.injEq] at classesOk
    obtain ⟨cls, clsOk, classes, restOk, rfl⟩ := classesOk
    cases vals with | nil => simp [argsView] at view | cons v vals =>
    simp only [argsView, Bool.and_eq_true] at view
    simp only [externParams] at extern
    split at extern <;> cases extern
    rename_i here later hereOk laterOk
    have ih := cAgree mem words bounded tys (k + 1) (index + cls.wordCount) classes vals later
      restOk (by simpa [List.drop_drop, Nat.add_comm] using view.2) laterOk
    cases cls with
    | wide => exact (ofTy_wide clsOk).elim
    | none =>
      have hty := ofTy_none clsOk
      subst hty
      have hhere := externParam_unit hereOk
      subst hhere
      simp only [ParamClass.wordCount, Nat.add_zero] at ih
      have hb := paramBuffers_none words index classes tys
      have hv : (argsView .w64 mem (.none :: classes) (.unit :: tys) (v :: vals)
          (words.drop index)).spans = (argsView .w64 mem classes tys vals (words.drop index)).spans := by
        simp [argsView, paramView, ParamClass.wordCount]
      refine ⟨fun dropped hd => ?_, ?_, ?_, ?_, fun out written mem' h laid => ?_⟩
      · simpa [hb, Convention.paramBytes] using ih.events dropped (by simpa [hb] using hd)
      · simpa [hb] using ih.bytesIn
      · simpa [hb] using ih.access
      · simpa [hb, hv] using ih.spans
      · simp only [externFinals] at h
        simpa [hb, hv, finalsRepresent] using ih.finals out written mem' h (by simpa [hb] using laid)
    | word size =>
      obtain ⟨notUnit, notRef, notSlice, sized, small⟩ := ofTy_word clsOk
      obtain ⟨bytes, enc, blen, hhere⟩ := externParam_word notUnit notRef notSlice sized small hereOk
      subst hhere
      simp only [ParamClass.wordCount] at ih view
      have hb := paramBuffers_word words index classes tys size ty notRef notSlice
      obtain ⟨w, rest, hws⟩ : ∃ w rest, words.drop index = w :: rest := by
        cases h : words.drop index with
        | nil => simp [paramView, h] at view
        | cons w rest => exact ⟨w, rest, rfl⟩
      have hdrop : words.drop (index + 1) = rest := by
        have := congrArg (List.drop 1) hws
        rw [List.drop_drop] at this; simpa [Nat.add_comm] using this
      simp only [hws, List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
        paramView_word notRef notSlice mem size v w enc, beq_iff_eq] at view
      have hmod : w % 2 ^ (8 * size) = Layout.bytesToNat bytes := view.1
      have hspans : (argsView .w64 mem (.word size :: classes) (ty :: tys) (v :: vals)
          (words.drop index)).spans = (argsView .w64 mem classes tys vals (words.drop (index + 1))).spans := by
        simp [argsView, paramView_word notRef notSlice mem size v w enc, hws, hdrop, ParamClass.wordCount]
      have fresh : ∀ dropped : List Nat, (∀ x, index ≤ x → (x ∈ dropped ↔
          ∃ b ∈ (paramBuffers .w64 words index (.word size :: classes) (ty :: tys)).inputs,
            b.addrArg = x)) → index ∉ dropped := fun dropped hd mem => by
        obtain ⟨b, hbm, hbi⟩ := (hd index (Nat.le_refl _)).1 mem
        rw [hb] at hbm
        have := (paramBuffers_shape words (index + 1) classes tys).2.2 b hbm
        omega
      refine ⟨fun dropped hd => ?_, ?_, ?_, ?_, fun out written mem' h laid => ?_⟩
      · have := ih.events dropped (fun x hx => by simpa [hb] using hd x (by omega))
        simp only [hdrop] at this
        simp [Convention.paramBytes, maskWords, hws, keepWords, fresh dropped hd, hmod] at this ⊢
        exact this
      · simpa [hb] using ih.bytesIn
      · simpa [hb] using ih.access
      · simpa [hb, hspans] using ih.spans
      · simp only [externFinals] at h
        rw [hspans, finalsRepresent_skip notRef notSlice]
        simpa [hb] using ih.finals out written mem' h (by simpa [hb] using laid)
    | ref =>
      obtain ⟨ex, t, rfl⟩ := ofTy_ref clsOk
      obtain ⟨bytes, enc, hhere⟩ := externParam_ref hereOk
      subst hhere
      simp only [ParamClass.wordCount] at ih view
      have blen : bytes.length = t.size .w64 := (Layout.roundTrip _ _ _ _ enc).1
      have hb := paramBuffers_ref words index classes tys ex t
      obtain ⟨w, rest, hws⟩ : ∃ w rest, words.drop index = w :: rest := by
        cases h : words.drop index with
        | nil => simp [paramView, h] at view
        | cons w rest => exact ⟨w, rest, rfl⟩
      have hdrop : words.drop (index + 1) = rest := by
        have := congrArg (List.drop 1) hws
        rw [List.drop_drop] at this; simpa [Nat.add_comm] using this
      have hget : words.getD index 0 = w := by
        have := congrArg (·[0]?) hws
        simp only [List.getElem?_drop, List.getElem?_cons_zero, Nat.add_zero] at this
        rw [List.getD_eq_getElem?_getD, this]; rfl
      simp only [hws, List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
        paramView, enc, Bool.and_eq_true, decide_eq_true_eq] at view
      obtain ⟨⟨held, -⟩, restView⟩ := view
      have held2 : mem.readBytes w bytes.length = bytes ∧
          (if ex = true then mem.writable w bytes.length else mem.readable w bytes.length) = true := by
        simpa [holdsBytes] using held
      have read : mem.readBytes w bytes.length = bytes := held2.1
      have spansEq : (argsView .w64 mem (.ref :: classes) (.ref ex t :: tys) (v :: vals)
          (words.drop index)).spans =
          ⟨w, bytes.length, ex⟩ :: (argsView .w64 mem classes tys vals (words.drop (index + 1))).spans := by
        simp [argsView, paramView, hws, hdrop, enc, ParamClass.wordCount]
      have buf0 : (⟨index, t.size .w64⟩ : Buffer).span words = ⟨w, bytes.length, true⟩ := by
        simp only [Buffer.span, Buffer.addr, hget, blen]
      have read' : mem.readBytes ((⟨index, t.size .w64⟩ : Buffer).addr words) (⟨index, t.size .w64⟩ : Buffer).len = bytes := by
        simp only [Buffer.addr, hget, ← blen]; exact read
      obtain ⟨out, sub, ge⟩ := paramBuffers_shape words (index + 1) classes tys
      refine ⟨fun dropped hd => ?_, ?_, ?_, ?_, fun out written mem' h laid => ?_⟩
      · have inD : index ∈ dropped := (hd index (Nat.le_refl _)).2
          ⟨⟨index, t.size .w64⟩, by simp [hb], rfl⟩
        have hd' : ∀ x, index + 1 ≤ x → (x ∈ dropped ↔
            ∃ b ∈ (paramBuffers .w64 words (index + 1) classes tys).inputs, b.addrArg = x) :=
          fun x hx => by
            rw [hd x (by omega)]
            simp only [hb, List.mem_cons]
            constructor
            · rintro ⟨b, rfl | m, rfl⟩
              · dsimp only at hx; omega
              · exact ⟨b, m, rfl⟩
            · rintro ⟨b, m, rfl⟩
              exact ⟨b, Or.inr m, rfl⟩
        have := ih.events dropped hd'
        rw [hdrop] at this
        simp [paramBytes_ref, maskWords, hws, keepWords, inD, this]
      · simp only [hb, List.flatMap_cons, read', List.flatMap_cons]
        exact congrArg (bytes ++ ·) ih.bytesIn
      · have iha := ih.access
        simp only [SyscallBuffers.accessible, SyscallBuffers.writes, out, Option.toList_none,
          List.nil_append, Bool.and_eq_true] at iha
        have acc := held2.2
        have addr0 : ∀ n, ({ addrArg := index, len := n } : Buffer).addr words = w := fun _ => hget
        simp only [hb, SyscallBuffers.accessible, SyscallBuffers.writes, out, Option.toList_none,
          List.nil_append, List.all_cons, Bool.and_eq_true, addr0, ← blen, iha.1]
        cases ex
        · simp only [Bool.false_eq_true, ↓reduceIte] at acc ⊢
          exact ⟨⟨acc, trivial⟩, iha.2⟩
        · simp only [↓reduceIte] at acc ⊢
          refine ⟨⟨Memory.readable_of_writable acc, trivial⟩, ?_⟩
          simp only [List.all_cons, Bool.and_eq_true, addr0]
          exact ⟨acc, iha.2⟩
      · cases ex
        · simpa [hb, spansEq] using ih.spans
        · simpa [hb, spansEq, buf0, List.filter_cons] using ih.spans
      · rw [spansEq]
        simp only [hb] at laid ⊢
        cases ex
        · simp only [externFinals, Bool.false_eq_true, ↓reduceIte] at h laid ⊢
          simpa [finalsRepresent] using ih.finals out written mem' h laid
        · simp only [externFinals, ↓reduceIte] at h laid
          split at h
          · rename_i final later' finalOk laterOk'
            cases h
            have encF := ofBytes_encode finalOk
            have lenE : (out.take bytes.length ++ bytes.drop (out.take bytes.length).length).length =
                bytes.length := by simp only [List.length_append, List.length_take, List.length_drop]; omega
            obtain ⟨lb0, laidRest⟩ := laid
            have addr0 : ∀ n, ({ addrArg := index, len := n } : Buffer).addr words = w := fun _ => hget
            simp only [addr0, ← blen, read] at lb0
            have ih' := ih.finals (out.drop bytes.length) later' mem' laterOk'
              (by simpa [← blen] using laidRest)
            refine ⟨?_, ?_⟩
            · simp only [finalsRepresent, ↓reduceIte, encF, lenE, lb0, beq_self_eq_true,
                Bool.true_and]
              exact ih'.1
            · simp [← blen, ih'.2, List.drop_drop]
          · cases h
    | slice =>
      obtain ⟨ex, elem, rfl⟩ := ofTy_slice clsOk
      obtain ⟨elems, bytes, rfl, enc, hhere⟩ := externParam_slice hereOk
      subst hhere
      simp only [ParamClass.wordCount] at ih view
      have blen : bytes.length = elems.length * elem.size .w64 := (Layout.roundTrip _ _ _ _ enc).1
      have hb := paramBuffers_slice words index classes tys ex elem
      obtain ⟨a, l, rest, hws⟩ : ∃ a l rest, words.drop index = a :: l :: rest := by
        cases h : words.drop index with
        | nil => simp [paramView, h] at view
        | cons a r =>
          cases r with
          | nil => simp [paramView, h] at view
          | cons l rest => exact ⟨a, l, rest, rfl⟩
      have hdrop : words.drop (index + 2) = rest := by
        have := congrArg (List.drop 2) hws
        rw [List.drop_drop] at this; simpa [Nat.add_comm] using this
      have hget : words.getD index 0 = a := by
        have := congrArg (·[0]?) hws
        simp only [List.getElem?_drop, List.getElem?_cons_zero, Nat.add_zero] at this
        rw [List.getD_eq_getElem?_getD, this]; rfl
      have hget1 : words.getD (index + 1) 0 = l := by
        have h1 : words[index + 1]? = some l := by
          have := congrArg (·[1]?) hws
          simpa [List.getElem?_drop] using this
        rw [List.getD_eq_getElem?_getD, h1]; rfl
      have lMem : l ∈ words := List.mem_of_mem_drop (by rw [hws]; simp)
      simp only [hws, List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
        paramView, enc, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at view
      obtain ⟨⟨⟨lenEq, held⟩, -⟩, restView⟩ := view
      have held2 : mem.readBytes a bytes.length = bytes ∧
          (if ex = true then mem.writable a bytes.length else mem.readable a bytes.length) = true := by
        simpa [holdsBytes] using held
      have read : mem.readBytes a bytes.length = bytes := held2.1
      have spansEq : (argsView .w64 mem (.slice :: classes) (.slice ex elem :: tys)
          (.agg elems :: vals) (words.drop index)).spans =
          ⟨a, bytes.length, ex⟩ ::
            (argsView .w64 mem classes tys vals (words.drop (index + 2))).spans := by
        simp [argsView, paramView, hws, hdrop, enc, ParamClass.wordCount]
      have lenB : l * elem.size .w64 = bytes.length := by rw [blen, lenEq]
      have buf0 : (⟨index, l * elem.size .w64⟩ : Buffer).span words = ⟨a, bytes.length, true⟩ := by
        simp only [Buffer.span, Buffer.addr, hget, lenB]
      have read' : mem.readBytes ((⟨index, l * elem.size .w64⟩ : Buffer).addr words)
          (⟨index, l * elem.size .w64⟩ : Buffer).len = bytes := by
        simp only [Buffer.addr, hget, lenB]; exact read
      obtain ⟨out, sub, ge⟩ := paramBuffers_shape words (index + 2) classes tys
      have addr0 : ∀ n, ({ addrArg := index, len := n } : Buffer).addr words = a := fun _ => hget
      simp only [hget1] at hb
      refine ⟨fun dropped hd => ?_, ?_, ?_, ?_, fun out written mem' h laid => ?_⟩
      · have inD : index ∈ dropped := (hd index (Nat.le_refl _)).2
          ⟨⟨index, l * elem.size .w64⟩, by simp [hb], rfl⟩
        have hd' : ∀ x, index + 2 ≤ x → (x ∈ dropped ↔
            ∃ b ∈ (paramBuffers .w64 words (index + 2) classes tys).inputs, b.addrArg = x) :=
          fun x hx => by
            rw [hd x (by omega)]
            simp only [hb, List.mem_cons]
            constructor
            · rintro ⟨b, rfl | m, rfl⟩
              · dsimp only at hx; omega
              · exact ⟨b, m, rfl⟩
            · rintro ⟨b, m, rfl⟩
              exact ⟨b, Or.inr m, rfl⟩
        have notD : index + 1 ∉ dropped := fun mem => by
          obtain ⟨b, hbm, hbi⟩ := (hd (index + 1) (by omega)).1 mem
          simp only [hb, List.mem_cons] at hbm
          rcases hbm with rfl | hbm
          · dsimp only at hbi; omega
          · have := ge b hbm; omega
        have := ih.events dropped hd'
        rw [hdrop] at this
        have lt : elems.length < 2 ^ 64 := lenEq ▸ bounded l lMem
        simp [paramBytes_slice, maskWords, hws, keepWords, inD, notD, this, Nat.mod_eq_of_lt lt,
          lenEq]
      · simp only [hb, List.flatMap_cons, read']
        exact congrArg (bytes ++ ·) ih.bytesIn
      · have iha := ih.access
        simp only [SyscallBuffers.accessible, SyscallBuffers.writes, out, Option.toList_none,
          List.nil_append, Bool.and_eq_true] at iha
        have acc := held2.2
        simp only [hb, SyscallBuffers.accessible, SyscallBuffers.writes, out, Option.toList_none,
          List.nil_append, List.all_cons, Bool.and_eq_true, addr0, lenB, iha.1]
        cases ex
        · simp only [Bool.false_eq_true, ↓reduceIte] at acc ⊢
          exact ⟨⟨acc, trivial⟩, iha.2⟩
        · simp only [↓reduceIte] at acc ⊢
          refine ⟨⟨Memory.readable_of_writable acc, trivial⟩, ?_⟩
          simp only [List.all_cons, Bool.and_eq_true, addr0]
          exact ⟨acc, iha.2⟩
      · cases ex
        · simpa [hb, spansEq] using ih.spans
        · simpa [hb, spansEq, buf0, List.filter_cons] using ih.spans
      · rw [spansEq]
        simp only [hb] at laid ⊢
        cases ex
        · simp only [externFinals, Bool.false_eq_true, ↓reduceIte] at h laid ⊢
          simpa [finalsRepresent] using ih.finals out written mem' h laid
        · simp only [externFinals, ↓reduceIte] at h laid
          split at h
          · rename_i final later' finalOk laterOk'
            cases h
            have encF := ofBytes_encode finalOk
            have lenE : (out.take bytes.length ++ bytes.drop (out.take bytes.length).length).length =
                bytes.length := by simp only [List.length_append, List.length_take, List.length_drop]; omega
            obtain ⟨fe, rfl, feLen⟩ : ∃ fe, final = .agg fe ∧ fe.length = elems.length := by
              cases final <;> simp_all [Ty.encode]
            obtain ⟨lb0, laidRest⟩ := laid
            simp only [addr0, lenB, read] at lb0
            have ih' := ih.finals (out.drop bytes.length) later' mem' laterOk'
              (by simpa [lenB] using laidRest)
            refine ⟨?_, ?_⟩
            · simp only [finalsRepresent, ↓reduceIte, feLen, encF, lenE, lb0, beq_self_eq_true,
                Bool.true_and]
              exact ih'.1
            · simp [lenB, ih'.2, List.drop_drop]
          · cases h

/-! ## The result -/

/-- A result of class `none` takes no bytes. -/
theorem resultClass_none {ty : Ty} (h : ResultClass.ofTy .w64 ty = .ok .none) :
    ty.size .w64 = 0 := by
  unfold ResultClass.ofTy at h
  dsimp only at h
  repeat' split at h
  all_goals simp_all [Ty.size, Ty.shape]

/-- A result of class `words count bytes` has that many bytes, which fit in `count` words. -/
theorem resultClass_words {ty : Ty} {count bytes : Nat}
    (h : ResultClass.ofTy .w64 ty = .ok (.words count bytes)) :
    ty.size .w64 = bytes ∧ 0 < bytes ∧ (count = 1 ∧ bytes ≤ 8 ∨ count = 2 ∧ 8 < bytes ∧ bytes ≤ 16) := by
  unfold ResultClass.ofTy at h
  dsimp only at h
  repeat' split at h
  all_goals simp_all [Ty.size]
  all_goals omega

/-- A result of class `hidden bytes` has more than two words of bytes. -/
theorem resultClass_hidden {ty : Ty} {bytes : Nat}
    (h : ResultClass.ofTy .w64 ty = .ok (.hidden bytes)) : ty.size .w64 = bytes ∧ 16 < bytes := by
  unfold ResultClass.ofTy at h
  dsimp only at h
  repeat' split at h
  all_goals simp_all [Ty.size]
  all_goals omega

/-- The result words of a value of at most eight bytes. -/
theorem resultWords_one (n size : Nat) (h : size ≤ 8) :
    resultWords (Memory.natBytes n size) 1 = [n % 256 ^ size] := by
  simp only [resultWords, List.range_one, List.map_cons, List.map_nil, Nat.mul_zero, Layout.window,
    List.drop_zero]
  rw [List.take_of_length_le (by simpa using h), Layout.bytesToNat_natBytes]

/-- The result words of a value of more than eight and at most sixteen bytes. -/
theorem resultWords_two (n s : Nat) (h : s ≤ 8) :
    resultWords (Memory.natBytes n (8 + s)) 2 = [n % 256 ^ 8, n / 256 ^ 8 % 256 ^ s] := by
  have split : Memory.natBytes n (8 + s) = Memory.natBytes n 8 ++ Memory.natBytes (n / 256 ^ 8) s :=
    natBytes_add n 8 s
  have l8 : (Memory.natBytes n 8).length = 8 := Memory.natBytes_length _ _
  have lS : (Memory.natBytes (n / 256 ^ 8) s).length ≤ 8 := by simpa using h
  have e0 : Layout.window (Memory.natBytes n 8 ++ Memory.natBytes (n / 256 ^ 8) s) 0 8 =
      Memory.natBytes n 8 := by
    simp only [Layout.window, List.drop_zero]
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have e1 : Layout.window (Memory.natBytes n 8 ++ Memory.natBytes (n / 256 ^ 8) s) 8 8 =
      Memory.natBytes (n / 256 ^ 8) s := by
    simp only [Layout.window]
    rw [List.drop_left' l8, List.take_of_length_le (by omega)]
  have two : List.range 2 = [0, 1] := rfl
  simp only [resultWords, two, List.map_cons, List.map_nil, split, Nat.mul_zero, Nat.mul_one, e0, e1,
    Layout.bytesToNat_natBytes]

/-- A result of one or two words, which a C function returns in the result registers with
whatever it leaves above the result's bytes, is read from them as the result's encoding. -/
theorem result_words {sig : Sig} {v : Val} {n count bytes : Nat} {words : List Nat} {mem : Memory}
    (cls : ResultClass.ofTy .w64 sig.result = .ok (.words count bytes))
    (enc : sig.result.encode .w64 v = some (Memory.natBytes n bytes)) :
    resultRepresents .w64 (.words count bytes) sig.result v words
      ((cutResults .w64 sig (if count = 2 then [BitVec.ofNat 64 n, BitVec.ofNat 64 (n / 2 ^ 64)]
        else [BitVec.ofNat 64 n].take count)).map (·.toNat)) mem = true := by
  obtain ⟨hsize, pos, hc⟩ := resultClass_words cls
  simp only [resultRepresents, enc, beq_iff_eq]
  rcases hc with ⟨rfl, small⟩ | ⟨rfl, big, le⟩
  · by_cases w32 : sig.result = .scalar .i32 ∨ sig.result = .scalar .u32
    · have hsz : bytes = 4 := by
        rcases w32 with h | h <;> rw [h] at hsize <;>
          simpa [Ty.size, Ty.shape, Scalar.bytes] using hsize.symm
      subst hsz
      have lt32 : n % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
      have lt64 : Scalar.word .i32 (n % 2 ^ 32) < 2 ^ 64 := by
        simp only [Scalar.word]; split <;> omega
      simp only [resultWordsFor, w32, true_and, ↓reduceIte, Layout.bytesToNat_natBytes,
        show (256 : Nat) ^ 4 = 2 ^ 32 by decide, cutResults, hsize,
        show (1 : Nat) ≠ 2 by omega, List.take_succ_cons, List.take_zero, List.mapIdx_cons,
        List.mapIdx_nil, List.map_cons, List.map_nil, BitVec.toNat_ofNat, Nat.mul_zero,
        Nat.sub_zero, show min 8 4 = 4 by decide,
        Nat.mod_mod_of_dvd _ (by decide : 2 ^ 32 ∣ 2 ^ 64), Nat.mod_eq_of_lt lt64]
    · simp only [resultWordsFor, w32, and_false, ↓reduceIte, resultWords_one n bytes small,
        cutResults, hsize, List.take_succ_cons, List.take_zero, List.mapIdx_cons,
        List.mapIdx_nil, List.map_cons, List.map_nil, BitVec.toNat_ofNat, Nat.mul_zero,
        Nat.sub_zero, show (1 : Nat) ≠ 2 by omega, ↓reduceIte, List.cons.injEq, and_true]
      rw [show min 8 bytes = bytes by omega]
      have h1 : n % 2 ^ 64 % 2 ^ (8 * bytes) = n % 2 ^ (8 * bytes) :=
        Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega))
      have h2 : n % 2 ^ (8 * bytes) < 2 ^ 64 :=
        Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.pow_pos (by omega)))
          (Nat.pow_le_pow_right (by omega) (by omega))
      rw [h1, Nat.mod_eq_of_lt h2, Nat.pow_mul]
  · obtain ⟨s, rfl⟩ : ∃ s, bytes = 8 + s := ⟨bytes - 8, by omega⟩
    have nw32 : ¬(sig.result = .scalar .i32 ∨ sig.result = .scalar .u32) := by
      rintro (h | h) <;> rw [h] at hsize <;>
        simp [Ty.size, Ty.shape, Scalar.bytes] at hsize <;> omega
    simp only [resultWordsFor, show (2 : Nat) ≠ 1 by omega, false_and, ↓reduceIte]
    rw [resultWords_two n s (by omega)]
    simp only [cutResults, hsize, nw32, and_false, ↓reduceIte, List.mapIdx_cons,
      List.mapIdx_nil, List.map_cons, List.map_nil, BitVec.toNat_ofNat, Nat.mul_zero, Nat.sub_zero,
      List.cons.injEq, and_true]
    have p8 : (256 : Nat) ^ 8 = 2 ^ 64 := by decide
    have ps : (256 : Nat) ^ s = 2 ^ (8 * s) := by rw [Nat.pow_mul]
    rw [show 8 + s - 8 * (0 + 1) = s by omega, show min 8 (8 + s) = 8 by omega,
      show min 8 s = s by omega, p8, ps]
    refine ⟨by simp, ?_⟩
    have h1 : n / 2 ^ 64 % 2 ^ 64 % 2 ^ (8 * s) = n / 2 ^ 64 % 2 ^ (8 * s) :=
      Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega))
    have h2 : n / 2 ^ 64 % 2 ^ (8 * s) < 2 ^ 64 :=
      Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.pow_pos (by omega)))
        (Nat.pow_le_pow_right (by omega) (by omega))
    rw [h1, Nat.mod_eq_of_lt h2]

/-! ## The call -/

/-- The result of an extern call whose result has at most two words is the encoding of the low
bytes of the answer's word. -/
theorem externResult_encode {ty : Ty} {answer : ExternAnswer} {rest : List UInt8} {result : Val}
    (small : ty.size .w64 ≤ 16) (h : externResult .w64 ty answer rest = some result) :
    ty.encode .w64 result = some (Memory.natBytes answer.result (ty.size .w64)) := by
  simp only [externResult, small, show 2 * Width.w64.bytes = 16 from rfl, ↓reduceIte] at h
  exact ofBytes_encode h

/-- The answer's bytes written over buffers that are the exclusive spans of an accepted list are
laid over each buffer in order, and no byte outside the exclusive spans changes. -/
theorem writes_facts (words : List Nat) (mem : Memory) (writes : List Buffer) (spans : List Span)
    (out : List UInt8) (hW : writes.map (·.span words) = spans.filter (·.exclusive))
    (apart : exclusiveApart spans = true) :
    Laid (mem.writeBuffers words writes out) mem words writes out ∧
      ∀ a, (∀ span ∈ spans, span.exclusive = true → span.contains a = false) →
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

/-- **A machine's call of the C entry that `CEntry.ofSig` makes from a signature realises Core's
extern call of the function.** Both answer from the oracle, and the machine's outcome, with its
result words cut to the bytes of the result, represents Core's. -/
theorem cCallMeaning_realises (oracle : Oracle) {addr : Nat} {sym : String} {sig : Sig}
    {entry : CEntry} (made : CEntry.ofSig addr sym sig = .ok entry) (core : Env)
    (free : Nat → Bool) :
    RealisesC .w64 free sig
      (({ width := .w64, env := core, oracle } : Ctx).callExtern (.cfn sym) sig)
      fun world words mem out =>
        cCallMeaning oracle entry world (words.map (BitVec.ofNat 64)) mem = some out := by
  intro conv convOk vals world r words mem bounded represents freeOk called
  simp only [CEntry.ofSig, convOk, except_bind_ok, pure, Except.pure, Except.ok.injEq] at made
  obtain ⟨_, rfl, hEntry⟩ := made
  have eSym : entry.symbol = sym := by rw [← hEntry]
  have eArity : entry.arity = conv.argWords := by rw [← hEntry]
  have eBuffers : entry.buffers = cBuffers .w64 sig conv := by rw [← hEntry]
  have eWords : entry.resultWords = conv.resultWords := by rw [← hEntry]
  have eBytes : entry.argBytes = conv.argBytes .w64 := by rw [← hEntry]
  have eHidden : entry.hiddenResult = (match conv.result with | .hidden _ => true | _ => false) := by
    subst hEntry; rfl
  obtain ⟨paramsOk, resultOk⟩ := ofSig_parts convOk
  simp only [Ctx.callExtern, Bool.true_or, ↓reduceIte, Bool.not_true, Bool.and_false,
    Bool.false_eq_true] at called
  split at called <;> try cases called
  rename_i ps hps
  generalize hout : World.callExtern oracle world
    ⟨.cfn sym, ps.flatMap (·.words), ps.flatMap (·.bytes)⟩ = outc at called
  split at called <;> try cases called
  rename_i written hwr
  split at called <;> try cases called
  rename_i result hres
  simp only [callView, Bool.and_eq_true, beq_iff_eq] at represents
  obtain ⟨⟨⟨lenOk, argsRep⟩, hiddenOk⟩, apartOk⟩ := represents
  have bounded' : ∀ w ∈ words, w < 2 ^ 64 := bounded
  have argNats : (words.map (BitVec.ofNat 64)).map (·.toNat) = words :=
    List.ext_getElem (by simp) fun _ _ _ => by
      simp [Nat.mod_eq_of_lt (bounded' _ (List.getElem_mem _))]
  by_cases nh : ∀ b, conv.result ≠ .hidden b
  · have pw : paramWords conv words = words := by
      cases hr : conv.result <;> simp_all [paramWords]
    have hs : hiddenSpan conv words = none := by
      cases hr : conv.result <;> simp_all [hiddenSpan]
    have hbuf : cBuffers .w64 sig conv words = paramBuffers .w64 words 0 conv.params sig.params := by
      cases hr : conv.result <;> simp_all [cBuffers]
    rw [pw] at argsRep
    simp only [pw, hs, Option.toList_none, List.append_nil] at apartOk
    have cA := cAgree mem words bounded' sig.params 0 0 conv.params vals ps paramsOk
      (by simpa using argsRep) hps
    have wf := writes_facts words mem (paramBuffers .w64 words 0 conv.params sig.params).outputs
      (argsView .w64 mem conv.params sig.params vals words).spans outc.answer.bytesOut
      (by simpa using cA.spans) apartOk
    have noHidden : entry.hiddenResult = false := by
      rw [eHidden]; cases hr : conv.result <;> simp_all
    have events : keepWords (paramBuffers .w64 words 0 conv.params sig.params).addrArgs 0
        (maskWords entry.argBytes words) = ps.flatMap (·.words) := by
      have := cA.events _ fun x _ => paramBuffers_addrArgs words 0 conv.params sig.params x
      simpa [eBytes, Convention.argBytes, nh] using this
    have meaning : cCallMeaning oracle entry world (words.map (BitVec.ofNat 64)) mem = some
        { results := cResults entry words outc.answer.result,
          mem := mem.writeBuffers words (paramBuffers .w64 words 0 conv.params sig.params).outputs
            outc.answer.bytesOut, world := outc.world } := by
      unfold cCallMeaning
      simp only [argNats, eBuffers, hbuf, eArity, List.length_map, lenOk, cA.access, and_self,
        ↓reduceIte, eSym, events, cA.bytesIn, hout]
      simp [SyscallBuffers.writes, (paramBuffers_shape words 0 conv.params sig.params).1]
    have spansEq : (callView .w64 sig conv vals words mem).spans =
        (argsView .w64 mem conv.params sig.params vals words).spans := by
      simp [callView, pw, hs]
    refine ⟨_, ⟨_, meaning, rfl⟩, ?_⟩
    refine ⟨rfl, ?_, ?_, ?_, ?_⟩
    · dsimp only
      cases hr : conv.result with
      | hidden b => exact absurd hr (nh b)
      | none =>
        have sz := resultClass_none (hr ▸ resultOk)
        have enc := externResult_encode (by omega) hres
        simp only [sz, Memory.natBytes, List.range_zero, List.map_nil] at enc
        simp [resultRepresents, cResults, noHidden, eWords, Convention.resultWords,
          ResultClass.wordCount, hr, cutResults, enc]
      | words count b =>
        have cls : ResultClass.ofTy .w64 sig.result = .ok (.words count b) := hr ▸ resultOk
        obtain ⟨sz, -, -⟩ := resultClass_words cls
        have enc := externResult_encode (by have := (resultClass_words cls).2.2; omega) hres
        rw [sz] at enc
        have := result_words (words := words)
          (mem := mem.writeBuffers words (paramBuffers .w64 words 0 conv.params sig.params).outputs
            outc.answer.bytesOut) cls enc
        simpa [cResults, noHidden, eWords, Convention.resultWords, ResultClass.wordCount, hr]
          using this
    · simp only [spansEq]
      exact (cA.finals outc.answer.bytesOut written _ hwr (by simpa using wf.1)).1
    · exact Memory.writeBuffers_regions _ _ _ _
    · intro a _ outside
      exact wf.2 a (by simpa [spansEq] using outside)
  · obtain ⟨b, hr⟩ : ∃ b, conv.result = .hidden b :=
      Classical.byContradiction fun h => nh fun b hb => h ⟨b, hb⟩
    have cls : ResultClass.ofTy .w64 sig.result = .ok (.hidden b) := hr ▸ resultOk
    obtain ⟨sz, big⟩ := resultClass_hidden cls
    obtain ⟨h0, ws, rfl⟩ : ∃ h0 ws, words = h0 :: ws := by
      cases words with
      | nil => simp only [Convention.argWords, hr, List.length_nil] at lenOk; omega
      | cons h0 ws => exact ⟨h0, ws, rfl⟩
    have pw : paramWords conv (h0 :: ws) = ws := by simp [paramWords, hr]
    have hs : hiddenSpan conv (h0 :: ws) = some ⟨h0, b, true⟩ := by simp [hiddenSpan, hr]
    have hbuf : cBuffers .w64 sig conv (h0 :: ws) =
        { paramBuffers .w64 (h0 :: ws) 1 conv.params sig.params with
          outputs := (paramBuffers .w64 (h0 :: ws) 1 conv.params sig.params).outputs ++
            [⟨0, b⟩] } := by simp [cBuffers, hr]
    rw [pw] at argsRep
    simp only [pw, hs, Option.toList_some] at apartOk hiddenOk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hiddenOk
    have cA := cAgree mem (h0 :: ws) bounded' sig.params 0 1 conv.params vals ps paramsOk
      (by simpa using argsRep) hps
    have shape := paramBuffers_shape (h0 :: ws) 1 conv.params sig.params
    have wf := writes_facts (h0 :: ws) mem
      ((paramBuffers .w64 (h0 :: ws) 1 conv.params sig.params).outputs ++ [⟨0, b⟩])
      ((argsView .w64 mem conv.params sig.params vals ws).spans ++ [⟨h0, b, true⟩])
      outc.answer.bytesOut (by
        simp only [List.map_append, List.filter_append, List.map_cons, List.map_nil,
          List.filter_cons, List.filter_nil, ↓reduceIte]
        simpa [Buffer.span, Buffer.addr] using cA.spans) apartOk
    have noHidden : entry.hiddenResult = true := by rw [eHidden]; simp [hr]
    have hd : ∀ x, 1 ≤ x → (x ∈ (cBuffers .w64 sig conv (h0 :: ws)).addrArgs ↔
        ∃ b' ∈ (paramBuffers .w64 (h0 :: ws) 1 conv.params sig.params).inputs, b'.addrArg = x) := by
      intro x hx
      rw [hbuf]
      simp only [SyscallBuffers.addrArgs, SyscallBuffers.writes, shape.1, Option.toList_none,
        List.nil_append, List.mem_append, List.map_append, List.mem_map, List.map_cons, List.map_nil,
        List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro (h | ⟨a, m, rfl⟩ | rfl)
        · exact h
        · exact ⟨a, shape.2.1 a m, rfl⟩
        · omega
      · exact (Or.inl ·)
    have events : keepWords (cBuffers .w64 sig conv (h0 :: ws)).addrArgs 0
        (maskWords entry.argBytes (h0 :: ws)) = ps.flatMap (·.words) := by
      have zeroD : 0 ∈ (cBuffers .w64 sig conv (h0 :: ws)).addrArgs := by
        rw [hbuf]; simp [SyscallBuffers.addrArgs, SyscallBuffers.writes, shape.1]
      have := cA.events _ hd
      rw [eBytes]
      simpa [Convention.argBytes, hr, maskWords, keepWords, zeroD] using this
    have access : (cBuffers .w64 sig conv (h0 :: ws)).accessible (h0 :: ws) mem = true := by
      have iha := cA.access
      simp only [SyscallBuffers.accessible, SyscallBuffers.writes, shape.1, Option.toList_none,
        List.nil_append, Bool.and_eq_true] at iha
      rw [hbuf]
      simp only [SyscallBuffers.accessible, SyscallBuffers.writes, shape.1, Option.toList_none,
        List.nil_append, Bool.and_eq_true, List.all_append, List.all_cons, List.all_nil,
        Bool.and_true]
      exact ⟨iha.1, iha.2, hiddenOk.1⟩
    have writesEq : (cBuffers .w64 sig conv (h0 :: ws)).writes =
        (paramBuffers .w64 (h0 :: ws) 1 conv.params sig.params).outputs ++ [⟨0, b⟩] := by
      rw [hbuf]; simp [SyscallBuffers.writes, shape.1]
    have meaning : cCallMeaning oracle entry world ((h0 :: ws).map (BitVec.ofNat 64)) mem = some
        { results := cResults entry (h0 :: ws) outc.answer.result,
          mem := mem.writeBuffers (h0 :: ws)
            ((paramBuffers .w64 (h0 :: ws) 1 conv.params sig.params).outputs ++ [⟨0, b⟩])
            outc.answer.bytesOut, world := outc.world } := by
      have bytesIn : (cBuffers .w64 sig conv (h0 :: ws)).inputs.flatMap
          (fun buf => mem.readBytes (buf.addr (h0 :: ws)) buf.len) = ps.flatMap (·.bytes) := by
        rw [hbuf]; exact cA.bytesIn
      unfold cCallMeaning
      simp only [argNats, eBuffers, eArity, List.length_map, lenOk, access, and_self,
        ↓reduceIte, eSym, events, bytesIn, hout, writesEq]
    have spansEq : (callView .w64 sig conv vals (h0 :: ws) mem).spans =
        (argsView .w64 mem conv.params sig.params vals ws).spans ++ [⟨h0, b, true⟩] := by
      simp [callView, pw, hs]
    refine ⟨_, ⟨_, meaning, rfl⟩, ?_⟩
    refine ⟨rfl, ?_, ?_, ?_, ?_⟩
    · dsimp only
      have hbig : ¬ sig.result.size .w64 ≤ 2 * Width.w64.bytes := by rw [sz]; simp; omega
      simp only [externResult, hbig, ↓reduceIte] at hres
      have enc := ofBytes_encode hres
      have len : (written.rest.take (sig.result.size .w64)).length = b :=
        (Layout.roundTrip _ _ _ _ enc).1.trans sz
      have fin := (cA.finals outc.answer.bytesOut written _ hwr (Laid.append_left wf.1)).2
      have lh := (Laid.append_right wf.1).1
      simp only [Buffer.addr, ← fin] at lh
      simp only [sz] at enc len
      rw [len, List.drop_eq_nil_of_le (by rw [readBytes_length]; exact Nat.le_refl _)] at lh
      simp only [resultRepresents, hr, enc, Bool.and_eq_true, beq_iff_eq, len]
      refine ⟨?_, ?_⟩
      · have lt : h0 < 2 ^ 64 := bounded' h0 (List.mem_cons_self ..)
        have nw32 : ¬(sig.result = .scalar .i32 ∨ sig.result = .scalar .u32) := by
          rintro (h | h) <;> rw [h] at hbig <;>
            simp [Ty.size, Ty.shape, Scalar.bytes, Width.bytes] at hbig
        simp [cResults, noHidden, eWords, Convention.resultWords, ResultClass.wordCount, hr,
          cutResults, nw32, Nat.mod_eq_of_lt lt]
        rw [sz, show min 8 b = 8 by omega, show 8 * 8 = 64 from rfl, Nat.mod_eq_of_lt lt,
          Nat.mod_eq_of_lt lt]
      · simpa using lh
    · rw [spansEq]
      dsimp only
      simpa using finalsRepresent_append _ _ _ _ _
        (cA.finals outc.answer.bytesOut written _ hwr (Laid.append_left wf.1)).1
    · exact Memory.writeBuffers_regions _ _ _ _
    · intro a _ outside
      exact wf.2 a (by simpa [spansEq] using outside)

end Millipede.Lower.Sim

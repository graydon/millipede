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
  | _ :: _, _, _, h => by simpa [List.drop_drop, Nat.add_comm] using Laid.append_right h.2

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
    rw [readBytes_writeBuffers_apart words addr count bufs _ _ fun b m => apart b (.tail _ m)]
    exact readBytes_writeBytes_disjoint mem addr count _ buf.len _
      (by rw [List.length_take]; omega) (apart buf (.head _))

/-- Writing the answer over buffers changes no byte outside them. -/
private theorem writeBuffers_bytes (words : List Nat) (a : Nat)
    (bufs : List Buffer) (out : List UInt8) (mem : Memory)
    (outside : ∀ buf ∈ bufs, (buf.span words).contains a = false) :
    (mem.writeBuffers words bufs out).bytes a = mem.bytes a :=
  (Millipede.writeBuffers_bytes words a bufs mem mem out).2.1 fun buf m ⟨h1, h2⟩ => by
    have := outside buf m; simp [Buffer.span, Span.contains, h1, h2] at this

/-- Writing the answer over buffers that are apart lays it over each in turn. -/
private theorem laid_writeBuffers (words : List Nat) :
    ∀ (bufs : List Buffer) (out : List UInt8) (mem : Memory),
      bufs.Pairwise (fun b c => (b.span words).disjoint (c.span words) = true) →
        Laid (mem.writeBuffers words bufs out) mem words bufs out
  | [], _, _, _ => trivial
  | buf :: bufs, out, mem, apart => by
    rw [List.pairwise_cons] at apart; simp only [Memory.writeBuffers]
    refine ⟨?_, Laid.congr (fun b m => ?_) (laid_writeBuffers words bufs _ _ apart.2)⟩
    · rw [readBytes_writeBuffers_apart words _ _ bufs _ _ apart.1]
      exact readBytes_writeBytes_prefix _ _ _ _ (by rw [List.length_take]; omega)
    · exact readBytes_writeBytes_disjoint mem _ _ _ buf.len _
        (by rw [List.length_take]; omega) (by rw [Span.disjoint_comm]; exact apart.1 b m)

/-! ## The parameters one at a time -/

section Buffers

variable (width : Width) (words : List Nat) (index : Nat) (classes : List ParamClass) (tys : List Ty)

private theorem paramBuffers_none :
    paramBuffers width words index (.none :: classes) (.unit :: tys) =
      paramBuffers width words index classes tys :=
  rfl

private theorem paramBuffers_word (size : Nat) (ty : Ty) (noRef : ∀ ex t, ty ≠ .ref ex t)
    (noSlice : ∀ ex t, ty ≠ .slice ex t) :
    paramBuffers width words index (.word size :: classes) (ty :: tys) =
      paramBuffers width words (index + 1) classes tys := by
  cases ty with
  | ref => exact absurd rfl (noRef _ _)
  | slice => exact absurd rfl (noSlice _ _)
  | _ => rfl

private theorem paramBuffers_wide (ty : Ty) (noRef : ∀ ex t, ty ≠ .ref ex t)
    (noSlice : ∀ ex t, ty ≠ .slice ex t) :
    paramBuffers width words index (.wide :: classes) (ty :: tys) =
      paramBuffers width words (index + 2) classes tys := by
  cases ty with
  | ref => exact absurd rfl (noRef _ _)
  | slice => exact absurd rfl (noSlice _ _)
  | _ => rfl

private theorem paramBuffers_ref (ex : Bool) (target : Ty) :
    paramBuffers width words index (.ref :: classes) (.ref ex target :: tys) =
      let later := paramBuffers width words (index + 1) classes tys
      { later with
        inputs := ⟨index, target.size width⟩ :: later.inputs,
        outputs := if ex then ⟨index, target.size width⟩ :: later.outputs else later.outputs } :=
  rfl

private theorem paramBuffers_slice (ex : Bool) (elem : Ty) :
    paramBuffers width words index (.slice :: classes) (.slice ex elem :: tys) =
      let later := paramBuffers width words (index + 2) classes tys
      { later with
        inputs := ⟨index, words.getD (index + 1) 0 * elem.size width⟩ :: later.inputs,
        outputs :=
          if ex then ⟨index, words.getD (index + 1) 0 * elem.size width⟩ :: later.outputs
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
    fun b h => (List.mem_cons.1 h).elim (· ▸ Nat.le_refl _) (fun hm => by have := ge b hm; omega)⟩

/-- The buffers of parameters from `index` on: no other buffer is the call's output, the buffers it
writes are among those it reads, and the address words are at `index` or after. -/
private theorem paramBuffers_shape :
    ∀ (index : Nat) (classes : List ParamClass) (tys : List Ty),
      (paramBuffers width words index classes tys).output = none ∧
        (∀ b ∈ (paramBuffers width words index classes tys).outputs,
          b ∈ (paramBuffers width words index classes tys).inputs) ∧
        ∀ b ∈ (paramBuffers width words index classes tys).inputs, index ≤ b.addrArg
  | index, cls :: classes, ty :: tys => by
    obtain ⟨out, sub, ge⟩ := paramBuffers_shape (index + cls.wordCount) classes tys
    cases cls <;> cases ty <;> first
      | exact ⟨out, paramBuffers_shape_step (by decide) sub ge _⟩
      | exact ⟨out, sub, fun b h => Nat.le_trans (Nat.le_add_right _ _) (ge b h)⟩
  | _, [], _ | _, _ :: _, [] => by simp [paramBuffers]

/-- The address words of the buffers of parameters from `index` on are those of the buffers they
read, and they are at `index` or after. -/
private theorem paramBuffers_addrArgs (x : Nat) :
    x ∈ (paramBuffers width words index classes tys).addrArgs ↔
      ∃ b ∈ (paramBuffers width words index classes tys).inputs, b.addrArg = x := by
  obtain ⟨out, sub, -⟩ := paramBuffers_shape width words index classes tys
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
private theorem ofTy_none {width : Width} {k : Nat} {ty : Ty}
    (h : ParamClass.ofTy width k ty = .ok .none) : ty = .unit := by
  rcases ofTy_class h with ⟨-, rfl⟩ | ⟨_, c, _⟩ | ⟨c, _⟩ | ⟨_, _, c, _⟩ | ⟨_, _, c, _⟩ <;>
    first | cases c | rfl

/-- A parameter of class `word size` is a scalar or an aggregate of `size` bytes, at most a word,
neither a unit, a reference nor a slice. -/
public theorem ofTy_word {width : Width} {k size : Nat} {ty : Ty}
    (h : ParamClass.ofTy width k ty = .ok (.word size)) :
    ty ≠ .unit ∧ (∀ ex t, ty ≠ .ref ex t) ∧ (∀ ex e, ty ≠ .slice ex e) ∧
      ty.size width = size ∧ size ≤ width.bytes := by
  rcases ofTy_class h with ⟨c, _⟩ | ⟨_, hcls, -, sz, sm, byRef⟩ | ⟨c, _⟩ | ⟨_, _, c, _⟩ | ⟨_, _, c, _⟩
  · cases c
  · cases hcls
    exact ⟨fun eq => (by rw [eq] at h; cases h), fun _ _ eq => (by rw [eq] at byRef; cases byRef),
      fun _ _ eq => (by rw [eq] at byRef; cases byRef), sz, sm⟩
  all_goals cases c

/-- A parameter of class `ref` is a reference. -/
private theorem ofTy_ref {width : Width} {k : Nat} {ty : Ty}
    (h : ParamClass.ofTy width k ty = .ok .ref) : ∃ ex t, ty = .ref ex t := by
  rcases ofTy_class h with ⟨c, _⟩ | ⟨_, c, _⟩ | ⟨c, _⟩ | ⟨_, _, -, rfl, -⟩ | ⟨_, _, c, _⟩ <;>
    first | cases c | exact ⟨_, _, rfl⟩

/-- A parameter of class `slice` is a slice. -/
private theorem ofTy_slice {width : Width} {k : Nat} {ty : Ty}
    (h : ParamClass.ofTy width k ty = .ok .slice) : ∃ ex e, ty = .slice ex e := by
  rcases ofTy_class h with ⟨c, _⟩ | ⟨_, c, _⟩ | ⟨c, _⟩ | ⟨_, _, c, _⟩ | ⟨_, _, -, rfl, -⟩ <;>
    first | cases c | exact ⟨_, _, rfl⟩

/-- A parameter of class `wide` is a scalar wider than a word, of two words. -/
private theorem ofTy_wide {width : Width} {k : Nat} {ty : Ty}
    (h : ParamClass.ofTy width k ty = .ok .wide) :
    ty ≠ .unit ∧ (∀ ex t, ty ≠ .ref ex t) ∧ (∀ ex e, ty ≠ .slice ex e) ∧
      ∃ s, ty = .scalar s ∧ width.bytes < ty.size width ∧ ty.size width = 2 * width.bytes := by
  cases ty with
  | scalar s =>
    simp only [ParamClass.ofTy] at h; split at h <;> cases h; rename_i hlt
    have hsz : (Ty.scalar s).size width = 2 * width.bytes := by
      rcases width.valid with hw | hw <;> cases s <;>
        simp [Width.bytes, Scalar.bytes, Ty.size, Ty.shape, hw] at hlt ⊢
    exact ⟨nofun, fun _ _ => nofun, fun _ _ => nofun, s, rfl, by simpa [Ty.size, Ty.shape] using hlt, hsz⟩
  | _ => simp only [ParamClass.ofTy] at h; (repeat' split at h) <;> cases h

/-! ## What the parameters of a call of C show -/

private theorem paramBytes_ref (width : Width) (classes : List ParamClass) :
    Convention.paramBytes width (.ref :: classes) =
      width.bytes :: Convention.paramBytes width classes :=
  rfl

private theorem paramBytes_slice (width : Width) (classes : List ParamClass) :
    Convention.paramBytes width (.slice :: classes) =
      width.bytes :: width.bytes :: Convention.paramBytes width classes :=
  rfl

private theorem paramBytes_wide (width : Width) (classes : List ParamClass) :
    Convention.paramBytes width (.wide :: classes) =
      width.bytes :: width.bytes :: Convention.paramBytes width classes :=
  rfl

/-- A `Unit` crosses an extern call in no word. -/
private theorem externParam_unit {width : Width} {v : Val} {here : ExternParam}
    (h : externParam width .unit v = some here) : here = ⟨[], none, [], false⟩ := by
  simp only [externParam] at h; split at h <;> simp_all

/-- A scalar or an aggregate of one word crosses an extern call in the number of its bytes. -/
private theorem externParam_word {width : Width} {ty : Ty} {v : Val} {here : ExternParam} {size : Nat}
    (notUnit : ty ≠ .unit) (notRef : ∀ ex t, ty ≠ .ref ex t) (notSlice : ∀ ex e, ty ≠ .slice ex e)
    (sized : ty.size width = size) (small : size ≤ width.bytes)
    (h : externParam width ty v = some here) :
    ∃ bytes,
      ty.encode width v = some bytes ∧
        bytes.length = size ∧ here = ⟨[Layout.bytesToNat bytes], none, [], false⟩ := by
  have key : ∀ bytes, ty.encode width v = some bytes → bytes.length = size := fun bytes enc =>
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

/-- A wide scalar crosses an extern call in its low and high words. -/
private theorem externParam_wide {width : Width} {s : Scalar} {v : Val} {here : ExternParam}
    (wide : width.bytes < (Ty.scalar s).size width)
    (sized : (Ty.scalar s).size width = 2 * width.bytes)
    (h : externParam width (.scalar s) v = some here) :
    ∃ bytes,
      (Ty.scalar s).encode width v = some bytes ∧
        bytes.length = 2 * width.bytes ∧
          here =
            ⟨[Layout.bytesToNat (bytes.take width.bytes),
                Layout.bytesToNat (bytes.drop width.bytes)],
              none, [], false⟩ := by
  obtain ⟨bytes, enc, rfl⟩ := Option.map_eq_some_iff.1 h
  have len : bytes.length = 2 * width.bytes := (Layout.roundTrip _ _ _ _ enc).1.trans sized
  have notSmall : ¬bytes.length ≤ width.bytes := by omega
  exact ⟨bytes, enc, len, by simp [scalarWords, notSmall]⟩

/-- A reference crosses an extern call as the memory of its target. -/
private theorem externParam_ref {width : Width} {ex : Bool} {t : Ty} {v : Val} {here : ExternParam}
    (h : externParam width (.ref ex t) v = some here) :
    ∃ bytes, t.encode width v = some bytes ∧ here = ⟨[], some t, bytes, ex⟩ :=
  let ⟨bytes, enc, eq⟩ := Option.map_eq_some_iff.1 h;
  ⟨bytes, enc, eq.symm⟩

/-- A slice crosses an extern call as its length and the memory of its elements. -/
private theorem externParam_slice {width : Width} {ex : Bool} {e : Ty} {v : Val} {here : ExternParam}
    (h : externParam width (.slice ex e) v = some here) :
    ∃ elems bytes,
      v = .agg elems ∧
        (Ty.arr e elems.length).encode width v = some bytes ∧
        here = ⟨[elems.length], some (.arr e elems.length), bytes, ex⟩ := by
  simp only [externParam] at h; split at h
  · obtain ⟨bytes, enc, rfl⟩ := Option.map_eq_some_iff.1 h; exact ⟨_, bytes, rfl, enc, rfl⟩
  · cases h

/-- What the parameters of a call of C show, from the word `index` of the argument words `words`:
the event's words with the addresses of the buffers dropped, the bytes the buffers hold, that every
buffer is accessible, the spans of the buffers the call writes, and the final values of the
exclusive parameters once the answer's bytes are laid over their buffers in order. Proof-only
evidence. -/
private structure CAgree (width : Width) (mem : Memory) (words : List Nat) (index : Nat)
    (tys : List Ty) (classes : List ParamClass) (vals : List Val) (ps : List ExternParam) :
    Prop where
  /-- the event's words -/
  events :
    ∀ dropped : List Nat,
      (∀ x,
          index ≤ x →
            (x ∈ dropped ↔
              ∃ b ∈ (paramBuffers width words index classes tys).inputs, b.addrArg = x)) →
        keepWords dropped index
            (maskWords (Convention.paramBytes width classes) (words.drop index)) =
          ps.flatMap (·.words)
  /-- the bytes the buffers hold -/
  bytesIn :
    (paramBuffers width words index classes tys).inputs.flatMap
        (fun buf => mem.readBytes (buf.addr words) buf.len) =
      ps.flatMap (·.bytes)
  /-- every buffer is accessible -/
  access : (paramBuffers width words index classes tys).accessible words mem = true
  /-- the buffers the call writes are the exclusive spans -/
  spans :
    (paramBuffers width words index classes tys).outputs.map (·.span words) =
      (argsView width mem classes tys vals (words.drop index)).spans.filter (·.exclusive)
  /-- the final values -/
  finals :
    ∀ (out : List UInt8) (written : ExternFinals) (mem' : Memory),
      externFinals width ps out = some written →
        Laid mem' mem words (paramBuffers width words index classes tys).outputs out →
        finalsRepresent width mem' tys
              (argsView width mem classes tys vals (words.drop index)).spans written.finals =
            true ∧
          written.rest =
            out.drop ((paramBuffers width words index classes tys).outputs.map (·.len)).sum

/-- Spans after those of the parameters change nothing about the final values. -/
private theorem finalsRepresent_append (width : Width) (mem : Memory) :
    ∀ (tys : List Ty) (spans extra : List Span) (finals : List Val),
      finalsRepresent width mem tys spans finals = true →
        finalsRepresent width mem tys (spans ++ extra) finals = true
  | [], _, _, _, h => h
  | ty :: tys, spans, extra, finals, h => by
    cases ty <;> first
      | simpa [finalsRepresent] using
          finalsRepresent_append width mem tys spans extra finals (by simpa [finalsRepresent] using h)
      | (cases spans with
          | nil => simp [finalsRepresent] at h
          | cons span spans =>
            simp only [finalsRepresent, List.cons_append] at h ⊢; rename_i ex _
            cases ex
            · exact finalsRepresent_append width mem tys spans extra finals h
            · cases finals with
              | nil => simp at h
              | cons final finals =>
                first
                | (simp only [↓reduceIte, Bool.and_eq_true] at h ⊢
                   exact ⟨h.1, finalsRepresent_append width mem tys spans extra finals h.2⟩)
                | (cases final <;> simp only [↓reduceIte, Bool.and_eq_true, Bool.false_eq_true] at h ⊢
                   exact ⟨h.1, finalsRepresent_append width mem tys spans extra finals h.2⟩))

/-- A parameter that is neither a reference nor a slice adds no span or final value. -/
private theorem finalsRepresent_skip {width : Width} {ty : Ty} (notRef : ∀ ex t, ty ≠ .ref ex t)
    (notSlice : ∀ ex e, ty ≠ .slice ex e) (mem : Memory) (tys : List Ty) (spans : List Span)
    (finals : List Val) :
    finalsRepresent width mem (ty :: tys) spans finals =
      finalsRepresent width mem tys spans finals := by
  cases ty with
  | ref ex t => exact absurd rfl (notRef ex t)
  | slice ex e => exact absurd rfl (notSlice ex e)
  | _ => simp [finalsRepresent]

/-- A parameter that is neither a reference nor a slice, passed in one word, passes no span, and the
word represents it when its low bytes are the value's encoding. -/
private theorem paramView_word {width : Width} {ty : Ty} (notRef : ∀ ex t, ty ≠ .ref ex t)
    (notSlice : ∀ ex e, ty ≠ .slice ex e) (mem : Memory) (size : Nat) (v : Val) (w : Nat)
    {bytes : List UInt8} (enc : ty.encode width v = some bytes) :
    paramView width mem (.word size) ty v [w] =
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
    (hd : ∀ x, index ≤ x →
      (x ∈ dropped ↔ ∃ b ∈ (⟨index, len⟩ :: later.inputs : List Buffer), b.addrArg = x)) :
    ∀ x, index + step ≤ x → (x ∈ dropped ↔ ∃ b ∈ later.inputs, b.addrArg = x) := by
  intro x hx; rw [hd x (by omega)]; simp only [List.mem_cons]
  refine ⟨fun ⟨b, hm, he⟩ => ?_, fun ⟨b, hm, he⟩ => ⟨b, Or.inr hm, he⟩⟩
  rcases hm with rfl | hm
  · dsimp only at he; omega
  · exact ⟨b, hm, he⟩

private theorem drop_cons {words : List Nat} {index w : Nat} {rest : List Nat}
    (hws : words.drop index = w :: rest) : words.drop (index + 1) = rest ∧ words.getD index 0 = w :=
  ⟨by simpa [List.drop_drop, Nat.add_comm] using congrArg (List.drop 1) hws, by
    have := congrArg (·[0]?) hws
    simp only [List.getElem?_drop, List.getElem?_cons_zero, Nat.add_zero] at this
    rw [List.getD_eq_getElem?_getD, this]; rfl⟩

private theorem cAgree_buf_tail {width : Width} {mem : Memory} {words : List Nat}
    {index step n addr : Nat} {ex : Bool} {bytes : List UInt8} {tys : List Ty}
    {classes : List ParamClass} {vals : List Val} {ps : List ExternParam} {cls : ParamClass}
    {ty : Ty} {v : Val}
    (ih : CAgree width mem words (index + step) tys classes vals ps)
    (hbuf : paramBuffers width words index (cls :: classes) (ty :: tys) =
      { paramBuffers width words (index + step) classes tys with
        inputs := ⟨index, n⟩ :: (paramBuffers width words (index + step) classes tys).inputs,
        outputs := if ex then ⟨index, n⟩ :: (paramBuffers width words (index + step) classes tys).outputs
          else (paramBuffers width words (index + step) classes tys).outputs })
    (hout : (paramBuffers width words (index + step) classes tys).output = none)
    (hget : words.getD index 0 = addr) (lenB : n = bytes.length)
    (read : mem.readBytes addr bytes.length = bytes)
    (hacc : (if ex = true then mem.writable addr bytes.length else mem.readable addr bytes.length) = true)
    (spansEq : (argsView width mem (cls :: classes) (ty :: tys) (v :: vals) (words.drop index)).spans =
      ⟨addr, bytes.length, ex⟩ :: (argsView width mem classes tys vals (words.drop (index + step))).spans) :
    (paramBuffers width words index (cls :: classes) (ty :: tys)).inputs.flatMap
          (fun buf => mem.readBytes (buf.addr words) buf.len) = bytes ++ ps.flatMap (·.bytes) ∧
      (paramBuffers width words index (cls :: classes) (ty :: tys)).accessible words mem = true ∧
      (paramBuffers width words index (cls :: classes) (ty :: tys)).outputs.map (·.span words) =
        (argsView width mem (cls :: classes) (ty :: tys) (v :: vals) (words.drop index)).spans.filter
          (·.exclusive) := by
  have read' : mem.readBytes ((⟨index, n⟩ : Buffer).addr words) (⟨index, n⟩ : Buffer).len = bytes := by
    simp only [Buffer.addr, hget, lenB]; exact read
  have buf0 : (⟨index, n⟩ : Buffer).span words = ⟨addr, bytes.length, true⟩ := by
    simp only [Buffer.span, Buffer.addr, hget, lenB]
  refine ⟨?_, ?_, ?_⟩
  · simp only [hbuf, List.flatMap_cons, read']; exact congrArg (bytes ++ ·) ih.bytesIn
  · rw [hbuf]; exact cAgree_access hout ih.access hget hacc lenB
  · cases ex <;> simpa [hbuf, spansEq, buf0, List.filter_cons] using ih.spans

private theorem cAgree_finals_ex {width : Width} {mem mem' : Memory} {words : List Nat}
    {index step n addr : Nat} {bytes : List UInt8} {tys : List Ty} {classes : List ParamClass}
    {vals : List Val} {laterPs : List ExternParam} {out : List UInt8} {ty : Ty} {final : Val}
    {laterFinals : ExternFinals} {b : Bool}
    (ih : CAgree width mem words (index + step) tys classes vals laterPs)
    (hlater : externFinals width laterPs (out.drop bytes.length) = some laterFinals)
    (hget : words.getD index 0 = addr) (lenB : n = bytes.length)
    (read : mem.readBytes addr bytes.length = bytes)
    (laid : Laid mem' mem words
      (⟨index, n⟩ :: (paramBuffers width words (index + step) classes tys).outputs) out)
    (hrep : finalsRepresent width mem' (ty :: tys)
        (⟨addr, bytes.length, true⟩ ::
          (argsView width mem classes tys vals (words.drop (index + step))).spans)
        (final :: laterFinals.finals) =
      (b && finalsRepresent width mem' tys
        (argsView width mem classes tys vals (words.drop (index + step))).spans laterFinals.finals))
    (hp : mem'.readBytes addr bytes.length =
        out.take bytes.length ++ bytes.drop (out.take bytes.length).length →
      (out.take bytes.length ++ bytes.drop (out.take bytes.length).length).length = bytes.length →
      b = true) :
    finalsRepresent width mem' (ty :: tys)
        (⟨addr, bytes.length, true⟩ ::
          (argsView width mem classes tys vals (words.drop (index + step))).spans)
        (final :: laterFinals.finals) = true ∧
      laterFinals.rest = out.drop
        ((⟨index, n⟩ :: (paramBuffers width words (index + step) classes tys).outputs).map (·.len)).sum := by
  obtain ⟨lb0, laidRest⟩ := laid
  have lenE : (out.take bytes.length ++ bytes.drop (out.take bytes.length).length).length = bytes.length := by
    simp only [List.length_append, List.length_take, List.length_drop]; omega
  simp only [Buffer.addr, hget, lenB, read] at lb0
  have ih' := ih.finals (out.drop bytes.length) laterFinals mem' hlater (by simpa [lenB] using laidRest)
  exact ⟨by rw [hrep, Bool.and_eq_true]; exact ⟨hp lb0 lenE, ih'.1⟩, by simp [lenB, ih'.2, List.drop_drop]⟩

private theorem not_in_dropped (k : Nat) {dropped : List Nat} {inputs : List Buffer}
    (hne : ∀ b ∈ inputs, b.addrArg ≠ k) (hd : k ∈ dropped → ∃ b ∈ inputs, b.addrArg = k) :
    k ∉ dropped :=
  fun mem => let ⟨b, hb, eq⟩ := hd mem; hne b hb eq

private theorem cAgree_skip (step : Nat) {width : Width} {mem : Memory} {words : List Nat}
    {index : Nat} {tys : List Ty} {classes : List ParamClass} {vals : List Val}
    {ps : List ExternParam} {cls : ParamClass} {ty : Ty} {v : Val} {ws : List Nat}
    (ih : CAgree width mem words (index + step) tys classes vals ps)
    (notRef : ∀ ex t, ty ≠ .ref ex t) (notSlice : ∀ ex e, ty ≠ .slice ex e)
    (hb : paramBuffers width words index (cls :: classes) (ty :: tys) =
      paramBuffers width words (index + step) classes tys)
    (hspans :
      (argsView width mem (cls :: classes) (ty :: tys) (v :: vals) (words.drop index)).spans =
        (argsView width mem classes tys vals (words.drop (index + step))).spans)
    (hevents :
      ∀ dropped : List Nat,
        (∀ x, index ≤ x →
          (x ∈ dropped ↔
            ∃ b ∈ (paramBuffers width words index (cls :: classes) (ty :: tys)).inputs,
              b.addrArg = x)) →
          keepWords dropped index
              (maskWords (Convention.paramBytes width (cls :: classes)) (words.drop index)) =
            ws ++ ps.flatMap (·.words)) :
    CAgree width mem words index (ty :: tys) (cls :: classes) (v :: vals)
      (⟨ws, none, [], false⟩ :: ps) :=
  ⟨hevents, by simpa [hb] using ih.bytesIn, by simpa [hb] using ih.access,
    by simpa [hb, hspans] using ih.spans, fun out written mem' h laid => by
      simp only [externFinals] at h
      rw [hspans, finalsRepresent_skip notRef notSlice]
      simpa [hb] using ih.finals out written mem' h (by simpa [hb] using laid)⟩

private theorem cAgree_wide {width : Width} {mem : Memory} {words : List Nat}
    {index k : Nat} {tys : List Ty} {classes : List ParamClass} {vals : List Val}
    {ps : List ExternParam} {ty : Ty} {v : Val} {here : ExternParam}
    (clsOk : ParamClass.ofTy width k ty = .ok .wide)
    (hereOk : externParam width ty v = some here)
    (view : (paramView width mem .wide ty v ((words.drop index).take 2)).represents = true)
    (ih : CAgree width mem words (index + 2) tys classes vals ps) :
    CAgree width mem words index (ty :: tys) (.wide :: classes) (v :: vals) (here :: ps) := by
  obtain ⟨_, notRef, notSlice, s, rfl, wide, sized⟩ := ofTy_wide clsOk
  obtain ⟨bytes, enc, _, rfl⟩ := externParam_wide wide sized hereOk
  have hb := paramBuffers_wide width words index classes tys (.scalar s) notRef notSlice
  obtain ⟨w0, w1, rest, hws⟩ : ∃ w0 w1 rest, words.drop index = w0 :: w1 :: rest := by
    cases h : words.drop index with
    | nil => simp [paramView, h] at view
    | cons w0 r => cases r with | nil => simp [paramView, h] at view | cons w1 rest => exact ⟨w0, w1, rest, rfl⟩
  obtain ⟨hdrop1, -⟩ := drop_cons hws; obtain ⟨hdrop, -⟩ := drop_cons hdrop1
  simp only [hws, List.take_succ_cons, List.take_zero, paramView, enc, Bool.and_eq_true, beq_iff_eq] at view
  obtain ⟨⟨-, hw0⟩, hw1⟩ := view
  have hspans :
      (argsView width mem (.wide :: classes) (.scalar s :: tys) (v :: vals) (words.drop index)).spans =
        (argsView width mem classes tys vals (words.drop (index + 2))).spans := by
    simp [argsView, paramView, enc, hws, hdrop, ParamClass.wordCount]
  obtain ⟨-, -, ge⟩ := paramBuffers_shape width words (index + 2) classes tys
  refine cAgree_skip 2 ih notRef notSlice hb hspans fun dropped hd => ?_
  have f0 := not_in_dropped index (fun b hbm => by have := ge b hbm; omega)
    fun m => by simpa [hb] using (hd index (Nat.le_refl _)).1 m
  have f1 := not_in_dropped (index + 1) (fun b hbm => by have := ge b hbm; omega)
    fun m => by simpa [hb] using (hd (index + 1) (by omega)).1 m
  have := ih.events dropped (fun x hx => by simpa [hb] using hd x (by omega))
  simp only [hdrop] at this
  simpa [paramBytes_wide, maskWords, hws, keepWords, f0, f1, hw0, hw1] using this

private theorem cAgree_word {width : Width} {mem : Memory} {words : List Nat}
    {index k size : Nat} {tys : List Ty} {classes : List ParamClass} {vals : List Val}
    {ps : List ExternParam} {ty : Ty} {v : Val} {here : ExternParam}
    (clsOk : ParamClass.ofTy width k ty = .ok (.word size))
    (hereOk : externParam width ty v = some here)
    (view : (paramView width mem (.word size) ty v ((words.drop index).take 1)).represents = true)
    (ih : CAgree width mem words (index + 1) tys classes vals ps) :
    CAgree width mem words index (ty :: tys) (.word size :: classes) (v :: vals) (here :: ps) := by
  obtain ⟨notUnit, notRef, notSlice, sized, small⟩ := ofTy_word clsOk
  obtain ⟨bytes, enc, _, rfl⟩ := externParam_word notUnit notRef notSlice sized small hereOk
  have hb := paramBuffers_word width words index classes tys size ty notRef notSlice
  obtain ⟨w, rest, hws⟩ : ∃ w rest, words.drop index = w :: rest := by
    cases h : words.drop index with | nil => simp [paramView, h] at view | cons w rest => exact ⟨w, rest, rfl⟩
  obtain ⟨hdrop, -⟩ := drop_cons hws
  simp only [hws, List.take_succ_cons, List.take_zero, paramView_word notRef notSlice mem size v w enc, beq_iff_eq] at view
  have hspans :
      (argsView width mem (.word size :: classes) (ty :: tys) (v :: vals) (words.drop index)).spans =
        (argsView width mem classes tys vals (words.drop (index + 1))).spans := by
    simp [argsView, paramView_word notRef notSlice mem size v w enc, hws, hdrop, ParamClass.wordCount]
  have ge := (paramBuffers_shape width words (index + 1) classes tys).2.2
  refine cAgree_skip 1 ih notRef notSlice hb hspans fun dropped hd => ?_
  have f0 := not_in_dropped index (fun b hbm => by have := ge b hbm; omega)
    fun m => by simpa [hb] using (hd index (Nat.le_refl _)).1 m
  have := ih.events dropped (fun x hx => by simpa [hb] using hd x (by omega))
  simp only [hdrop] at this
  simpa [Convention.paramBytes, maskWords, hws, keepWords, f0, view] using this

private theorem cAgree_ref {width : Width} {mem : Memory} {words : List Nat}
    {index k : Nat} {tys : List Ty} {classes : List ParamClass} {vals : List Val}
    {ps : List ExternParam} {ty : Ty} {v : Val} {here : ExternParam}
    (clsOk : ParamClass.ofTy width k ty = .ok .ref)
    (hereOk : externParam width ty v = some here)
    (view : (paramView width mem .ref ty v ((words.drop index).take 1)).represents = true)
    (ih : CAgree width mem words (index + 1) tys classes vals ps) :
    CAgree width mem words index (ty :: tys) (.ref :: classes) (v :: vals) (here :: ps) := by
  obtain ⟨ex, t, rfl⟩ := ofTy_ref clsOk; obtain ⟨bytes, enc, rfl⟩ := externParam_ref hereOk
  have blen : bytes.length = t.size width := (Layout.roundTrip _ _ _ _ enc).1
  have hb := paramBuffers_ref width words index classes tys ex t
  obtain ⟨w, rest, hws⟩ : ∃ w rest, words.drop index = w :: rest := by
    cases h : words.drop index with | nil => simp [paramView, h] at view | cons w rest => exact ⟨w, rest, rfl⟩
  obtain ⟨hdrop, hget⟩ := drop_cons hws
  simp only [hws, List.take_succ_cons, List.take_zero, paramView, enc, Bool.and_eq_true, decide_eq_true_eq] at view
  have held2 : mem.readBytes w bytes.length = bytes ∧
      (if ex = true then mem.writable w bytes.length else mem.readable w bytes.length) = true := by
    simpa [holdsBytes] using view.1
  have spansEq :
      (argsView width mem (.ref :: classes) (.ref ex t :: tys) (v :: vals) (words.drop index)).spans =
        ⟨w, bytes.length, ex⟩ :: (argsView width mem classes tys vals (words.drop (index + 1))).spans := by
    simp [argsView, paramView, hws, hdrop, enc, ParamClass.wordCount]
  obtain ⟨out, -, -⟩ := paramBuffers_shape width words (index + 1) classes tys
  obtain ⟨hBytes, hAcc, hSpans⟩ := cAgree_buf_tail ih hb out hget blen.symm held2.1 held2.2 spansEq
  refine ⟨fun dropped hd => ?_, hBytes, hAcc, hSpans, fun out written mem' h laid => ?_⟩
  · have inD : index ∈ dropped := (hd index (Nat.le_refl _)).2 ⟨⟨index, t.size width⟩, by simp [hb], rfl⟩
    have := ih.events dropped (cAgree_hd (Nat.le_refl 1) (by simp only [hb] at hd; exact hd))
    rw [hdrop] at this; simp [paramBytes_ref, maskWords, hws, keepWords, inD, this]
  · rw [spansEq]; simp only [hb] at laid ⊢
    cases ex
    · simp only [externFinals, Bool.false_eq_true, ↓reduceIte] at h laid ⊢
      simpa [finalsRepresent] using ih.finals out written mem' h laid
    · simp only [externFinals, ↓reduceIte] at h laid
      split at h
      · rename_i final later' finalOk laterOk'; cases h
        exact cAgree_finals_ex ih laterOk' hget blen.symm held2.1 laid
          (by simp only [finalsRepresent, ↓reduceIte]; rfl)
          fun hmem hlen => by simp only [ofBytes_encode finalOk, hmem, hlen, beq_self_eq_true]
      · cases h

private theorem cAgree_slice {width : Width} {mem : Memory} {words : List Nat}
    (bounded : ∀ w ∈ words, w < 2 ^ width.bits)
    {index k : Nat} {tys : List Ty} {classes : List ParamClass} {vals : List Val}
    {ps : List ExternParam} {ty : Ty} {v : Val} {here : ExternParam}
    (clsOk : ParamClass.ofTy width k ty = .ok .slice)
    (hereOk : externParam width ty v = some here)
    (view : (paramView width mem .slice ty v ((words.drop index).take 2)).represents = true)
    (ih : CAgree width mem words (index + 2) tys classes vals ps) :
    CAgree width mem words index (ty :: tys) (.slice :: classes) (v :: vals) (here :: ps) := by
  obtain ⟨ex, elem, rfl⟩ := ofTy_slice clsOk
  obtain ⟨elems, bytes, rfl, enc, rfl⟩ := externParam_slice hereOk
  have blen : bytes.length = elems.length * elem.size width := (Layout.roundTrip _ _ _ _ enc).1
  have hb := paramBuffers_slice width words index classes tys ex elem
  obtain ⟨a, l, rest, hws⟩ : ∃ a l rest, words.drop index = a :: l :: rest := by
    cases h : words.drop index with
    | nil => simp [paramView, h] at view
    | cons a r => cases r with | nil => simp [paramView, h] at view | cons l rest => exact ⟨a, l, rest, rfl⟩
  obtain ⟨hdrop1, hget⟩ := drop_cons hws; obtain ⟨hdrop, hget1⟩ := drop_cons hdrop1
  have lMem : l ∈ words := List.mem_of_mem_drop (by rw [hws]; simp)
  simp only [hws, List.take_succ_cons, List.take_zero, paramView, enc, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq] at view
  obtain ⟨⟨lenEq, held⟩, -⟩ := view
  have held2 : mem.readBytes a bytes.length = bytes ∧
      (if ex = true then mem.writable a bytes.length else mem.readable a bytes.length) = true := by
    simpa [holdsBytes] using held
  have spansEq :
      (argsView width mem (.slice :: classes) (.slice ex elem :: tys) (.agg elems :: vals)
          (words.drop index)).spans =
        ⟨a, bytes.length, ex⟩ :: (argsView width mem classes tys vals (words.drop (index + 2))).spans := by
    simp [argsView, paramView, hws, hdrop, enc, ParamClass.wordCount]
  have lenB : l * elem.size width = bytes.length := by rw [blen, lenEq]
  obtain ⟨out, -, ge⟩ := paramBuffers_shape width words (index + 2) classes tys
  simp only [hget1] at hb
  obtain ⟨hBytes, hAcc, hSpans⟩ := cAgree_buf_tail ih hb out hget lenB held2.1 held2.2 spansEq
  refine ⟨fun dropped hd => ?_, hBytes, hAcc, hSpans, fun out written mem' h laid => ?_⟩
  · have inD : index ∈ dropped :=
      (hd index (Nat.le_refl _)).2 ⟨⟨index, l * elem.size width⟩, by simp [hb], rfl⟩
    have notD := not_in_dropped (index + 1)
      (fun b hbm => by
        simp only [hb, List.mem_cons] at hbm
        rcases hbm with rfl | hbm
        · dsimp only; omega
        · have := ge b hbm; omega)
      fun m => (hd (index + 1) (by omega)).1 m
    have := ih.events dropped (cAgree_hd (by omega) (by simp only [hb] at hd; exact hd))
    rw [hdrop] at this
    have lt : elems.length < 2 ^ width.bits := lenEq ▸ bounded l lMem
    have hbits : 8 * width.bytes = width.bits := by
      rcases width.valid with h | h <;> simp [Width.bytes, h]
    simp [paramBytes_slice, maskWords, hws, keepWords, inD, notD, this, lenEq, hbits,
      Nat.mod_eq_of_lt lt]
  · rw [spansEq]; simp only [hb] at laid ⊢
    cases ex
    · simp only [externFinals, Bool.false_eq_true, ↓reduceIte] at h laid ⊢
      simpa [finalsRepresent] using ih.finals out written mem' h laid
    · simp only [externFinals, ↓reduceIte] at h laid
      split at h
      · rename_i final later' finalOk laterOk'; cases h
        have encF := ofBytes_encode finalOk
        obtain ⟨fe, rfl, feLen⟩ : ∃ fe, final = .agg fe ∧ fe.length = elems.length := by
          cases final <;> simp_all [Ty.encode]
        exact cAgree_finals_ex ih laterOk' hget lenB held2.1 laid
          (by simp only [finalsRepresent, ↓reduceIte]; rfl)
          fun hmem hlen => by simp only [feLen, encF, hmem, hlen, beq_self_eq_true]
      · cases h

private theorem cAgree (width : Width) (mem : Memory) (words : List Nat)
    (bounded : ∀ w ∈ words, w < 2 ^ width.bits) :
    ∀ (tys : List Ty) (k index : Nat) (classes : List ParamClass) (vals : List Val)
      (ps : List ExternParam),
      paramClasses width k tys = .ok classes →
        (argsView width mem classes tys vals (words.drop index)).represents = true →
        externParams width tys vals = some ps → CAgree width mem words index tys classes vals ps
  | [], k, index, classes, vals, ps, classesOk, view, extern => by
    simp only [paramClasses, Except.ok.injEq] at classesOk; subst classesOk
    cases vals with
    | cons => simp [argsView] at view
    | nil =>
      simp only [externParams, Option.some.injEq] at extern; subst extern
      cases hw : words.drop index with
      | cons => simp [argsView, hw] at view
      | nil =>
        refine ⟨fun _ _ => by simp [Convention.paramBytes, maskWords, keepWords, hw],
          by simp [paramBuffers], by simp [paramBuffers, SyscallBuffers.accessible, SyscallBuffers.writes],
          by simp [paramBuffers, argsView, hw], fun _ _ _ h _ => ?_⟩
        simp only [externFinals, Option.some.injEq] at h; subst h
        simp [finalsRepresent, paramBuffers]
  | ty :: tys, k, index, classes, vals, ps, classesOk, view, extern => by
    obtain ⟨cls, clsOk, classes, restOk, rfl⟩ := by
      simpa only [paramClasses, except_bind_ok, pure, Except.pure, Except.ok.injEq] using classesOk
    cases vals with
    | nil => simp [argsView] at view
    | cons v vals =>
      simp only [argsView, Bool.and_eq_true] at view; simp only [externParams] at extern
      split at extern <;> cases extern
      next here later hereOk laterOk =>
        have ih :=
          cAgree width mem words bounded tys (k + 1) (index + cls.wordCount) classes vals later
            restOk (by simpa [List.drop_drop, Nat.add_comm] using view.2) laterOk
        cases cls with
        | wide =>
          exact cAgree_wide clsOk hereOk
            (by simpa [ParamClass.wordCount, List.drop_drop] using view.1) ih
        | none =>
          obtain rfl := ofTy_none clsOk; obtain rfl := externParam_unit hereOk
          simp only [ParamClass.wordCount, Nat.add_zero] at ih
          have hb := paramBuffers_none width words index classes tys
          have hspans :
            (argsView width mem (.none :: classes) (.unit :: tys) (v :: vals)
                  (words.drop index)).spans =
              (argsView width mem classes tys vals (words.drop index)).spans := by
            simp [argsView, paramView, ParamClass.wordCount]
          exact cAgree_skip 0 ih (fun _ _ => nofun) (fun _ _ => nofun) hb hspans fun dropped hd => by
            simpa [hb, Convention.paramBytes] using ih.events dropped (by simpa [hb] using hd)
        | word size =>
          exact cAgree_word clsOk hereOk
            (by simpa [ParamClass.wordCount, List.drop_drop] using view.1) ih
        | ref => exact cAgree_ref clsOk hereOk view.1 ih
        | slice => exact cAgree_slice bounded clsOk hereOk view.1 ih

/-! ## The result -/

/-- A result of class `none` takes no bytes. -/
private theorem resultClass_none {width : Width} {ty : Ty}
    (h : ResultClass.ofTy width ty = .ok .none) : ty.size width = 0 := by
  rcases (ofTy_ok h).2 with ⟨-, sz⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ <;>
    first
    | cases c
    | exact sz

/-- A result of class `words count bytes` has that many bytes, which fit in `count` words. -/
private theorem resultClass_words {width : Width} {ty : Ty} {count bytes : Nat}
    (h : ResultClass.ofTy width ty = .ok (.words count bytes)) :
    ty.size width = bytes ∧
      0 < bytes ∧
        (count = 1 ∧ bytes ≤ width.bytes ∨
          count = 2 ∧ width.bytes < bytes ∧ bytes ≤ 2 * width.bytes) := by
  rcases (ofTy_ok h).2 with ⟨c, _⟩ | ⟨c, pos, le⟩ | ⟨c, gt, le⟩ | ⟨c, _⟩
  · cases c
  · cases c; exact ⟨rfl, pos, .inl ⟨rfl, le⟩⟩
  · cases c; exact ⟨rfl, by omega, .inr ⟨rfl, gt, le⟩⟩
  · cases c

/-- A result of class `hidden bytes` has more than two words of bytes. -/
private theorem resultClass_hidden {width : Width} {ty : Ty} {bytes : Nat}
    (h : ResultClass.ofTy width ty = .ok (.hidden bytes)) :
    ty.size width = bytes ∧ 2 * width.bytes < bytes := by
  rcases (ofTy_ok h).2 with ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, gt⟩ <;> cases c
  exact ⟨rfl, gt⟩

private theorem mod_mod_lt_bits (width : Width) (x : Nat) {k : Nat} (hk : k ≤ width.bytes) :
    x % 2 ^ width.bits % 2 ^ (8 * k) % 2 ^ width.bits = x % 2 ^ (8 * k) := by
  have hkbits : 8 * k ≤ width.bits := by
    rcases width.valid with hw | hw <;> simp [Width.bytes, hw] at hk ⊢ <;> omega
  have h1 : x % 2 ^ width.bits % 2 ^ (8 * k) = x % 2 ^ (8 * k) :=
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hkbits)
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
    Layout.window
        (Memory.natBytes n width.bytes ++ Memory.natBytes (n / 256 ^ width.bytes) s) 0
        width.bytes =
      Memory.natBytes n width.bytes := by
    simp only [Layout.window, List.drop_zero];
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have e1 :
    Layout.window
        (Memory.natBytes n width.bytes ++ Memory.natBytes (n / 256 ^ width.bytes) s)
        width.bytes width.bytes =
      Memory.natBytes (n / 256 ^ width.bytes) s := by
    simp only [Layout.window]; rw [List.drop_left' lw, List.take_of_length_le (by omega)]
  have two : List.range 2 = [0, 1] := rfl
  simp only [resultWords, two, List.map_cons, List.map_nil, natBytes_add, Nat.mul_zero, Nat.mul_one,
    e0, e1, Layout.bytesToNat_natBytes]

/-- A result of one or two words, which a C function returns in the result registers with
whatever it leaves above the result's bytes, is read from them as the result's encoding. -/
private theorem result_words {width : Width} {sig : Sig} {v : Val} {n count bytes : Nat}
    {words : List Nat} {mem : Memory}
    (cls : ResultClass.ofTy width sig.result = .ok (.words count bytes))
    (enc : sig.result.encode width v = some (Memory.natBytes n bytes)) :
    resultRepresents width (.words count bytes) sig.result v words
        ((cutResults width sig
              (if count = 2 then
                [BitVec.ofNat width.bits n, BitVec.ofNat width.bits (n / 2 ^ width.bits)]
              else [BitVec.ofNat width.bits n].take count)).map
          (·.toNat))
        mem =
      true := by
  obtain ⟨hsize, pos, hc⟩ := resultClass_words cls
  have hpow : (256 : Nat) ^ width.bytes = 2 ^ width.bits := by
    rcases width.valid with hw | hw <;> simp [Width.bytes, hw] <;> decide
  have hdvd32 : 2 ^ 32 ∣ 2 ^ width.bits :=
    Nat.pow_dvd_pow 2 (by rcases width.valid with hw | hw <;> simp [hw])
  have h4le : 4 ≤ width.bytes := by rcases width.valid with hw | hw <;> simp [Width.bytes, hw]
  simp only [resultRepresents, enc, beq_iff_eq]
  rcases hc with ⟨rfl, small⟩ | ⟨rfl, big, le⟩
  · by_cases w32 : sig.result = .scalar .i32 ∨ sig.result = .scalar .u32
    · have hsz : bytes = 4 := by
        rcases w32 with h | h <;> rw [h] at hsize <;>
          simpa [Ty.size, Ty.shape, Scalar.bytes] using hsize.symm
      subst hsz; have lt32 : n % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
      rcases width.valid with hw | hw
      · simp only [resultWordsFor, hw, w32, true_and, ↓reduceIte, resultWords_one width n 4 small,
          cutResults, hsize, show (1 : Nat) ≠ 2 by omega, List.take_succ_cons, List.take_zero,
          List.mapIdx_cons, List.mapIdx_nil, List.map_cons, List.map_nil, BitVec.toNat_ofNat,
          Nat.mul_zero, Nat.sub_zero, show min width.bytes 4 = 4 by omega,
          show (256 : Nat) ^ 4 = 2 ^ 32 by decide]
        simp [Nat.mod_eq_of_lt lt32]
      · have hw' : width = .w64 := by cases width; simp at hw; subst hw; rfl
        have lt64 : Scalar.word .w64 .i32 (n % 2 ^ 32) < 2 ^ 64 := by
          dsimp [Scalar.word]; split <;> omega
        rw [hw'] at hsize ⊢
        simp only [resultWordsFor, cutResults, hsize, w64_bits, w64_bytes, w32,
          Layout.bytesToNat_natBytes, show (256 : Nat) ^ 4 = 2 ^ 32 by decide,
          show (1 : Nat) ≠ 2 by omega, List.take_succ_cons, List.take_zero, List.mapIdx_cons,
          List.mapIdx_nil, List.map_cons, List.map_nil, BitVec.toNat_ofNat, Nat.mul_zero,
          Nat.sub_zero, show min 8 4 = 4 by decide, true_and, ↓reduceIte, List.cons.injEq, and_true]
        rw [Nat.mod_mod_of_dvd _ (by decide : 2 ^ 32 ∣ 2 ^ 64), Nat.mod_eq_of_lt lt64]
    · simp only [resultWordsFor, w32, and_false, ↓reduceIte, resultWords_one width n bytes small,
        cutResults, hsize, List.take_succ_cons, List.take_zero, List.mapIdx_cons,
        List.mapIdx_nil, List.map_cons, List.map_nil, BitVec.toNat_ofNat, Nat.mul_zero,
        Nat.sub_zero, show (1 : Nat) ≠ 2 by omega, ↓reduceIte, List.cons.injEq, and_true,
        show min width.bytes bytes = bytes by omega, Nat.pow_mul]
      simpa [Nat.pow_mul] using mod_mod_lt_bits width n small
  · obtain ⟨s, rfl⟩ : ∃ s, bytes = width.bytes + s := ⟨bytes - width.bytes, by omega⟩
    have nw32 : ¬(sig.result = .scalar .i32 ∨ sig.result = .scalar .u32) := by
      rintro (h | h) <;> rw [h] at hsize <;> simp [Ty.size, Ty.shape, Scalar.bytes] at hsize <;>
        omega
    simp only [resultWordsFor, show (2 : Nat) ≠ 1 by omega, ↓reduceIte,
      resultWords_two width n s (by omega), cutResults, hsize, nw32, and_false, List.mapIdx_cons,
      List.mapIdx_nil, List.map_cons, List.map_nil, BitVec.toNat_ofNat, Nat.mul_zero, Nat.sub_zero,
      List.cons.injEq, and_true, show width.bytes + s - width.bytes * (0 + 1) = s by omega,
      show min width.bytes (width.bytes + s) = width.bytes by omega,
      show min width.bytes s = s by omega, hpow,
      show (256 : Nat) ^ s = 2 ^ (8 * s) by rw [Nat.pow_mul]]
    have hbits : 8 * width.bytes = width.bits := by
      rcases width.valid with hw | hw <;> simp [Width.bytes, hw]
    exact ⟨by rw [hbits]; simp, mod_mod_lt_bits width (n / 2 ^ width.bits) (by omega)⟩

/-! ## The call -/

/-- The result of an extern call whose result has at most two words is the encoding of the low
bytes of the answer's word. -/
private theorem externResult_encode {width : Width} {ty : Ty} {answer : ExternAnswer}
    {rest : List UInt8} {result : Val} (small : ty.size width ≤ 2 * width.bytes)
    (h : externResult width ty answer rest = some result) :
    ty.encode width result = some (Memory.natBytes answer.result (ty.size width)) := by
  simp only [externResult, small, ↓reduceIte] at h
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

private structure CCallSetup where
  width : Width
  oracle : Oracle
  addr : Nat
  sym : String
  sig : Sig
  conv : Convention
  world : World
  words : List Nat
  mem : Memory
  vals : List Val
  ps : List ExternParam
  outc : ExternOutcome
  written : ExternFinals
  result : Val
  resultOk : ResultClass.ofTy width sig.result = .ok conv.result
  argNats : (words.map (BitVec.ofNat width.bits)).map (·.toNat) = words
  lenOk : words.length = conv.argWords
  argsRep : (argsView width mem conv.params sig.params vals (paramWords conv words)).represents = true
  hiddenOk : (match (hiddenSpan conv words).toList with
    | [span] => mem.writable span.addr span.len && decide (span.addr + span.len ≤ 2 ^ width.bits)
    | _ => true) = true
  apartOk : exclusiveApart ((argsView width mem conv.params sig.params vals (paramWords conv words)).spans ++
    (hiddenSpan conv words).toList) = true
  paramsOk : paramClasses width 0 sig.params = .ok conv.params
  hps : externParams width sig.params vals = some ps
  bounded : ∀ w ∈ words, w < 2 ^ width.bits
  hwr : externFinals width ps outc.answer.bytesOut = some written
  hres : externResult width sig.result outc.answer written.rest = some result
  hout : World.callExtern oracle world ⟨.cfn sym, ps.flatMap (·.words), ps.flatMap (·.bytes)⟩ = outc
  free : Nat → Bool

private def CCallSetup.entry (S : CCallSetup) : CEntry :=
  { addr := S.addr, symbol := S.sym, arity := S.conv.argWords, buffers := cBuffers S.width S.sig S.conv,
    resultWords := S.conv.resultWords, argBytes := S.conv.argBytes S.width,
    hiddenResult := S.conv.result.isHidden }

private theorem CCallSetup.finish (S : CCallSetup) (writes : List Buffer) (spans : List Span)
    (hacc : (cBuffers S.width S.sig S.conv S.words).accessible S.words S.mem = true)
    (hevt : keepWords (cBuffers S.width S.sig S.conv S.words).addrArgs 0
        (maskWords (S.conv.argBytes S.width) S.words) = S.ps.flatMap (·.words))
    (hbytes : (cBuffers S.width S.sig S.conv S.words).inputs.flatMap
        (fun buf => S.mem.readBytes (buf.addr S.words) buf.len) = S.ps.flatMap (·.bytes))
    (hwrites : (cBuffers S.width S.sig S.conv S.words).writes = writes)
    (hW : writes.map (·.span S.words) = spans.filter (·.exclusive))
    (hspans : (callView S.width S.sig S.conv S.vals S.words S.mem).spans = spans)
    (apart : exclusiveApart spans = true)
    (hrep : resultRepresents S.width S.conv.result S.sig.result S.result S.words
        ((cutResults S.width S.sig (cResults S.entry S.words S.outc.answer.result S.width.bits)).map
          (·.toNat))
        (S.mem.writeBuffers S.words writes S.outc.answer.bytesOut) = true)
    (hfin : finalsRepresent S.width (S.mem.writeBuffers S.words writes S.outc.answer.bytesOut)
        S.sig.params spans S.written.finals = true) :
    ∃ out, cCallMeaning S.oracle S.entry S.world (S.words.map (BitVec.ofNat S.width.bits)) S.mem = some out ∧
      out.world = S.outc.world ∧
      resultRepresents S.width S.conv.result S.sig.result S.result S.words
        ((cutResults S.width S.sig out.results).map (·.toNat)) out.mem = true ∧
      finalsRepresent S.width out.mem S.sig.params
          (callView S.width S.sig S.conv S.vals S.words S.mem).spans S.written.finals = true ∧
      out.mem.regions = S.mem.regions ∧
      ∀ a, S.free a = false → (∀ span ∈ (callView S.width S.sig S.conv S.vals S.words S.mem).spans,
        span.exclusive = true → span.contains a = false) → out.mem.bytes a = S.mem.bytes a := by
  have wf := writes_facts S.words S.mem writes spans S.outc.answer.bytesOut hW apart
  have meaning : cCallMeaning S.oracle S.entry S.world
      (S.words.map (BitVec.ofNat S.width.bits)) S.mem =
      some { results := cResults S.entry S.words S.outc.answer.result S.width.bits,
             mem := S.mem.writeBuffers S.words writes S.outc.answer.bytesOut, world := S.outc.world } := by
    unfold cCallMeaning CCallSetup.entry
    simp only [S.argNats, List.length_map, S.lenOk, hacc, and_self, ↓reduceIte, hevt, hbytes,
      S.hout, hwrites]
  exact ⟨_, meaning, rfl, hrep, hspans ▸ hfin, Memory.writeBuffers_regions _ _ _ _,
    fun a _ outside => wf.2 a (hspans ▸ outside)⟩

private theorem CCallSetup.realises_no_hidden (S : CCallSetup) (nh : ∀ b, S.conv.result ≠ .hidden b) :
    ∃ out, cCallMeaning S.oracle S.entry S.world (S.words.map (BitVec.ofNat S.width.bits)) S.mem = some out ∧
      out.world = S.outc.world ∧
      resultRepresents S.width S.conv.result S.sig.result S.result S.words
        ((cutResults S.width S.sig out.results).map (·.toNat)) out.mem = true ∧
      finalsRepresent S.width out.mem S.sig.params
          (callView S.width S.sig S.conv S.vals S.words S.mem).spans S.written.finals = true ∧
      out.mem.regions = S.mem.regions ∧
      ∀ a, S.free a = false → (∀ span ∈ (callView S.width S.sig S.conv S.vals S.words S.mem).spans,
        span.exclusive = true → span.contains a = false) → out.mem.bytes a = S.mem.bytes a := by
  obtain ⟨pw, hs, hbuf, -⟩ :
    paramWords S.conv S.words = S.words ∧ hiddenSpan S.conv S.words = none ∧
      cBuffers S.width S.sig S.conv S.words = paramBuffers S.width S.words 0 S.conv.params S.sig.params ∧
      S.conv.result.isHidden = false := by
    cases hr : S.conv.result with
    | hidden b => exact absurd hr (nh b)
    | none | words _ _ => simp [paramWords, hiddenSpan, cBuffers, hr, ResultClass.isHidden]
  have argsRep : (argsView S.width S.mem S.conv.params S.sig.params S.vals S.words).represents = true := by
    simpa [pw] using S.argsRep
  have apartOk : exclusiveApart (argsView S.width S.mem S.conv.params S.sig.params S.vals S.words).spans = true := by
    simpa [pw, hs] using S.apartOk
  have cA := cAgree S.width S.mem S.words S.bounded S.sig.params 0 0 S.conv.params S.vals S.ps S.paramsOk argsRep S.hps
  have hW : (paramBuffers S.width S.words 0 S.conv.params S.sig.params).outputs.map (·.span S.words) =
      (argsView S.width S.mem S.conv.params S.sig.params S.vals S.words).spans.filter (·.exclusive) :=
    by simpa using cA.spans
  have wf := writes_facts S.words S.mem (paramBuffers S.width S.words 0 S.conv.params S.sig.params).outputs
    (argsView S.width S.mem S.conv.params S.sig.params S.vals S.words).spans S.outc.answer.bytesOut hW apartOk
  refine S.finish (paramBuffers S.width S.words 0 S.conv.params S.sig.params).outputs
    (argsView S.width S.mem S.conv.params S.sig.params S.vals S.words).spans
    (by rw [hbuf]; exact cA.access)
    (by simpa [hbuf, Convention.argBytes, nh] using
        cA.events _ fun x _ => paramBuffers_addrArgs S.width S.words 0 S.conv.params S.sig.params x)
    (by rw [hbuf]; exact cA.bytesIn)
    (by rw [hbuf]; simp [SyscallBuffers.writes, (paramBuffers_shape S.width S.words 0 S.conv.params S.sig.params).1])
    hW (by simp [callView, pw, hs]) apartOk ?_
    (cA.finals S.outc.answer.bytesOut S.written _ S.hwr wf.1).1
  cases hr : S.conv.result with
  | hidden b => exact absurd hr (nh b)
  | none =>
    have sz := resultClass_none (hr ▸ S.resultOk)
    have enc := externResult_encode (by omega) S.hres
    simp only [sz, Memory.natBytes, List.range_zero, List.map_nil] at enc
    simp [resultRepresents, cResults, CCallSetup.entry, ResultClass.isHidden, Convention.resultWords,
      ResultClass.wordCount, hr, cutResults, enc]
  | words count b =>
    have cls : ResultClass.ofTy S.width S.sig.result = .ok (.words count b) := hr ▸ S.resultOk
    obtain ⟨sz, -, bnd⟩ := resultClass_words cls
    have enc := externResult_encode (by omega) S.hres; rw [sz] at enc
    simpa [cResults, CCallSetup.entry, ResultClass.isHidden, Convention.resultWords,
      ResultClass.wordCount, hr] using
      result_words (words := S.words) (mem := S.mem.writeBuffers S.words
        (paramBuffers S.width S.words 0 S.conv.params S.sig.params).outputs S.outc.answer.bytesOut) cls enc

private theorem CCallSetup.realises_hidden (S : CCallSetup) {b : Nat} (hr : S.conv.result = .hidden b) :
    ∃ out, cCallMeaning S.oracle S.entry S.world (S.words.map (BitVec.ofNat S.width.bits)) S.mem = some out ∧
      out.world = S.outc.world ∧
      resultRepresents S.width S.conv.result S.sig.result S.result S.words
        ((cutResults S.width S.sig out.results).map (·.toNat)) out.mem = true ∧
      finalsRepresent S.width out.mem S.sig.params
          (callView S.width S.sig S.conv S.vals S.words S.mem).spans S.written.finals = true ∧
      out.mem.regions = S.mem.regions ∧
      ∀ a, S.free a = false → (∀ span ∈ (callView S.width S.sig S.conv S.vals S.words S.mem).spans,
        span.exclusive = true → span.contains a = false) → out.mem.bytes a = S.mem.bytes a := by
  rcases S with ⟨width, oracle, addr, sym, sig, conv, world, words, mem, vals, ps, outc, written,
    result, resultOk, argNats, lenOk, argsRep, hiddenOk, apartOk, paramsOk, hps, bounded, hwr, hres, hout, free⟩
  dsimp at hr
  have cls : ResultClass.ofTy width sig.result = .ok (.hidden b) := hr ▸ resultOk
  obtain ⟨sz, big⟩ := resultClass_hidden cls
  obtain ⟨h0, ws, rfl⟩ : ∃ h0 ws, words = h0 :: ws := by
    cases words with
    | nil => simp only [Convention.argWords, hr, List.length_nil] at lenOk; omega
    | cons h0 ws => exact ⟨h0, ws, rfl⟩
  have pw : paramWords conv (h0 :: ws) = ws := by simp [paramWords, hr]
  have hs : hiddenSpan conv (h0 :: ws) = some ⟨h0, b, true⟩ := by simp [hiddenSpan, hr]
  have hbuf : cBuffers width sig conv (h0 :: ws) =
      { paramBuffers width (h0 :: ws) 1 conv.params sig.params with
        outputs := (paramBuffers width (h0 :: ws) 1 conv.params sig.params).outputs ++ [⟨0, b⟩] } := by
    simp [cBuffers, hr]
  rw [pw] at argsRep; simp only [pw, hs, Option.toList_some, Bool.and_eq_true] at apartOk hiddenOk
  have cA := cAgree width mem (h0 :: ws) bounded sig.params 0 1 conv.params vals ps paramsOk
    (by simpa using argsRep) hps
  have shape := paramBuffers_shape width (h0 :: ws) 1 conv.params sig.params
  have hW : ((paramBuffers width (h0 :: ws) 1 conv.params sig.params).outputs ++ [(⟨0, b⟩ : Buffer)]).map
      (·.span (h0 :: ws)) =
      ((argsView width mem conv.params sig.params vals ws).spans ++ [(⟨h0, b, true⟩ : Span)]).filter
        (·.exclusive) := by
    simp only [List.map_append, List.filter_append, List.map_cons, List.map_nil,
      List.filter_cons, List.filter_nil]
    simpa [Buffer.span, Buffer.addr] using cA.spans
  have wf := writes_facts (h0 :: ws) mem _ _ outc.answer.bytesOut hW apartOk
  have hd : ∀ x, 1 ≤ x → (x ∈ (cBuffers width sig conv (h0 :: ws)).addrArgs ↔
      ∃ b' ∈ (paramBuffers width (h0 :: ws) 1 conv.params sig.params).inputs, b'.addrArg = x) :=
    fun x hx => by
    simp only [hbuf, SyscallBuffers.addrArgs, SyscallBuffers.writes, shape.1, Option.toList_none,
      List.nil_append, List.mem_append, List.map_append, List.mem_map, List.map_cons, List.map_nil,
      List.mem_cons, List.not_mem_nil, or_false]
    exact ⟨by rintro (h | ⟨a, m, rfl⟩ | rfl) <;> first | exact h | exact ⟨a, shape.2.1 a m, rfl⟩ | omega,
      Or.inl⟩
  have zeroD : 0 ∈ (cBuffers width sig conv (h0 :: ws)).addrArgs := by
    rw [hbuf]; simp [SyscallBuffers.addrArgs, SyscallBuffers.writes, shape.1]
  have access : (cBuffers width sig conv (h0 :: ws)).accessible (h0 :: ws) mem = true := by
    have iha := cA.access
    simp only [SyscallBuffers.accessible, SyscallBuffers.writes, shape.1, Option.toList_none,
      List.nil_append, Bool.and_eq_true] at iha
    simp only [hbuf, SyscallBuffers.accessible, SyscallBuffers.writes, shape.1, Option.toList_none,
      List.nil_append, Bool.and_eq_true, List.all_append, List.all_cons, List.all_nil, Bool.and_true]
    exact ⟨iha.1, iha.2, hiddenOk.1⟩
  refine CCallSetup.finish ⟨width, oracle, addr, sym, sig, conv, world, h0 :: ws, mem, vals, ps, outc,
      written, result, resultOk, argNats, lenOk, by simpa [pw] using argsRep,
      by simp [hs, hiddenOk],
      by simpa [pw, hs] using apartOk, paramsOk, hps, bounded, hwr, hres, hout, free⟩
    _ _ access (by simpa [Convention.argBytes, hr, maskWords, keepWords, zeroD] using cA.events _ hd)
    (by rw [hbuf]; exact cA.bytesIn) (by rw [hbuf]; simp [SyscallBuffers.writes, shape.1]) hW
    (by simp only [callView, pw, hs, Option.toList_some]) apartOk ?_ ?_
  · have hbig : ¬sig.result.size width ≤ 2 * width.bytes := by rw [sz]; omega
    simp only [externResult, hbig, ↓reduceIte] at hres
    have enc := ofBytes_encode hres
    have len : (written.rest.take (sig.result.size width)).length = b :=
      (Layout.roundTrip _ _ _ _ enc).1.trans sz
    have fin := (cA.finals outc.answer.bytesOut written _ hwr (Laid.append_left wf.1)).2
    have lh := (Laid.append_right wf.1).1
    simp only [Buffer.addr, ← fin] at lh; rw [sz] at enc len
    rw [len, List.drop_eq_nil_of_le (by rw [readBytes_length]; exact Nat.le_refl _)] at lh
    have nw32 : ¬(sig.result = .scalar .i32 ∨ sig.result = .scalar .u32) := by
      rintro (h | h) <;> rw [h] at hbig <;> simp [Ty.size, Ty.shape, Scalar.bytes] at hbig <;>
        rcases width.valid with hw | hw <;> simp [Width.bytes, hw] at hbig
    have h4le : 4 ≤ width.bytes := by rcases width.valid with hw | hw <;> simp [Width.bytes, hw]
    have hbits : 8 * width.bytes = width.bits := by rcases width.valid with hw | hw <;> simp [Width.bytes, hw]
    simp only [resultRepresents, hr, enc, Bool.and_eq_true, beq_iff_eq, len]
    refine ⟨?_, by simpa using lh⟩
    simp [cResults, CCallSetup.entry, ResultClass.isHidden, Convention.resultWords,
      ResultClass.wordCount, hr, cutResults, nw32, Nat.mod_eq_of_lt (bounded h0 (List.mem_cons_self ..)),
      sz, show min width.bytes b = width.bytes by omega, hbits]
  · simpa only [Buffer.span, Buffer.addr, List.drop_succ_cons, List.drop_zero] using
      finalsRepresent_append width _ _ _ _ _
        (cA.finals outc.answer.bytesOut written _ hwr (Laid.append_left wf.1)).1

/-- **A machine's call of the C entry that `CEntry.ofSig` makes from a signature realises Core's
extern call of the function.** Both answer from the oracle, and the machine's outcome, with its
result words cut to the bytes of the result, represents Core's. -/
public theorem cCallMeaning_realises {width : Width} (oracle : Oracle) {addr : Nat} {sym : String}
    {sig : Sig} {entry : CEntry} (made : CEntry.ofSig addr sym sig width = .ok entry)
    (core : Env) (free : Nat → Bool) :
    RealisesC width free sig
      (({ width, env := core, oracle } : Ctx).callExtern (.cfn sym) sig)
      fun world words mem out =>
      cCallMeaning oracle entry world (words.map (BitVec.ofNat width.bits)) mem = some out := by
  intro conv convOk vals world r words mem bounded represents freeOk called
  simp only [CEntry.ofSig, convOk, except_bind_ok, pure, Except.pure, Except.ok.injEq] at made
  obtain ⟨_, rfl, rfl⟩ := made; obtain ⟨paramsOk, resultOk⟩ := ofSig_parts convOk
  simp only [Ctx.callExtern, Bool.true_or, ↓reduceIte, Bool.not_true, Bool.and_false,
    Bool.false_eq_true] at called
  split at called <;> try cases called
  next ps hps =>
    generalize hout :
      World.callExtern oracle world ⟨.cfn sym, ps.flatMap (·.words), ps.flatMap (·.bytes)⟩ =
      outc at called
    split at called <;> try cases called
    next written hwr =>
      split at called <;> try cases called
      next result hres =>
        simp only [callView, Bool.and_eq_true, beq_iff_eq] at represents
        obtain ⟨⟨⟨lenOk, argsRep⟩, hiddenOk⟩, apartOk⟩ := represents
        have argNats : (words.map (BitVec.ofNat width.bits)).map (·.toNat) = words :=
          List.ext_getElem (by simp) fun _ _ _ => by
            simp [Nat.mod_eq_of_lt (bounded _ (List.getElem_mem _))]
        let S : CCallSetup :=
          ⟨width, oracle, addr, sym, sig, conv, world, words, mem, vals, ps, outc, written, result,
           resultOk, argNats, lenOk, argsRep, hiddenOk, apartOk, paramsOk, hps, bounded, hwr, hres,
           hout, free⟩
        by_cases nh : ∀ b, conv.result ≠ .hidden b
        · obtain ⟨out, h1, h2, h3, h4, h5, h6⟩ := S.realises_no_hidden nh
          exact ⟨{ results := cutResults width sig out.results, mem := out.mem, world := out.world },
            ⟨out, h1, rfl⟩, h2, h3, h4, h5, h6⟩
        · obtain ⟨b, hr⟩ : ∃ b, conv.result = .hidden b :=
            Classical.byContradiction fun h => nh fun b hb => h ⟨b, hb⟩
          obtain ⟨out, h1, h2, h3, h4, h5, h6⟩ := S.realises_hidden hr
          exact ⟨{ results := cutResults width sig out.results, mem := out.mem, world := out.world },
            ⟨out, h1, rfl⟩, h2, h3, h4, h5, h6⟩

end Millipede.Lower.Sim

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
@[expose]
public def Laid (mem' mem : Memory) (words : List Nat) : List Buffer → List UInt8 → Prop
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

/-- Writing at most `n` bytes at `at_` leaves the bytes of a span disjoint from `at_`'s `n`
bytes unchanged. -/
private theorem readBytes_writeBytes_disjoint {mem : Memory} {addr count at_ n : Nat}
    {data : List UInt8} (le : data.length ≤ n)
    (apart : (Span.disjoint ⟨addr, count, true⟩ ⟨at_, n, true⟩) = true) :
    (mem.writeBytes at_ data).readBytes addr count = mem.readBytes addr count := by
  simp only [Span.disjoint, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at apart
  rcases apart with ((c | c) | c) | c
  · subst c
    rfl
  · subst c
    rw [show data = [] from List.eq_nil_of_length_eq_zero (by omega), writeBytes_nil]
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
    have lenLe : (out.take buf.len).length ≤ buf.len := by
      rw [List.length_take]
      omega
    exact readBytes_writeBytes_disjoint lenLe (apart buf (.head _))

/-- Writing the answer over buffers changes no byte outside them. -/
private theorem writeBuffers_bytes {words : List Nat} {a : Nat} {bufs : List Buffer}
    {out : List UInt8} {mem : Memory}
    (outside : ∀ buf ∈ bufs, (buf.span words).contains a = false) :
    (mem.writeBuffers words bufs out).bytes a = mem.bytes a :=
  (Millipede.writeBuffers_bytes words a bufs mem mem out).2.1 fun buf m ⟨h1, h2⟩ => by
    have h := outside buf m
    simp [Buffer.span, Span.contains, h1, h2] at h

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
      have lenLe : (out.take buf.len).length ≤ buf.len := by
        rw [List.length_take]
        omega
      exact readBytes_writeBytes_prefix mem (buf.addr words) buf.len (out.take buf.len) lenLe
    · have lenLe : (out.take buf.len).length ≤ buf.len := by
        rw [List.length_take]
        omega
      have disj : (b.span words).disjoint (buf.span words) = true := by
        rw [Span.disjoint_comm]
        exact apart.1 b m
      exact readBytes_writeBytes_disjoint lenLe disj

/-! ## The parameters one at a time -/

/-- The call-site environment shared while walking parameter buffers and argument words.
This is data. -/
private structure ArgCtx where
  /-- the target word width -/
  width : Width
  /-- the memory at call entry -/
  mem : Memory
  /-- the argument words passed to the C function -/
  words : List Nat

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

/-- One parameter added at the front of a `ParamTail`. This is data. -/
private structure ParamHead where
  /-- the number of argument words consumed by this parameter -/
  step : Nat
  /-- the parameter's ABI class -/
  cls : ParamClass
  /-- the parameter's Core type -/
  ty : Ty
  /-- the parameter's Core value -/
  val : Val
  /-- the parameter's encoded extern parameter -/
  param : ExternParam

/-- The extended `ParamTail` with `head` prepended to `tail` starting at argument word `index`. -/
private def ParamHead.cons (head : ParamHead) (index : Nat) (tail : ParamTail) : ParamTail :=
  { index
    tys := head.ty :: tail.tys
    classes := head.cls :: tail.classes
    vals := head.val :: tail.vals
    params := head.param :: tail.params }

/-- A non-reference, non-slice parameter adds no buffers and advances `index` by `cls.wordCount`. -/
private theorem paramBuffers_noBuf (ctx : ArgCtx) {ty : Ty} (notRef : ∀ ex t, ty ≠ .ref ex t)
    (notSlice : ∀ ex t, ty ≠ .slice ex t) :
    ∀ {index : Nat} {cls : ParamClass} {tail : ParamTail},
      paramBuffers ctx.width ctx.words index (cls :: tail.classes) (ty :: tail.tys) =
        paramBuffers ctx.width ctx.words (index + cls.wordCount) tail.classes tail.tys := by
  intro _ cls _
  cases cls <;> cases ty <;>
    first
    | exact absurd rfl (notRef _ _)
    | exact absurd rfl (notSlice _ _)
    | rfl

/-- Structural invariants of `paramBuffers` from `index` on: no standalone output buffer, every
written buffer is also read, and every address word lies at or after `index`. This is proof-only
evidence. -/
private structure ParamBuffersShape (bufs : SyscallBuffers) (index : Nat) : Prop where
  /-- no separate single-output buffer is used -/
  noOutput : bufs.output = none
  /-- every output buffer is among the input buffers -/
  outputsSub : ∀ b ∈ bufs.outputs, b ∈ bufs.inputs
  /-- every input buffer's address word is at or after `index` -/
  addrGe : ∀ b ∈ bufs.inputs, index ≤ b.addrArg

/-- Prepending a buffer at `index` preserves the subset and lower-bound invariants of
`ParamBuffersShape`. -/
private theorem paramBuffers_shape_step {later : SyscallBuffers} {index len wc : Nat} (hwc : 1 ≤ wc)
    (shape : ParamBuffersShape later (index + wc)) (ex : Bool) :
    ParamBuffersShape
      { later with
        inputs := ⟨index, len⟩ :: later.inputs,
        outputs := if ex then ⟨index, len⟩ :: later.outputs else later.outputs }
      index := by
  refine ⟨shape.noOutput, ?_, ?_⟩
  · intro b hb
    cases ex <;> simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hb
    · exact List.mem_cons_of_mem _ (shape.outputsSub b hb)
    · rcases hb with rfl | hm
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (shape.outputsSub b hm)
  · intro b hb
    rcases List.mem_cons.1 hb with rfl | hm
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

/-- The address words of the buffers of parameters from `index` on are those of the buffers they
read. -/
private theorem paramBuffers_addrArgs (ctx : ArgCtx) {index : Nat} {classes : List ParamClass}
    {tys : List Ty} (x : Nat) :
    x ∈ (paramBuffers ctx.width ctx.words index classes tys).addrArgs ↔
      ∃ b ∈ (paramBuffers ctx.width ctx.words index classes tys).inputs, b.addrArg = x := by
  have shape := paramBuffers_shape ctx.width ctx.words index classes tys
  simp only [SyscallBuffers.addrArgs, SyscallBuffers.writes, shape.noOutput, Option.toList_none,
    List.nil_append, List.mem_append, List.mem_map]
  exact ⟨fun h => h.elim id fun ⟨b, h, e⟩ => ⟨b, shape.outputsSub b h, e⟩, Or.inl⟩

/-! ## The classes of parameters -/

@[simp]
public theorem w64_bits : Width.w64.bits = 64 :=
  rfl

/-- A 64-bit word occupies 8 bytes. -/
@[simp]
public theorem w64_bytes : Width.w64.bytes = 8 :=
  rfl

/-- A parameter of class `none` is a `Unit`. -/
private theorem ofTy_none {width : Width} {k : Nat} {ty : Ty}
    (h : ParamClass.ofTy width k ty = .ok .none) : ty = .unit := by
  rcases ofTy_class h with ⟨-, rfl⟩ | ⟨_, c, _⟩ | ⟨c, _⟩ | ⟨_, _, c, _⟩ | ⟨_, _, c, _⟩ <;>
    first
    | cases c
    | rfl

/-- Structured properties of a type classified as `.word size`. This is proof-only evidence. -/
private structure WordTyInfo (width : Width) (ty : Ty) (size : Nat) : Prop where
  /-- the type is not `Unit` -/
  notUnit : ty ≠ .unit
  /-- the type is not a reference -/
  notRef : ∀ ex t, ty ≠ .ref ex t
  /-- the type is not a slice -/
  notSlice : ∀ ex e, ty ≠ .slice ex e
  /-- the type's byte size equals `size` -/
  sized : ty.size width = size
  /-- the type fits in one target word -/
  small : size ≤ width.bytes

/-- A parameter of class `word size` satisfies `WordTyInfo`. -/
private theorem ofTy_wordInfo {width : Width} {k size : Nat} {ty : Ty}
    (h : ParamClass.ofTy width k ty = .ok (.word size)) : WordTyInfo width ty size := by
  rcases ofTy_class h with ⟨c, _⟩ | ⟨_, hcls, -, sz, sm, byRef⟩ | ⟨c, _⟩ | ⟨_, _, c, _⟩ |
    ⟨_, _, c, _⟩
  · cases c
  · cases hcls
    refine ⟨?_, ?_, ?_, sz, sm⟩
    · intro eq
      rw [eq] at h
      cases h
    · intro _ _ eq
      rw [eq] at byRef
      cases byRef
    · intro _ _ eq
      rw [eq] at byRef
      cases byRef
  all_goals cases c

/-- A parameter of class `word size` is a scalar or an aggregate of `size` bytes, at most a word,
neither a unit, a reference nor a slice. -/
public theorem ofTy_word {width : Width} {k size : Nat} {ty : Ty}
    (h : ParamClass.ofTy width k ty = .ok (.word size)) :
    ty ≠ .unit ∧
      (∀ ex t, ty ≠ .ref ex t) ∧
      (∀ ex e, ty ≠ .slice ex e) ∧ ty.size width = size ∧ size ≤ width.bytes := by
  have info := ofTy_wordInfo h
  exact ⟨info.notUnit, info.notRef, info.notSlice, info.sized, info.small⟩

/-- A parameter of class `ref` is a reference. -/
private theorem ofTy_ref {width : Width} {k : Nat} {ty : Ty}
    (h : ParamClass.ofTy width k ty = .ok .ref) : ∃ ex t, ty = .ref ex t := by
  rcases ofTy_class h with ⟨c, _⟩ | ⟨_, c, _⟩ | ⟨c, _⟩ | ⟨_, _, -, rfl, -⟩ | ⟨_, _, c, _⟩ <;>
    first
    | cases c
    | exact ⟨_, _, rfl⟩

/-- A parameter of class `slice` is a slice. -/
private theorem ofTy_slice {width : Width} {k : Nat} {ty : Ty}
    (h : ParamClass.ofTy width k ty = .ok .slice) : ∃ ex e, ty = .slice ex e := by
  rcases ofTy_class h with ⟨c, _⟩ | ⟨_, c, _⟩ | ⟨c, _⟩ | ⟨_, _, c, _⟩ | ⟨_, _, -, rfl, -⟩ <;>
    first
    | cases c
    | exact ⟨_, _, rfl⟩

/-- Structured properties of a type classified as `.wide`. This is proof-only evidence. -/
private structure WideTyInfo (width : Width) (ty : Ty) (s : Scalar) : Prop where
  /-- the type is not `Unit` -/
  notUnit : ty ≠ .unit
  /-- the type is not a reference -/
  notRef : ∀ ex t, ty ≠ .ref ex t
  /-- the type is not a slice -/
  notSlice : ∀ ex e, ty ≠ .slice ex e
  /-- the type is the scalar `s` -/
  eqScalar : ty = .scalar s
  /-- the scalar is wider than one word -/
  wide : width.bytes < ty.size width
  /-- the scalar occupies two target words -/
  sized : ty.size width = 2 * width.bytes

/-- A parameter of class `wide` is a scalar wider than a word, of two words. -/
private theorem ofTy_wide {width : Width} {k : Nat} {ty : Ty}
    (h : ParamClass.ofTy width k ty = .ok .wide) : ∃ s, WideTyInfo width ty s := by
  cases ty with
  | scalar s =>
    simp only [ParamClass.ofTy] at h
    split at h <;> cases h
    rename_i hlt
    have hsz : (Ty.scalar s).size width = 2 * width.bytes := by
      rcases width.valid with hw | hw <;> cases s <;>
        simp [Width.bytes, Scalar.bytes, Ty.size, Ty.shape, hw] at hlt ⊢
    exact
      ⟨s,
        ⟨nofun, fun _ _ => nofun, fun _ _ => nofun, rfl, by simpa [Ty.size, Ty.shape] using hlt,
          hsz⟩⟩
  | _ =>
    simp only [ParamClass.ofTy] at h
    (repeat' split at h) <;> cases h

/-! ## What the parameters of a call of C show -/

/-- A `Unit` crosses an extern call in no word. -/
private theorem externParam_unit {width : Width} {v : Val} {here : ExternParam}
    (h : externParam width .unit v = some here) : here = ⟨[], none, [], false⟩ := by
  simp only [externParam] at h
  split at h <;> simp_all

/-- Outcome of encoding a pure word-passed parameter for an extern call. This is proof-only
evidence. -/
private structure PureParamEncoded (width : Width) (ty : Ty) (v : Val) (here : ExternParam)
    (size : Nat) (words : List Nat) (bytes : List UInt8) : Prop where
  /-- the value encodes to `bytes` -/
  encoded : ty.encode width v = some bytes
  /-- the encoded byte count equals `size` -/
  lengthEq : bytes.length = size
  /-- the extern parameter carries `words` with no buffer -/
  paramEq : here = ⟨words, none, [], false⟩

/-- A scalar or an aggregate of one word crosses an extern call in the number of its bytes. -/
private theorem externParam_word {width : Width} {size : Nat} {head : ParamHead}
    (info : WordTyInfo width head.ty size)
    (h : externParam width head.ty head.val = some head.param) :
    ∃ bytes,
      PureParamEncoded width head.ty head.val head.param size [Layout.bytesToNat bytes] bytes := by
  have key : ∀ bytes, head.ty.encode width head.val = some bytes → bytes.length = size :=
    fun bytes enc => (Layout.roundTrip width head.ty head.val bytes enc).1.trans info.sized
  cases hty : head.ty with
  | unit => exact absurd hty info.notUnit
  | ref ex t => exact absurd hty (info.notRef ex t)
  | slice ex e => exact absurd hty (info.notSlice ex e)
  | scalar s =>
    rw [hty] at h key info
    obtain ⟨bytes, enc, hparam⟩ := Option.map_eq_some_iff.1 h
    exact
      ⟨bytes,
        ⟨by simpa [hty] using enc, key bytes enc, by
          simp [← hparam, scalarWords, key bytes enc, info.small]⟩⟩
  | _ =>
    rw [hty] at h key
    simp only [externParam] at h
    split at h
    · split at h
      · exact ⟨_, ⟨by simpa [hty] using ‹_›, key _ ‹_›, (Option.some.inj h).symm⟩⟩
      · exact nomatch h
    · exact nomatch h

/-- A wide scalar crosses an extern call in its low and high words. -/
private theorem externParam_wide {width : Width} {s : Scalar} {v : Val} {here : ExternParam}
    (info : WideTyInfo width (.scalar s) s) (h : externParam width (.scalar s) v = some here) :
    ∃ bytes,
      PureParamEncoded width (.scalar s) v here (2 * width.bytes)
        [Layout.bytesToNat (bytes.take width.bytes), Layout.bytesToNat (bytes.drop width.bytes)]
        bytes := by
  obtain ⟨bytes, enc, rfl⟩ := Option.map_eq_some_iff.1 h
  have len : bytes.length = 2 * width.bytes :=
    (Layout.roundTrip width (.scalar s) v bytes enc).1.trans info.sized
  have hwide := info.wide
  have hsz := info.sized
  have notSmall : ¬bytes.length ≤ width.bytes := by omega
  exact ⟨bytes, ⟨enc, len, by simp [scalarWords, notSmall]⟩⟩

/-- A reference crosses an extern call as the memory of its target. -/
private theorem externParam_ref {width : Width} {ex : Bool} {t : Ty} {v : Val} {here : ExternParam}
    (h : externParam width (.ref ex t) v = some here) :
    ∃ bytes, t.encode width v = some bytes ∧ here = ⟨[], some t, bytes, ex⟩ :=
  let ⟨bytes, enc, eq⟩ := Option.map_eq_some_iff.1 h
  ⟨bytes, enc, eq.symm⟩

/-- Outcome of encoding a slice parameter for an extern call. This is proof-only evidence. -/
private structure SliceParamEncoded (width : Width) (ex : Bool) (e : Ty) (v : Val)
    (here : ExternParam) (elems : List Val) (bytes : List UInt8) : Prop where
  /-- the slice value is an aggregate of `elems` -/
  valEq : v = .agg elems
  /-- the elements encode to `bytes` as a fixed-length array -/
  encoded : (Ty.arr e elems.length).encode width v = some bytes
  /-- the extern parameter carries the length word and element bytes -/
  paramEq : here = ⟨[elems.length], some (.arr e elems.length), bytes, ex⟩

/-- A slice crosses an extern call as its length and the memory of its elements. -/
private theorem externParam_slice {width : Width} {ex : Bool} {e : Ty} {v : Val}
    {here : ExternParam} (h : externParam width (.slice ex e) v = some here) :
    ∃ elems bytes, SliceParamEncoded width ex e v here elems bytes := by
  simp only [externParam] at h
  split at h
  · obtain ⟨bytes, enc, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨_, bytes, ⟨rfl, enc, rfl⟩⟩
  · cases h

/-- What the parameters of a call of C show, from the word `tail.index` of `ctx.words`:
the event's words with the addresses of the buffers dropped, the bytes the buffers hold, that every
buffer is accessible, the spans of the buffers the call writes, and the final values of the
exclusive parameters once the answer's bytes are laid over their buffers in order. This is
proof-only evidence. -/
private structure CAgree (ctx : ArgCtx) (tail : ParamTail) : Prop where
  /-- the event's words -/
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
  /-- the bytes the buffers hold -/
  bytesIn :
    (paramBuffers ctx.width ctx.words tail.index tail.classes tail.tys).inputs.flatMap
        (fun buf => ctx.mem.readBytes (buf.addr ctx.words) buf.len) =
      tail.params.flatMap (·.bytes)
  /-- every buffer is accessible -/
  access :
    (paramBuffers ctx.width ctx.words tail.index tail.classes tail.tys).accessible ctx.words
        ctx.mem =
      true
  /-- the buffers the call writes are the exclusive spans -/
  spans :
    (paramBuffers ctx.width ctx.words tail.index tail.classes tail.tys).outputs.map
        (·.span ctx.words) =
      (argsView ctx.width ctx.mem tail.classes tail.tys tail.vals
            (ctx.words.drop tail.index)).spans.filter
        (·.exclusive)
  /-- the final values -/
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

/-- Spans after those of the parameters change nothing about the final values. -/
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

/-- Masking concatenated byte-width and word lists of matching prefix length splits across the
concatenation. -/
private theorem maskWords_append :
    ∀ {bs bs' ws ws' : List Nat},
      bs.length = ws.length →
        maskWords (bs ++ bs') (ws ++ ws') = maskWords bs ws ++ maskWords bs' ws'
  | [], _, [], _, _ => rfl
  | _ :: _, _, _ :: _, _, h => by
    simp only [List.cons_append, maskWords, List.cons.injEq, true_and]
    exact maskWords_append (Nat.succ.inj h)

/-- Dropping address words across a concatenation of masked word lists splits at
`index + xs.length`. -/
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
  | _ :: _, _ :: _, h => by
    simp only [maskWords, List.length_cons]
    exact congrArg (· + 1) (maskWords_length (Nat.succ.inj h))

/-- Splitting `words.drop index = w :: rest` yields `words.drop (index + 1) = rest` and the word at
`index`. -/
private theorem drop_cons {words : List Nat} {index w : Nat} {rest : List Nat}
    (hws : words.drop index = w :: rest) : words.drop (index + 1) = rest ∧ words.getD index 0 = w :=
  ⟨by simpa [List.drop_drop, Nat.add_comm] using congrArg (List.drop 1) hws, by
    have := congrArg (·[0]?) hws
    simp only [List.getElem?_drop, List.getElem?_cons_zero, Nat.add_zero] at this
    rw [List.getD_eq_getElem?_getD, this]
    rfl⟩

/-- Two consecutive argument words and the remaining suffix after them. This is data. -/
private structure TwoWords where
  /-- the first extracted word -/
  first : Nat
  /-- the second extracted word -/
  second : Nat
  /-- the remaining argument words after the pair -/
  rest : List Nat

/-- Extraction of two consecutive argument words starting at `index`. This is proof-only evidence. -/
private structure DropTwo (words : List Nat) (index : Nat) (tw : TwoWords) : Prop where
  /-- dropping `index` words yields `tw.first :: tw.second :: tw.rest` -/
  dropEq : words.drop index = tw.first :: tw.second :: tw.rest
  /-- dropping `index + 2` words yields `tw.rest` -/
  drop2Eq : words.drop (index + 2) = tw.rest
  /-- word `index` equals `tw.first` -/
  get0 : words.getD index 0 = tw.first
  /-- word `index + 1` equals `tw.second` -/
  get1 : words.getD (index + 1) 0 = tw.second

/-- Splitting `words.drop index = w0 :: w1 :: rest` yields `DropTwo words index ⟨w0, w1, rest⟩`. -/
private theorem dropTwo_of {words : List Nat} {index w0 w1 : Nat} {rest : List Nat}
    (hws : words.drop index = w0 :: w1 :: rest) : DropTwo words index ⟨w0, w1, rest⟩ := by
  obtain ⟨hdrop1, hget0⟩ := drop_cons hws
  obtain ⟨hdrop2, hget1⟩ := drop_cons hdrop1
  exact ⟨hws, hdrop2, hget0, hget1⟩

/-- Buffer metadata for a reference or slice parameter passed by address at `index`. This is
data. -/
private structure ParamBuf where
  /-- the buffer byte length recorded in `paramBuffers` -/
  len : Nat
  /-- the buffer base address in entry memory -/
  addr : Nat
  /-- whether the buffer is exclusive -/
  exclusive : Bool
  /-- the Core type encoded into and decoded from the buffer -/
  targetTy : Ty
  /-- the entry bytes held in the buffer -/
  bytes : List UInt8

/-- Per-parameter word, byte-width, and optional buffer data for one step of `cAgree`. This is
data. -/
private structure ParamStepData where
  /-- the call-site environment -/
  ctx : ArgCtx
  /-- the parameter head being prepended -/
  head : ParamHead
  /-- the starting argument word index -/
  index : Nat
  /-- the remaining parameter tail -/
  tail : ParamTail
  /-- the argument words consumed by this parameter -/
  headWords : List Nat
  /-- the event byte widths for this parameter's argument words -/
  byteWidths : List Nat
  /-- the buffer passed by this parameter, if it is a reference or slice -/
  buf? : Option ParamBuf

/-- The input buffers prepended by `d`, either empty or a single buffer at `d.index`. -/
private def ParamStepData.headInputs (d : ParamStepData) : List Buffer :=
  match d.buf? with
  | none => []
  | some b => [⟨d.index, b.len⟩]

/-- The output buffers prepended by `d`, nonempty only for an exclusive buffer parameter. -/
private def ParamStepData.headOutputs (d : ParamStepData) : List Buffer :=
  match d.buf? with
  | none => []
  | some b => if b.exclusive then [⟨d.index, b.len⟩] else []

/-- The call-view spans prepended by `d`, either empty or a single span for its buffer. -/
private def ParamStepData.headSpans (d : ParamStepData) : List Span :=
  match d.buf? with
  | none => []
  | some b => [⟨b.addr, b.bytes.length, b.exclusive⟩]

/-- Buffer-specific side conditions for a parameter step that passes memory at `d.index`. This is
proof-only evidence. -/
private structure ParamBufSpec (d : ParamStepData) (b : ParamBuf) : Prop where
  /-- a buffer parameter consumes at least one argument word -/
  stepPos : 1 ≤ d.head.step
  /-- the argument word at `d.index` is `b.addr` -/
  addrEq : d.ctx.words.getD d.index 0 = b.addr
  /-- the buffer length equals `b.bytes.length` -/
  lenEq : b.len = b.bytes.length
  /-- reading the buffer in entry memory yields `b.bytes` -/
  readEq : d.ctx.mem.readBytes b.addr b.bytes.length = b.bytes
  /-- the buffer region is readable, or writable when exclusive -/
  accessOk :
    (if b.exclusive = true then d.ctx.mem.writable b.addr b.bytes.length
      else d.ctx.mem.readable b.addr b.bytes.length) =
      true
  /-- for a shared buffer, `finalsRepresent` skips this parameter and its span -/
  finalsShared :
    b.exclusive = false →
      ∀ mem' spans fs,
        finalsRepresent d.ctx.width mem' (d.head.ty :: d.tail.tys)
            (⟨b.addr, b.bytes.length, false⟩ :: spans) fs =
          finalsRepresent d.ctx.width mem' d.tail.tys spans fs
  /-- for an exclusive buffer, matching encoded bytes reduce `finalsRepresent` to the tail -/
  finalsEx :
    b.exclusive = true →
      ∀ mem' spans final fs encoded,
        b.targetTy.encode d.ctx.width final = some encoded →
          encoded.length = b.bytes.length →
          mem'.readBytes b.addr b.bytes.length = encoded →
          finalsRepresent d.ctx.width mem' (d.head.ty :: d.tail.tys)
              (⟨b.addr, b.bytes.length, true⟩ :: spans) (final :: fs) =
            finalsRepresent d.ctx.width mem' d.tail.tys spans fs

/-- Generic specification for prepending one parameter to an agreed tail in `cAgree`. This is
proof-only evidence. -/
private structure ParamStepSpec (d : ParamStepData) : Prop where
  /-- the tail index equals `d.index + d.head.step` -/
  tailIndex : d.tail.index = d.index + d.head.step
  /-- the remaining parameters satisfy `CAgree` -/
  ih : CAgree d.ctx d.tail
  /-- the argument words from `d.index` split into `d.headWords` and the tail words -/
  wordsSplit : d.ctx.words.drop d.index = d.headWords ++ d.ctx.words.drop d.tail.index
  /-- `d.headWords` has length `d.head.step` -/
  wordsLen : d.headWords.length = d.head.step
  /-- `d.byteWidths` has length `d.head.step` -/
  byteWidthsLen : d.byteWidths.length = d.head.step
  /-- `Convention.paramBytes` prepends `d.byteWidths` -/
  paramBytesEq :
    Convention.paramBytes d.ctx.width (d.head.cls :: d.tail.classes) =
      d.byteWidths ++ Convention.paramBytes d.ctx.width d.tail.classes
  /-- `paramBuffers` prepends `d.headInputs` and `d.headOutputs` -/
  bufsEq :
    paramBuffers d.ctx.width d.ctx.words d.index (d.head.cls :: d.tail.classes)
        (d.head.ty :: d.tail.tys) =
      let later := paramBuffers d.ctx.width d.ctx.words d.tail.index d.tail.classes d.tail.tys
      { later with
        inputs := d.headInputs ++ later.inputs, outputs := d.headOutputs ++ later.outputs }
  /-- `argsView.spans` prepends `d.headSpans` -/
  spansEq :
    (argsView d.ctx.width d.ctx.mem (d.head.cls :: d.tail.classes) (d.head.ty :: d.tail.tys)
          (d.head.val :: d.tail.vals) (d.ctx.words.drop d.index)).spans =
      d.headSpans ++
        (argsView d.ctx.width d.ctx.mem d.tail.classes d.tail.tys d.tail.vals
            (d.ctx.words.drop d.tail.index)).spans
  /-- the encoded extern parameter matches `d.buf?` -/
  paramEq :
    d.head.param =
      match d.buf? with
      | none => ⟨d.head.param.words, none, [], false⟩
      | some b => ⟨d.head.param.words, some b.targetTy, b.bytes, b.exclusive⟩
  /-- masking and filtering `d.headWords` produces `d.head.param.words` -/
  headEvents :
    ∀ dropped : List Nat,
      (∀ k, d.index ≤ k → k < d.tail.index → (k ∈ dropped ↔ ∃ b ∈ d.headInputs, b.addrArg = k)) →
        keepWords dropped d.index (maskWords d.byteWidths d.headWords) = d.head.param.words
  /-- buffer or non-buffer invariants depending on `d.buf?` -/
  bufOk :
    match d.buf? with
    | none =>
      ∀ mem' spans fs,
        finalsRepresent d.ctx.width mem' (d.head.ty :: d.tail.tys) spans fs =
          finalsRepresent d.ctx.width mem' d.tail.tys spans fs
    | some b => ParamBufSpec d b

/-- Event-word preservation for any `ParamStepSpec`. -/
private theorem cAgree_step_events {d : ParamStepData} (spec : ParamStepSpec d) :
    ∀ dropped : List Nat,
      (∀ x,
          d.index ≤ x →
            (x ∈ dropped ↔
              ∃
                b ∈
                  (paramBuffers d.ctx.width d.ctx.words d.index (d.head.cls :: d.tail.classes)
                      (d.head.ty :: d.tail.tys)).inputs,
                b.addrArg = x)) →
        keepWords dropped d.index
            (maskWords (Convention.paramBytes d.ctx.width (d.head.cls :: d.tail.classes))
              (d.ctx.words.drop d.index)) =
          (d.head.cons d.index d.tail).params.flatMap (·.words) := by
  intro dropped hd
  have shape := paramBuffers_shape d.ctx.width d.ctx.words d.tail.index d.tail.classes d.tail.tys
  have headLt : ∀ b ∈ d.headInputs, b.addrArg < d.tail.index := by
    cases hb : d.buf? with
    | none => simp [ParamStepData.headInputs, hb]
    | some b =>
      have bspec : ParamBufSpec d b := by simpa [hb] using spec.bufOk
      simp only [ParamStepData.headInputs, hb, List.mem_singleton]
      rintro _ rfl
      have hpos := bspec.stepPos
      have hti := spec.tailIndex
      dsimp only
      omega
  have hdHead :
    ∀ k, d.index ≤ k → k < d.tail.index → (k ∈ dropped ↔ ∃ b ∈ d.headInputs, b.addrArg = k) := by
    intro k hlo hhi
    rw [hd k hlo, spec.bufsEq]
    simp only [List.mem_append]
    refine ⟨fun ⟨b, hm, he⟩ => ?_, fun ⟨b, hm, he⟩ => ⟨b, Or.inl hm, he⟩⟩
    rcases hm with hm | hm
    · exact ⟨b, hm, he⟩
    · have hge := shape.addrGe b hm
      omega
  have hdTail :
    ∀ x,
      d.tail.index ≤ x →
        (x ∈ dropped ↔
          ∃
            b ∈
              (paramBuffers d.ctx.width d.ctx.words d.tail.index d.tail.classes d.tail.tys).inputs,
            b.addrArg = x) := by
    intro x hx
    have hti := spec.tailIndex
    rw [hd x (by omega), spec.bufsEq]
    simp only [List.mem_append]
    refine ⟨fun ⟨b, hm, he⟩ => ?_, fun ⟨b, hm, he⟩ => ⟨b, Or.inr hm, he⟩⟩
    rcases hm with hm | hm
    · have hlt := headLt b hm
      omega
    · exact ⟨b, hm, he⟩
  have hlen : d.byteWidths.length = d.headWords.length :=
    spec.byteWidthsLen.trans spec.wordsLen.symm
  have hmlen : (maskWords d.byteWidths d.headWords).length = d.head.step :=
    (maskWords_length hlen).trans spec.byteWidthsLen
  rw [spec.paramBytesEq, spec.wordsSplit, maskWords_append hlen, keepWords_append, hmlen, ←
    spec.tailIndex, spec.headEvents dropped hdHead, spec.ih.events dropped hdTail]
  rfl

/-- Buffer accessibility preservation for a `ParamStepSpec` with buffer `b`. -/
private theorem cAgree_step_access {d : ParamStepData} {b : ParamBuf} (spec : ParamStepSpec d)
    (hb : d.buf? = some b) (bspec : ParamBufSpec d b) :
    (paramBuffers d.ctx.width d.ctx.words d.index (d.head.cls :: d.tail.classes)
            (d.head.ty :: d.tail.tys)).accessible
        d.ctx.words d.ctx.mem =
      true := by
  have shape := paramBuffers_shape d.ctx.width d.ctx.words d.tail.index d.tail.classes d.tail.tys
  have iha := spec.ih.access
  simp only [SyscallBuffers.accessible, SyscallBuffers.writes, shape.noOutput, Option.toList_none,
    List.nil_append, Bool.and_eq_true] at iha
  rw [spec.bufsEq]
  simp only [SyscallBuffers.accessible, SyscallBuffers.writes, shape.noOutput, Option.toList_none,
    List.nil_append, ParamStepData.headInputs, ParamStepData.headOutputs, hb, List.singleton_append,
    List.all_cons, Bool.and_eq_true, Buffer.addr, bspec.addrEq, bspec.lenEq]
  have hacc := bspec.accessOk
  cases hex : b.exclusive
  · simp only [hex, Bool.false_eq_true, ↓reduceIte, List.nil_append] at hacc ⊢
    exact ⟨⟨hacc, iha.1⟩, iha.2⟩
  · simp only [hex, ↓reduceIte, List.singleton_append, List.all_cons, Bool.and_eq_true,
      bspec.addrEq] at hacc ⊢
    exact ⟨⟨Memory.readable_of_writable hacc, iha.1⟩, ⟨hacc, iha.2⟩⟩

/-- Final-value preservation for any `ParamStepSpec`. -/
private theorem cAgree_step_finals {d : ParamStepData} (spec : ParamStepSpec d) :
    ∀ (out : List UInt8) (written : ExternFinals) (mem' : Memory),
      externFinals d.ctx.width (d.head.param :: d.tail.params) out = some written →
        Laid mem' d.ctx.mem d.ctx.words
          (paramBuffers d.ctx.width d.ctx.words d.index (d.head.cls :: d.tail.classes)
              (d.head.ty :: d.tail.tys)).outputs
          out →
        finalsRepresent d.ctx.width mem' (d.head.ty :: d.tail.tys)
              (argsView d.ctx.width d.ctx.mem (d.head.cls :: d.tail.classes)
                  (d.head.ty :: d.tail.tys) (d.head.val :: d.tail.vals)
                  (d.ctx.words.drop d.index)).spans
              written.finals =
            true ∧
          written.rest =
            out.drop
              ((paramBuffers d.ctx.width d.ctx.words d.index (d.head.cls :: d.tail.classes)
                      (d.head.ty :: d.tail.tys)).outputs.map
                  (·.len)).sum := by
  intro out written mem' h laid
  rw [spec.spansEq, spec.bufsEq]
  rw [spec.bufsEq] at laid
  have hparam := spec.paramEq
  have hbufOk := spec.bufOk
  cases hb : d.buf? with
  | none =>
    simp only [hb] at hparam hbufOk
    rw [hparam] at h
    simp only [externFinals] at h
    simp only [ParamStepData.headSpans, ParamStepData.headOutputs, hb, List.nil_append] at laid ⊢
    rw [hbufOk]
    exact spec.ih.finals out written mem' h laid
  | some b =>
    simp only [hb] at hparam hbufOk
    rw [hparam] at h
    simp only [externFinals] at h
    simp only [ParamStepData.headSpans, ParamStepData.headOutputs, hb,
      List.singleton_append] at laid ⊢
    cases hex : b.exclusive
    · simp only [hex, Bool.false_eq_true, ↓reduceIte, List.nil_append] at h laid ⊢
      rw [hbufOk.finalsShared hex]
      exact spec.ih.finals out written mem' h laid
    · simp only [hex, ↓reduceIte, List.singleton_append] at h laid ⊢
      split at h <;> try cases h
      rename_i final later' finalOk laterOk
      obtain ⟨lb0, laidRest⟩ := laid
      have lenE :
        (out.take b.bytes.length ++ b.bytes.drop (out.take b.bytes.length).length).length =
          b.bytes.length := by
        simp only [List.length_append, List.length_take, List.length_drop]
        omega
      simp only [Buffer.addr, hbufOk.addrEq, hbufOk.lenEq, hbufOk.readEq] at lb0
      have ih' :=
        spec.ih.finals (out.drop b.bytes.length) later' mem' laterOk
          (by simpa [hbufOk.lenEq] using laidRest)
      refine ⟨?_, by simp [hbufOk.lenEq, ih'.2, List.drop_drop]⟩
      rw [hbufOk.finalsEx hex mem' _ final later'.finals _ (ofBytes_encode finalOk) lenE lb0]
      exact ih'.1

/-- Any parameter satisfying `ParamStepSpec` preserves `CAgree`. -/
private theorem cAgree_step {d : ParamStepData} (spec : ParamStepSpec d) :
    CAgree d.ctx (d.head.cons d.index d.tail) := by
  refine ⟨cAgree_step_events spec, ?_, ?_, ?_, cAgree_step_finals spec⟩
  · have hparam := spec.paramEq
    have hbufOk := spec.bufOk
    cases hb : d.buf? with
    | none =>
      simp only [hb] at hparam
      rw [ParamHead.cons]
      dsimp only
      rw [spec.bufsEq, hparam]
      simpa [ParamStepData.headInputs, hb] using spec.ih.bytesIn
    | some b =>
      simp only [hb] at hparam hbufOk
      rw [ParamHead.cons]
      dsimp only
      rw [spec.bufsEq, hparam]
      simp only [ParamStepData.headInputs, hb, List.singleton_append, List.flatMap_cons,
        Buffer.addr, hbufOk.addrEq, hbufOk.lenEq, hbufOk.readEq]
      exact congrArg (b.bytes ++ ·) spec.ih.bytesIn
  · have hbufOk := spec.bufOk
    cases hb : d.buf? with
    | none =>
      rw [ParamHead.cons]
      dsimp only
      rw [spec.bufsEq]
      simpa [ParamStepData.headInputs, ParamStepData.headOutputs, hb] using spec.ih.access
    | some b =>
      simp only [hb] at hbufOk
      exact cAgree_step_access spec hb hbufOk
  · have hbufOk := spec.bufOk
    cases hb : d.buf? with
    | none =>
      rw [ParamHead.cons]
      dsimp only
      rw [spec.bufsEq, spec.spansEq]
      simpa [ParamStepData.headOutputs, ParamStepData.headSpans, hb] using spec.ih.spans
    | some b =>
      simp only [hb] at hbufOk
      have buf0 :
        (⟨d.index, b.len⟩ : Buffer).span d.ctx.words = ⟨b.addr, b.bytes.length, true⟩ := by
        simp only [Buffer.span, Buffer.addr, hbufOk.addrEq, hbufOk.lenEq]
      rw [ParamHead.cons]
      dsimp only
      rw [spec.bufsEq, spec.spansEq]
      cases hex : b.exclusive <;>
        simpa [ParamStepData.headOutputs, ParamStepData.headSpans, hb, hex, buf0,
          List.filter_cons] using spec.ih.spans

/-- Data for one parameter step in `cAgree`. This is data. -/
private structure OneParamData where
  /-- the call-site environment -/
  ctx : ArgCtx
  /-- the parameter head being checked -/
  head : ParamHead
  /-- the argument word index of this parameter -/
  index : Nat
  /-- the parameter position in the Core signature -/
  pos : Nat
  /-- the remaining parameter tail -/
  tail : ParamTail

/-- Evidence for one parameter step in `cAgree`. This is proof-only evidence. -/
private structure OneParamOk (d : OneParamData) : Prop where
  /-- the tail index equals `d.index + d.head.step` -/
  tailIndex : d.tail.index = d.index + d.head.step
  /-- `ParamClass.ofTy` classifies `d.head.ty` as `d.head.cls` -/
  clsOk : ParamClass.ofTy d.ctx.width d.pos d.head.ty = .ok d.head.cls
  /-- `externParam` encodes `d.head.val` as `d.head.param` -/
  hereOk : externParam d.ctx.width d.head.ty d.head.val = some d.head.param
  /-- `paramView` accepts the head argument words -/
  viewOk :
    (paramView d.ctx.width d.ctx.mem d.head.cls d.head.ty d.head.val
          ((d.ctx.words.drop d.index).take d.head.step)).represents =
      true
  /-- the remaining parameters satisfy `CAgree` -/
  ih : CAgree d.ctx d.tail

/-- `finalsRepresent` skips any type that is neither a reference nor a slice. -/
private theorem finalsRepresent_skip {width : Width} {ty : Ty} {tys : List Ty}
    (notRef : ∀ ex t, ty ≠ .ref ex t) (notSlice : ∀ ex e, ty ≠ .slice ex e) :
    ∀ mem spans fs,
      finalsRepresent width mem (ty :: tys) spans fs = finalsRepresent width mem tys spans fs := by
  intro mem spans fs
  cases ty with
  | ref ex t => exact absurd rfl (notRef ex t)
  | slice ex e => exact absurd rfl (notSlice ex e)
  | _ => rfl

/-- Zero-word unit-parameter step of `cAgree`. -/
private theorem cAgree_none {d : OneParamData} (hCls : d.head.cls = .none) (hStep : d.head.step = 0)
    (step : OneParamOk d) : CAgree d.ctx (d.head.cons d.index d.tail) := by
  have tailIdx : d.tail.index = d.index := by simpa [hStep] using step.tailIndex
  have clsOk := step.clsOk
  rw [hCls] at clsOk
  have hty : d.head.ty = .unit := ofTy_none clsOk
  have hereOk := step.hereOk
  rw [hty] at hereOk
  have hparam : d.head.param = ⟨[], none, [], false⟩ := externParam_unit hereOk
  refine
    cAgree_step (d := ⟨d.ctx, d.head, d.index, d.tail, [], [], none⟩)
      ⟨step.tailIndex, step.ih, by simp [tailIdx], by simp [hStep], by simp [hStep], by
        simp [hCls, Convention.paramBytes], ?_, ?_, by simp [hparam], fun _ _ => by
        simp [hparam, maskWords, keepWords], fun _ _ _ => by simp [hty, finalsRepresent]⟩
  · simp [hCls, hty, tailIdx, paramBuffers, ParamClass.wordCount, ParamStepData.headInputs,
      ParamStepData.headOutputs]
  · simp [hCls, hty, argsView, paramView, ParamClass.wordCount, tailIdx, ParamStepData.headSpans]

/-- A one-word parameter preserves `CAgree`. -/
private theorem cAgree_word {d : OneParamData} {size : Nat} (hCls : d.head.cls = .word size)
    (hStep : d.head.step = 1) (step : OneParamOk d) :
    CAgree d.ctx (d.head.cons d.index d.tail) := by
  have tailIdx : d.tail.index = d.index + 1 := by rw [step.tailIndex, hStep]
  have clsOk := step.clsOk
  rw [hCls] at clsOk
  have info := ofTy_wordInfo clsOk
  obtain ⟨bytes, encInfo⟩ := externParam_word info step.hereOk
  have view := step.viewOk
  rw [hCls, hStep] at view
  obtain ⟨w, rest, hws⟩ : ∃ w rest, d.ctx.words.drop d.index = w :: rest := by
    cases h : d.ctx.words.drop d.index with
    | nil => simp [paramView, h] at view
    | cons w rest => exact ⟨w, rest, rfl⟩
  obtain ⟨hdrop, -⟩ := drop_cons hws
  have pvWord :
    paramView d.ctx.width d.ctx.mem (.word size) d.head.ty d.head.val [w] =
      ⟨w % 2 ^ (8 * size) == Layout.bytesToNat bytes, none⟩ := by
    cases hty : d.head.ty with
    | ref ex t => exact absurd hty (info.notRef ex t)
    | slice ex e => exact absurd hty (info.notSlice ex e)
    | _ => simp only [paramView, ← hty, encInfo.encoded]
  simp only [hws, List.take_succ_cons, List.take_zero, pvWord, beq_iff_eq] at view
  refine
    cAgree_step (d := ⟨d.ctx, d.head, d.index, d.tail, [w], [size], none⟩)
      ⟨step.tailIndex, step.ih, by simp [hws, tailIdx, hdrop], by simp [hStep], by simp [hStep], by
        simp [hCls, Convention.paramBytes], ?_, ?_, by simp [encInfo.paramEq], ?_,
        finalsRepresent_skip info.notRef info.notSlice⟩
  · rw [hCls, tailIdx]
    exact paramBuffers_noBuf d.ctx info.notRef info.notSlice
  · simp [hCls, argsView, pvWord, hws, hdrop, tailIdx, ParamClass.wordCount,
      ParamStepData.headSpans]
  · intro dropped hd
    have hlt : d.index < d.tail.index := by omega
    have h0 := hd d.index (Nat.le_refl _) hlt
    have f0 : d.index ∉ dropped := by simpa [ParamStepData.headInputs] using h0
    simp [maskWords, keepWords, f0, view, encInfo.paramEq]

/-- A wide scalar parameter preserves `CAgree`. -/
private theorem cAgree_wide {d : OneParamData} (hCls : d.head.cls = .wide) (hStep : d.head.step = 2)
    (step : OneParamOk d) : CAgree d.ctx (d.head.cons d.index d.tail) := by
  have tailIdx : d.tail.index = d.index + 2 := by rw [step.tailIndex, hStep]
  have clsOk := step.clsOk
  rw [hCls] at clsOk
  obtain ⟨s, info⟩ := ofTy_wide clsOk
  have hty : d.head.ty = .scalar s := info.eqScalar
  have hereOk := step.hereOk
  rw [hty] at hereOk
  obtain ⟨bytes, encInfo⟩ := externParam_wide (by rwa [hty] at info) hereOk
  have view := step.viewOk
  rw [hCls, hStep, hty] at view
  obtain ⟨tw, htwo⟩ : ∃ tw : TwoWords, DropTwo d.ctx.words d.index tw := by
    cases h : d.ctx.words.drop d.index with
    | nil => simp [paramView, h] at view
    | cons w0 r =>
      cases r with
      | nil => simp [paramView, h] at view
      | cons w1 rest => exact ⟨⟨w0, w1, rest⟩, dropTwo_of h⟩
  simp only [htwo.dropEq, List.take_succ_cons, List.take_zero, paramView, encInfo.encoded,
    Bool.and_eq_true, beq_iff_eq] at view
  obtain ⟨⟨-, hw0⟩, hw1⟩ := view
  refine
    cAgree_step (d :=
      ⟨d.ctx, d.head, d.index, d.tail, [tw.first, tw.second],
        [d.ctx.width.bytes, d.ctx.width.bytes], none⟩)
      ⟨step.tailIndex, step.ih, by simp [htwo.dropEq, tailIdx, htwo.drop2Eq], by simp [hStep], by
        simp [hStep], by simp [hCls, Convention.paramBytes], ?_, ?_, by simp [encInfo.paramEq], ?_,
        finalsRepresent_skip info.notRef info.notSlice⟩
  · rw [hCls, tailIdx]
    exact paramBuffers_noBuf d.ctx info.notRef info.notSlice
  · simp [hCls, hty, argsView, paramView, encInfo.encoded, htwo.dropEq, htwo.drop2Eq, tailIdx,
      ParamClass.wordCount, ParamStepData.headSpans]
  · intro dropped hd
    have hlt0 : d.index < d.tail.index := by omega
    have hlt1 : d.index + 1 < d.tail.index := by omega
    have h0 := hd d.index (Nat.le_refl _) hlt0
    have h1 := hd (d.index + 1) (Nat.le_succ _) hlt1
    have f0 : d.index ∉ dropped := by simpa [ParamStepData.headInputs] using h0
    have f1 : d.index + 1 ∉ dropped := by simpa [ParamStepData.headInputs] using h1
    simp [maskWords, keepWords, f0, f1, hw0, hw1, encInfo.paramEq]

/-- A reference parameter preserves `CAgree`. -/
private theorem cAgree_ref {d : OneParamData} (hCls : d.head.cls = .ref) (hStep : d.head.step = 1)
    (step : OneParamOk d) : CAgree d.ctx (d.head.cons d.index d.tail) := by
  have tailIdx : d.tail.index = d.index + 1 := by rw [step.tailIndex, hStep]
  have clsOk := step.clsOk
  rw [hCls] at clsOk
  obtain ⟨ex, t, hty⟩ := ofTy_ref clsOk
  have hereOk := step.hereOk
  rw [hty] at hereOk
  obtain ⟨bytes, enc, hparam⟩ := externParam_ref hereOk
  have blen : bytes.length = t.size d.ctx.width :=
    (Layout.roundTrip d.ctx.width t d.head.val bytes enc).1
  have view := step.viewOk
  rw [hCls, hStep, hty] at view
  obtain ⟨w, rest, hws⟩ : ∃ w rest, d.ctx.words.drop d.index = w :: rest := by
    cases h : d.ctx.words.drop d.index with
    | nil => simp [paramView, h] at view
    | cons w rest => exact ⟨w, rest, rfl⟩
  obtain ⟨hdrop, hget⟩ := drop_cons hws
  simp only [hws, List.take_succ_cons, List.take_zero, paramView, enc, Bool.and_eq_true,
    decide_eq_true_eq] at view
  have held2 :
    d.ctx.mem.readBytes w bytes.length = bytes ∧
      (if ex = true then d.ctx.mem.writable w bytes.length else d.ctx.mem.readable w bytes.length) =
        true := by
    simpa [holdsBytes] using view.1
  let buf : ParamBuf := ⟨t.size d.ctx.width, w, ex, t, bytes⟩
  refine
    cAgree_step (d := ⟨d.ctx, d.head, d.index, d.tail, [w], [d.ctx.width.bytes], some buf⟩)
      ⟨step.tailIndex, step.ih, by simp [hws, tailIdx, hdrop], by simp [hStep], by simp [hStep], by
        simp [hCls, Convention.paramBytes], ?_, ?_, by simp [hparam, buf], ?_, ?_⟩
  · cases ex <;>
      simp [hCls, hty, tailIdx, paramBuffers, ParamClass.wordCount, ParamStepData.headInputs,
        ParamStepData.headOutputs, buf]
  · simp [hCls, hty, argsView, paramView, hws, hdrop, tailIdx, enc, ParamClass.wordCount,
      ParamStepData.headSpans, buf]
  · intro dropped hd
    have hlt : d.index < d.tail.index := by omega
    have h0 := hd d.index (Nat.le_refl _) hlt
    have inD : d.index ∈ dropped :=
      h0.2 ⟨⟨d.index, buf.len⟩, by simp [ParamStepData.headInputs], rfl⟩
    simp [maskWords, keepWords, inD, hparam]
  · refine ⟨by simp [hStep], hget, blen.symm, held2.1, held2.2, ?_, ?_⟩
    · intro hex _ _ _
      dsimp only [buf] at hex
      simp [hty, hex, finalsRepresent]
    · intro hex mem' spans final fs encoded henc hlen hread
      dsimp only [buf] at hex henc hlen hread ⊢
      simp [hty, hex, finalsRepresent, henc, hlen, hread]

/-- Eight times a target width's byte count equals its bit width. -/
private theorem width_bits_eq (width : Width) : 8 * width.bytes = width.bits := by
  rcases width.valid with h | h <;> simp [Width.bytes, h]

/-- Unpacked argument-word and memory facts for a represented slice parameter. This is proof-only
evidence. -/
private structure SliceViewOk (ctx : ArgCtx) (index : Nat) (ex : Bool) (elems : List Val)
    (bytes : List UInt8) (tw : TwoWords) : Prop where
  /-- the two argument words starting at `index` satisfy `DropTwo` -/
  dropTwo : DropTwo ctx.words index tw
  /-- the length word is in `ctx.words` -/
  lenMem : tw.second ∈ ctx.words
  /-- the length word equals `elems.length` -/
  lenEq : tw.second = elems.length
  /-- entry memory holds `bytes` at `tw.first` -/
  readEq : ctx.mem.readBytes tw.first bytes.length = bytes
  /-- entry memory is readable or writable at `tw.first` -/
  accessOk :
    (if ex = true then ctx.mem.writable tw.first bytes.length
      else ctx.mem.readable tw.first bytes.length) =
      true

/-- A `paramView`-accepted slice parameter yields `SliceViewOk`. -/
private theorem slice_view_ok {ctx : ArgCtx} {index : Nat} {ex : Bool} {elem : Ty} :
    ∀ {elems : List Val} {bytes : List UInt8},
      (Ty.arr elem elems.length).encode ctx.width (.agg elems) = some bytes →
        (paramView ctx.width ctx.mem .slice (.slice ex elem) (.agg elems)
              ((ctx.words.drop index).take 2)).represents =
          true →
        ∃ tw : TwoWords, SliceViewOk ctx index ex elems bytes tw := by
  intro elems bytes hEnc view
  obtain ⟨tw, htwo⟩ : ∃ tw : TwoWords, DropTwo ctx.words index tw := by
    cases h : ctx.words.drop index with
    | nil => simp [paramView, h] at view
    | cons a r =>
      cases r with
      | nil => simp [paramView, h] at view
      | cons l rest => exact ⟨⟨a, l, rest⟩, dropTwo_of h⟩
  have lMem : tw.second ∈ ctx.words := by
    apply List.mem_of_mem_drop
    rw [htwo.dropEq]
    simp
  simp only [htwo.dropEq, List.take_succ_cons, List.take_zero, paramView, hEnc, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq] at view
  obtain ⟨⟨lenEq, held⟩, -⟩ := view
  have held2 :
    ctx.mem.readBytes tw.first bytes.length = bytes ∧
      (if ex = true then ctx.mem.writable tw.first bytes.length
        else ctx.mem.readable tw.first bytes.length) =
        true := by
    simpa [holdsBytes] using held
  exact ⟨tw, ⟨htwo, lMem, lenEq, held2.1, held2.2⟩⟩

/-- A slice parameter preserves `CAgree`. -/
private theorem cAgree_slice {d : OneParamData}
    (bounded : ∀ w ∈ d.ctx.words, w < 2 ^ d.ctx.width.bits) (hCls : d.head.cls = .slice)
    (hStep : d.head.step = 2) (step : OneParamOk d) :
    CAgree d.ctx (d.head.cons d.index d.tail) := by
  have tailIdx : d.tail.index = d.index + 2 := by rw [step.tailIndex, hStep]
  have clsOk := step.clsOk
  rw [hCls] at clsOk
  obtain ⟨ex, elem, hty⟩ := ofTy_slice clsOk
  have hereOk := step.hereOk
  rw [hty] at hereOk
  obtain ⟨elems, bytes, encInfo⟩ := externParam_slice hereOk
  have hEnc : (Ty.arr elem elems.length).encode d.ctx.width (.agg elems) = some bytes := by
    simpa [encInfo.valEq] using encInfo.encoded
  have blen : bytes.length = elems.length * elem.size d.ctx.width :=
    (Layout.roundTrip d.ctx.width (.arr elem elems.length) (.agg elems) bytes hEnc).1
  have view := step.viewOk
  rw [hCls, hStep, hty, encInfo.valEq] at view
  obtain ⟨tw, sv⟩ := slice_view_ok hEnc view
  let buf : ParamBuf :=
    ⟨tw.second * elem.size d.ctx.width, tw.first, ex, .arr elem elems.length, bytes⟩
  refine
    cAgree_step (d :=
      ⟨d.ctx, d.head, d.index, d.tail, [tw.first, tw.second],
        [d.ctx.width.bytes, d.ctx.width.bytes], some buf⟩)
      ⟨step.tailIndex, step.ih, by simp [sv.dropTwo.dropEq, tailIdx, sv.dropTwo.drop2Eq], by
        simp [hStep], by simp [hStep], by simp [hCls, Convention.paramBytes], ?_, ?_, by
        simp [encInfo.paramEq, buf], ?_, ?_⟩
  · cases ex <;>
      simp only [hCls, hty, tailIdx, paramBuffers, ParamClass.wordCount, sv.dropTwo.get1,
        ParamStepData.headInputs, ParamStepData.headOutputs, buf, Bool.false_eq_true, ↓reduceIte,
        List.singleton_append, List.nil_append]
  · simp [hCls, hty, encInfo.valEq, argsView, paramView, sv.dropTwo.dropEq, sv.dropTwo.drop2Eq,
      tailIdx, hEnc, ParamClass.wordCount, ParamStepData.headSpans, buf]
  · intro dropped hd
    have inD : d.index ∈ dropped :=
      (hd d.index (Nat.le_refl _) (Nat.lt_of_lt_of_eq (by omega) tailIdx.symm)).2
        ⟨⟨d.index, buf.len⟩, by simp [ParamStepData.headInputs], rfl⟩
    have notD : d.index + 1 ∉ dropped := by
      have h1 := hd (d.index + 1) (Nat.le_succ _) (Nat.lt_of_lt_of_eq (by omega) tailIdx.symm)
      simp only [ParamStepData.headInputs, List.mem_singleton, exists_eq_left] at h1
      intro hm
      have haddr := h1.1 hm
      change d.index = d.index + 1 at haddr
      omega
    have lt : elems.length < 2 ^ d.ctx.width.bits := by
      rw [← sv.lenEq]
      exact bounded tw.second sv.lenMem
    simp [maskWords, keepWords, inD, notD, sv.lenEq, width_bits_eq, Nat.mod_eq_of_lt lt,
      encInfo.paramEq]
  · refine ⟨by simp [hStep], sv.dropTwo.get0, ?_, sv.readEq, sv.accessOk, ?_, ?_⟩
    · dsimp only [buf]
      rw [blen, sv.lenEq]
    · intro hex _ _ _
      dsimp only [buf] at hex
      simp [hty, hex, finalsRepresent]
    · intro hex mem' spans final fs encoded henc hlen hread
      dsimp only [buf] at hex henc hlen hread ⊢
      obtain ⟨fe, rfl, feLen⟩ : ∃ fe, final = .agg fe ∧ fe.length = elems.length := by
        cases final <;> simp_all [Ty.encode]
      simp [hty, hex, finalsRepresent, feLen, henc, hlen, hread]

/-- Splitting `paramClasses` on a non-empty type list yields the head class and tail classes.
This is proof-only evidence. -/
private structure ParamClassCons (width : Width) (k : Nat) (ty : Ty) (tys : List Ty)
    (classes : List ParamClass) (cls : ParamClass) (rest : List ParamClass) : Prop where
  /-- `ParamClass.ofTy` classifies `ty` as `cls` -/
  headOk : ParamClass.ofTy width k ty = .ok cls
  /-- `paramClasses` classifies `tys` as `rest` -/
  tailOk : paramClasses width (k + 1) tys = .ok rest
  /-- `classes` is `cls :: rest` -/
  eq : classes = cls :: rest

/-- A succeeding `paramClasses` call on `ty :: tys` yields `ParamClassCons`. -/
private theorem paramClasses_cons {width : Width} {k : Nat} {ty : Ty} {tys : List Ty}
    {classes : List ParamClass} (h : paramClasses width k (ty :: tys) = .ok classes) :
    ∃ cls rest, ParamClassCons width k ty tys classes cls rest := by
  simp only [paramClasses, except_bind_ok, pure, Except.pure, Except.ok.injEq] at h
  obtain ⟨cls, headOk, hTail⟩ := h
  obtain ⟨rest, tailOk, eq⟩ := hTail
  exact ⟨cls, rest, ⟨headOk, tailOk, eq.symm⟩⟩

/-- Base case of `cAgree` for an empty parameter list. -/
private theorem cAgree_nil {ctx : ArgCtx} {t : ParamTail} (hNil : t.tys = [])
    (classesOk : paramClasses ctx.width 0 t.tys = .ok t.classes)
    (view :
      (argsView ctx.width ctx.mem t.classes t.tys t.vals (ctx.words.drop t.index)).represents =
        true)
    (extern : externParams ctx.width t.tys t.vals = some t.params) : CAgree ctx t := by
  rw [hNil] at classesOk view extern
  have hcls : t.classes = [] := by
    simp only [paramClasses, Except.ok.injEq] at classesOk
    exact classesOk.symm
  cases hv : t.vals with
  | cons => simp [hcls, hv, argsView] at view
  | nil =>
    have hps : t.params = [] := by
      simp only [hv, externParams, Option.some.injEq] at extern
      exact extern.symm
    cases hw : ctx.words.drop t.index with
    | cons => simp [hcls, hv, argsView, hw] at view
    | nil =>
      refine
        ⟨fun _ _ => by simp [hcls, hps, Convention.paramBytes, maskWords, keepWords, hw], by
          simp [hNil, hcls, hps, paramBuffers], by
          simp [hNil, hcls, paramBuffers, SyscallBuffers.accessible, SyscallBuffers.writes], by
          simp [hNil, hcls, hv, paramBuffers, argsView, hw], fun _ _ _ h _ => ?_⟩
      simp only [hps, externFinals, Option.some.injEq] at h
      subst h
      simp [hNil, hcls, finalsRepresent, paramBuffers]

/-- Well-typed, represented argument words for a parameter list satisfy `CAgree`. -/
private theorem cAgree (ctx : ArgCtx) (bounded : ∀ w ∈ ctx.words, w < 2 ^ ctx.width.bits) :
    ∀ (tys : List Ty) (k index : Nat) (classes : List ParamClass) (vals : List Val)
      (ps : List ExternParam),
      paramClasses ctx.width k tys = .ok classes →
        (argsView ctx.width ctx.mem classes tys vals (ctx.words.drop index)).represents = true →
        externParams ctx.width tys vals = some ps → CAgree ctx ⟨index, tys, classes, vals, ps⟩
  | [], _, index, classes, vals, ps, classesOk, view, extern =>
    cAgree_nil (ctx := ctx) (t := ⟨index, [], classes, vals, ps⟩) rfl
      (by simpa [paramClasses] using classesOk) view extern
  | ty :: tys, k, index, classes, vals, ps, classesOk, view, extern => by
    obtain ⟨cls, rest, hcons⟩ := paramClasses_cons classesOk
    have clsEq := hcons.eq
    subst clsEq
    cases vals with
    | nil => simp [argsView] at view
    | cons v vals =>
      simp only [argsView, Bool.and_eq_true] at view
      simp only [externParams] at extern
      split at extern <;> cases extern
      next here later hereOk
        laterOk =>
        have ih :=
          cAgree ctx bounded tys (k + 1) (index + cls.wordCount) rest vals later hcons.tailOk
            (by simpa [List.drop_drop, Nat.add_comm] using view.2) laterOk
        cases cls with
        | wide =>
          exact
            cAgree_wide (d := ⟨ctx, ⟨2, .wide, ty, v, here⟩, index, k, _⟩) rfl rfl
              ⟨rfl, hcons.headOk, hereOk, by
                simpa [ParamClass.wordCount, List.drop_drop] using view.1, ih⟩
        | none =>
          exact
            cAgree_none (d := ⟨ctx, ⟨0, .none, ty, v, here⟩, index, k, _⟩) rfl rfl
              ⟨rfl, hcons.headOk, hereOk, by
                simpa [ParamClass.wordCount, List.drop_drop] using view.1, ih⟩
        | word size =>
          exact
            cAgree_word (d := ⟨ctx, ⟨1, .word size, ty, v, here⟩, index, k, _⟩) rfl rfl
              ⟨rfl, hcons.headOk, hereOk, by
                simpa [ParamClass.wordCount, List.drop_drop] using view.1, ih⟩
        | ref =>
          exact
            cAgree_ref (d := ⟨ctx, ⟨1, .ref, ty, v, here⟩, index, k, _⟩) rfl rfl
              ⟨rfl, hcons.headOk, hereOk, view.1, ih⟩
        | slice =>
          exact
            cAgree_slice (d := ⟨ctx, ⟨2, .slice, ty, v, here⟩, index, k, _⟩) bounded rfl rfl
              ⟨rfl, hcons.headOk, hereOk, view.1, ih⟩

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
  · cases c
    exact ⟨rfl, pos, .inl ⟨rfl, le⟩⟩
  · cases c
    exact ⟨rfl, by omega, .inr ⟨rfl, gt, le⟩⟩
  · cases c

/-- A result of class `hidden bytes` has more than two words of bytes. -/
private theorem resultClass_hidden {width : Width} {ty : Ty} {bytes : Nat}
    (h : ResultClass.ofTy width ty = .ok (.hidden bytes)) :
    ty.size width = bytes ∧ 2 * width.bytes < bytes := by
  rcases (ofTy_ok h).2 with ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, gt⟩ <;> cases c
  exact ⟨rfl, gt⟩

/-- Reducing a word modulo `2 ^ width.bits` before and after taking `k` low bytes leaves the low
`k` bytes unchanged when `k ≤ width.bytes`. -/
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
  have h4le : 4 ≤ site.width.bytes := by
    rcases site.width.valid with hw | hw <;> simp [Width.bytes, hw]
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
    have lt64 : Scalar.word .w64 .i32 (site.raw % 2 ^ 32) < 2 ^ 64 := by
      dsimp [Scalar.word]
      split <;> omega
    rw [hw'] at hsize ⊢
    simp only [resultWordsFor, cutResults, hsize, w64_bits, w64_bytes, w32,
      Layout.bytesToNat_natBytes, show (256 : Nat) ^ 4 = 2 ^ 32 by decide, List.mapIdx_cons,
      List.mapIdx_nil, List.map_cons, List.map_nil, BitVec.toNat_ofNat, Nat.mul_zero, Nat.sub_zero,
      show min 8 4 = 4 by decide, true_and, ↓reduceIte, List.cons.injEq, and_true]
    rw [Nat.mod_mod_of_dvd _ (by decide : 2 ^ 32 ∣ 2 ^ 64), Nat.mod_eq_of_lt lt64]

/-- A result of one or two words, which a C function returns in the result registers with
whatever it leaves above the result's bytes, is read from them as the result's encoding. -/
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
  obtain ⟨hsize, pos, hc⟩ := resultClass_words cls
  have hpow : (256 : Nat) ^ site.width.bytes = 2 ^ site.width.bits := by
    rcases site.width.valid with hw | hw <;> simp [Width.bytes, hw] <;> decide
  have h4le : 4 ≤ site.width.bytes := by
    rcases site.width.valid with hw | hw <;> simp [Width.bytes, hw]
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

/-! ## The call -/

/-- The answer's bytes written over buffers that are the exclusive spans of an accepted list are
laid over each buffer in order, and no byte outside the exclusive spans changes. -/
private theorem writes_facts (ctx : ArgCtx) {writes : List Buffer} {spans : List Span}
    {out : List UInt8} (hW : writes.map (·.span ctx.words) = spans.filter (·.exclusive))
    (apart : exclusiveApart spans = true) :
    Laid (ctx.mem.writeBuffers ctx.words writes out) ctx.mem ctx.words writes out ∧
      ∀ a,
        (∀ span ∈ spans, span.exclusive = true → span.contains a = false) →
          (ctx.mem.writeBuffers ctx.words writes out).bytes a = ctx.mem.bytes a := by
  refine ⟨laid_writeBuffers ctx.words writes out ctx.mem ?_, fun a outside => ?_⟩
  · have pair := exclusiveApart_pairwise apart
    rw [← hW, List.pairwise_map] at pair
    exact pair
  · refine writeBuffers_bytes fun buf m => ?_
    have inFilt : buf.span ctx.words ∈ spans.filter (·.exclusive) := by
      rw [← hW]
      exact List.mem_map_of_mem m
    obtain ⟨inSpans, ex⟩ := List.mem_filter.1 inFilt
    exact outside _ inSpans ex

/-- All inputs and proof hypotheses for one C call realisation step. This is a mix of data fields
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
  /-- `ResultClass.ofTy` produces `conv.result` -/
  resultOk : ResultClass.ofTy width sig.result = .ok conv.result
  /-- converting `words` to bitvectors and back is the identity -/
  argNats : (words.map (BitVec.ofNat width.bits)).map (·.toNat) = words
  /-- the argument word count matches `conv.argWords` -/
  lenOk : words.length = conv.argWords
  /-- the argument words represent `vals` in `mem` -/
  argsRep :
    (argsView width mem conv.params sig.params vals (paramWords conv words)).represents = true
  /-- the hidden result span, if present, is writable and within the address space -/
  hiddenOk :
    (match (hiddenSpan conv words).toList with
      | [span] => mem.writable span.addr span.len && decide (span.addr + span.len ≤ 2 ^ width.bits)
      | _ => true) =
      true
  /-- all exclusive spans of the call are pairwise disjoint -/
  apartOk :
    exclusiveApart
        ((argsView width mem conv.params sig.params vals (paramWords conv words)).spans ++
          (hiddenSpan conv words).toList) =
      true
  /-- `paramClasses` produces `conv.params` -/
  paramsOk : paramClasses width 0 sig.params = .ok conv.params
  /-- `externParams` produces `ps` -/
  hps : externParams width sig.params vals = some ps
  /-- every argument word fits in `width.bits` bits -/
  bounded : ∀ w ∈ words, w < 2 ^ width.bits
  /-- `externFinals` produces `written` -/
  hwr : externFinals width ps outc.answer.bytesOut = some written
  /-- `externResult` produces `result` -/
  hres : externResult width sig.result outc.answer written.rest = some result
  /-- the oracle produces `outc` for the encoded call -/
  hout : World.callExtern oracle world ⟨.cfn sym, ps.flatMap (·.words), ps.flatMap (·.bytes)⟩ = outc
  /-- the predicate marking free memory addresses -/
  free : Nat → Bool

/-- The `CEntry` constructed from a `CCallSetup`. -/
private def CCallSetup.entry (S : CCallSetup) : CEntry :=
  { addr := S.addr, symbol := S.sym, arity := S.conv.argWords,
    buffers := cBuffers S.width S.sig S.conv, resultWords := S.conv.resultWords,
    argBytes := S.conv.argBytes S.width, hiddenResult := S.conv.result.isHidden }

/-- The `ArgCtx` projection of a `CCallSetup`. -/
private def CCallSetup.argCtx (S : CCallSetup) : ArgCtx :=
  ⟨S.width, S.mem, S.words⟩

/-- The result of a `CCallSetup` whose result has at most two words is the encoding of the low
bytes of the answer's word. -/
private theorem CCallSetup.result_encode (S : CCallSetup)
    (small : S.sig.result.size S.width ≤ 2 * S.width.bytes) :
    S.sig.result.encode S.width S.result =
      some (Memory.natBytes S.outc.answer.result (S.sig.result.size S.width)) := by
  have h := S.hres
  simp only [externResult, small, ↓reduceIte] at h
  exact ofBytes_encode h

/-- Proof that a machine C call outcome `out` realises the Core call described by `S`. This is
proof-only evidence. -/
private structure CCallRealised (S : CCallSetup) (out : CallOutcome S.width.bits) : Prop where
  /-- `cCallMeaning` evaluates to `out` -/
  called :
    cCallMeaning S.oracle S.entry S.world (S.words.map (BitVec.ofNat S.width.bits)) S.mem = some out
  /-- the resulting world matches the oracle outcome -/
  world : out.world = S.outc.world
  /-- the cut result words and memory represent the Core result -/
  result :
    resultRepresents S.width S.conv.result S.sig.result S.result S.words
        ((cutResults S.width S.sig out.results).map (·.toNat)) out.mem =
      true
  /-- the resulting memory represents all exclusive final values -/
  finals :
    finalsRepresent S.width out.mem S.sig.params
        (callView S.width S.sig S.conv S.vals S.words S.mem).spans S.written.finals =
      true
  /-- memory regions are preserved -/
  regions : out.mem.regions = S.mem.regions
  /-- bytes outside exclusive spans and free regions are unchanged -/
  untouched :
    ∀ a,
      S.free a = false →
        (∀ span ∈ (callView S.width S.sig S.conv S.vals S.words S.mem).spans,
          span.exclusive = true → span.contains a = false) →
        out.mem.bytes a = S.mem.bytes a

/-- Evidence needed by `CCallSetup.finish` to package `CCallRealised` once buffers, events,
results, and finals have been matched. This is proof-only evidence. -/
private structure CCallFinishEvidence (S : CCallSetup) (writes : List Buffer) (spans : List Span) :
    Prop where
  /-- all buffers of the call are accessible -/
  access : (cBuffers S.width S.sig S.conv S.words).accessible S.words S.mem = true
  /-- the masked event words agree with the Core extern parameters -/
  events :
    keepWords (cBuffers S.width S.sig S.conv S.words).addrArgs 0
        (maskWords (S.conv.argBytes S.width) S.words) =
      S.ps.flatMap (·.words)
  /-- the input buffer bytes agree with the Core extern parameters -/
  bytesIn :
    (cBuffers S.width S.sig S.conv S.words).inputs.flatMap
        (fun buf => S.mem.readBytes (buf.addr S.words) buf.len) =
      S.ps.flatMap (·.bytes)
  /-- the buffers written by `cBuffers` equal `writes` -/
  writesEq : (cBuffers S.width S.sig S.conv S.words).writes = writes
  /-- `writes` map to the exclusive spans of `spans` -/
  spansMap : writes.map (·.span S.words) = spans.filter (·.exclusive)
  /-- `callView.spans` equals `spans` -/
  spansEq : (callView S.width S.sig S.conv S.vals S.words S.mem).spans = spans
  /-- exclusive spans in `spans` are pairwise disjoint -/
  apart : exclusiveApart spans = true
  /-- the result representation check holds after writing `writes` -/
  resultRep :
    resultRepresents S.width S.conv.result S.sig.result S.result S.words
        ((cutResults S.width S.sig (cResults S.entry S.words S.outc.answer.result S.width.bits)).map
          (·.toNat))
        (S.mem.writeBuffers S.words writes S.outc.answer.bytesOut) =
      true
  /-- the final-value representation check holds after writing `writes` -/
  finalsRep :
    finalsRepresent S.width (S.mem.writeBuffers S.words writes S.outc.answer.bytesOut) S.sig.params
        spans S.written.finals =
      true

/-- Assemble `CCallRealised` from `CCallFinishEvidence`. -/
private theorem CCallSetup.finish (S : CCallSetup) (writes : List Buffer) (spans : List Span)
    (ev : CCallFinishEvidence S writes spans) : ∃ out, CCallRealised S out := by
  have wf := writes_facts S.argCtx (out := S.outc.answer.bytesOut) ev.spansMap ev.apart
  have meaning :
    cCallMeaning S.oracle S.entry S.world (S.words.map (BitVec.ofNat S.width.bits)) S.mem =
      some
        { results := cResults S.entry S.words S.outc.answer.result S.width.bits,
          mem := S.mem.writeBuffers S.words writes S.outc.answer.bytesOut,
          world := S.outc.world } := by
    unfold cCallMeaning CCallSetup.entry
    simp only [S.argNats, List.length_map, S.lenOk, ev.access, and_self, ↓reduceIte, ev.events,
      ev.bytesIn, S.hout, ev.writesEq]
  refine
    ⟨_,
      ⟨meaning, rfl, ev.resultRep, ?_,
        Memory.writeBuffers_regions S.words writes S.outc.answer.bytesOut S.mem, ?_⟩⟩
  · rw [ev.spansEq]
    exact ev.finalsRep
  · intro a _ outside
    rw [ev.spansEq] at outside
    exact wf.2 a outside

/-- A non-hidden result satisfies `resultRepresents` after writing the parameter outputs. -/
private theorem CCallSetup.no_hidden_result_rep (S : CCallSetup)
    (nh : ∀ b, S.conv.result ≠ .hidden b) :
    resultRepresents S.width S.conv.result S.sig.result S.result S.words
        ((cutResults S.width S.sig (cResults S.entry S.words S.outc.answer.result S.width.bits)).map
          (·.toNat))
        (S.mem.writeBuffers S.words
          (paramBuffers S.width S.words 0 S.conv.params S.sig.params).outputs
          S.outc.answer.bytesOut) =
      true := by
  cases hr : S.conv.result with
  | hidden b => exact absurd hr (nh b)
  | none =>
    have cls : ResultClass.ofTy S.width S.sig.result = .ok .none := by
      rw [← hr]
      exact S.resultOk
    have sz := resultClass_none cls
    have enc := S.result_encode (by omega)
    simp only [sz, Memory.natBytes, List.range_zero, List.map_nil] at enc
    simp [resultRepresents, cResults, CCallSetup.entry, ResultClass.isHidden,
      Convention.resultWords, ResultClass.wordCount, hr, cutResults, enc]
  | words count
    b =>
    have cls : ResultClass.ofTy S.width S.sig.result = .ok (.words count b) := by
      rw [← hr]
      exact S.resultOk
    obtain ⟨sz, -, bnd⟩ := resultClass_words cls
    have enc := S.result_encode (by omega)
    rw [sz] at enc
    have rep :=
      result_words
        ⟨S.width, S.sig, S.result, S.outc.answer.result, count, b, S.words,
          S.mem.writeBuffers S.words
            (paramBuffers S.width S.words 0 S.conv.params S.sig.params).outputs
            S.outc.answer.bytesOut⟩
        cls enc
    simpa [cResults, CCallSetup.entry, ResultClass.isHidden, Convention.resultWords,
      ResultClass.wordCount, hr] using rep

/-- A C call satisfies `CCallRealised` when the result is returned without a hidden pointer. -/
private theorem CCallSetup.realises_no_hidden (S : CCallSetup)
    (nh : ∀ b, S.conv.result ≠ .hidden b) : ∃ out, CCallRealised S out := by
  have noHiddenParts :
    paramWords S.conv S.words = S.words ∧
      hiddenSpan S.conv S.words = none ∧
      cBuffers S.width S.sig S.conv S.words =
        paramBuffers S.width S.words 0 S.conv.params S.sig.params := by
    cases hr : S.conv.result with
    | hidden b => exact absurd hr (nh b)
    | none
    | words _ _ => simp [paramWords, hiddenSpan, cBuffers, hr]
  obtain ⟨pw, hs, hbuf⟩ := noHiddenParts
  have argsRep :
    (argsView S.width S.mem S.conv.params S.sig.params S.vals S.words).represents = true := by
    simpa [pw] using S.argsRep
  have apartOk :
    exclusiveApart (argsView S.width S.mem S.conv.params S.sig.params S.vals S.words).spans =
      true := by
    simpa [pw, hs] using S.apartOk
  have cA :=
    cAgree S.argCtx S.bounded S.sig.params 0 0 S.conv.params S.vals S.ps S.paramsOk argsRep S.hps
  have hW :
    (paramBuffers S.width S.words 0 S.conv.params S.sig.params).outputs.map (·.span S.words) =
      (argsView S.width S.mem S.conv.params S.sig.params S.vals S.words).spans.filter
        (·.exclusive) := by
    simpa [CCallSetup.argCtx] using cA.spans
  have wf := writes_facts S.argCtx (out := S.outc.answer.bytesOut) hW apartOk
  have shape0 := paramBuffers_shape S.width S.words 0 S.conv.params S.sig.params
  have accessOk : (cBuffers S.width S.sig S.conv S.words).accessible S.words S.mem = true := by
    rw [hbuf]
    exact cA.access
  have eventsOk :
    keepWords (cBuffers S.width S.sig S.conv S.words).addrArgs 0
        (maskWords (S.conv.argBytes S.width) S.words) =
      S.ps.flatMap (·.words) := by
    simpa [hbuf, Convention.argBytes, nh, CCallSetup.argCtx] using
      cA.events _ fun x _ => paramBuffers_addrArgs S.argCtx x
  have bytesOk :
    (cBuffers S.width S.sig S.conv S.words).inputs.flatMap
        (fun buf => S.mem.readBytes (buf.addr S.words) buf.len) =
      S.ps.flatMap (·.bytes) := by
    rw [hbuf]
    exact cA.bytesIn
  have writesEq :
    (cBuffers S.width S.sig S.conv S.words).writes =
      (paramBuffers S.width S.words 0 S.conv.params S.sig.params).outputs := by
    rw [hbuf]
    simp [SyscallBuffers.writes, shape0.noOutput]
  exact
    S.finish (paramBuffers S.width S.words 0 S.conv.params S.sig.params).outputs
      (argsView S.width S.mem S.conv.params S.sig.params S.vals S.words).spans
      ⟨accessOk, eventsOk, bytesOk, writesEq, hW, by simp [callView, pw, hs], apartOk,
        S.no_hidden_result_rep nh, (cA.finals S.outc.answer.bytesOut S.written _ S.hwr wf.1).1⟩

/-- Address-word characterization and accessibility for a call with a hidden result buffer at
argument word `0`. This is proof-only evidence. -/
private structure HiddenBufferFacts (S : CCallSetup) (h0 : Nat) (ws : List Nat) (b : Nat) :
    Prop where
  /-- argument words from index `1` on are dropped exactly when they are parameter buffer addresses -/
  droppedFrom1 :
    ∀ x,
      1 ≤ x →
        (x ∈ (cBuffers S.width S.sig S.conv (h0 :: ws)).addrArgs ↔
          ∃ b' ∈ (paramBuffers S.width (h0 :: ws) 1 S.conv.params S.sig.params).inputs,
            b'.addrArg = x)
  /-- index `0` is dropped as the hidden result pointer -/
  zeroDropped : 0 ∈ (cBuffers S.width S.sig S.conv (h0 :: ws)).addrArgs
  /-- all buffers including the hidden result buffer are accessible -/
  accessible : (cBuffers S.width S.sig S.conv (h0 :: ws)).accessible (h0 :: ws) S.mem = true

/-- Parameter accessibility and hidden-span writability yield `HiddenBufferFacts`. -/
private theorem CCallSetup.hidden_buffer_facts (S : CCallSetup) {h0 b : Nat} {ws : List Nat}
    (hr : S.conv.result = .hidden b)
    (paramAcc :
      (paramBuffers S.width (h0 :: ws) 1 S.conv.params S.sig.params).accessible (h0 :: ws) S.mem =
        true)
    (hiddenWrite : S.mem.writable h0 b = true) : HiddenBufferFacts S h0 ws b := by
  have hbuf :
    cBuffers S.width S.sig S.conv (h0 :: ws) =
      { paramBuffers S.width (h0 :: ws) 1 S.conv.params S.sig.params with
        outputs :=
          (paramBuffers S.width (h0 :: ws) 1 S.conv.params S.sig.params).outputs ++ [⟨0, b⟩] } := by
    simp [cBuffers, hr]
  have shape := paramBuffers_shape S.width (h0 :: ws) 1 S.conv.params S.sig.params
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    simp only [hbuf, SyscallBuffers.addrArgs, SyscallBuffers.writes, shape.noOutput,
      Option.toList_none, List.nil_append, List.mem_append, List.map_append, List.mem_map,
      List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
    refine ⟨?_, Or.inl⟩
    rintro (h | ⟨a, m, rfl⟩ | rfl)
    · exact h
    · exact ⟨a, shape.outputsSub a m, rfl⟩
    · omega
  · rw [hbuf]
    simp [SyscallBuffers.addrArgs, SyscallBuffers.writes, shape.noOutput]
  · simp only [SyscallBuffers.accessible, SyscallBuffers.writes, shape.noOutput, Option.toList_none,
      List.nil_append, Bool.and_eq_true] at paramAcc
    simp only [hbuf, SyscallBuffers.accessible, SyscallBuffers.writes, shape.noOutput,
      Option.toList_none, List.nil_append, Bool.and_eq_true, List.all_append, List.all_cons,
      List.all_nil, Bool.and_true]
    exact ⟨paramAcc.1, paramAcc.2, hiddenWrite⟩

/-- Inputs for proving `resultRepresents` on a hidden-pointer result. This is proof-only evidence. -/
private structure HiddenResultPremises (S : CCallSetup) (h0 b : Nat) (ws : List Nat) : Prop where
  /-- the call's argument words start with hidden pointer `h0` -/
  wordsEq : S.words = h0 :: ws
  /-- the ABI result class is `.hidden b` -/
  resultIsHidden : S.conv.result = .hidden b
  /-- the answer bytes are laid over the parameter outputs and trailing hidden buffer -/
  laid :
    Laid
      (S.mem.writeBuffers (h0 :: ws)
        ((paramBuffers S.width (h0 :: ws) 1 S.conv.params S.sig.params).outputs ++ [⟨0, b⟩])
        S.outc.answer.bytesOut)
      S.mem (h0 :: ws)
      ((paramBuffers S.width (h0 :: ws) 1 S.conv.params S.sig.params).outputs ++ [⟨0, b⟩])
      S.outc.answer.bytesOut
  /-- the remaining answer bytes after parameter finals start right after parameter outputs -/
  restEq :
    S.written.rest =
      S.outc.answer.bytesOut.drop
        ((paramBuffers S.width (h0 :: ws) 1 S.conv.params S.sig.params).outputs.map (·.len)).sum

/-- Writing the answer bytes over parameter outputs and the trailing hidden result buffer yields
`resultRepresents`. -/
private theorem CCallSetup.hidden_result_rep {S : CCallSetup} {h0 b : Nat} {ws : List Nat}
    (pre : HiddenResultPremises S h0 b ws) :
    resultRepresents S.width S.conv.result S.sig.result S.result (h0 :: ws)
        ((cutResults S.width S.sig
              (cResults S.entry (h0 :: ws) S.outc.answer.result S.width.bits)).map
          (·.toNat))
        (S.mem.writeBuffers (h0 :: ws)
          ((paramBuffers S.width (h0 :: ws) 1 S.conv.params S.sig.params).outputs ++ [⟨0, b⟩])
          S.outc.answer.bytesOut) =
      true := by
  have hr := pre.resultIsHidden
  have cls : ResultClass.ofTy S.width S.sig.result = .ok (.hidden b) := by
    rw [← hr]
    exact S.resultOk
  obtain ⟨sz, big⟩ := resultClass_hidden cls
  have hbig : ¬S.sig.result.size S.width ≤ 2 * S.width.bytes := by
    rw [sz]
    omega
  have hres := S.hres
  simp only [externResult, hbig, ↓reduceIte] at hres
  have enc := ofBytes_encode hres
  have len : (S.written.rest.take (S.sig.result.size S.width)).length = b :=
    (Layout.roundTrip S.width S.sig.result S.result
          (S.written.rest.take (S.sig.result.size S.width)) enc).1.trans
      sz
  have lh := (Laid.append_right pre.laid).1
  simp only [Buffer.addr, List.getD_cons_zero, ← pre.restEq] at lh
  rw [sz] at enc len
  have lenRead : (S.mem.readBytes h0 b).length ≤ b := by
    rw [readBytes_length]
    exact Nat.le_refl _
  have dropNil : (S.mem.readBytes h0 b).drop b = [] := List.drop_eq_nil_of_le lenRead
  rw [len, dropNil] at lh
  have nw32 : ¬(S.sig.result = .scalar .i32 ∨ S.sig.result = .scalar .u32) := by
    rintro (h | h) <;> rw [h] at hbig <;> simp [Ty.size, Ty.shape, Scalar.bytes] at hbig <;>
      rcases S.width.valid with hwv | hwv <;>
      simp [Width.bytes, hwv] at hbig
  have hbits := width_bits_eq S.width
  have h0Bound : h0 < 2 ^ S.width.bits := by
    apply S.bounded
    rw [pre.wordsEq]
    exact List.mem_cons_self
  simp only [resultRepresents, hr, enc, Bool.and_eq_true, beq_iff_eq, len]
  refine ⟨?_, by simpa using lh⟩
  simp [cResults, CCallSetup.entry, ResultClass.isHidden, Convention.resultWords,
    ResultClass.wordCount, hr, cutResults, nw32, Nat.mod_eq_of_lt h0Bound, sz,
    show min S.width.bytes b = S.width.bytes by omega, hbits]

/-- Unpacked preconditions for a hidden-pointer result call. This is proof-only evidence. -/
private structure HiddenUnpacked (S : CCallSetup) (h0 b : Nat) (ws : List Nat) : Prop where
  /-- the call's argument words equal `h0 :: ws` -/
  wordsEq : S.words = h0 :: ws
  /-- `paramWords` strips `h0` -/
  paramWordsEq : paramWords S.conv (h0 :: ws) = ws
  /-- `hiddenSpan` is `some ⟨h0, b, true⟩` -/
  hiddenSpanEq : hiddenSpan S.conv (h0 :: ws) = some ⟨h0, b, true⟩
  /-- `cBuffers` appends `[⟨0, b⟩]` to the parameter outputs -/
  buffersEq :
    cBuffers S.width S.sig S.conv (h0 :: ws) =
      { paramBuffers S.width (h0 :: ws) 1 S.conv.params S.sig.params with
        outputs :=
          (paramBuffers S.width (h0 :: ws) 1 S.conv.params S.sig.params).outputs ++ [⟨0, b⟩] }
  /-- the parameter argument words represent `S.vals` -/
  argsRep : (argsView S.width S.mem S.conv.params S.sig.params S.vals ws).represents = true
  /-- all exclusive spans including the hidden result span are disjoint -/
  apartOk :
    exclusiveApart
        ((argsView S.width S.mem S.conv.params S.sig.params S.vals ws).spans ++
          [(⟨h0, b, true⟩ : Span)]) =
      true
  /-- the hidden result span is writable in entry memory -/
  hiddenWrite : S.mem.writable h0 b = true

/-- A hidden-pointer result convention on `S` yields `HiddenUnpacked` preconditions. -/
private theorem CCallSetup.unpack_hidden (S : CCallSetup) {b : Nat}
    (hr : S.conv.result = .hidden b) : ∃ h0 ws, HiddenUnpacked S h0 b ws := by
  obtain ⟨h0, ws, hw⟩ : ∃ h0 ws, S.words = h0 :: ws := by
    cases hwords : S.words with
    | nil =>
      have lenOk := S.lenOk
      rw [hwords] at lenOk
      simp only [Convention.argWords, hr, List.length_nil] at lenOk
      omega
    | cons h0 ws => exact ⟨h0, ws, rfl⟩
  have pw : paramWords S.conv (h0 :: ws) = ws := by simp [paramWords, hr]
  have hs : hiddenSpan S.conv (h0 :: ws) = some ⟨h0, b, true⟩ := by simp [hiddenSpan, hr]
  have hbuf :
    cBuffers S.width S.sig S.conv (h0 :: ws) =
      { paramBuffers S.width (h0 :: ws) 1 S.conv.params S.sig.params with
        outputs :=
          (paramBuffers S.width (h0 :: ws) 1 S.conv.params S.sig.params).outputs ++ [⟨0, b⟩] } := by
    simp [cBuffers, hr]
  have argsRep :
    (argsView S.width S.mem S.conv.params S.sig.params S.vals ws).represents = true := by
    have h := S.argsRep
    rw [hw, pw] at h
    exact h
  have apartOk :
    exclusiveApart
        ((argsView S.width S.mem S.conv.params S.sig.params S.vals ws).spans ++
          [(⟨h0, b, true⟩ : Span)]) =
      true := by
    have h := S.apartOk
    rw [hw, pw, hs] at h
    simpa using h
  have hiddenWrite : S.mem.writable h0 b = true := by
    have h := S.hiddenOk
    rw [hw, hs] at h
    simp only [Option.toList_some, Bool.and_eq_true] at h
    exact h.1
  exact ⟨h0, ws, ⟨hw, pw, hs, hbuf, argsRep, apartOk, hiddenWrite⟩⟩

/-- A C call satisfies `CCallRealised` when the result is returned through a hidden pointer at
argument word `0`. -/
private theorem CCallSetup.realises_hidden (S : CCallSetup) {b : Nat}
    (hr : S.conv.result = .hidden b) : ∃ out, CCallRealised S out := by
  obtain ⟨h0, ws, u⟩ := S.unpack_hidden hr
  have hw := u.wordsEq
  have bnd : ∀ w ∈ h0 :: ws, w < 2 ^ S.width.bits := by
    rw [← hw]
    exact S.bounded
  have cA :=
    cAgree ⟨S.width, S.mem, h0 :: ws⟩ bnd S.sig.params 0 1 S.conv.params S.vals S.ps S.paramsOk
      (by simpa using u.argsRep) S.hps
  have shape := paramBuffers_shape S.width (h0 :: ws) 1 S.conv.params S.sig.params
  have hW :
    ((paramBuffers S.width (h0 :: ws) 1 S.conv.params S.sig.params).outputs ++
            [(⟨0, b⟩ : Buffer)]).map
        (·.span (h0 :: ws)) =
      ((argsView S.width S.mem S.conv.params S.sig.params S.vals ws).spans ++
            [(⟨h0, b, true⟩ : Span)]).filter
        (·.exclusive) := by
    simp only [List.map_append, List.filter_append, List.map_cons, List.map_nil, List.filter_cons,
      List.filter_nil]
    simpa [Buffer.span, Buffer.addr] using cA.spans
  have wf := writes_facts ⟨S.width, S.mem, h0 :: ws⟩ (out := S.outc.answer.bytesOut) hW u.apartOk
  have hbf := S.hidden_buffer_facts hr cA.access u.hiddenWrite
  have paramFin := cA.finals S.outc.answer.bytesOut S.written _ S.hwr (Laid.append_left wf.1)
  have resRep := S.hidden_result_rep ⟨hw, hr, wf.1, paramFin.2⟩
  have finRep :
    finalsRepresent S.width
        (S.mem.writeBuffers (h0 :: ws)
          ((paramBuffers S.width (h0 :: ws) 1 S.conv.params S.sig.params).outputs ++ [⟨0, b⟩])
          S.outc.answer.bytesOut)
        S.sig.params
        ((argsView S.width S.mem S.conv.params S.sig.params S.vals ws).spans ++ [⟨h0, b, true⟩])
        S.written.finals =
      true := by
    simpa only [Buffer.span, Buffer.addr, List.drop_succ_cons, List.drop_zero] using
      finalsRepresent_append S.width _ S.sig.params _ _ S.written.finals paramFin.1
  refine
    S.finish ((paramBuffers S.width S.words 1 S.conv.params S.sig.params).outputs ++ [⟨0, b⟩])
      ((argsView S.width S.mem S.conv.params S.sig.params S.vals ws).spans ++ [⟨h0, b, true⟩])
      ⟨?_, ?_, ?_, ?_, ?_, ?_, u.apartOk, ?_, ?_⟩
  · rw [hw]
    exact hbf.accessible
  · rw [hw]
    simpa [Convention.argBytes, hr, maskWords, keepWords, hbf.zeroDropped] using
      cA.events _ hbf.droppedFrom1
  · rw [hw, u.buffersEq]
    exact cA.bytesIn
  · rw [hw, u.buffersEq]
    simp [SyscallBuffers.writes, shape.noOutput]
  · rw [hw]
    exact hW
  · rw [hw]
    simp only [callView, u.paramWordsEq, u.hiddenSpanEq, Option.toList_some]
  · rw [hw]
    exact resRep
  · rw [hw]
    exact finRep

/-- Decomposed parts of `callView ... .represents = true`. This is proof-only evidence. -/
private structure CallViewOk (v : CallViewSite) : Prop where
  /-- the argument word count matches `v.conv.argWords` -/
  lenOk : v.words.length = v.conv.argWords
  /-- the parameter argument words represent `v.vals` in `v.mem` -/
  argsRep :
    (argsView v.width v.mem v.conv.params v.sig.params v.vals
          (paramWords v.conv v.words)).represents =
      true
  /-- the hidden result span, if present, is writable and within the address space -/
  hiddenOk :
    (match (hiddenSpan v.conv v.words).toList with
      | [span] =>
        v.mem.writable span.addr span.len && decide (span.addr + span.len ≤ 2 ^ v.width.bits)
      | _ => true) =
      true
  /-- all exclusive spans of the call are pairwise disjoint -/
  apartOk :
    exclusiveApart
        ((argsView v.width v.mem v.conv.params v.sig.params v.vals
              (paramWords v.conv v.words)).spans ++
          (hiddenSpan v.conv v.words).toList) =
      true

/-- A represented `callView` satisfies `CallViewOk`. -/
private theorem callView_ok {v : CallViewSite}
    (represents : (callView v.width v.sig v.conv v.vals v.words v.mem).represents = true) :
    CallViewOk v := by
  simp only [callView, Bool.and_eq_true, beq_iff_eq] at represents
  have ⟨hPrefix, apartOk⟩ := represents
  have ⟨hCore, hiddenOk⟩ := hPrefix
  have ⟨lenOk, argsRep⟩ := hCore
  exact ⟨lenOk, argsRep, hiddenOk, apartOk⟩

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
  intro conv convOk vals world r words mem bounded represents freeOk called
  simp only [CEntry.ofSig, convOk, except_bind_ok, pure, Except.pure, Except.ok.injEq] at made
  obtain ⟨_, rfl, hEntry⟩ := made
  rw [← hEntry]
  obtain ⟨paramsOk, resultOk⟩ := ofSig_parts convOk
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
        have cv := callView_ok (v := ⟨spec.ctx.width, spec.sig, conv, vals, words, mem⟩) represents
        have argNats : (words.map (BitVec.ofNat spec.ctx.width.bits)).map (·.toNat) = words :=
          List.ext_getElem (by simp) fun _ _ _ => by
            simp [Nat.mod_eq_of_lt (bounded _ (List.getElem_mem _))]
        let S : CCallSetup :=
          ⟨spec.ctx.width, spec.ctx.oracle, spec.addr, spec.sym, spec.sig, conv, world, words, mem,
            vals, ps, outc, written, result, resultOk, argNats, cv.lenOk, cv.argsRep, cv.hiddenOk,
            cv.apartOk, paramsOk, hps, bounded, hwr, hres, hout, spec.free⟩
        by_cases nh : ∀ b, conv.result ≠ .hidden b
        · obtain ⟨out, realised⟩ := S.realises_no_hidden nh
          exact
            ⟨{ results := cutResults spec.ctx.width spec.sig out.results, mem := out.mem,
               world := out.world },
              ⟨out, realised.called, rfl⟩, realised.world, realised.result, realised.finals,
              realised.regions, realised.untouched⟩
        · obtain ⟨b, hr⟩ : ∃ b, conv.result = .hidden b :=
            Classical.byContradiction fun h => nh fun b hb => h ⟨b, hb⟩
          obtain ⟨out, realised⟩ := S.realises_hidden hr
          exact
            ⟨{ results := cutResults spec.ctx.width spec.sig out.results, mem := out.mem,
               world := out.world },
              ⟨out, realised.called, rfl⟩, realised.world, realised.result, realised.finals,
              realised.regions, realised.untouched⟩

end Millipede.Lower.Sim

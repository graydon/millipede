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

/-- The buffers of a `Unit` parameter coincide with the remaining parameters' buffers. -/
private theorem paramBuffers_none (ctx : ArgCtx) (index : Nat) (classes : List ParamClass)
    (tys : List Ty) :
    paramBuffers ctx.width ctx.words index (.none :: classes) (.unit :: tys) =
      paramBuffers ctx.width ctx.words index classes tys :=
  rfl

/-- A one-word non-reference, non-slice parameter adds no buffers and advances `index` by one. -/
private theorem paramBuffers_word (ctx : ArgCtx) {index size : Nat} {tail : ParamTail} {ty : Ty}
    (notRef : ∀ ex t, ty ≠ .ref ex t) (notSlice : ∀ ex t, ty ≠ .slice ex t) :
    paramBuffers ctx.width ctx.words index (.word size :: tail.classes) (ty :: tail.tys) =
      paramBuffers ctx.width ctx.words (index + 1) tail.classes tail.tys := by
  cases ty with
  | ref => exact absurd rfl (notRef _ _)
  | slice => exact absurd rfl (notSlice _ _)
  | _ => rfl

/-- A two-word non-reference, non-slice parameter adds no buffers and advances `index` by two. -/
private theorem paramBuffers_wide (ctx : ArgCtx) {index : Nat} {tail : ParamTail} {ty : Ty}
    (notRef : ∀ ex t, ty ≠ .ref ex t) (notSlice : ∀ ex t, ty ≠ .slice ex t) :
    paramBuffers ctx.width ctx.words index (.wide :: tail.classes) (ty :: tail.tys) =
      paramBuffers ctx.width ctx.words (index + 2) tail.classes tail.tys := by
  cases ty with
  | ref => exact absurd rfl (notRef _ _)
  | slice => exact absurd rfl (notSlice _ _)
  | _ => rfl

/-- A reference parameter prepends one buffer at `index` and advances `index` by one. -/
private theorem paramBuffers_ref (ctx : ArgCtx) {index : Nat} {classes : List ParamClass}
    {tys : List Ty} (ex : Bool) (target : Ty) :
    paramBuffers ctx.width ctx.words index (.ref :: classes) (.ref ex target :: tys) =
      let later := paramBuffers ctx.width ctx.words (index + 1) classes tys
      { later with
        inputs := ⟨index, target.size ctx.width⟩ :: later.inputs,
        outputs :=
          if ex then ⟨index, target.size ctx.width⟩ :: later.outputs else later.outputs } :=
  rfl

/-- A slice parameter prepends one buffer at `index` and advances `index` by two. -/
private theorem paramBuffers_slice (ctx : ArgCtx) {index : Nat} {classes : List ParamClass}
    {tys : List Ty} (ex : Bool) (elem : Ty) :
    paramBuffers ctx.width ctx.words index (.slice :: classes) (.slice ex elem :: tys) =
      let later := paramBuffers ctx.width ctx.words (index + 2) classes tys
      { later with
        inputs := ⟨index, ctx.words.getD (index + 1) 0 * elem.size ctx.width⟩ :: later.inputs,
        outputs :=
          if ex then ⟨index, ctx.words.getD (index + 1) 0 * elem.size ctx.width⟩ :: later.outputs
          else later.outputs } :=
  rfl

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

/-- `paramBytes` for a reference parameter records one full word width. -/
private theorem paramBytes_ref (width : Width) (classes : List ParamClass) :
    Convention.paramBytes width (.ref :: classes) =
      width.bytes :: Convention.paramBytes width classes :=
  rfl

/-- `paramBytes` for a slice parameter records two full word widths. -/
private theorem paramBytes_slice (width : Width) (classes : List ParamClass) :
    Convention.paramBytes width (.slice :: classes) =
      width.bytes :: width.bytes :: Convention.paramBytes width classes :=
  rfl

/-- `paramBytes` for a wide scalar parameter records two full word widths. -/
private theorem paramBytes_wide (width : Width) (classes : List ParamClass) :
    Convention.paramBytes width (.wide :: classes) =
      width.bytes :: width.bytes :: Convention.paramBytes width classes :=
  rfl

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

/-- Evidence for prepending one accessible buffer to `later`. This is proof-only evidence. -/
private structure PrependAccessPremises (ctx : ArgCtx) (later : SyscallBuffers)
    (index len addr n : Nat) (ex : Bool) : Prop where
  /-- `later` has no separate output buffer -/
  noOutput : later.output = none
  /-- `later` is already accessible -/
  laterAccess : later.accessible ctx.words ctx.mem = true
  /-- the address word at `index` equals `addr` -/
  addrEq : ctx.words.getD index 0 = addr
  /-- the new buffer's region is readable, or writable when exclusive -/
  regionAccess : (if ex = true then ctx.mem.writable addr n else ctx.mem.readable addr n) = true
  /-- the buffer length equals `n` -/
  lenEq : len = n

/-- Prepending a readable buffer, or a writable buffer when exclusive, preserves
`SyscallBuffers.accessible`. -/
private theorem cAgree_access {ctx : ArgCtx} {later : SyscallBuffers} {index len addr n : Nat}
    {ex : Bool} (pre : PrependAccessPremises ctx later index len addr n ex) :
    ({ later with
              inputs := ⟨index, len⟩ :: later.inputs,
              outputs := if ex then ⟨index, len⟩ :: later.outputs else later.outputs } :
            SyscallBuffers).accessible
        ctx.words ctx.mem =
      true := by
  have lenEq := pre.lenEq
  subst lenEq
  have iha := pre.laterAccess
  simp only [SyscallBuffers.accessible, SyscallBuffers.writes, pre.noOutput, Option.toList_none,
    List.nil_append, Bool.and_eq_true] at iha
  simp only [SyscallBuffers.accessible, SyscallBuffers.writes, pre.noOutput, Option.toList_none,
    List.nil_append, List.all_cons, Bool.and_eq_true, Buffer.addr, pre.addrEq]
  have hacc := pre.regionAccess
  cases ex
  · simp only [Bool.false_eq_true, ↓reduceIte] at hacc ⊢
    exact ⟨⟨hacc, iha.1⟩, iha.2⟩
  · simp only [↓reduceIte] at hacc ⊢
    refine ⟨⟨Memory.readable_of_writable hacc, iha.1⟩, ?_⟩
    simp only [List.all_cons, Bool.and_eq_true, pre.addrEq]
    exact ⟨hacc, iha.2⟩

/-- Dropping a buffer at `index` restricts the address-word characterization to `index + step` on. -/
private theorem cAgree_hd {index step len : Nat} {later : SyscallBuffers} {dropped : List Nat}
    (hle : 1 ≤ step)
    (hd :
      ∀ x,
        index ≤ x →
          (x ∈ dropped ↔ ∃ b ∈ (⟨index, len⟩ :: later.inputs : List Buffer), b.addrArg = x)) :
    ∀ x, index + step ≤ x → (x ∈ dropped ↔ ∃ b ∈ later.inputs, b.addrArg = x) := by
  intro x hx
  rw [hd x (by omega)]
  simp only [List.mem_cons]
  refine ⟨fun ⟨b, hm, he⟩ => ?_, fun ⟨b, hm, he⟩ => ⟨b, Or.inr hm, he⟩⟩
  rcases hm with rfl | hm
  · dsimp only at he
    omega
  · exact ⟨b, hm, he⟩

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

/-- Inputs describing one reference or slice buffer prepended at `index`. This is data. -/
private structure BufStepData where
  /-- the call-site environment -/
  ctx : ArgCtx
  /-- the parameter head being prepended -/
  head : ParamHead
  /-- the starting argument word index -/
  index : Nat
  /-- the byte length recorded in the buffer -/
  len : Nat
  /-- the buffer's base address -/
  addr : Nat
  /-- whether the buffer is exclusive -/
  exclusive : Bool
  /-- the bytes held in the buffer at call entry -/
  bytes : List UInt8
  /-- the remaining parameter tail -/
  tail : ParamTail

/-- Evidence for prepending a reference or slice buffer parameter to an agreed tail. This is
proof-only evidence. -/
private structure BufTailStep (d : BufStepData) : Prop where
  /-- the tail index equals `d.index + d.head.step` -/
  tailIndex : d.tail.index = d.index + d.head.step
  /-- the tail satisfies `CAgree` -/
  ih : CAgree d.ctx d.tail
  /-- `paramBuffers` prepends the buffer at `d.index` -/
  bufEq :
    paramBuffers d.ctx.width d.ctx.words d.index (d.head.cls :: d.tail.classes)
        (d.head.ty :: d.tail.tys) =
      { paramBuffers d.ctx.width d.ctx.words d.tail.index d.tail.classes d.tail.tys with
        inputs :=
          ⟨d.index, d.len⟩ ::
            (paramBuffers d.ctx.width d.ctx.words d.tail.index d.tail.classes d.tail.tys).inputs,
        outputs :=
          if d.exclusive then
            ⟨d.index, d.len⟩ ::
              (paramBuffers d.ctx.width d.ctx.words d.tail.index d.tail.classes d.tail.tys).outputs
          else
            (paramBuffers d.ctx.width d.ctx.words d.tail.index d.tail.classes d.tail.tys).outputs }
  /-- the tail's buffers have no separate output buffer -/
  noOutput :
    (paramBuffers d.ctx.width d.ctx.words d.tail.index d.tail.classes d.tail.tys).output = none
  /-- the argument word at `d.index` is `d.addr` -/
  addrEq : d.ctx.words.getD d.index 0 = d.addr
  /-- the buffer length equals `d.bytes.length` -/
  lenEq : d.len = d.bytes.length
  /-- reading the buffer yields `d.bytes` -/
  readEq : d.ctx.mem.readBytes d.addr d.bytes.length = d.bytes
  /-- the buffer region is readable, or writable when exclusive -/
  accessOk :
    (if d.exclusive = true then d.ctx.mem.writable d.addr d.bytes.length
      else d.ctx.mem.readable d.addr d.bytes.length) =
      true
  /-- `argsView` prepends this parameter's span -/
  spansEq :
    (argsView d.ctx.width d.ctx.mem (d.head.cls :: d.tail.classes) (d.head.ty :: d.tail.tys)
          (d.head.val :: d.tail.vals) (d.ctx.words.drop d.index)).spans =
      ⟨d.addr, d.bytes.length, d.exclusive⟩ ::
        (argsView d.ctx.width d.ctx.mem d.tail.classes d.tail.tys d.tail.vals
            (d.ctx.words.drop d.tail.index)).spans

/-- The three non-event, non-final buffer facts produced by `cAgree_buf_tail`. This is proof-only
evidence. -/
private structure BufTailFacts (d : BufStepData) : Prop where
  /-- reading the input buffers yields `d.bytes` followed by the tail's bytes -/
  bytesIn :
    (paramBuffers d.ctx.width d.ctx.words d.index (d.head.cls :: d.tail.classes)
            (d.head.ty :: d.tail.tys)).inputs.flatMap
        (fun buf => d.ctx.mem.readBytes (buf.addr d.ctx.words) buf.len) =
      d.bytes ++ d.tail.params.flatMap (·.bytes)
  /-- all buffers remain accessible -/
  access :
    (paramBuffers d.ctx.width d.ctx.words d.index (d.head.cls :: d.tail.classes)
            (d.head.ty :: d.tail.tys)).accessible
        d.ctx.words d.ctx.mem =
      true
  /-- the output buffers match the exclusive spans -/
  spans :
    (paramBuffers d.ctx.width d.ctx.words d.index (d.head.cls :: d.tail.classes)
            (d.head.ty :: d.tail.tys)).outputs.map
        (·.span d.ctx.words) =
      (argsView d.ctx.width d.ctx.mem (d.head.cls :: d.tail.classes) (d.head.ty :: d.tail.tys)
            (d.head.val :: d.tail.vals) (d.ctx.words.drop d.index)).spans.filter
        (·.exclusive)

/-- Prepending a buffer parameter preserves input-byte agreement, accessibility, and exclusive-span
matching. -/
private theorem cAgree_buf_tail {d : BufStepData} (step : BufTailStep d) : BufTailFacts d := by
  have read' :
    d.ctx.mem.readBytes ((⟨d.index, d.len⟩ : Buffer).addr d.ctx.words)
        (⟨d.index, d.len⟩ : Buffer).len =
      d.bytes := by
    simp only [Buffer.addr, step.addrEq, step.lenEq]
    exact step.readEq
  have buf0 : (⟨d.index, d.len⟩ : Buffer).span d.ctx.words = ⟨d.addr, d.bytes.length, true⟩ := by
    simp only [Buffer.span, Buffer.addr, step.addrEq, step.lenEq]
  refine ⟨?_, ?_, ?_⟩
  · simp only [step.bufEq, List.flatMap_cons, read']
    exact congrArg (d.bytes ++ ·) step.ih.bytesIn
  · rw [step.bufEq]
    exact cAgree_access ⟨step.noOutput, step.ih.access, step.addrEq, step.accessOk, step.lenEq⟩
  · cases hex : d.exclusive
    · simpa [hex, step.bufEq, step.spansEq, buf0, List.filter_cons] using step.ih.spans
    · simpa [hex, step.bufEq, step.spansEq, buf0, List.filter_cons] using step.ih.spans

/-- Inputs for propagating `finalsRepresent` across one exclusive buffer parameter. This is data. -/
private structure FinalsExData where
  /-- the call-site environment -/
  ctx : ArgCtx
  /-- the memory after writing answer bytes -/
  mem' : Memory
  /-- the argument word index of this buffer -/
  index : Nat
  /-- the buffer byte length -/
  len : Nat
  /-- the buffer base address -/
  addr : Nat
  /-- the entry bytes held in this buffer -/
  bytes : List UInt8
  /-- the remaining answer bytes before this parameter -/
  out : List UInt8
  /-- the parameter's Core type -/
  ty : Ty
  /-- the decoded final value for this parameter -/
  final : Val
  /-- the decoded final values for the tail -/
  laterFinals : ExternFinals
  /-- the remaining parameter tail -/
  tail : ParamTail
  /-- the boolean check for this parameter's final value -/
  headCheck : Bool

/-- Evidence for propagating final-value representation across an exclusive buffer parameter. This
is proof-only evidence. -/
private structure FinalsExPremises (d : FinalsExData) : Prop where
  /-- the tail satisfies `CAgree` -/
  ih : CAgree d.ctx d.tail
  /-- decoding the remaining finals succeeds -/
  laterOk : externFinals d.ctx.width d.tail.params (d.out.drop d.bytes.length) = some d.laterFinals
  /-- the argument word at `d.index` is `d.addr` -/
  addrEq : d.ctx.words.getD d.index 0 = d.addr
  /-- the buffer length equals `d.bytes.length` -/
  lenEq : d.len = d.bytes.length
  /-- reading the buffer in entry memory yields `d.bytes` -/
  readEq : d.ctx.mem.readBytes d.addr d.bytes.length = d.bytes
  /-- the answer bytes are laid over this buffer and the tail's outputs -/
  laid :
    Laid d.mem' d.ctx.mem d.ctx.words
      (⟨d.index, d.len⟩ ::
        (paramBuffers d.ctx.width d.ctx.words d.tail.index d.tail.classes d.tail.tys).outputs)
      d.out
  /-- `finalsRepresent` splits into `d.headCheck` and the tail check -/
  repSplit :
    finalsRepresent d.ctx.width d.mem' (d.ty :: d.tail.tys)
        (⟨d.addr, d.bytes.length, true⟩ ::
          (argsView d.ctx.width d.ctx.mem d.tail.classes d.tail.tys d.tail.vals
              (d.ctx.words.drop d.tail.index)).spans)
        (d.final :: d.laterFinals.finals) =
      (d.headCheck &&
        finalsRepresent d.ctx.width d.mem' d.tail.tys
          (argsView d.ctx.width d.ctx.mem d.tail.classes d.tail.tys d.tail.vals
              (d.ctx.words.drop d.tail.index)).spans
          d.laterFinals.finals)
  /-- the laid bytes establish `d.headCheck` -/
  headOk :
    d.mem'.readBytes d.addr d.bytes.length =
        d.out.take d.bytes.length ++ d.bytes.drop (d.out.take d.bytes.length).length →
      (d.out.take d.bytes.length ++ d.bytes.drop (d.out.take d.bytes.length).length).length =
        d.bytes.length →
      d.headCheck = true

/-- An exclusive buffer parameter preserves `finalsRepresent` and accounts for its slice of the
answer bytes. -/
private theorem cAgree_finals_ex {d : FinalsExData} (pre : FinalsExPremises d) :
    finalsRepresent d.ctx.width d.mem' (d.ty :: d.tail.tys)
          (⟨d.addr, d.bytes.length, true⟩ ::
            (argsView d.ctx.width d.ctx.mem d.tail.classes d.tail.tys d.tail.vals
                (d.ctx.words.drop d.tail.index)).spans)
          (d.final :: d.laterFinals.finals) =
        true ∧
      d.laterFinals.rest =
        d.out.drop
          ((⟨d.index, d.len⟩ ::
                  (paramBuffers d.ctx.width d.ctx.words d.tail.index d.tail.classes
                      d.tail.tys).outputs).map
              (·.len)).sum := by
  obtain ⟨lb0, laidRest⟩ := pre.laid
  have lenE :
    (d.out.take d.bytes.length ++ d.bytes.drop (d.out.take d.bytes.length).length).length =
      d.bytes.length := by
    simp only [List.length_append, List.length_take, List.length_drop]
    omega
  simp only [Buffer.addr, pre.addrEq, pre.lenEq, pre.readEq] at lb0
  have ih' :=
    pre.ih.finals (d.out.drop d.bytes.length) d.laterFinals d.mem' pre.laterOk
      (by simpa [pre.lenEq] using laidRest)
  refine ⟨?_, ?_⟩
  · rw [pre.repSplit, Bool.and_eq_true]
    exact ⟨pre.headOk lb0 lenE, ih'.1⟩
  · simp [pre.lenEq, ih'.2, List.drop_drop]

/-- An index absent from every buffer's `addrArg` is not in the dropped-address list. -/
private theorem not_in_dropped (k : Nat) {dropped : List Nat} {inputs : List Buffer}
    (hne : ∀ b ∈ inputs, b.addrArg ≠ k) (hd : k ∈ dropped → ∃ b ∈ inputs, b.addrArg = k) :
    k ∉ dropped := fun mem =>
    let ⟨b, hb, eq⟩ := hd mem
    hne b hb eq

/-- Evidence for prepending a unit, word, or wide scalar parameter without buffers to an agreed
tail. This is proof-only evidence. -/
private structure SkipStep (ctx : ArgCtx) (head : ParamHead) (index : Nat) (tail : ParamTail)
    (ws : List Nat) : Prop where
  /-- the tail index equals `index + head.step` -/
  tailIndex : tail.index = index + head.step
  /-- the head parameter is pure words with no buffer -/
  paramEq : head.param = ⟨ws, none, [], false⟩
  /-- the tail satisfies `CAgree` -/
  ih : CAgree ctx tail
  /-- the head type is neither a reference nor a slice -/
  notRefSlice : (∀ ex t, head.ty ≠ .ref ex t) ∧ (∀ ex e, head.ty ≠ .slice ex e)
  /-- prepending the head does not change `paramBuffers` -/
  bufEq :
    paramBuffers ctx.width ctx.words index (head.cls :: tail.classes) (head.ty :: tail.tys) =
      paramBuffers ctx.width ctx.words tail.index tail.classes tail.tys
  /-- prepending the head does not change `argsView.spans` -/
  spansEq :
    (argsView ctx.width ctx.mem (head.cls :: tail.classes) (head.ty :: tail.tys)
          (head.val :: tail.vals) (ctx.words.drop index)).spans =
      (argsView ctx.width ctx.mem tail.classes tail.tys tail.vals (ctx.words.drop tail.index)).spans
  /-- the event words prepend `ws` to the tail's event words -/
  eventsOk :
    ∀ dropped : List Nat,
      (∀ x,
          index ≤ x →
            (x ∈ dropped ↔
              ∃
                b ∈
                  (paramBuffers ctx.width ctx.words index (head.cls :: tail.classes)
                      (head.ty :: tail.tys)).inputs,
                b.addrArg = x)) →
        keepWords dropped index
            (maskWords (Convention.paramBytes ctx.width (head.cls :: tail.classes))
              (ctx.words.drop index)) =
          ws ++ tail.params.flatMap (·.words)

/-- Prepending a non-buffer parameter preserves `CAgree`. -/
private theorem cAgree_skip {ctx : ArgCtx} {head : ParamHead} {index : Nat} {tail : ParamTail}
    {ws : List Nat} (step : SkipStep ctx head index tail ws) :
    CAgree ctx (head.cons index tail) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro dropped hd
    simpa [ParamHead.cons, step.paramEq] using step.eventsOk dropped hd
  · simpa [ParamHead.cons, step.paramEq, step.bufEq] using step.ih.bytesIn
  · simpa [ParamHead.cons, step.bufEq] using step.ih.access
  · simpa [ParamHead.cons, step.bufEq, step.spansEq] using step.ih.spans
  · intro out written mem' h laid
    simp only [ParamHead.cons, step.paramEq, externFinals] at h
    simp only [ParamHead.cons] at laid ⊢
    rw [step.spansEq]
    have skipRep :
      finalsRepresent ctx.width mem' (head.ty :: tail.tys)
          (argsView ctx.width ctx.mem tail.classes tail.tys tail.vals
              (ctx.words.drop tail.index)).spans
          written.finals =
        finalsRepresent ctx.width mem' tail.tys
          (argsView ctx.width ctx.mem tail.classes tail.tys tail.vals
              (ctx.words.drop tail.index)).spans
          written.finals := by
      cases hty : head.ty with
      | ref ex t => exact absurd hty (step.notRefSlice.1 ex t)
      | slice ex e => exact absurd hty (step.notRefSlice.2 ex e)
      | _ => simp [finalsRepresent]
    rw [skipRep]
    simpa [step.bufEq] using step.ih.finals out written mem' h (by simpa [step.bufEq] using laid)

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

/-- A wide scalar parameter preserves `CAgree`. -/
private theorem cAgree_wide {d : OneParamData} (hCls : d.head.cls = .wide) (hStep : d.head.step = 2)
    (step : OneParamOk d) : CAgree d.ctx (d.head.cons d.index d.tail) := by
  have tailIdx : d.tail.index = d.index + 2 := by rw [step.tailIndex, hStep]
  have clsOk := step.clsOk
  rw [hCls] at clsOk
  obtain ⟨s, info⟩ := ofTy_wide clsOk
  have hty : d.head.ty = .scalar s := info.eqScalar
  have infoS : WideTyInfo d.ctx.width (.scalar s) s := by rwa [hty] at info
  have hereS : externParam d.ctx.width (.scalar s) d.head.val = some d.head.param := by
    rw [← hty]
    exact step.hereOk
  obtain ⟨bytes, encInfo⟩ := externParam_wide infoS hereS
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
  have hspans :
    (argsView d.ctx.width d.ctx.mem (d.head.cls :: d.tail.classes) (d.head.ty :: d.tail.tys)
          (d.head.val :: d.tail.vals) (d.ctx.words.drop d.index)).spans =
      (argsView d.ctx.width d.ctx.mem d.tail.classes d.tail.tys d.tail.vals
          (d.ctx.words.drop d.tail.index)).spans := by
    simp [hCls, hty, argsView, paramView, encInfo.encoded, htwo.dropEq, htwo.drop2Eq, tailIdx,
      ParamClass.wordCount]
  have shape := paramBuffers_shape d.ctx.width d.ctx.words (d.index + 2) d.tail.classes d.tail.tys
  have hbTail :
    paramBuffers d.ctx.width d.ctx.words d.index (d.head.cls :: d.tail.classes)
        (d.head.ty :: d.tail.tys) =
      paramBuffers d.ctx.width d.ctx.words d.tail.index d.tail.classes d.tail.tys := by
    rw [hCls, tailIdx]
    exact paramBuffers_wide d.ctx info.notRef info.notSlice
  refine
    cAgree_skip
      ⟨step.tailIndex, encInfo.paramEq, step.ih, ⟨info.notRef, info.notSlice⟩, hbTail, hspans,
        fun dropped hd => ?_⟩
  have f0 :=
    not_in_dropped d.index
      (fun b hbm => by
        have := shape.addrGe b hbm
        omega)
      fun m => by simpa [hbTail, tailIdx] using (hd d.index (Nat.le_refl _)).1 m
  have f1 :=
    not_in_dropped (d.index + 1)
      (fun b hbm => by
        have := shape.addrGe b hbm
        omega)
      fun m => by simpa [hbTail, tailIdx] using (hd (d.index + 1) (by omega)).1 m
  have ihEvt :=
    step.ih.events dropped fun x hx => by
      rw [tailIdx] at hx ⊢
      simpa [hbTail, tailIdx] using hd x (by omega)
  rw [tailIdx, htwo.drop2Eq] at ihEvt
  simpa [hCls, paramBytes_wide, maskWords, htwo.dropEq, keepWords, f0, f1, hw0, hw1] using ihEvt

/-- A one-word parameter preserves `CAgree`. -/
private theorem cAgree_word {d : OneParamData} {size : Nat} (hCls : d.head.cls = .word size)
    (hStep : d.head.step = 1) (step : OneParamOk d) :
    CAgree d.ctx (d.head.cons d.index d.tail) := by
  have tailIdx : d.tail.index = d.index + 1 := by rw [step.tailIndex, hStep]
  have clsOk := step.clsOk
  rw [hCls] at clsOk
  have info := ofTy_wordInfo clsOk
  obtain ⟨bytes, encInfo⟩ := externParam_word info step.hereOk
  have hb :=
    paramBuffers_word d.ctx (index := d.index) (tail := d.tail) (size := size) info.notRef
      info.notSlice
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
  have hspans :
    (argsView d.ctx.width d.ctx.mem (d.head.cls :: d.tail.classes) (d.head.ty :: d.tail.tys)
          (d.head.val :: d.tail.vals) (d.ctx.words.drop d.index)).spans =
      (argsView d.ctx.width d.ctx.mem d.tail.classes d.tail.tys d.tail.vals
          (d.ctx.words.drop d.tail.index)).spans := by
    simp [hCls, argsView, pvWord, hws, hdrop, tailIdx, ParamClass.wordCount]
  have shape := paramBuffers_shape d.ctx.width d.ctx.words (d.index + 1) d.tail.classes d.tail.tys
  have hbTail :
    paramBuffers d.ctx.width d.ctx.words d.index (d.head.cls :: d.tail.classes)
        (d.head.ty :: d.tail.tys) =
      paramBuffers d.ctx.width d.ctx.words d.tail.index d.tail.classes d.tail.tys := by
    rw [hCls, tailIdx]
    exact hb
  refine
    cAgree_skip
      ⟨step.tailIndex, encInfo.paramEq, step.ih, ⟨info.notRef, info.notSlice⟩, hbTail, hspans,
        fun dropped hd => ?_⟩
  have f0 :=
    not_in_dropped d.index
      (fun b hbm => by
        have hge := shape.addrGe b hbm
        omega)
      fun m => by simpa [hbTail, tailIdx] using (hd d.index (Nat.le_refl _)).1 m
  have ihEvt :=
    step.ih.events dropped
      (fun x hx => by
        rw [tailIdx] at hx ⊢
        simpa [hbTail, tailIdx] using hd x (by omega))
  rw [tailIdx, hdrop] at ihEvt
  simpa [hCls, Convention.paramBytes, maskWords, hws, keepWords, f0, view] using ihEvt

/-- Final-value preservation for a reference parameter with `BufStepData` and `BufTailStep`. -/
private theorem cAgree_ref_finals {d : BufStepData} {t : Ty} (step : BufTailStep d)
    (hTy : d.head.ty = .ref d.exclusive t)
    (paramEq : d.head.param = ⟨[], some t, d.bytes, d.exclusive⟩) :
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
  rw [step.spansEq, step.bufEq]
  rw [step.bufEq] at laid
  simp only [paramEq, hTy] at h laid ⊢
  cases hex : d.exclusive
  · simp only [hex, externFinals, Bool.false_eq_true, ↓reduceIte] at h laid ⊢
    simpa [finalsRepresent] using step.ih.finals out written mem' h laid
  · simp only [hex, externFinals, ↓reduceIte] at h laid ⊢
    split at h
    · rename_i final later' finalOk laterOk'
      cases h
      have repSplit :
        finalsRepresent d.ctx.width mem' (.ref true t :: d.tail.tys)
            (⟨d.addr, d.bytes.length, true⟩ ::
              (argsView d.ctx.width d.ctx.mem d.tail.classes d.tail.tys d.tail.vals
                  (d.ctx.words.drop d.tail.index)).spans)
            (final :: later'.finals) =
          ((match t.encode d.ctx.width final with
            | some encoded => mem'.readBytes d.addr encoded.length == encoded
            | none => false) &&
            finalsRepresent d.ctx.width mem' d.tail.tys
              (argsView d.ctx.width d.ctx.mem d.tail.classes d.tail.tys d.tail.vals
                  (d.ctx.words.drop d.tail.index)).spans
              later'.finals) := by
        simp only [finalsRepresent, ↓reduceIte]
        rfl
      exact
        cAgree_finals_ex (d :=
          ⟨d.ctx, mem', d.index, d.len, d.addr, d.bytes, out, .ref true t, final, later', d.tail,
            _⟩)
          ⟨step.ih, laterOk', step.addrEq, step.lenEq, step.readEq, laid, repSplit, fun hmem hlen =>
            by simp only [ofBytes_encode finalOk, hlen, hmem, beq_self_eq_true]⟩
    · cases h

/-- Event-word preservation for a reference parameter at `d.index`. -/
private theorem cAgree_ref_events {d : BufStepData} (step : BufTailStep d)
    (hCls : d.head.cls = .ref) (hStep : d.head.step = 1)
    (hws : ∃ w rest, d.ctx.words.drop d.index = w :: rest) :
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
          d.tail.params.flatMap (·.words) := by
  intro dropped hd
  obtain ⟨w, rest, hws⟩ := hws
  obtain ⟨hdrop, -⟩ := drop_cons hws
  have hti : d.tail.index = d.index + 1 := by rw [step.tailIndex, hStep]
  have inD : d.index ∈ dropped :=
    (hd d.index (Nat.le_refl _)).2 ⟨⟨d.index, d.len⟩, by simp [step.bufEq], rfl⟩
  have hdTail :
    ∀ x,
      d.tail.index ≤ x →
        (x ∈ dropped ↔
          ∃
            b ∈
              (paramBuffers d.ctx.width d.ctx.words d.tail.index d.tail.classes d.tail.tys).inputs,
            b.addrArg = x) := by
    rw [hti]
    have hd' :
      ∀ x,
        d.index ≤ x →
          (x ∈ dropped ↔
            ∃
              b ∈
                (⟨d.index, d.len⟩ ::
                    (paramBuffers d.ctx.width d.ctx.words d.tail.index d.tail.classes
                        d.tail.tys).inputs :
                  List Buffer),
              b.addrArg = x) := by
      simpa only [step.bufEq] using hd
    have hd'' := cAgree_hd (Nat.le_refl 1) hd'
    simpa only [hti] using hd''
  have ihEvt := step.ih.events dropped hdTail
  rw [hti, hdrop] at ihEvt
  simp [hCls, paramBytes_ref, maskWords, hws, keepWords, inD, ihEvt]

/-- A reference parameter preserves `CAgree`. -/
private theorem cAgree_ref {d : OneParamData} (hCls : d.head.cls = .ref) (hStep : d.head.step = 1)
    (step : OneParamOk d) : CAgree d.ctx (d.head.cons d.index d.tail) := by
  have tailIdx : d.tail.index = d.index + 1 := by rw [step.tailIndex, hStep]
  obtain ⟨ex, t, hty⟩ :=
    ofTy_ref
      (by
        rw [← hCls]
        exact step.clsOk)
  obtain ⟨bytes, enc, hparam⟩ :=
    externParam_ref
      (by
        rw [← hty]
        exact step.hereOk)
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
  have spansEq :
    (argsView d.ctx.width d.ctx.mem (d.head.cls :: d.tail.classes) (d.head.ty :: d.tail.tys)
          (d.head.val :: d.tail.vals) (d.ctx.words.drop d.index)).spans =
      ⟨w, bytes.length, ex⟩ ::
        (argsView d.ctx.width d.ctx.mem d.tail.classes d.tail.tys d.tail.vals
            (d.ctx.words.drop d.tail.index)).spans := by
    simp [hCls, hty, argsView, paramView, hws, hdrop, tailIdx, enc, ParamClass.wordCount]
  have shape := paramBuffers_shape d.ctx.width d.ctx.words (d.index + 1) d.tail.classes d.tail.tys
  let bData : BufStepData := ⟨d.ctx, d.head, d.index, t.size d.ctx.width, w, ex, bytes, d.tail⟩
  have hnoOut := shape.noOutput
  rw [← tailIdx] at hnoOut
  have bStep : BufTailStep bData :=
    ⟨step.tailIndex, step.ih, by
      rw [hCls, hty, tailIdx]
      exact paramBuffers_ref d.ctx ex t, hnoOut, hget, blen.symm, held2.1, held2.2, spansEq⟩
  have facts := cAgree_buf_tail bStep
  exact
    ⟨fun dropped hd => by
      simpa [ParamHead.cons, hparam] using
        cAgree_ref_events bStep hCls hStep ⟨w, rest, hws⟩ dropped hd,
      by simpa [ParamHead.cons, hparam] using facts.bytesIn, facts.access, facts.spans,
      cAgree_ref_finals bStep hty hparam⟩

/-- Extra slice-specific equalities attached to a `BufStepData` for a slice parameter. This is
proof-only evidence. -/
private structure SliceStepShape (d : BufStepData) (ex : Bool) (elem : Ty) (elems : List Val) :
    Prop where
  /-- the head class is `.slice` -/
  clsEq : d.head.cls = .slice
  /-- the head consumes two words -/
  stepEq : d.head.step = 2
  /-- the head Core type is `.slice ex elem` -/
  tyEq : d.head.ty = .slice ex elem
  /-- the exclusivity flag matches `ex` -/
  exEq : d.exclusive = ex
  /-- the encoded extern parameter carries `elems.length` and `d.bytes` -/
  paramEq : d.head.param = ⟨[elems.length], some (.arr elem elems.length), d.bytes, ex⟩

/-- Final-value preservation for a slice parameter with `BufStepData` and `BufTailStep`. -/
private theorem cAgree_slice_finals {d : BufStepData} {ex : Bool} {elem : Ty} {elems : List Val}
    (step : BufTailStep d) (sh : SliceStepShape d ex elem elems) :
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
  rw [step.spansEq, step.bufEq]
  rw [step.bufEq] at laid
  simp only [sh.paramEq, sh.tyEq, sh.exEq] at h laid ⊢
  cases ex
  · simp only [externFinals, Bool.false_eq_true, ↓reduceIte] at h laid ⊢
    simpa [finalsRepresent] using step.ih.finals out written mem' h laid
  · simp only [externFinals, ↓reduceIte] at h laid ⊢
    split at h
    · rename_i final later' finalOk laterOk'
      cases h
      have encF := ofBytes_encode finalOk
      obtain ⟨fe, rfl, feLen⟩ : ∃ fe, final = .agg fe ∧ fe.length = elems.length := by
        cases final <;> simp_all [Ty.encode]
      have repSplit :
        finalsRepresent d.ctx.width mem' (.slice true elem :: d.tail.tys)
            (⟨d.addr, d.bytes.length, true⟩ ::
              (argsView d.ctx.width d.ctx.mem d.tail.classes d.tail.tys d.tail.vals
                  (d.ctx.words.drop d.tail.index)).spans)
            (.agg fe :: later'.finals) =
          ((match (Ty.arr elem fe.length).encode d.ctx.width (.agg fe) with
            | some encoded => mem'.readBytes d.addr encoded.length == encoded
            | none => false) &&
            finalsRepresent d.ctx.width mem' d.tail.tys
              (argsView d.ctx.width d.ctx.mem d.tail.classes d.tail.tys d.tail.vals
                  (d.ctx.words.drop d.tail.index)).spans
              later'.finals) := by
        simp only [finalsRepresent, ↓reduceIte]
        rfl
      exact
        cAgree_finals_ex (d :=
          ⟨d.ctx, mem', d.index, d.len, d.addr, d.bytes, out, .slice true elem, .agg fe, later',
            d.tail, _⟩)
          ⟨step.ih, laterOk', step.addrEq, step.lenEq, step.readEq, laid, repSplit, fun hmem hlen =>
            by simp only [feLen, encF, hlen, hmem, beq_self_eq_true]⟩
    · cases h

/-- Premises for preserving event words across a slice parameter at `d.index`. This is proof-only
evidence. -/
private structure SliceEventsPremises (d : BufStepData) (tw : TwoWords) (elems : List Val) :
    Prop where
  /-- the buffer step satisfies `BufTailStep` -/
  step : BufTailStep d
  /-- the head class is `.slice` -/
  clsEq : d.head.cls = .slice
  /-- the head consumes two argument words -/
  stepEq : d.head.step = 2
  /-- the two argument words starting at `d.index` satisfy `DropTwo` -/
  dropTwo : DropTwo d.ctx.words d.index tw
  /-- the length word equals `elems.length` -/
  lenEq : tw.second = elems.length
  /-- the length word fits in `d.ctx.width.bits` bits -/
  lenBound : tw.second < 2 ^ d.ctx.width.bits

/-- Event-word preservation for a slice parameter at `d.index` with extracted pair `tw`. -/
private theorem cAgree_slice_events {d : BufStepData} {tw : TwoWords} {elems : List Val}
    (pre : SliceEventsPremises d tw elems) :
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
          elems.length :: d.tail.params.flatMap (·.words) := by
  intro dropped hd
  have hti : d.tail.index = d.index + 2 := by rw [pre.step.tailIndex, pre.stepEq]
  have shape := paramBuffers_shape d.ctx.width d.ctx.words d.tail.index d.tail.classes d.tail.tys
  have inD : d.index ∈ dropped :=
    (hd d.index (Nat.le_refl _)).2 ⟨⟨d.index, d.len⟩, by simp [pre.step.bufEq], rfl⟩
  have notD :=
    not_in_dropped (d.index + 1)
      (fun b hbm => by
        simp only [pre.step.bufEq, List.mem_cons] at hbm
        rcases hbm with rfl | hbm
        · dsimp only
          omega
        · have hge := shape.addrGe b hbm
          omega)
      fun m => (hd (d.index + 1) (by omega)).1 m
  have hdTail :
    ∀ x,
      d.tail.index ≤ x →
        (x ∈ dropped ↔
          ∃
            b ∈
              (paramBuffers d.ctx.width d.ctx.words d.tail.index d.tail.classes d.tail.tys).inputs,
            b.addrArg = x) := by
    rw [hti]
    have hd' :
      ∀ x,
        d.index ≤ x →
          (x ∈ dropped ↔
            ∃
              b ∈
                (⟨d.index, d.len⟩ ::
                    (paramBuffers d.ctx.width d.ctx.words d.tail.index d.tail.classes
                        d.tail.tys).inputs :
                  List Buffer),
              b.addrArg = x) := by
      simpa only [pre.step.bufEq] using hd
    have hd'' := cAgree_hd (step := 2) (by omega) hd'
    simpa only [hti] using hd''
  have ihEvt := pre.step.ih.events dropped hdTail
  rw [hti, pre.dropTwo.drop2Eq] at ihEvt
  have hbits : 8 * d.ctx.width.bytes = d.ctx.width.bits := by
    rcases d.ctx.width.valid with h | h <;> simp [Width.bytes, h]
  have lt : elems.length < 2 ^ d.ctx.width.bits := by
    rw [← pre.lenEq]
    exact pre.lenBound
  simp [pre.clsEq, paramBytes_slice, maskWords, pre.dropTwo.dropEq, keepWords, inD, notD, ihEvt,
    pre.lenEq, hbits, Nat.mod_eq_of_lt lt]

/-- Inputs for unpacking `paramView` on a slice parameter. This is data. -/
private structure SliceViewInput where
  /-- the call-site environment -/
  ctx : ArgCtx
  /-- the starting argument word index -/
  index : Nat
  /-- whether the slice is exclusive -/
  exclusive : Bool
  /-- the slice element type -/
  elem : Ty
  /-- the Core slice element values -/
  elems : List Val
  /-- the encoded element bytes -/
  bytes : List UInt8

/-- Unpacked view evidence for a slice parameter at `v.index`. This is proof-only evidence. -/
private structure SliceViewFacts (v : SliceViewInput) (tw : TwoWords) : Prop where
  /-- the two argument words starting at `v.index` satisfy `DropTwo` -/
  dropTwo : DropTwo v.ctx.words v.index tw
  /-- the length word is in `v.ctx.words` -/
  lenMem : tw.second ∈ v.ctx.words
  /-- the length word equals `v.elems.length` -/
  lenEq : tw.second = v.elems.length
  /-- entry memory holds `v.bytes` at `tw.first` -/
  readEq : v.ctx.mem.readBytes tw.first v.bytes.length = v.bytes
  /-- entry memory is readable or writable at `tw.first` -/
  accessOk :
    (if v.exclusive = true then v.ctx.mem.writable tw.first v.bytes.length
      else v.ctx.mem.readable tw.first v.bytes.length) =
      true

/-- A `paramView`-accepted slice parameter yields a `SliceViewFacts` witness. -/
private theorem slice_view_facts {v : SliceViewInput}
    (enc : (Ty.arr v.elem v.elems.length).encode v.ctx.width (.agg v.elems) = some v.bytes)
    (view :
      (paramView v.ctx.width v.ctx.mem .slice (.slice v.exclusive v.elem) (.agg v.elems)
            ((v.ctx.words.drop v.index).take 2)).represents =
        true) :
    ∃ tw : TwoWords, SliceViewFacts v tw := by
  obtain ⟨tw, htwo⟩ : ∃ tw : TwoWords, DropTwo v.ctx.words v.index tw := by
    cases h : v.ctx.words.drop v.index with
    | nil => simp [paramView, h] at view
    | cons a r =>
      cases r with
      | nil => simp [paramView, h] at view
      | cons l rest => exact ⟨⟨a, l, rest⟩, dropTwo_of h⟩
  have lMem : tw.second ∈ v.ctx.words := by
    apply List.mem_of_mem_drop
    rw [htwo.dropEq]
    simp
  simp only [htwo.dropEq, List.take_succ_cons, List.take_zero, paramView, enc, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq] at view
  obtain ⟨⟨lenEq, held⟩, -⟩ := view
  have held2 :
    v.ctx.mem.readBytes tw.first v.bytes.length = v.bytes ∧
      (if v.exclusive = true then v.ctx.mem.writable tw.first v.bytes.length
        else v.ctx.mem.readable tw.first v.bytes.length) =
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
  have hereS := step.hereOk
  rw [hty] at hereS
  obtain ⟨elems, bytes, encInfo⟩ := externParam_slice hereS
  have hEnc : (Ty.arr elem elems.length).encode d.ctx.width (.agg elems) = some bytes := by
    simpa [encInfo.valEq] using encInfo.encoded
  have blen : bytes.length = elems.length * elem.size d.ctx.width :=
    (Layout.roundTrip d.ctx.width (.arr elem elems.length) (.agg elems) bytes hEnc).1
  have view := step.viewOk
  rw [hCls, hStep, hty, encInfo.valEq] at view
  obtain ⟨tw, sv⟩ := slice_view_facts (v := ⟨d.ctx, d.index, ex, elem, elems, bytes⟩) hEnc view
  have spansEq :
    (argsView d.ctx.width d.ctx.mem (d.head.cls :: d.tail.classes) (d.head.ty :: d.tail.tys)
          (d.head.val :: d.tail.vals) (d.ctx.words.drop d.index)).spans =
      ⟨tw.first, bytes.length, ex⟩ ::
        (argsView d.ctx.width d.ctx.mem d.tail.classes d.tail.tys d.tail.vals
            (d.ctx.words.drop d.tail.index)).spans := by
    simp [hCls, hty, encInfo.valEq, argsView, paramView, sv.dropTwo.dropEq, sv.dropTwo.drop2Eq,
      tailIdx, hEnc, ParamClass.wordCount]
  have lenB : tw.second * elem.size d.ctx.width = bytes.length := by rw [blen, sv.lenEq]
  have shape := paramBuffers_shape d.ctx.width d.ctx.words (d.index + 2) d.tail.classes d.tail.tys
  have hb :=
    paramBuffers_slice d.ctx (index := d.index) (classes := d.tail.classes) (tys := d.tail.tys) ex
      elem
  simp only [sv.dropTwo.get1] at hb
  have hnoOut := shape.noOutput
  rw [← tailIdx] at hnoOut
  let bData : BufStepData :=
    ⟨d.ctx, d.head, d.index, tw.second * elem.size d.ctx.width, tw.first, ex, bytes, d.tail⟩
  have bStep : BufTailStep bData :=
    ⟨step.tailIndex, step.ih, by
      rw [hCls, hty, tailIdx]
      exact hb, hnoOut, sv.dropTwo.get0, lenB, sv.readEq, sv.accessOk, spansEq⟩
  have facts := cAgree_buf_tail bStep
  exact
    ⟨fun dropped hd => by
      simpa [ParamHead.cons, encInfo.paramEq] using
        cAgree_slice_events ⟨bStep, hCls, hStep, sv.dropTwo, sv.lenEq, bounded tw.second sv.lenMem⟩
          dropped hd,
      by simpa [ParamHead.cons, encInfo.paramEq] using facts.bytesIn, facts.access, facts.spans,
      cAgree_slice_finals bStep ⟨hCls, hStep, hty, rfl, encInfo.paramEq⟩⟩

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

/-- Zero-word unit-parameter step of `cAgree`. -/
private theorem cAgree_none {d : OneParamData} (hCls : d.head.cls = .none) (hStep : d.head.step = 0)
    (step : OneParamOk d) : CAgree d.ctx (d.head.cons d.index d.tail) := by
  have tailIdx : d.tail.index = d.index := by simpa [hStep] using step.tailIndex
  have hty : d.head.ty = .unit :=
    ofTy_none
      (by
        rw [← hCls]
        exact step.clsOk)
  have hparam : d.head.param = ⟨[], none, [], false⟩ :=
    externParam_unit
      (by
        rw [← hty]
        exact step.hereOk)
  have hb := paramBuffers_none d.ctx d.index d.tail.classes d.tail.tys
  have hbTail :
    paramBuffers d.ctx.width d.ctx.words d.index (d.head.cls :: d.tail.classes)
        (d.head.ty :: d.tail.tys) =
      paramBuffers d.ctx.width d.ctx.words d.tail.index d.tail.classes d.tail.tys := by
    rw [hCls, hty, tailIdx]
    exact hb
  have hspans :
    (argsView d.ctx.width d.ctx.mem (d.head.cls :: d.tail.classes) (d.head.ty :: d.tail.tys)
          (d.head.val :: d.tail.vals) (d.ctx.words.drop d.index)).spans =
      (argsView d.ctx.width d.ctx.mem d.tail.classes d.tail.tys d.tail.vals
          (d.ctx.words.drop d.tail.index)).spans := by
    simp [hCls, hty, argsView, paramView, ParamClass.wordCount, tailIdx]
  have notRS : (∀ ex t, d.head.ty ≠ .ref ex t) ∧ (∀ ex e, d.head.ty ≠ .slice ex e) :=
    ⟨(fun _ _ h => by
        rw [hty] at h
        cases h),
      (fun _ _ h => by
        rw [hty] at h
        cases h)⟩
  exact
    cAgree_skip
      ⟨step.tailIndex, hparam, step.ih, notRS, hbTail, hspans, fun dropped hd => by
        simpa [hCls, hbTail, tailIdx, Convention.paramBytes] using
          step.ih.events dropped (by simpa [hbTail, tailIdx] using hd)⟩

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
    have hbits : 8 * site.width.bytes = site.width.bits := by
      rcases site.width.valid with hw | hw <;> simp [Width.bytes, hw]
    refine ⟨?_, mod_mod_lt_bits site.width (site.raw / 2 ^ site.width.bits) (by omega)⟩
    rw [hbits]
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
  have hbits : 8 * S.width.bytes = S.width.bits := by
    rcases S.width.valid with hwv | hwv <;> simp [Width.bytes, hwv]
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

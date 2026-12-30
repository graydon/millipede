module

public import Millipede.Compile.LowerSimCallResult

/-!
# What a system call gives back

`syscall_perform` shows that the target's model of a system call, `SyscallSpec.perform`, does
what Core's extern call of it does when the model agrees with Core's view of the call,
`SyscallAgrees`, and both answer from the same oracle. The call's argument words are the Core
arguments' as `ArgsHold` shows them, so the event records the same words once the slices'
addresses are dropped, reads the same input bytes from the shared slices, and the answer's bytes
land on the one exclusive slice as Core's `externFinals` lays them. `params_agree` follows the
parameters one at a time for all of this.
-/

namespace Millipede.Lower.Sim

open Millipede.Core

/-! ## A callee's answer -/

/-- Result words that agree with the words of a represented result on the bytes the result
carries, as a C function leaves them. Proof-only evidence. -/
@[expose]
public def CutTo {bits : Nat} (width : Width) (sig : Sig) (raw out : List (Word bits)) : Prop :=
  raw.length = out.length ∧
    ∀ k x y,
      raw[k]? = some x →
        out[k]? = some y →
        x.toNat % 2 ^ (8 * min width.bytes (sig.result.size width - width.bytes * k)) =
          y.toNat % 2 ^ (8 * min width.bytes (sig.result.size width - width.bytes * k))

/-- Result words agree with themselves cut to the bytes the result carries. -/
public theorem cutTo_cutResults {width : Width} (sig : Sig) (raw : List (Word width.bits)) :
    CutTo width sig raw (cutResults width sig raw) := by
  refine ⟨by simp [cutResults], fun k x y hx hy => ?_⟩
  simp only [cutResults, List.getElem?_mapIdx, hx, Option.map_some, Option.some.injEq] at hy
  subst hy
  by_cases h32 : width.bits = 64 ∧ k = 0 ∧ (sig.result = .scalar .i32 ∨ sig.result = .scalar .u32)
  · have ⟨hBits, hK, hResTy⟩ := h32
    have sz4 : sig.result.size width = 4 := by
      rcases hResTy with h | h <;> simp [h, Ty.size, Ty.shape, Scalar.bytes]
    have wb8 : width.bytes = 8 := by simp [Width.bytes, hBits]
    have w64bits : Width.w64.bits = 64 := rfl
    have lt64 : Scalar.word .w64 .i32 (x.toNat % 2 ^ 32) < 2 ^ 64 := by
      simp only [Scalar.word, w64bits]
      split <;> omega
    rw [show 8 * min width.bytes (sig.result.size width - width.bytes * k) = 32 by
        simp [sz4, hK, wb8]]
    simp only [h32, and_self, ↓reduceIte, BitVec.toNat_ofNat, Scalar.word, w64bits]
    have lt32 : x.toNat % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
    split <;> omega
  · simp only [h32, ↓reduceIte, BitVec.toNat_ofNat]
    have leBits : 8 * min width.bytes (sig.result.size width - width.bytes * k) ≤ width.bits := by
      cases width.valid with
      | inl h =>
        simp [Width.bytes, h]
        omega
      | inr h =>
        simp [Width.bytes, h]
        omega
    rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 leBits), Nat.mod_mod]

/-- The first words of words that agree agree. -/
public theorem CutTo.take {bits : Nat} {width : Width} {sig : Sig} {raw out : List (Word bits)}
    (cut : CutTo width sig raw out) (n : Nat) : CutTo width sig (raw.take n) (out.take n) :=
  ⟨by simp [cut.1], fun k x y hx hy => by
    rw [List.getElem?_take] at hx hy
    split at hx <;> (try cases hx)
    split at hy <;> (try contradiction)
    exact cut.2 k x y hx hy⟩

/-- What a call of a Millipede function, a C function or a system call needs of its input to
reach the callee through `Callees`: the words fit in a word and represent the passed values, and
no region of memory covers the callee's free stack. Proof-only evidence. -/
public structure CallInput {width : Width} (run : Run width) (sig : Sig) (conv : Convention)
    (passed : List Val) (words : List Nat) (mem : Memory) : Prop where
  /-- the convention is the signature's -/
  convOk : Convention.ofSig width sig = .ok conv
  /-- the words fit in a word -/
  bounded : ∀ w ∈ words, w < 2 ^ width.bits
  /-- the words represent the passed values -/
  view : (callView width sig conv passed words mem).represents = true
  /-- no region covers the callee's free stack -/
  free : ∀ a, calleeFree run a = true → (mem.regions.any fun region => region.contains a) = false

/-- A callee's outcome `raw` answers a call with the words `words` and memory `mem` as Core's
call answers it with `r`: its memory and events are those of an outcome `out` that represents
`r`, and its first result words agree with `out`'s on the bytes the result carries. A system call
leaves a result word even when the result has no bytes. Proof-only evidence. -/
public structure Answers {width : Width} (run : Run width) (sig : Sig) (conv : Convention)
    (passed : List Val) (words : List Nat) (mem : Memory) (r : CallResult)
    (raw out : CallOutcome width.bits) : Prop where
  /-- `out` represents Core's answer -/
  rep :
    Represents width (calleeFree run) sig conv words mem
      (callView width sig conv passed words mem).spans r out
  /-- the memory is `out`'s -/
  mem : raw.mem = out.mem
  /-- the events are `out`'s -/
  world : raw.world = out.world
  /-- the result words agree with `out`'s -/
  cut : CutTo width sig (raw.results.take conv.resultWords) out.results

/-! ## The slices among the parameters -/

/-- Every slice of `sliceSlots` from `start` has its address word at or after `start`. -/
private theorem sliceSlots_ge :
    ∀ {start : Nat} {tys : List Ty} {classes : List ParamClass} {s : Nat × Bool},
      s ∈ sliceSlots start tys classes → start ≤ s.1
  | _, [], _, _, h | _, _ :: _, [], _, h => by simp [sliceSlots] at h
  | start, ty :: tys, cls :: classes, s, h => by
    rcases List.mem_append.1 h with h | h
    · split at h
      · simp only [List.mem_singleton] at h
        rw [h]
        exact Nat.le_refl _
      · cases h
    · have hGe := sliceSlots_ge h
      omega

/-- A value read from bytes encodes as those bytes. -/
public theorem ofBytes_encode {width : Width} {ty : Ty} {bytes : List UInt8} {v : Val}
    (h : ty.ofBytes? width bytes = some v) : ty.encode width v = some bytes := by
  unfold Ty.ofBytes? at h
  split at h
  · split at h
    · cases h
      assumption
    · cases h
  · cases h

/-! ## The parameters one at a time -/

/-- Invariant on the suffix of system call parameters from `index`, relating parameter classes,
lowered argument words `ws`, passed values `passed`, scalar or byte-slice shapes, and Core's
extern parameter view `ps`. Proof-only evidence. -/
private structure SysParams (width : Width) (homeOf : Path → Option PathHome) (mem : Memory)
    (index : Nat) (tys : List Ty) (classes : List ParamClass) (vals passed : List Val)
    (ws : List Nat) (ps : List ExternParam) : Prop where
  /-- the classes of the parameters -/
  classesOk : paramClasses width index tys = .ok classes
  /-- the words the lowered code leaves -/
  holds : ArgsHold width homeOf false classes tys vals ws
  /-- the words and memory represent the passed values -/
  view : (argsView width mem classes tys passed ws).represents = true
  /-- each parameter is a scalar or a slice of bytes -/
  form :
    ∀ ty ∈ tys,
      (match ty with
        | .scalar _ | .slice _ (.scalar .u8) => true
        | _ => false) =
        true
  /-- how Core sees the parameters cross the call -/
  extern : externParams width tys passed = some ps

/-- What the parameters show to a system call whose argument words are `pre ++ ws`, `ws` being
theirs, with `slots` their slices as `sliceSlots` finds them: the event's words with the slices'
addresses dropped, the bytes of the shared slices, the spans, their access, and the final values
of the exclusive slices once the answer's bytes are laid over them. Proof-only evidence. -/
private structure SysAgree (width : Width) (mem : Memory) (pre ws : List Nat) (tys : List Ty)
    (classes : List ParamClass) (passed : List Val) (ps : List ExternParam) : Prop where
  /-- the event's words -/
  events :
    ∀ dropped : List Nat,
      (∀ x, pre.length ≤ x → (x ∈ dropped ↔ x ∈ (sliceSlots pre.length tys classes).map Prod.fst)) →
        keepWords dropped pre.length ws = ps.flatMap (·.words)
  /-- the bytes the shared slices pass -/
  bytesIn :
    ((sliceSlots pre.length tys classes).filter (!·.2)).flatMap
        (fun s => mem.readBytes ((pre ++ ws).getD s.1 0) ((pre ++ ws).getD (s.1 + 1) 0)) =
      ps.flatMap fun p => if p.exclusive then [] else p.bytes
  /-- the spans the slices pass -/
  spans :
    (argsView width mem classes tys passed ws).spans =
      (sliceSlots pre.length tys classes).map fun s =>
        ⟨(pre ++ ws).getD s.1 0, (pre ++ ws).getD (s.1 + 1) 0, s.2⟩
  /-- a shared slice is readable and an exclusive one writable -/
  access :
    ∀ s ∈ sliceSlots pre.length tys classes,
      (if s.2 then mem.writable else mem.readable) ((pre ++ ws).getD s.1 0)
          ((pre ++ ws).getD (s.1 + 1) 0) =
        true
  /-- memory that holds the answer's bytes over the old bytes of the one exclusive slice holds
  the final values Core reads from them -/
  finals :
    ∀ (out : List UInt8) (written : ExternFinals) (mem' : Memory),
      externFinals width ps out = some written →
        ((sliceSlots pre.length tys classes).filter (·.2)).length ≤ 1 →
          (∀ s ∈ sliceSlots pre.length tys classes,
              s.2 = true →
                mem'.readBytes ((pre ++ ws).getD s.1 0) ((pre ++ ws).getD (s.1 + 1) 0) =
                  let old := mem.readBytes ((pre ++ ws).getD s.1 0) ((pre ++ ws).getD (s.1 + 1) 0)
                  out.take old.length ++ old.drop (out.take old.length).length) →
            finalsRepresent width mem' tys
                ((sliceSlots pre.length tys classes).map fun s =>
                  ⟨(pre ++ ws).getD s.1 0, (pre ++ ws).getD (s.1 + 1) 0, s.2⟩)
                written.finals =
              true

/-- Step context for advancing `SysAgree` across one head parameter. This is data. -/
private structure SysParamStepCtx (width : Width) where
  /-- path-to-home lookup -/
  homeOf : Path → Option PathHome
  /-- Flat memory before the syscall -/
  mem : Memory
  /-- parameter index -/
  index : Nat
  /-- head parameter type -/
  ty : Ty
  /-- remaining parameter types -/
  tys : List Ty
  /-- head parameter class -/
  cls : ParamClass
  /-- remaining parameter classes -/
  classes : List ParamClass
  /-- head Core value -/
  val : Val
  /-- head passed value -/
  passed : Val
  /-- remaining passed values -/
  passedRest : List Val
  /-- words for this parameter and remaining parameters -/
  words : List Nat
  /-- head extern parameter view -/
  here : ExternParam
  /-- remaining extern parameter views -/
  later : List ExternParam
  /-- words already consumed before this parameter -/
  pre : List Nat

/-- Hypotheses for stepping `SysAgree` across a single parameter. This is proof-only evidence. -/
private structure SysParamStepIn {width : Width} (c : SysParamStepCtx width) : Prop where
  /-- head parameter class matches `c.ty` -/
  clsOk : ParamClass.ofTy width c.index c.ty = .ok c.cls
  /-- head words satisfy `ArgHolds` -/
  holdsHere : ArgHolds width c.homeOf false c.cls c.ty c.val (c.words.take c.cls.wordCount)
  /-- head words represent `c.passed` -/
  viewHere :
    (paramView width c.mem c.cls c.ty c.passed (c.words.take c.cls.wordCount)).represents = true
  /-- head extern parameter encoding -/
  hereOk : externParam width c.ty c.passed = some c.here
  /-- induction hypothesis on the remaining parameters -/
  tailAgree :
    SysAgree width c.mem (c.pre ++ c.words.take c.cls.wordCount) (c.words.drop c.cls.wordCount)
      c.tys c.classes c.passedRest c.later

/-- Context for proving event-word agreement across a single-word scalar parameter. This is data. -/
private structure ScalarNarrowEventCtx (width : Width) where
  /-- step context -/
  step : SysParamStepCtx width
  /-- scalar type -/
  scalar : Scalar
  /-- single argument word -/
  word : Nat
  /-- remaining argument words -/
  restWords : List Nat
  /-- encoded bytes of the passed value -/
  passedBytes : List UInt8
  /-- dropped word indices -/
  dropped : List Nat

/-- Proof obligations for `params_agree_scalar_narrow_events`. This is proof-only evidence. -/
private structure ScalarNarrowEventIn {width : Width} (e : ScalarNarrowEventCtx width) : Prop where
  /-- induction hypothesis on remaining parameters -/
  tailAgree :
    SysAgree width e.step.mem (e.step.pre ++ [e.word]) e.restWords e.step.tys e.step.classes
      e.step.passedRest e.step.later
  /-- `scalarWords` produces `[e.word]` -/
  words : scalarWords width e.passedBytes = [e.word]
  /-- `e.dropped` matches slice address slots from `e.step.pre.length` onward -/
  same :
    ∀ x,
      e.step.pre.length ≤ x →
        (x ∈ e.dropped ↔
          x ∈
            (sliceSlots e.step.pre.length (.scalar e.scalar :: e.step.tys)
                  (.word (e.scalar.bytes width) :: e.step.classes)).map
              (·.1))

/-- Event-word agreement for a single-word scalar parameter. -/
private theorem params_agree_scalar_narrow_events {width : Width} {e : ScalarNarrowEventCtx width}
    (inp : ScalarNarrowEventIn e) :
    keepWords e.dropped e.step.pre.length (e.word :: e.restWords) =
      ({ words := scalarWords width e.passedBytes, passes := none, bytes := e.passedBytes,
         exclusive := false } ::
            e.step.later).flatMap
        (·.words) := by
  have slots :
    sliceSlots e.step.pre.length (.scalar e.scalar :: e.step.tys)
        (.word (e.scalar.bytes width) :: e.step.classes) =
      sliceSlots (e.step.pre.length + 1) e.step.tys e.step.classes := by
    simp [sliceSlots, ParamClass.wordCount]
  have pl : (e.step.pre ++ [e.word]).length = e.step.pre.length + 1 := by simp
  have same := inp.same
  rw [slots] at same
  have out : e.step.pre.length ∉ e.dropped := fun h => by
    obtain ⟨_, mem, _⟩ := List.mem_map.1 ((same _ (Nat.le_refl _)).1 h)
    have hGe := sliceSlots_ge mem
    omega
  have rest :=
    inp.tailAgree.events e.dropped fun x le => by
      have hLe : e.step.pre.length ≤ x := by
        simp at le
        omega
      simpa using same x hLe
  simp only [pl, keepWords, out, ↓reduceIte, inp.words, List.flatMap_cons,
    List.singleton_append] at rest ⊢
  rw [rest]

/-- `SysAgree` steps past a single-word scalar parameter. -/
private theorem params_agree_scalar_narrow {width : Width} {c : SysParamStepCtx width} {s : Scalar}
    (inp : SysParamStepIn c) (hTy : c.ty = .scalar s) (small : s.bytes width ≤ width.bytes) :
    SysAgree width c.mem c.pre c.words (c.ty :: c.tys) (c.cls :: c.classes)
      (c.passed :: c.passedRest) (c.here :: c.later) := by
  have clsOk := inp.clsOk
  have holdsHere := inp.holdsHere
  have viewHere := inp.viewHere
  have hereOk := inp.hereOk
  have tailAgree := inp.tailAgree
  rw [hTy] at clsOk holdsHere viewHere hereOk ⊢
  simp only [ParamClass.ofTy, small, ↓reduceIte, Except.ok.injEq] at clsOk
  rw [← clsOk] at holdsHere viewHere tailAgree ⊢
  obtain ⟨b, wv⟩ :=
    argHolds_word_view (env :=
      ⟨width, c.homeOf, false, c.words.take (ParamClass.word (s.bytes width)).wordCount⟩) holdsHere
  dsimp only at wv
  have blen := wv.len
  have take1 := wv.wordsEq
  simp only [Bool.false_eq_true, false_and, and_false, ↓reduceIte] at take1
  cases hw : c.words with
  | nil =>
    rw [hw] at take1
    cases take1
  | cons w ws' =>
    rw [hw] at take1 viewHere tailAgree
    simp only [ParamClass.wordCount, List.take_succ_cons, List.take_zero, List.drop_succ_cons,
      List.drop_zero, List.cons.injEq, and_true] at take1 viewHere tailAgree
    obtain ⟨b', enc', hHere⟩ := Option.map_eq_some_iff.1 hereOk
    rw [← hHere]
    simp only [paramView, enc', beq_iff_eq] at viewHere
    have b'len := (Layout.roundTrip width _ _ _ enc').1
    have wEq : w = Layout.bytesToNat b' := by
      rw [← viewHere, Nat.mod_eq_of_lt (by simpa [take1, Nat.pow_mul, blen] using bytesToNat_lt b)]
    have words : scalarWords width b' = [w] := by
      simp [scalarWords, b'len, Ty.size, Ty.shape, small, wEq]
    have slots :
      sliceSlots c.pre.length (.scalar s :: c.tys) (.word (s.bytes width) :: c.classes) =
        sliceSlots (c.pre.length + 1) c.tys c.classes := by
      simp [sliceSlots, ParamClass.wordCount]
    have pl : (c.pre ++ [w]).length = c.pre.length + 1 := by simp
    have pa : (c.pre ++ [w]) ++ ws' = c.pre ++ w :: ws' := by simp
    exact
      ⟨fun dropped same =>
        params_agree_scalar_narrow_events (e := ⟨c, s, w, ws', b', dropped⟩)
          ⟨tailAgree, words, same⟩,
        by
        simpa only [slots, ParamClass.wordCount, List.flatMap_cons, List.nil_append,
          Bool.false_eq_true, ↓reduceIte, pl, pa] using tailAgree.bytesIn,
        by
        simpa only [argsView, paramView, enc', slots, ParamClass.wordCount, List.take_succ_cons,
          List.take_zero, List.drop_succ_cons, List.drop_zero, Option.toList_none, List.nil_append,
          pl, pa] using tailAgree.spans,
        by simpa only [slots, ParamClass.wordCount, pl, pa] using tailAgree.access,
        fun out written mem' h => by
        simp only [externFinals] at h
        simpa only [ParamClass.wordCount, finalsRepresent, slots, pl, pa] using
          tailAgree.finals out written mem' h⟩

/-- Context for decoding the two 32-bit words of a wide scalar syscall parameter. This is data. -/
private structure WideScalarDecodeCtx (width : Width) where
  /-- scalar type -/
  scalar : Scalar
  /-- Core argument value -/
  val : Val
  /-- passed value -/
  passed : Val
  /-- encoded bytes of `val` -/
  bytes : List UInt8
  /-- encoded bytes of `passed` -/
  passedBytes : List UInt8
  /-- low 32-bit word -/
  wordLo : Nat
  /-- high 32-bit word -/
  wordHi : Nat

/-- Hypotheses for `scalar_wide_words`. This is proof-only evidence. -/
private structure WideScalarDecodeIn {width : Width} (d : WideScalarDecodeCtx width) : Prop where
  /-- scalar exceeds one target machine word -/
  notSmall : ¬d.scalar.bytes width ≤ width.bytes
  /-- encoded argument bytes have length 8 -/
  bytesLen : d.bytes.length = 8
  /-- target machine word is narrower than 8 bytes -/
  widthNarrow : width.bytes < 8
  /-- low word matches the low 4 bytes -/
  loEq : d.wordLo = Layout.bytesToNat (d.bytes.take 4)
  /-- high word matches the high 4 bytes -/
  hiEq : d.wordHi = Layout.bytesToNat (d.bytes.drop 4)
  /-- passed bytes length matches the scalar size -/
  passedLen : d.passedBytes.length = (Ty.scalar d.scalar).size width
  /-- low word modulo `2 ^ 32` matches the low 4 passed bytes -/
  loMod : d.wordLo % 2 ^ (8 * 4) = Layout.bytesToNat (d.passedBytes.take 4)
  /-- high word modulo `2 ^ 32` matches the high 4 passed bytes -/
  hiMod : d.wordHi % 2 ^ (8 * 4) = Layout.bytesToNat (d.passedBytes.drop 4)

/-- A wide scalar parameter on a 32-bit target yields `width.bytes = 4` and
`scalarWords width d.passedBytes = [d.wordLo, d.wordHi]`. -/
private theorem scalar_wide_words {width : Width} {d : WideScalarDecodeCtx width}
    (inp : WideScalarDecodeIn d) :
    width.bytes = 4 ∧ scalarWords width d.passedBytes = [d.wordLo, d.wordHi] := by
  have wb4 : width.bytes = 4 := by
    cases width.valid with
    | inl h => simp [Width.bytes, h]
    | inr h =>
      have hLt := inp.widthNarrow
      simp [Width.bytes, h] at hLt
  have wloEq : d.wordLo = Layout.bytesToNat (d.passedBytes.take 4) := by
    have lt32 : Layout.bytesToNat (d.bytes.take 4) < 2 ^ 32 := by
      simpa [List.length_take, inp.bytesLen, Nat.pow_mul] using bytesToNat_lt (d.bytes.take 4)
    rw [← inp.loMod, inp.loEq, show 8 * 4 = 32 by decide, Nat.mod_eq_of_lt lt32]
  have whiEq : d.wordHi = Layout.bytesToNat (d.passedBytes.drop 4) := by
    have lt32 : Layout.bytesToNat (d.bytes.drop 4) < 2 ^ 32 := by
      simpa [List.length_drop, inp.bytesLen, Nat.pow_mul] using bytesToNat_lt (d.bytes.drop 4)
    rw [← inp.hiMod, inp.hiEq, show 8 * 4 = 32 by decide, Nat.mod_eq_of_lt lt32]
  have b'gt : ¬d.passedBytes.length ≤ 4 := by
    rw [inp.passedLen, Ty.size, Ty.shape, ← wb4]
    exact inp.notSmall
  exact ⟨wb4, by simp [scalarWords, wb4, b'gt, wloEq, whiEq]⟩

/-- Context for proving event-word agreement across a two-word wide scalar parameter. This is
data. -/
private structure ScalarWideEventCtx (width : Width) where
  /-- step context -/
  step : SysParamStepCtx width
  /-- scalar type -/
  scalar : Scalar
  /-- low 32-bit argument word -/
  wordLo : Nat
  /-- high 32-bit argument word -/
  wordHi : Nat
  /-- remaining argument words -/
  restWords : List Nat
  /-- encoded bytes of the passed value -/
  passedBytes : List UInt8
  /-- dropped word indices -/
  dropped : List Nat

/-- Proof obligations for `params_agree_scalar_wide_events`. This is proof-only evidence. -/
private structure ScalarWideEventIn {width : Width} (e : ScalarWideEventCtx width) : Prop where
  /-- induction hypothesis on remaining parameters -/
  tailAgree :
    SysAgree width e.step.mem (e.step.pre ++ [e.wordLo, e.wordHi]) e.restWords e.step.tys
      e.step.classes e.step.passedRest e.step.later
  /-- `scalarWords` produces `[e.wordLo, e.wordHi]` -/
  words : scalarWords width e.passedBytes = [e.wordLo, e.wordHi]
  /-- `e.dropped` matches slice address slots from `e.step.pre.length` onward -/
  same :
    ∀ x,
      e.step.pre.length ≤ x →
        (x ∈ e.dropped ↔
          x ∈
            (sliceSlots e.step.pre.length (.scalar e.scalar :: e.step.tys)
                  (.wide :: e.step.classes)).map
              (·.1))

/-- Event-word agreement for a two-word wide scalar parameter. -/
private theorem params_agree_scalar_wide_events {width : Width} {e : ScalarWideEventCtx width}
    (inp : ScalarWideEventIn e) :
    keepWords e.dropped e.step.pre.length (e.wordLo :: e.wordHi :: e.restWords) =
      ({ words := scalarWords width e.passedBytes, passes := none, bytes := e.passedBytes,
         exclusive := false } ::
            e.step.later).flatMap
        (·.words) := by
  have slots :
    sliceSlots e.step.pre.length (.scalar e.scalar :: e.step.tys) (.wide :: e.step.classes) =
      sliceSlots (e.step.pre.length + 2) e.step.tys e.step.classes := by
    simp [sliceSlots, ParamClass.wordCount]
  have pl : (e.step.pre ++ [e.wordLo, e.wordHi]).length = e.step.pre.length + 2 := by simp
  have same := inp.same
  rw [slots] at same
  have out0 : e.step.pre.length ∉ e.dropped := fun h => by
    obtain ⟨_, mem, _⟩ := List.mem_map.1 ((same _ (Nat.le_refl _)).1 h)
    have hGe := sliceSlots_ge mem
    omega
  have out1 : e.step.pre.length + 1 ∉ e.dropped := fun h => by
    obtain ⟨_, mem, _⟩ := List.mem_map.1 ((same _ (by omega)).1 h)
    have hGe := sliceSlots_ge mem
    omega
  have rest :=
    inp.tailAgree.events e.dropped fun x le => by
      have hLe : e.step.pre.length ≤ x := by
        simp at le
        omega
      simpa using same x hLe
  simp only [pl, keepWords, out0, out1, ↓reduceIte, inp.words, List.flatMap_cons, List.cons_append,
    List.nil_append] at rest ⊢
  rw [rest]

/-- `SysAgree` steps past a two-word wide scalar parameter on 32-bit targets. -/
private theorem params_agree_scalar_wide {width : Width} {c : SysParamStepCtx width} {s : Scalar}
    (inp : SysParamStepIn c) (hTy : c.ty = .scalar s) (notSmall : ¬s.bytes width ≤ width.bytes) :
    SysAgree width c.mem c.pre c.words (c.ty :: c.tys) (c.cls :: c.classes)
      (c.passed :: c.passedRest) (c.here :: c.later) := by
  have clsOk := inp.clsOk
  have holdsHere := inp.holdsHere
  have viewHere := inp.viewHere
  have hereOk := inp.hereOk
  have tailAgree := inp.tailAgree
  rw [hTy] at clsOk holdsHere viewHere hereOk ⊢
  simp only [ParamClass.ofTy, notSmall, ↓reduceIte, Except.ok.injEq] at clsOk
  rw [← clsOk] at holdsHere viewHere tailAgree ⊢
  obtain ⟨b, wv⟩ :=
    argHolds_wide_view (env := ⟨width, c.homeOf, false, c.words.take ParamClass.wide.wordCount⟩)
      holdsHere
  have take2 := wv.wordsEq
  match hw : c.words with
  | [] => simp [hw, ParamClass.wordCount] at take2
  | [_] => simp [hw, ParamClass.wordCount] at take2
  | wlo :: whi :: ws' =>
    rw [hw] at take2 viewHere tailAgree
    simp only [ParamClass.wordCount, List.take_succ_cons, List.take_zero, List.cons.injEq,
      and_true] at take2
    simp only [ParamClass.wordCount, List.take_succ_cons, List.take_zero, List.drop_succ_cons,
      List.drop_zero] at viewHere tailAgree
    obtain ⟨b', enc', hHere⟩ := Option.map_eq_some_iff.1 hereOk
    rw [← hHere]
    have wb4 : width.bytes = 4 := by
      have wbLt := wv.lt8
      rcases width.valid with h | h <;> simp [Width.bytes, h] at wbLt ⊢
    simp only [paramView, enc', wb4, Bool.and_eq_true, beq_iff_eq] at viewHere
    obtain ⟨⟨_, hLoMod⟩, hHiMod⟩ := viewHere
    have b'len := (Layout.roundTrip width _ _ _ enc').1
    have ⟨_, words⟩ :=
      scalar_wide_words (d := ⟨s, c.val, c.passed, b, b', wlo, whi⟩)
        ⟨notSmall, wv.len, wv.lt8, take2.1, take2.2, b'len, hLoMod, hHiMod⟩
    have slots :
      sliceSlots c.pre.length (.scalar s :: c.tys) (.wide :: c.classes) =
        sliceSlots (c.pre.length + 2) c.tys c.classes := by
      simp [sliceSlots, ParamClass.wordCount]
    have pl : (c.pre ++ [wlo, whi]).length = c.pre.length + 2 := by simp
    have pa : (c.pre ++ [wlo, whi]) ++ ws' = c.pre ++ wlo :: whi :: ws' := by simp
    exact
      ⟨fun dropped same =>
        params_agree_scalar_wide_events (e := ⟨c, s, wlo, whi, ws', b', dropped⟩)
          ⟨tailAgree, words, same⟩,
        by
        simpa only [slots, ParamClass.wordCount, List.flatMap_cons, List.nil_append,
          Bool.false_eq_true, ↓reduceIte, pl, pa] using tailAgree.bytesIn,
        by
        simpa only [argsView, paramView, enc', wb4, slots, ParamClass.wordCount,
          List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
          Option.toList_none, List.nil_append, pl, pa] using tailAgree.spans,
        by simpa only [slots, ParamClass.wordCount, pl, pa] using tailAgree.access,
        fun out written mem' h => by
        simp only [externFinals] at h
        simpa only [ParamClass.wordCount, finalsRepresent, slots, pl, pa] using
          tailAgree.finals out written mem' h⟩

/-- Context for the `finals` obligation of a byte-slice parameter in `SysAgree`. This is data. -/
private structure SliceFinalsCtx (width : Width) where
  /-- Flat memory before the syscall -/
  mem : Memory
  /-- Flat memory after the syscall -/
  memAfter : Memory
  /-- exclusivity of the head slice -/
  exclusive : Bool
  /-- remaining parameter types -/
  tys : List Ty
  /-- remaining parameter classes -/
  classes : List ParamClass
  /-- remaining passed values -/
  passedRest : List Val
  /-- remaining extern parameter views -/
  later : List ExternParam
  /-- prefix words before this slice -/
  pre : List Nat
  /-- remaining words after this slice -/
  restWords : List Nat
  /-- address word of the head slice -/
  addr : Nat
  /-- elements of the head slice -/
  elems : List Val
  /-- encoded bytes of the head slice -/
  bytes : List UInt8
  /-- output bytes returned by the syscall -/
  out : List UInt8
  /-- extern finals produced by Core -/
  written : ExternFinals

/-- Hypotheses for `params_agree_slice_finals`. This is proof-only evidence. -/
private structure SliceFinalsIn {width : Width} (s : SliceFinalsCtx width) : Prop where
  /-- slice bytes have length `s.elems.length` -/
  blen : s.bytes.length = s.elems.length
  /-- pre-syscall memory holds `s.bytes` at `s.addr` -/
  read : s.mem.readBytes s.addr s.elems.length = s.bytes
  /-- induction hypothesis on remaining parameters -/
  tailAgree :
    SysAgree width s.mem (s.pre ++ [s.addr, s.elems.length]) s.restWords s.tys s.classes
      s.passedRest s.later
  /-- Core `externFinals` succeeded -/
  externOk :
    externFinals width
        ({ words := [s.elems.length], passes := some (.arr (.scalar .u8) s.elems.length),
           bytes := s.bytes, exclusive := s.exclusive } ::
          s.later)
        s.out =
      some s.written
  /-- at most one exclusive slice across all parameters -/
  oneEx :
    ((sliceSlots s.pre.length (.slice s.exclusive (.scalar .u8) :: s.tys)
              (.slice :: s.classes)).filter
          (·.2)).length ≤
      1
  /-- post-syscall memory holds the prefix-updated bytes at every exclusive slice -/
  hold :
    ∀
      slot ∈
        sliceSlots s.pre.length (.slice s.exclusive (.scalar .u8) :: s.tys) (.slice :: s.classes),
      slot.2 = true →
        s.memAfter.readBytes ((s.pre ++ s.addr :: s.elems.length :: s.restWords).getD slot.1 0)
            ((s.pre ++ s.addr :: s.elems.length :: s.restWords).getD (slot.1 + 1) 0) =
          let old :=
            s.mem.readBytes ((s.pre ++ s.addr :: s.elems.length :: s.restWords).getD slot.1 0)
              ((s.pre ++ s.addr :: s.elems.length :: s.restWords).getD (slot.1 + 1) 0)
          s.out.take old.length ++ old.drop (s.out.take old.length).length

/-- Exclusive head-slice branch of `params_agree_slice_finals`. -/
private theorem params_agree_slice_finals_ex {width : Width} {s : SliceFinalsCtx width}
    (inp : SliceFinalsIn s) (hEx : s.exclusive = true) :
    finalsRepresent width s.memAfter (.slice s.exclusive (.scalar .u8) :: s.tys)
        ((sliceSlots s.pre.length (.slice s.exclusive (.scalar .u8) :: s.tys)
              (.slice :: s.classes)).map
          fun slot =>
          ⟨(s.pre ++ s.addr :: s.elems.length :: s.restWords).getD slot.1 0,
            (s.pre ++ s.addr :: s.elems.length :: s.restWords).getD (slot.1 + 1) 0, slot.2⟩)
        s.written.finals =
      true := by
  have slots :
    sliceSlots s.pre.length (.slice s.exclusive (.scalar .u8) :: s.tys) (.slice :: s.classes) =
      (s.pre.length, s.exclusive) :: sliceSlots (s.pre.length + 2) s.tys s.classes := by
    simp only [sliceSlots, ParamClass.wordCount, List.singleton_append]
  have preLen : (s.pre ++ [s.addr, s.elems.length]).length = s.pre.length + 2 := by simp
  have preApp :
    (s.pre ++ [s.addr, s.elems.length]) ++ s.restWords =
      s.pre ++ s.addr :: s.elems.length :: s.restWords := by
    simp
  have at₀ : (s.pre ++ s.addr :: s.elems.length :: s.restWords)[s.pre.length]?.getD 0 = s.addr := by
    simp
  have at₁ :
    (s.pre ++ s.addr :: s.elems.length :: s.restWords)[s.pre.length + 1]?.getD 0 =
      s.elems.length := by
    simp
  have one := inp.oneEx
  have hold := inp.hold
  have hExt := inp.externOk
  rw [slots, hEx] at one hold ⊢
  simp only [externFinals, hEx] at hExt
  split at hExt <;> simp only [Option.some.injEq, reduceCtorEq] at hExt
  rename_i final later' finalOk laterOk'
  rw [← hExt]
  have encF := ofBytes_encode finalOk
  obtain ⟨fe, rfl, feLen⟩ : ∃ fe, final = .agg fe ∧ fe.length = s.elems.length := by
    cases final <;> simp only [Ty.encode, reduceCtorEq] at encF
    split at encF <;>
      first
      | exact ⟨_, rfl, ‹_›⟩
      | cases encF
  have mine := hold _ (.head _) rfl
  simp only [List.getD_eq_getElem?_getD, at₀, at₁, inp.read, inp.blen] at mine
  have empty : (sliceSlots (s.pre.length + 2) s.tys s.classes).filter (·.2) = [] :=
    List.length_eq_zero_iff.1
      (by
        simp only [List.filter_cons, ↓reduceIte, List.length_cons] at one
        omega)
  simp only [finalsRepresent, List.map_cons, List.getD_eq_getElem?_getD, at₀, at₁, encF, feLen,
    ↓reduceIte, Bool.and_eq_true, beq_iff_eq]
  refine
    ⟨by
      rw [List.length_append, List.length_take, List.length_drop, inp.blen,
        show
          min s.elems.length s.out.length + (s.elems.length - min s.elems.length s.out.length) =
            s.elems.length
          by omega,
        mine, List.length_take],
      ?_⟩
  have ihF := inp.tailAgree.finals _ _ s.memAfter laterOk'
  simp only [preLen, preApp] at ihF
  exact
    ihF (by simp [empty]) fun slot mem ex =>
      absurd mem fun hm => by simp [List.filter_eq_nil_iff.1 empty slot hm] at ex

/-- Post-syscall memory holds the final values Core reads across a head byte slice and the
remaining parameters. -/
private theorem params_agree_slice_finals {width : Width} {s : SliceFinalsCtx width}
    (inp : SliceFinalsIn s) :
    finalsRepresent width s.memAfter (.slice s.exclusive (.scalar .u8) :: s.tys)
        ((sliceSlots s.pre.length (.slice s.exclusive (.scalar .u8) :: s.tys)
              (.slice :: s.classes)).map
          fun slot =>
          ⟨(s.pre ++ s.addr :: s.elems.length :: s.restWords).getD slot.1 0,
            (s.pre ++ s.addr :: s.elems.length :: s.restWords).getD (slot.1 + 1) 0, slot.2⟩)
        s.written.finals =
      true := by
  by_cases hEx : s.exclusive = true
  · exact params_agree_slice_finals_ex inp hEx
  · have hExF : s.exclusive = false := Bool.eq_false_iff.2 hEx
    have slots :
      sliceSlots s.pre.length (.slice s.exclusive (.scalar .u8) :: s.tys) (.slice :: s.classes) =
        (s.pre.length, s.exclusive) :: sliceSlots (s.pre.length + 2) s.tys s.classes := by
      simp only [sliceSlots, ParamClass.wordCount, List.singleton_append]
    have preLen : (s.pre ++ [s.addr, s.elems.length]).length = s.pre.length + 2 := by simp
    have preApp :
      (s.pre ++ [s.addr, s.elems.length]) ++ s.restWords =
        s.pre ++ s.addr :: s.elems.length :: s.restWords := by
      simp
    have one := inp.oneEx
    have hold := inp.hold
    have hExt := inp.externOk
    rw [slots, hExF] at one hold ⊢
    simp only [externFinals, hExF] at hExt
    simp only [finalsRepresent, List.map_cons, List.filter_cons, Bool.false_eq_true,
      ↓reduceIte] at one ⊢
    have ihF := inp.tailAgree.finals s.out s.written s.memAfter hExt
    simp only [preLen, preApp] at ihF
    exact ihF one fun slot mem ex => hold slot (List.mem_cons_of_mem _ mem) ex

/-- Context for proving event-word agreement across a byte-slice parameter. This is data. -/
private structure SliceEventCtx (width : Width) where
  /-- step context -/
  step : SysParamStepCtx width
  /-- exclusivity of the head slice -/
  exclusive : Bool
  /-- address word of the head slice -/
  addr : Nat
  /-- remaining argument words -/
  restWords : List Nat
  /-- elements of the head slice -/
  elems : List Val
  /-- encoded bytes of the head slice -/
  bytes : List UInt8
  /-- dropped word indices -/
  dropped : List Nat

/-- Proof obligations for `params_agree_slice_events`. This is proof-only evidence. -/
private structure SliceEventIn {width : Width} (e : SliceEventCtx width) : Prop where
  /-- induction hypothesis on remaining parameters -/
  tailAgree :
    SysAgree width e.step.mem (e.step.pre ++ [e.addr, e.elems.length]) e.restWords e.step.tys
      e.step.classes e.step.passedRest e.step.later
  /-- `e.dropped` matches slice address slots from `e.step.pre.length` onward -/
  same :
    ∀ x,
      e.step.pre.length ≤ x →
        (x ∈ e.dropped ↔
          x ∈
            (sliceSlots e.step.pre.length (.slice e.exclusive (.scalar .u8) :: e.step.tys)
                  (.slice :: e.step.classes)).map
              (·.1))

/-- Event-word agreement for a byte-slice parameter whose address word is dropped. -/
private theorem params_agree_slice_events {width : Width} {e : SliceEventCtx width}
    (inp : SliceEventIn e) :
    keepWords e.dropped e.step.pre.length (e.addr :: e.elems.length :: e.restWords) =
      ({ words := [e.elems.length], passes := some (.arr (.scalar .u8) e.elems.length),
         bytes := e.bytes, exclusive := e.exclusive } ::
            e.step.later).flatMap
        (·.words) := by
  have preLen : (e.step.pre ++ [e.addr, e.elems.length]).length = e.step.pre.length + 2 := by simp
  have slots :
    sliceSlots e.step.pre.length (.slice e.exclusive (.scalar .u8) :: e.step.tys)
        (.slice :: e.step.classes) =
      (e.step.pre.length, e.exclusive) ::
        sliceSlots (e.step.pre.length + 2) e.step.tys e.step.classes := by
    simp only [sliceSlots, ParamClass.wordCount, List.singleton_append]
  have same := inp.same
  rw [slots] at same
  have inD : e.step.pre.length ∈ e.dropped := (same _ (Nat.le_refl _)).2 (by simp)
  have outD : e.step.pre.length + 1 ∉ e.dropped := fun h => by
    obtain ⟨s', mem, eq⟩ := List.mem_map.1 ((same _ (by omega)).1 h)
    rcases List.mem_cons.1 mem with rfl | mem
    · simp at eq
    · have hGe := sliceSlots_ge mem
      omega
  have rest :=
    inp.tailAgree.events e.dropped fun x le => by
      rw [preLen] at le ⊢
      rw [same x (by omega), List.map_cons, List.mem_cons]
      exact or_iff_right (by omega)
  simp only [preLen, keepWords, inD, ↓reduceIte, outD, List.flatMap_cons,
    List.singleton_append] at rest ⊢
  rw [rest]

/-- Decoded view of a byte-slice parameter's elements, bytes, readback, and access check. This is
proof-only evidence. -/
private structure SliceStepDecoded {width : Width} (c : SysParamStepCtx width) (ex : Bool)
    (addr len : Nat) (elems : List Val) (bytes : List UInt8) : Prop where
  /-- passed value is `.agg elems` -/
  passedEq : c.passed = .agg elems
  /-- encoding of `.agg elems` yields `bytes` -/
  enc : (Ty.arr (.scalar .u8) elems.length).encode width (.agg elems) = some bytes
  /-- `c.here` is the extern slice parameter for `bytes` -/
  hereEq :
    { words := [elems.length], passes := some (.arr (.scalar .u8) elems.length), bytes := bytes,
      exclusive := ex } =
      c.here
  /-- length word equals `elems.length` -/
  lenEq : len = elems.length
  /-- encoded byte length equals `elems.length` -/
  blen : bytes.length = elems.length
  /-- memory holds `bytes` at `addr` -/
  read : c.mem.readBytes addr elems.length = bytes
  /-- memory has required read/write access at `addr` -/
  access :
    (if ex then c.mem.writable addr elems.length else c.mem.readable addr elems.length) = true

/-- A byte-slice parameter's `paramView` and `externParam` hypotheses decode into
`SliceStepDecoded`. -/
private theorem params_agree_slice_decode {width : Width} {c : SysParamStepCtx width} {ex : Bool}
    {addr len : Nat}
    (viewHere :
      (paramView width c.mem .slice (.slice ex (.scalar .u8)) c.passed [addr, len]).represents =
        true)
    (hereOk : externParam width (.slice ex (.scalar .u8)) c.passed = some c.here) :
    ∃ elems bytes, SliceStepDecoded c ex addr len elems bytes := by
  obtain ⟨elems, hPassed⟩ : ∃ elems, c.passed = .agg elems := by
    cases hP : c.passed
    case agg elems => exact ⟨elems, rfl⟩
    all_goals
      rw [hP] at viewHere
      simp only [paramView, Bool.false_eq_true] at viewHere
  rw [hPassed] at viewHere hereOk
  obtain ⟨bytes, enc, hHere⟩ := Option.map_eq_some_iff.1 hereOk
  simp only [paramView, enc, Bool.and_eq_true, beq_iff_eq, holdsBytes,
    decide_eq_true_eq] at viewHere
  have hLenEq : len = elems.length := by grind
  have hRead : c.mem.readBytes addr bytes.length = bytes := by grind
  have hAccess :
    (if ex then c.mem.writable addr bytes.length else c.mem.readable addr bytes.length) = true := by
    grind
  have blen : bytes.length = elems.length := by
    simpa [Ty.size, Ty.shape, Scalar.bytes] using (Layout.roundTrip width _ _ _ enc).1
  rw [blen] at hRead hAccess
  exact ⟨elems, bytes, hPassed, enc, hHere, hLenEq, blen, hRead, hAccess⟩

/-- Context for stepping `SysAgree` past a decoded byte-slice parameter. This is data. -/
private structure SliceCoreCtx (width : Width) where
  /-- enclosing parameter step context -/
  step : SysParamStepCtx width
  /-- whether the slice is exclusive -/
  exclusive : Bool
  /-- base address word of the slice -/
  addr : Nat
  /-- remaining parameter words after the slice -/
  restWords : List Nat
  /-- decoded byte elements of the slice -/
  elems : List Val
  /-- encoded bytes of the slice -/
  bytes : List UInt8

/-- `SysAgree` advances past a decoded byte-slice parameter. -/
private theorem params_agree_slice_core {width : Width} {s : SliceCoreCtx width}
    (dec : SliceStepDecoded s.step s.exclusive s.addr s.elems.length s.elems s.bytes)
    (tailAgree :
      SysAgree width s.step.mem (s.step.pre ++ [s.addr, s.elems.length]) s.restWords s.step.tys
        s.step.classes s.step.passedRest s.step.later) :
    SysAgree width s.step.mem s.step.pre (s.addr :: s.elems.length :: s.restWords)
      (.slice s.exclusive (.scalar .u8) :: s.step.tys) (.slice :: s.step.classes)
      (s.step.passed :: s.step.passedRest) (s.step.here :: s.step.later) := by
  rw [dec.passedEq, ← dec.hereEq]
  have ⟨preLen, preApp⟩ :
    (s.step.pre ++ [s.addr, s.elems.length]).length = s.step.pre.length + 2 ∧
      (s.step.pre ++ [s.addr, s.elems.length]) ++ s.restWords =
        s.step.pre ++ s.addr :: s.elems.length :: s.restWords :=
    by simp
  have slots :
    sliceSlots s.step.pre.length (.slice s.exclusive (.scalar .u8) :: s.step.tys)
        (.slice :: s.step.classes) =
      (s.step.pre.length, s.exclusive) ::
        sliceSlots (s.step.pre.length + 2) s.step.tys s.step.classes := by
    simp only [sliceSlots, ParamClass.wordCount, List.singleton_append]
  have ⟨at₀, at₁⟩ :
    (s.step.pre ++ s.addr :: s.elems.length :: s.restWords)[s.step.pre.length]?.getD 0 = s.addr ∧
      (s.step.pre ++ s.addr :: s.elems.length :: s.restWords)[s.step.pre.length + 1]?.getD 0 =
        s.elems.length :=
    by simp
  refine
    ⟨fun dropped same =>
      params_agree_slice_events (e :=
        ⟨s.step, s.exclusive, s.addr, s.restWords, s.elems, s.bytes, dropped⟩) ⟨tailAgree, same⟩,
      ?_, ?_, fun slot mem => ?_, fun out written mem' h one hold =>
      params_agree_slice_finals (s :=
        ⟨s.step.mem, mem', s.exclusive, s.step.tys, s.step.classes, s.step.passedRest, s.step.later,
          s.step.pre, s.restWords, s.addr, s.elems, s.bytes, out, written⟩)
        ⟨dec.blen, dec.read, tailAgree, h, one, hold⟩⟩
  · have hb := tailAgree.bytesIn
    simp only [preLen, preApp] at hb
    cases hEx : s.exclusive
    · rw [hEx] at slots
      simp only [slots, List.filter_cons, Bool.not_false, ↓reduceIte, List.flatMap_cons,
        List.getD_eq_getElem?_getD, at₀, at₁, dec.read, Bool.false_eq_true]
      exact congrArg (s.bytes ++ ·) hb
    · rw [hEx] at slots
      simp only [slots, List.filter_cons, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        List.flatMap_cons, List.nil_append]
      exact hb
  · have hs := tailAgree.spans
    simp only [preLen, preApp, List.getD_eq_getElem?_getD] at hs
    simp only [argsView, paramView, dec.enc, dec.blen, Option.toList_some, List.take_succ_cons,
      List.take_zero, List.drop_succ_cons, List.drop_zero, List.singleton_append, slots,
      List.map_cons, List.getD_eq_getElem?_getD, ParamClass.wordCount, hs, at₀, at₁]
  · rcases List.mem_cons.1 (by rwa [slots] at mem) with rfl | mem
    · have hAcc := dec.access
      cases hEx : s.exclusive <;> rw [hEx] at hAcc
      · simpa only [List.getD_eq_getElem?_getD, at₀, at₁, Bool.false_eq_true, ↓reduceIte] using hAcc
      · simpa only [List.getD_eq_getElem?_getD, at₀, at₁, ↓reduceIte] using hAcc
    · have ha := tailAgree.access slot
      simp only [preLen, preApp] at ha
      exact ha mem

/-- `SysAgree` steps past a byte-slice parameter. -/
private theorem params_agree_slice {width : Width} {c : SysParamStepCtx width} {ex : Bool}
    (inp : SysParamStepIn c) (hTy : c.ty = .slice ex (.scalar .u8)) :
    SysAgree width c.mem c.pre c.words (c.ty :: c.tys) (c.cls :: c.classes)
      (c.passed :: c.passedRest) (c.here :: c.later) := by
  have clsOk := inp.clsOk
  have holdsHere := inp.holdsHere
  have viewHere := inp.viewHere
  have hereOk := inp.hereOk
  have tailAgree := inp.tailAgree
  rw [hTy] at clsOk holdsHere viewHere hereOk ⊢
  simp only [ParamClass.ofTy, Ty.holdsRef, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at clsOk
  rw [← clsOk] at holdsHere viewHere tailAgree ⊢
  cases hw : c.words with
  | nil =>
    rw [hw] at holdsHere
    cases hVal : c.val <;> rw [hVal] at holdsHere <;>
      simp [ArgHolds, ParamClass.wordCount] at holdsHere
  | cons addr rest₁ =>
    cases rest₁ with
    | nil =>
      rw [hw] at holdsHere
      cases hVal : c.val <;> rw [hVal] at holdsHere <;>
        simp [ArgHolds, ParamClass.wordCount] at holdsHere
    | cons len ws' =>
      rw [hw] at viewHere tailAgree
      simp only [ParamClass.wordCount, List.take_succ_cons, List.take_zero, List.drop_succ_cons,
        List.drop_zero] at viewHere tailAgree
      obtain ⟨elems, bytes, dec⟩ := params_agree_slice_decode viewHere hereOk
      have hLen := dec.lenEq
      subst hLen
      exact params_agree_slice_core (s := ⟨c, ex, addr, ws', elems, bytes⟩) dec tailAgree

/-- Context for the empty-parameter base case of `params_agree`. This is data. -/
private structure SysNilCtx (width : Width) where
  /-- Core path-to-home map -/
  homeOf : Path → Option PathHome
  /-- Flat memory -/
  mem : Memory
  /-- starting parameter index -/
  index : Nat
  /-- parameter classes -/
  classes : List ParamClass
  /-- Core argument values -/
  vals : List Val
  /-- Core passed values -/
  passed : List Val
  /-- remaining argument words -/
  words : List Nat
  /-- extern parameter views -/
  externs : List ExternParam
  /-- prefix words already seen -/
  pre : List Nat

/-- Base case of `params_agree` when no parameters remain. -/
private theorem params_agree_nil {width : Width} {n : SysNilCtx width}
    (h : SysParams width n.homeOf n.mem n.index [] n.classes n.vals n.passed n.words n.externs) :
    SysAgree width n.mem n.pre n.words [] n.classes n.passed n.externs := by
  have classesOk := h.classesOk
  have holds := h.holds
  have extern := h.extern
  have hCls : n.classes = [] := by simpa [paramClasses] using classesOk.symm
  rw [hCls] at holds ⊢
  cases hVals : n.vals with
  | cons _ _ =>
    rw [hVals] at holds
    cases holds
  | nil =>
    cases hPassed : n.passed with
    | cons _ _ =>
      rw [hPassed] at extern
      cases extern
    | nil =>
      rw [hVals] at holds
      rw [hPassed] at extern
      have hWords : n.words = [] := holds
      have hExt : n.externs = [] := (Option.some.inj extern).symm
      rw [hWords, hExt]
      exact
        ⟨fun _ _ => rfl, rfl, rfl, by simp [sliceSlots], fun _ _ _ hFin _ _ => by
          cases hFin
          rfl⟩

/-- System call parameters satisfy `SysAgree` by induction, mapping scalar words into the event
and dropping slice addresses while preserving their byte spans in memory. -/
private theorem params_agree {width : Width} {homeOf : Path → Option PathHome} {mem : Memory} :
    ∀ {index : Nat} {tys : List Ty} {classes : List ParamClass} {vals passed : List Val}
      {ws : List Nat} {ps : List ExternParam} (pre : List Nat),
      SysParams width homeOf mem index tys classes vals passed ws ps →
        SysAgree width mem pre ws tys classes passed ps
  | index, [], classes, vals, passed, ws, ps, pre, h =>
    params_agree_nil (n := ⟨homeOf, mem, index, classes, vals, passed, ws, ps, pre⟩) h
  | index, ty :: tys, classes, vals, passed, ws, ps, pre, h => by
    have classesOk := h.classesOk
    have holds := h.holds
    have view := h.view
    have form := h.form
    have extern := h.extern
    obtain ⟨cls, classesRest, pc⟩ := paramClasses_cons_view classesOk
    have hClsEq := pc.classesEq
    have clsOk := pc.headOk
    have restOk := pc.tailOk
    subst hClsEq
    cases vals with
    | nil => simp [ArgsHold] at holds
    | cons v vals =>
      cases passed with
      | nil => simp [externParams] at extern
      | cons p passed =>
        obtain ⟨holdsHere, holdsRest⟩ := holds
        simp only [argsView, Bool.and_eq_true] at view
        simp only [externParams] at extern
        split at extern <;> cases extern
        rename_i here later hereOk laterOk
        have tailAgree :=
          params_agree (pre ++ ws.take cls.wordCount)
            ⟨restOk, holdsRest, view.2, fun t mem => form t (.tail _ mem), laterOk⟩
        have tyForm := form ty (List.mem_cons_self ..)
        cases ty with
        | scalar
          s =>
          have stepIn :
            SysParamStepIn
              ⟨homeOf, mem, index, .scalar s, tys, cls, classesRest, v, p, passed, ws, here, later,
                pre⟩ :=
            ⟨clsOk, holdsHere, view.1, hereOk, tailAgree⟩
          by_cases small : s.bytes width ≤ width.bytes
          · exact params_agree_scalar_narrow stepIn rfl small
          · exact params_agree_scalar_wide stepIn rfl small
        | slice ex elem =>
          cases elem with
          | scalar s =>
            cases s with
            | u8 =>
              have stepIn :
                SysParamStepIn
                  ⟨homeOf, mem, index, .slice ex (.scalar .u8), tys, cls, classesRest, v, p, passed,
                    ws, here, later, pre⟩ :=
                ⟨clsOk, holdsHere, view.1, hereOk, tailAgree⟩
              exact params_agree_slice stepIn rfl
            | _ => simp at tyForm
          | _ => simp at tyForm
        | _ => simp at tyForm

/-! ## The system call -/

/-- Writing at most `count` bytes at the start of a run of `count` bytes leaves them followed by
the run's old bytes after them. -/
public theorem readBytes_writeBytes_prefix (mem : Memory) (addr count : Nat) (data : List UInt8)
    (le : data.length ≤ count) :
    (mem.writeBytes addr data).readBytes addr count =
      data ++ (mem.readBytes addr count).drop data.length := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le le
  rw [readBytes_add, readBytes_add, readBytes_writeBytes_self,
    readBytes_writeBytes_apart _ _ (by omega)]
  simp [readBytes_length]

/-- What a system call of `number` is given, with the argument words `ws`, memory `mem` and
events `world`: the words represent the passed values and are the lowered code's, Core's call of
the system call answers with `r`, the number fits in a word, and Core's words are the target's
64-bit ones. Proof-only evidence. -/
public structure SyscallInput {width : Width} (run : Run width) (number : Nat) (sig : Sig)
    (conv : Convention) (passed : List Val) (ws : List Nat) (mem : Memory) (world : World)
    (r : CallResult) : Prop where
  /-- the words represent the passed values -/
  input : CallInput run sig conv passed ws mem
  /-- the words are the lowered code's -/
  holds : ∃ homeOf vals, ArgsHold width homeOf false conv.params sig.params vals ws
  /-- Core's call answers -/
  core : run.core.call (.syscall number) sig passed world = some r
  /-- the number fits in a word -/
  fits : number < 2 ^ width.bits
  /-- Core's words are the target's -/
  coreWidth : run.core.width = width
  /-- the result fits in at most one word -/
  short : conv.resultWords ≤ 1

/-- Query for classifying the result of a system call. This is data. -/
public structure SyscallResultQuery (width : Width) where
  /-- calling convention of the syscall -/
  conv : Convention
  /-- Core evaluation context -/
  core : Ctx
  /-- syscall number -/
  number : Nat
  /-- syscall signature -/
  sig : Sig
  /-- passed argument values -/
  passed : List Val
  /-- event world before the syscall -/
  world : World
  /-- Core call result -/
  result : CallResult

/-- Facts about a scalar system call result fitting in one target word. This is proof-only
evidence. -/
public structure SyscallScalarResult (width : Width) (sig : Sig) (conv : Convention) (s : Scalar) :
    Prop where
  /-- result type is `.scalar s` -/
  tyEq : sig.result = .scalar s
  /-- result convention is one word of `s.bytes width` bytes -/
  resEq : conv.result = .words 1 (s.bytes width)
  /-- scalar fits in one target word -/
  small : s.bytes width ≤ width.bytes

/-- Classification of a system call's signature form and result convention. This is proof-only
evidence. -/
public structure SyscallResultOut (width : Width) (sig : Sig) (conv : Convention) : Prop where
  /-- signature satisfies `Sig.syscallForm` -/
  form : sig.syscallForm = true
  /-- result is either `()` with no word or a single-word scalar -/
  shape : (conv.result = .none ∧ sig.result = .unit) ∨ ∃ s, SyscallScalarResult width sig conv s

/-- A system call that Core's call answers has the form `Sig.syscallForm` asks for, so its
result is `()`, which crosses the call in no word, or a scalar, which crosses it in one. -/
public theorem syscall_result {width : Width} {q : SyscallResultQuery width}
    (short : q.conv.resultWords ≤ 1)
    (answer : q.core.call (.syscall q.number) q.sig q.passed q.world = some q.result)
    (convOk : Convention.ofSig width q.sig = .ok q.conv) : SyscallResultOut width q.sig q.conv := by
  have form : q.sig.syscallForm = true := by
    simp only [Ctx.call, Ctx.callExtern, Bool.false_or] at answer
    split at answer <;>
      first
      | assumption
      | cases answer
  refine ⟨form, ?_⟩
  obtain ⟨-, resOk⟩ := ofSig_parts convOk
  simp only [Sig.syscallForm, Bool.and_eq_true] at form
  cases hty : q.sig.result with
  | unit =>
    simp only [hty, ResultClass.ofTy, Lower.Ty.holdsRef, Bool.false_eq_true, ↓reduceIte,
      Except.ok.injEq] at resOk
    exact .inl ⟨resOk.symm, rfl⟩
  | scalar s =>
    obtain ⟨bytes8, pos, small8⟩ := Scalar.bytes_le width s
    by_cases small : s.bytes width ≤ width.bytes
    · simp only [hty, ResultClass.ofTy, Lower.Ty.holdsRef, Ty.size, Ty.shape, small,
        Nat.pos_iff_ne_zero.1 pos, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at resOk
      exact .inr ⟨s, hty, resOk.symm, small⟩
    · have le2 : s.bytes width ≤ 2 * width.bytes := by omega
      simp only [hty, ResultClass.ofTy, Lower.Ty.holdsRef, Ty.size, Ty.shape, small, le2,
        Nat.pos_iff_ne_zero.1 pos, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at resOk
      simp only [Convention.resultWords, ← resOk, ResultClass.wordCount] at short
      omega
  | _ => simp [hty] at form

/-- Query for locating the slice slot corresponding to a syscall buffer descriptor. This is
data. -/
private structure BufferAtQuery where
  /-- list of syscall buffer descriptors -/
  bufs : List Buffer
  /-- list of slice slot entries -/
  slots : List (Nat × Bool)
  /-- call argument words -/
  words : List Nat
  /-- predicate selecting shared or exclusive slice slots -/
  pred : Nat × Bool → Bool
  /-- buffer descriptor to locate -/
  buf : Buffer

/-- Matching slice slot witness for `buffer_at`. This is proof-only evidence. -/
private structure BufferAtOut (q : BufferAtQuery) (slot : Nat × Bool) : Prop where
  /-- `slot` belongs to `q.slots` -/
  mem : slot ∈ q.slots
  /-- `slot` satisfies `q.pred` -/
  predOk : q.pred slot = true
  /-- address argument index matches `q.buf.addrArg` -/
  addrEq : slot.1 = q.buf.addrArg
  /-- length word matches `q.buf.len` -/
  lenEq : q.words.getD (slot.1 + 1) 0 = q.buf.len

/-- A buffer in a list whose `(addrArg, len)` pairs match filtered slice slots corresponds to a
matching slice slot entry. -/
private theorem buffer_at {q : BufferAtQuery}
    (eq :
      q.bufs.map (fun b => (b.addrArg, b.len)) =
        (q.slots.filter q.pred).map fun s => (s.1, q.words.getD (s.1 + 1) 0))
    (mem : q.buf ∈ q.bufs) : ∃ slot, BufferAtOut q slot := by
  have m := List.mem_map_of_mem (f := fun b => (b.addrArg, b.len)) mem
  rw [eq] at m
  obtain ⟨s, hs, h⟩ := List.mem_map.1 m
  obtain ⟨hs, hf⟩ := List.mem_filter.1 hs
  exact ⟨s, hs, hf, congrArg Prod.fst h, congrArg Prod.snd h⟩

/-- Context for `syscall_perform`. This is data. -/
public structure SyscallPerformCtx (width : Width) where
  /-- run parameters -/
  run : Run width
  /-- syscall number -/
  number : Nat
  /-- syscall signature -/
  sig : Sig
  /-- call argument atoms -/
  args : List Atom
  /-- calling convention -/
  conv : Convention
  /-- passed Core values -/
  passed : List Val
  /-- argument words -/
  words : List Nat
  /-- Flat memory before the syscall -/
  mem : Memory
  /-- event world before the syscall -/
  world : World
  /-- Core call result -/
  result : CallResult

/-- Postcondition of `syscall_perform`. This is proof-only evidence. -/
public structure SyscallPerformOut {width : Width} (c : SyscallPerformCtx width)
    (raw out : CallOutcome width.bits) : Prop where
  /-- Flat syscall model returns `raw` -/
  performed :
    c.run.flat.syscalls.perform c.run.flat.oracle c.world c.mem
        (BitVec.ofNat width.bits c.number :: c.words.map (BitVec.ofNat width.bits)) =
      some raw
  /-- raw syscall returns one result word -/
  resultsLen : raw.results.length = 1
  /-- raw and cut outcomes answer Core's call -/
  answers : Answers c.run c.sig c.conv c.passed c.words c.mem c.result raw out

/-- Context for verifying syscall buffer address sets and accessibility. This is data. -/
private structure SyscallBufCtx where
  /-- target syscall buffers -/
  bufs : SyscallBuffers
  /-- slice slots of the syscall signature -/
  slots : List (Nat × Bool)
  /-- argument words -/
  words : List Nat
  /-- memory before the syscall -/
  mem : Memory

/-- Hypotheses for `syscall_buffers_accessible`. This is proof-only evidence. -/
private structure SyscallBufIn (b : SyscallBufCtx) : Prop where
  /-- input buffers match shared slice slots -/
  inputsEq :
    b.bufs.inputs.map (fun buf => (buf.addrArg, buf.len)) =
      (b.slots.filter (!·.2)).map fun s => (s.1, b.words.getD (s.1 + 1) 0)
  /-- output buffer matches exclusive slice slots -/
  outputEq :
    b.bufs.output.toList.map (fun buf => (buf.addrArg, buf.len)) =
      (b.slots.filter (·.2)).map fun s => (s.1, b.words.getD (s.1 + 1) 0)
  /-- there are no extra write buffers -/
  noMore : b.bufs.outputs = []
  /-- shared slices are readable and exclusive slices are writable -/
  access :
    ∀ s ∈ b.slots,
      (if s.2 then b.mem.writable else b.mem.readable) (b.words.getD s.1 0)
          (b.words.getD (s.1 + 1) 0) =
        true

/-- Syscall buffer descriptors address exactly the slice slots and are accessible in `b.mem`. -/
private theorem syscall_buffers_accessible {b : SyscallBufCtx} (inp : SyscallBufIn b) :
    (∀ x, x ∈ b.bufs.addrArgs ↔ x ∈ b.slots.map Prod.fst) ∧
      b.bufs.accessible b.words b.mem = true := by
  have addrs : ∀ x, x ∈ b.bufs.addrArgs ↔ x ∈ b.slots.map Prod.fst := fun x => by
    have e₁ := congrArg (List.map Prod.fst) inp.inputsEq
    have e₂ := congrArg (List.map Prod.fst) inp.outputEq
    simp only [List.map_map, Function.comp_def] at e₁ e₂
    simp only [SyscallBuffers.addrArgs, SyscallBuffers.writes, inp.noMore, List.append_nil,
      List.mem_append, e₁, e₂, List.mem_map, List.mem_filter]
    exact
      ⟨by rintro (⟨a, ⟨ha, -⟩, rfl⟩ | ⟨a, ⟨ha, -⟩, rfl⟩) <;> exact ⟨a, ha, rfl⟩, fun ⟨a, ha, h⟩ =>
        if h2 : a.2 then .inr ⟨a, ⟨ha, h2⟩, h⟩ else .inl ⟨a, ⟨ha, by simp [h2]⟩, h⟩⟩
  refine ⟨addrs, ?_⟩
  simp only [SyscallBuffers.accessible, SyscallBuffers.writes, inp.noMore, List.append_nil,
    Bool.and_eq_true, List.all_eq_true]
  refine ⟨fun buf h => ?_, fun buf h => ?_⟩
  · obtain ⟨s, bo⟩ := buffer_at (q := ⟨b.bufs.inputs, b.slots, b.words, (!·.2), buf⟩) inp.inputsEq h
    have hEx : s.2 = false := by simpa using bo.predOk
    have hAddr : s.1 = buf.addrArg := bo.addrEq
    have hLen : b.words.getD (s.1 + 1) 0 = buf.len := bo.lenEq
    simpa only [Buffer.addr, hEx, ← hAddr, ← hLen, Bool.false_eq_true, ↓reduceIte] using
      inp.access s bo.mem
  · obtain ⟨s, bo⟩ :=
      buffer_at (q := ⟨b.bufs.output.toList, b.slots, b.words, (·.2), buf⟩) inp.outputEq
        (by simpa [SyscallBuffers.writes, inp.noMore] using h)
    have hEx : s.2 = true := bo.predOk
    have hAddr : s.1 = buf.addrArg := bo.addrEq
    have hLen : b.words.getD (s.1 + 1) 0 = buf.len := bo.lenEq
    simpa only [Buffer.addr, hEx, ← hAddr, ← hLen, ite_true] using inp.access s bo.mem

/-- Context for checking `resultRepresents` on a cut syscall result word. This is data. -/
private structure SyscallResultRepCtx (width : Width) where
  /-- syscall signature -/
  sig : Sig
  /-- result convention -/
  resClass : ResultClass
  /-- Core result value -/
  result : Val
  /-- argument words -/
  words : List Nat
  /-- raw integer returned by the syscall oracle -/
  answerWord : Nat
  /-- Flat memory after the syscall -/
  memAfter : Memory

/-- Cutting the syscall oracle's result word represents the Core result value. -/
private theorem syscall_result_represents {width : Width} {r : SyscallResultRepCtx width}
    (shape :
      (r.resClass = .none ∧ r.sig.result = .unit) ∨
        ∃ s, SyscallScalarResult width r.sig ⟨[], r.resClass⟩ s)
    (encR :
      r.sig.result.encode width r.result =
        some (Memory.natBytes r.answerWord (r.sig.result.size width))) :
    resultRepresents width r.resClass r.sig.result r.result r.words
        (((cutResults width r.sig [BitVec.ofNat width.bits r.answerWord]).take
              r.resClass.wordCount).map
          (·.toNat))
        r.memAfter =
      true := by
  rcases shape with ⟨hRes, hty⟩ | ⟨s, sr⟩
  · rw [hty] at encR ⊢
    rw [hRes]
    simp [resultRepresents, encR, ResultClass.wordCount, Ty.size, Ty.shape, Memory.natBytes]
  · have hty : r.sig.result = .scalar s := sr.tyEq
    have hRes : r.resClass = .words 1 (s.bytes width) := sr.resEq
    have small : s.bytes width ≤ width.bytes := sr.small
    rw [hty] at encR ⊢
    rw [hRes]
    by_cases w32 : width.bits = 64 ∧ (s = .i32 ∨ s = .u32)
    · have hw64 : width = .w64 := by
        cases width
        simp only [Width.w64]
        congr 1
        exact w32.1
      subst hw64
      have sBytes : Scalar.bytes .w64 s = 4 := by
        rcases w32.2 with rfl | rfl <;> simp [Scalar.bytes]
      have wb8 : Width.w64.bytes = 8 := rfl
      have w64bits : Width.w64.bits = 64 := rfl
      have lt64 : Scalar.word .w64 .i32 (r.answerWord % 2 ^ 32) < 2 ^ 64 := by
        simp only [Scalar.word, w64bits]
        split <;> omega
      simp [resultRepresents, encR, ResultClass.wordCount, resultWordsFor, cutResults, Ty.size,
        Ty.shape, hty, w32, wb8, sBytes, Layout.bytesToNat_natBytes,
        show (256 : Nat) ^ 4 = 2 ^ 32 by decide, Nat.mod_mod_of_dvd _ (by decide : 2 ^ 32 ∣ 2 ^ 64),
        Nat.mod_eq_of_lt lt64]
    · have pow : (256 : Nat) ^ s.bytes width = 2 ^ (8 * s.bytes width) := by
        rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul]
      have leBits : 8 * s.bytes width ≤ width.bits := by
        cases width.valid with
        | inl h =>
          simp [Width.bytes, h] at small ⊢
          omega
        | inr h =>
          simp [Width.bytes, h] at small ⊢
          omega
      have lt : r.answerWord % 2 ^ (8 * s.bytes width) < 2 ^ width.bits :=
        Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.pow_pos (by decide)))
          (Nat.pow_le_pow_right (by decide) leBits)
      have lenLe : (Memory.natBytes r.answerWord (s.bytes width)).length ≤ width.bytes := by
        rw [Memory.natBytes_length]
        exact small
      simp [resultRepresents, encR, ResultClass.wordCount, resultWordsFor, resultWords, cutResults,
        Ty.size, Ty.shape, Layout.window, hty, small, w32, List.take_of_length_le lenLe,
        Layout.bytesToNat_natBytes, pow, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 leBits),
        Nat.mod_eq_of_lt lt]

/-- Context for checking `finalsRepresent` and `untouched` after writing the syscall output
buffer. This is data. -/
private structure SyscallWriteCtx (width : Width) where
  /-- syscall buffers descriptor -/
  bufs : SyscallBuffers
  /-- syscall signature -/
  sig : Sig
  /-- parameter classes -/
  params : List ParamClass
  /-- passed values -/
  passed : List Val
  /-- argument words -/
  words : List Nat
  /-- Core extern parameter views -/
  externs : List ExternParam
  /-- memory before the syscall -/
  mem : Memory
  /-- output bytes from the syscall oracle -/
  bytesOut : List UInt8
  /-- Core extern finals -/
  written : ExternFinals

/-- Memory after writing the optional syscall output buffer. -/
private def SyscallWriteCtx.memAfter {width : Width} (w : SyscallWriteCtx width) : Memory :=
  match w.bufs.output with
  | none => w.mem
  | some buf => w.mem.writeBytes (buf.addr w.words) (w.bytesOut.take buf.len)

/-- Hypotheses for `syscall_write_ok`. This is proof-only evidence. -/
private structure SyscallWriteIn {width : Width} (w : SyscallWriteCtx width) : Prop where
  /-- parameter agreement from `params_agree` -/
  agree : SysAgree width w.mem [] w.words w.sig.params w.params w.passed w.externs
  /-- output buffer matches exclusive slice slots -/
  outputEq :
    w.bufs.output.toList.map (fun buf => (buf.addrArg, buf.len)) =
      ((sliceSlots 0 w.sig.params w.params).filter (·.2)).map fun s =>
        (s.1, w.words.getD (s.1 + 1) 0)
  /-- Core `externFinals` produced `w.written` -/
  finalsOk : externFinals width w.externs w.bytesOut = some w.written

/-- Writing the optional syscall output buffer satisfies `finalsRepresent` and preserves all bytes
outside exclusive argument spans. -/
private theorem syscall_write_ok {width : Width} {w : SyscallWriteCtx width} {free : Nat → Bool}
    (inp : SyscallWriteIn w) :
    finalsRepresent width w.memAfter w.sig.params
          (argsView width w.mem w.params w.sig.params w.passed w.words).spans w.written.finals =
        true ∧
      Untouched free (argsView width w.mem w.params w.sig.params w.passed w.words).spans w.mem
        w.memAfter := by
  have spans := inp.agree.spans
  simp only [List.nil_append, List.length_nil] at spans
  refine ⟨?_, ?_, fun a _ apart => ?_⟩
  · have fin := inp.agree.finals w.bytesOut w.written w.memAfter inp.finalsOk
    simp only [List.nil_append, List.length_nil] at fin
    rw [spans]
    refine
      fin
        (by
          rw [← List.length_map (f := fun s => (s.1, w.words.getD (s.1 + 1) 0)), ← inp.outputEq]
          cases w.bufs.output <;> simp)
        fun s hs ex => ?_
    have hBufOut :
      ∃ buf, w.bufs.output = some buf ∧ s.1 = buf.addrArg ∧ w.words.getD (s.1 + 1) 0 = buf.len := by
      have m :=
        List.mem_map_of_mem (f := fun s => (s.1, w.words.getD (s.1 + 1) 0))
          (List.mem_filter.2 ⟨hs, ex⟩)
      rw [← inp.outputEq] at m
      cases ho : w.bufs.output <;> simp [ho] at m
      exact ⟨_, rfl, m.1, m.2⟩
    obtain ⟨buf, ho, hBufPos⟩ := hBufOut
    simp only [SyscallWriteCtx.memAfter, ho, Buffer.addr, ← hBufPos.1, hBufPos.2, readBytes_length]
    have hTakeLen : (w.bytesOut.take buf.len).length ≤ buf.len := by
      simp only [List.length_take]
      omega
    exact
      readBytes_writeBytes_prefix w.mem (w.words.getD s.1 0) buf.len (w.bytesOut.take buf.len)
        hTakeLen
  · cases ho : w.bufs.output with
    | none => simp [SyscallWriteCtx.memAfter, ho]
    | some buf => simp [SyscallWriteCtx.memAfter, ho, Memory.writeBytes]
  · cases ho : w.bufs.output with
    | none => simp [SyscallWriteCtx.memAfter, ho]
    | some
      buf =>
      obtain ⟨s, bo⟩ :=
        buffer_at (q :=
          ⟨w.bufs.output.toList, sliceSlots 0 w.sig.params w.params, w.words, (·.2), buf⟩)
          inp.outputEq (by simp [ho])
      have ha : s.1 = buf.addrArg := bo.addrEq
      have hl : w.words.getD (s.1 + 1) 0 = buf.len := bo.lenEq
      rw [ha] at hl
      have hApart :=
        apart _
          (by
            rw [spans]
            exact List.mem_map_of_mem bo.mem)
          (by simpa using bo.predOk)
      simp only [Span.contains, ha, hl, Bool.and_eq_false_iff, decide_eq_false_iff_not, Nat.not_le,
        Nat.not_lt] at hApart
      simp only [SyscallWriteCtx.memAfter, ho, Memory.writeBytes, Buffer.addr, List.length_take]
      split <;>
        first
        | rfl
        | omega

/-- Decoded Core system call execution parts used by `syscall_perform`. This is data. -/
private structure SyscallCoreParts (width : Width) where
  /-- extern parameter views -/
  externs : List ExternParam
  /-- oracle answer and updated world -/
  out : ExternOutcome
  /-- decoded extern finals -/
  written : ExternFinals
  /-- decoded Core return value -/
  result : Val

/-- Proof obligations linking `SyscallCoreParts` to a Core system call. This is proof-only
evidence. -/
private structure SyscallCoreDecoded {width : Width} (c : SyscallPerformCtx width)
    (d : SyscallCoreParts width) : Prop where
  /-- parameter types satisfy syscall form -/
  paramForm :
    ∀ ty ∈ c.sig.params,
      (match ty with
        | .scalar _ => true
        | .slice _ (.scalar .u8) => true
        | _ => false) =
        true
  /-- `externParams` produces `d.externs` -/
  externsOk : externParams width c.sig.params c.passed = some d.externs
  /-- oracle call yields `d.out` -/
  oracleOut :
    World.callExtern c.run.core.oracle c.world
        ⟨.syscall c.number, d.externs.flatMap (·.words),
          d.externs.flatMap fun p => if p.exclusive then [] else p.bytes⟩ =
      d.out
  /-- `externFinals` produces `d.written` -/
  finalsOk : externFinals width d.externs d.out.answer.bytesOut = some d.written
  /-- `c.result` matches `d.result`, `d.written.finals`, and `d.out.world` -/
  resEq : c.result = ⟨d.result, d.written.finals, d.out.world⟩
  /-- `c.conv.result` shape is unit or single-word scalar -/
  resultCls :
    (c.conv.result = .none ∧ c.sig.result = .unit) ∨ ∃ s, SyscallScalarResult width c.sig c.conv s
  /-- `d.result` encodes to the answer's result word bytes -/
  encR :
    c.sig.result.encode width d.result =
      some (Memory.natBytes d.out.answer.result (c.sig.result.size width))
  /-- `callView` spans equal `argsView` spans -/
  spansEq :
    (callView width c.sig c.conv c.passed c.words c.mem).spans =
      (argsView width c.mem c.conv.params c.sig.params c.passed c.words).spans
  /-- argument word count matches `c.conv.argWords` -/
  lenOk : c.words.length = c.conv.argWords
  /-- argument words represent `c.passed` -/
  argsRep : (argsView width c.mem c.conv.params c.sig.params c.passed c.words).represents = true

/-- A Core system call evaluation and its `callView` preconditions unpack into
`SyscallCoreDecoded`. -/
private theorem syscall_perform_decode {width : Width} {c : SyscallPerformCtx width}
    (call : SyscallInput c.run c.number c.sig c.conv c.passed c.words c.mem c.world c.result) :
    ∃ d : SyscallCoreParts width, SyscallCoreDecoded c d := by
  have convOk := call.input.convOk
  have view := call.input.view
  have core := call.core
  have resOut :=
    syscall_result (q := ⟨c.conv, c.run.core, c.number, c.sig, c.passed, c.world, c.result⟩)
      call.short core convOk
  have resultCls := resOut.shape
  simp only [Ctx.call, Ctx.callExtern, call.coreWidth, Bool.false_or] at core
  split at core <;> try cases core
  rename_i form
  split at core <;> try cases core
  rename_i ps hps
  simp only [Bool.not_false, Bool.and_true] at core
  generalize hout :
    World.callExtern c.run.core.oracle c.world
      ⟨.syscall c.number, ps.flatMap (·.words),
        ps.flatMap fun p => if p.exclusive then [] else p.bytes⟩ =
    out at core
  split at core <;> try cases core
  rename_i written hwr
  split at core
  case h_2 => cases core
  rename_i result hres
  have hResEq : c.result = ⟨result, written.finals, out.world⟩ := (Option.some.inj core).symm
  simp only [Sig.syscallForm, Bool.and_eq_true, List.all_eq_true] at form
  have ⟨wordsEq, hiddenNone⟩ :
    paramWords c.conv c.words = c.words ∧ hiddenSpan c.conv c.words = none := by
    rcases resultCls with ⟨hRes, -⟩ | ⟨s, sr⟩
    · have hR : c.conv.result = .none := hRes
      simp [paramWords, hiddenSpan, hR]
    · have hR : c.conv.result = .words 1 (s.bytes width) := sr.resEq
      simp [paramWords, hiddenSpan, hR]
  have spansEq :
    (callView width c.sig c.conv c.passed c.words c.mem).spans =
      (argsView width c.mem c.conv.params c.sig.params c.passed c.words).spans := by
    simp [callView, wordsEq, hiddenNone]
  simp only [callView, wordsEq, hiddenNone, Option.toList_none, List.append_nil, Bool.and_eq_true,
    beq_iff_eq] at view
  have lenOk : c.words.length = c.conv.argWords := by grind
  have argsRep :
    (argsView width c.mem c.conv.params c.sig.params c.passed c.words).represents = true := by grind
  have encR :
    c.sig.result.encode width result =
      some (Memory.natBytes out.answer.result (c.sig.result.size width)) := by
    simp only [externResult] at hres
    rcases resultCls with ⟨-, hty⟩ | ⟨s, sr⟩
    · rw [hty] at hres ⊢
      simp only [Ty.size, Ty.shape] at hres ⊢
      exact ofBytes_encode (by simpa using hres)
    · have hty : c.sig.result = .scalar s := sr.tyEq
      have small : s.bytes width ≤ width.bytes := sr.small
      rw [hty] at hres ⊢
      have le2 : s.bytes width ≤ 2 * width.bytes := by omega
      exact ofBytes_encode (by simpa [Ty.size, Ty.shape, le2] using hres)
  exact
    ⟨⟨ps, out, written, result⟩, form.1, hps, hout, hwr, hResEq, resultCls, encR, spansEq, lenOk,
      argsRep⟩

/-- The target's model of a system call answers it as Core's call does, when the model agrees
with Core's view of the call and both answer from Core's oracle. The proof unfolds both calls,
finds by `params_agree` that they make the same event, and lays the answer's bytes over the
exclusive slice; the result word, cut to the result's bytes, is Core's result. -/
public theorem syscall_perform {width : Width} {c : SyscallPerformCtx width}
    (callees : Callees c.run (.call (.syscall c.number) c.sig c.args))
    (call : SyscallInput c.run c.number c.sig c.conv c.passed c.words c.mem c.world c.result) :
    ∃ raw out, SyscallPerformOut c raw out := by
  obtain ⟨d, dec⟩ := syscall_perform_decode call
  obtain ⟨homeOf, vals, holds⟩ := call.holds
  obtain ⟨paramsOk, -⟩ := ofSig_parts call.input.convOk
  have agree :=
    params_agree (pre := []) ⟨paramsOk, holds, dec.argsRep, dec.paramForm, dec.externsOk⟩
  have agrees :=
    callees.syscalls c.number c.sig (by simp [syscallSites]) c.conv call.input.convOk c.words
  obtain ⟨inputsEq, outputEq, noMore⟩ := agrees dec.lenOk
  have access := agree.access
  simp only [List.nil_append, List.length_nil] at access
  obtain ⟨addrs, accessible⟩ :=
    syscall_buffers_accessible (b :=
      ⟨c.run.flat.syscalls.buffers c.number c.words, sliceSlots 0 c.sig.params c.conv.params,
        c.words, c.mem⟩)
      ⟨inputsEq, outputEq, noMore, access⟩
  let wCtx : SyscallWriteCtx width :=
    ⟨c.run.flat.syscalls.buffers c.number c.words, c.sig, c.conv.params, c.passed, c.words,
      d.externs, c.mem, d.out.answer.bytesOut, d.written⟩
  have bytesIn :
    (c.run.flat.syscalls.buffers c.number c.words).inputs.flatMap
        (fun buf => c.mem.readBytes (buf.addr c.words) buf.len) =
      d.externs.flatMap fun p => if p.exclusive then [] else p.bytes := by
    have sh := agree.bytesIn
    simp only [List.nil_append, List.length_nil] at sh
    rw [← sh]
    simpa only [List.flatMap_map, Buffer.addr] using
      congrArg (List.flatMap fun p => c.mem.readBytes (c.words.getD p.1 0) p.2) inputsEq
  have events :
    keepWords (c.run.flat.syscalls.buffers c.number c.words).addrArgs 0 c.words =
      d.externs.flatMap (·.words) :=
    agree.events _ fun x _ => by simpa only [List.length_nil] using addrs x
  obtain ⟨hFinals, hUntouched⟩ :=
    syscall_write_ok (w := wCtx) (free := calleeFree c.run) ⟨agree, outputEq, dec.finalsOk⟩
  have hResRep :=
    syscall_result_represents (r :=
      ⟨c.sig, c.conv.result, d.result, c.words, d.out.answer.result, wCtx.memAfter⟩)
      (dec.resultCls.imp id fun ⟨s, sr⟩ => ⟨s, sr.tyEq, sr.resEq, sr.small⟩) dec.encR
  have hRead :
    c.run.flat.syscalls.perform c.run.flat.oracle c.world c.mem
        (BitVec.ofNat width.bits c.number :: c.words.map (BitVec.ofNat width.bits)) =
      some ⟨[BitVec.ofNat width.bits d.out.answer.result], wCtx.memAfter, d.out.world⟩ := by
    simp [SyscallSpec.perform,
      show (c.words.map (BitVec.ofNat width.bits)).map BitVec.toNat = c.words from
          List.ext_getElem (by simp) fun _ _ _ => by
            simp [Nat.mod_eq_of_lt (call.input.bounded _ (List.getElem_mem _))],
      show (BitVec.ofNat width.bits c.number).toNat = c.number by simp [Nat.mod_eq_of_lt call.fits],
      accessible, events, bytesIn, callees.oracle, dec.oracleOut, wCtx, SyscallWriteCtx.memAfter]
    rfl
  exact
    ⟨_,
      ⟨(cutResults width c.sig [BitVec.ofNat width.bits d.out.answer.result]).take
          c.conv.result.wordCount,
        wCtx.memAfter, d.out.world⟩,
      hRead, rfl,
      ⟨by
        rw [dec.resEq]
        exact ⟨rfl, hResRep, by rwa [dec.spansEq], by rwa [dec.spansEq]⟩, rfl, rfl,
        (cutTo_cutResults c.sig _).take _⟩⟩

end Millipede.Lower.Sim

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
  · obtain ⟨hBits, hK, hResTy⟩ := h32
    have hw64 : width = .w64 := by
      cases width
      subst hBits
      rfl
    subst hw64
    have sz4 : sig.result.size .w64 = 4 := by
      rcases hResTy with h | h <;> simp [h, Ty.size, Ty.shape, Scalar.bytes]
    have lt32 : x.toNat % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
    rw [show 8 * min Width.w64.bytes (sig.result.size .w64 - Width.w64.bytes * k) = 32 by
        simp [sz4, hK, show Width.w64.bytes = 8 from rfl]]
    simp only [hK, hResTy, and_self, ↓reduceIte, BitVec.toNat_ofNat,
      show Width.w64.bits = 64 from rfl, Nat.mod_eq_of_lt (sext32_word_lt _ lt32),
      sext32_word_mod lt32]
  · simp only [h32, ↓reduceIte, BitVec.toNat_ofNat]
    have hBits := abi_width_bits width
    have leBits : 8 * min width.bytes (sig.result.size width - width.bytes * k) ≤ width.bits := by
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

/-- `keepWords` preserves a prefix of non-slice words whenever all dropped indices from `start`
onward lie at or past `start + head.length`. -/
private theorem keepWords_nonSlice {dropped : List Nat} :
    ∀ (head : List Nat) {start : Nat} {rest : List Nat},
      (∀ k < head.length, start + k ∉ dropped) →
        keepWords dropped start (head ++ rest) =
          head ++ keepWords dropped (start + head.length) rest
  | [], _, _, _ => by simp
  | w :: head, start, rest, hOut => by
    have h0 : start ∉ dropped := by simpa using hOut 0 (Nat.zero_lt_succ _)
    simp only [List.cons_append, keepWords, h0, ↓reduceIte, List.length_cons]
    rw [keepWords_nonSlice head fun k hk => by
        simpa [Nat.add_assoc, Nat.add_comm 1] using hOut (k + 1) (Nat.succ_lt_succ hk)]
    simp [Nat.add_assoc, Nat.add_comm 1]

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

/-- Event-word agreement for a parameter list's slice slots. -/
private def SysEventsOk (pre ws : List Nat) (tys : List Ty) (classes : List ParamClass)
    (ps : List ExternParam) : Prop :=
  ∀ dropped : List Nat,
    (∀ x, pre.length ≤ x → (x ∈ dropped ↔ x ∈ (sliceSlots pre.length tys classes).map Prod.fst)) →
      keepWords dropped pre.length ws = ps.flatMap (·.words)

/-- Memory holding the answer's bytes over the one exclusive slice represents `written.finals`. -/
private def SysFinalsOk (width : Width) (mem : Memory) (pre ws : List Nat) (tys : List Ty)
    (classes : List ParamClass) (ps : List ExternParam) : Prop :=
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

/-- What the parameters show to a system call whose argument words are `pre ++ ws`, `ws` being
theirs, with `slots` their slices as `sliceSlots` finds them: the event's words with the slices'
addresses dropped, the bytes of the shared slices, the spans, their access, and the final values
of the exclusive slices once the answer's bytes are laid over them. Proof-only evidence. -/
private structure SysAgree (width : Width) (mem : Memory) (pre ws : List Nat) (tys : List Ty)
    (classes : List ParamClass) (passed : List Val) (ps : List ExternParam) : Prop where
  /-- the event's words -/
  events : SysEventsOk pre ws tys classes ps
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
  finals : SysFinalsOk width mem pre ws tys classes ps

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

/-- Event-word agreement for any non-slice parameter whose `head` words match `scalarWords`. -/
private theorem scalar_step_events {width : Width} {c : SysParamStepCtx width} {b' : List UInt8}
    (inp : SysParamStepIn c) (hTy : ∃ s, c.ty = .scalar s)
    (hWords : scalarWords width b' = c.words.take c.cls.wordCount) :
    SysEventsOk c.pre c.words (c.ty :: c.tys) (c.cls :: c.classes)
      ({ words := scalarWords width b', passes := none, bytes := b', exclusive := false } ::
        c.later) := by
  intro dropped same
  obtain ⟨s, hs⟩ := hTy
  have hHeadLen : (c.words.take c.cls.wordCount).length = c.cls.wordCount := by
    have hv := inp.viewHere
    unfold paramView at hv
    split at hv <;>
      first
      | exact (congrArg List.length ‹_›).trans (by simp [‹c.cls = _›, ParamClass.wordCount])
      | cases hv
  have slots :
    sliceSlots c.pre.length (c.ty :: c.tys) (c.cls :: c.classes) =
      sliceSlots (c.pre.length + (c.words.take c.cls.wordCount).length) c.tys c.classes := by
    simp [hs, sliceSlots, hHeadLen]
  rw [slots] at same
  have hOut : ∀ k < (c.words.take c.cls.wordCount).length, c.pre.length + k ∉ dropped :=
    fun k hk hMem => by
    obtain ⟨_, mem, hEq⟩ := List.mem_map.1 ((same _ (by omega)).1 hMem)
    have hGe := sliceSlots_ge mem
    omega
  have hTail :=
    inp.tailAgree.events dropped fun x le => by
      simp only [List.length_append] at le ⊢
      exact same x (by omega)
  rw [← List.take_append_drop c.cls.wordCount c.words,
    keepWords_nonSlice (c.words.take c.cls.wordCount) hOut, List.flatMap_cons, hWords]
  simpa [List.length_append] using congrArg (c.words.take c.cls.wordCount ++ ·) hTail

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
  have take1 := wv.wordsEq
  simp only [Bool.false_eq_true, false_and, and_false, ↓reduceIte] at take1
  match hw : c.words with
  | [] => simp [hw] at take1
  | w :: ws' =>
    rw [hw] at take1 viewHere tailAgree
    simp only [ParamClass.wordCount, List.take_succ_cons, List.take_zero, List.drop_succ_cons,
      List.drop_zero, List.cons.injEq, and_true] at take1 viewHere tailAgree
    obtain ⟨b', enc', hHere⟩ := Option.map_eq_some_iff.1 hereOk
    rw [← hHere]
    simp only [paramView, enc', beq_iff_eq] at viewHere
    have b'len := (Layout.roundTrip width _ _ _ enc').1
    have wEq : w = Layout.bytesToNat b' := by
      rw [← viewHere,
        Nat.mod_eq_of_lt (by simpa [take1, Nat.pow_mul, wv.len] using bytesToNat_lt b)]
    have words : scalarWords width b' = [w] := by
      simp [scalarWords, b'len, Ty.size, Ty.shape, small, wEq]
    have slots :
      sliceSlots c.pre.length (.scalar s :: c.tys) (.word (s.bytes width) :: c.classes) =
        sliceSlots (c.pre.length + 1) c.tys c.classes := by
      simp [sliceSlots, ParamClass.wordCount]
    have pl : (c.pre ++ [w]).length = c.pre.length + 1 := by simp
    have pa : (c.pre ++ [w]) ++ ws' = c.pre ++ w :: ws' := by simp
    have hEv :=
      scalar_step_events (b' := b') inp ⟨s, hTy⟩
        (by
          rw [← clsOk, hw]
          exact words)
    rw [hTy, ← clsOk, hw] at hEv
    exact
      ⟨hEv, by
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
  | [] | [_] => simp [hw, ParamClass.wordCount] at take2
  | wlo :: whi :: ws' =>
    rw [hw] at take2 viewHere tailAgree
    simp only [ParamClass.wordCount, List.take_succ_cons, List.take_zero, List.drop_succ_cons,
      List.drop_zero, List.cons.injEq, and_true] at take2 viewHere tailAgree
    obtain ⟨b', enc', hHere⟩ := Option.map_eq_some_iff.1 hereOk
    rw [← hHere]
    have wb4 : width.bytes = 4 := by
      have := wv.lt8
      rcases width.valid with h | h <;> simp [Width.bytes, h] at this ⊢
    simp only [paramView, enc', wb4, Bool.and_eq_true, beq_iff_eq] at viewHere
    have ltLo : Layout.bytesToNat (b.take 4) < 2 ^ 32 := by
      simpa [List.length_take, wv.len, Nat.pow_mul] using bytesToNat_lt (b.take 4)
    have ltHi : Layout.bytesToNat (b.drop 4) < 2 ^ 32 := by
      simpa [List.length_drop, wv.len, Nat.pow_mul] using bytesToNat_lt (b.drop 4)
    have wloEq : wlo = Layout.bytesToNat (b'.take 4) := by
      rw [← viewHere.1.2, take2.1, show 8 * 4 = 32 by decide, Nat.mod_eq_of_lt ltLo]
    have whiEq : whi = Layout.bytesToNat (b'.drop 4) := by
      rw [← viewHere.2, take2.2, show 8 * 4 = 32 by decide, Nat.mod_eq_of_lt ltHi]
    have b'gt : ¬b'.length ≤ 4 := by
      rw [(Layout.roundTrip width _ _ _ enc').1, Ty.size, Ty.shape, ← wb4]
      exact notSmall
    have slots :
      sliceSlots c.pre.length (.scalar s :: c.tys) (.wide :: c.classes) =
        sliceSlots (c.pre.length + 2) c.tys c.classes := by
      simp [sliceSlots, ParamClass.wordCount]
    have pl : (c.pre ++ [wlo, whi]).length = c.pre.length + 2 := by simp
    have pa : (c.pre ++ [wlo, whi]) ++ ws' = c.pre ++ wlo :: whi :: ws' := by simp
    have hEv :=
      scalar_step_events (b' := b') inp ⟨s, hTy⟩
        (by simp [← clsOk, hw, scalarWords, wb4, b'gt, wloEq, whiEq, ParamClass.wordCount])
    rw [hTy, ← clsOk, hw] at hEv
    exact
      ⟨hEv, by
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

/-- Data for advancing `SysAgree` past a decoded byte-slice parameter. This is data. -/
private structure SliceStepData (width : Width) where
  /-- enclosing parameter step context -/
  step : SysParamStepCtx width
  /-- whether the slice is exclusive -/
  exclusive : Bool
  /-- base address word -/
  addr : Nat
  /-- remaining argument words after the slice's `(addr, len)` pair -/
  restWords : List Nat
  /-- aggregate elements carried by the slice -/
  elems : List Val
  /-- encoded bytes of `elems` -/
  bytes : List UInt8

/-- Decoded view of a byte-slice parameter's elements, bytes, readback, and access check. This is
proof-only evidence. -/
private structure SliceStepDecoded {width : Width} (d : SliceStepData width) (len : Nat) :
    Prop where
  /-- passed value is `.agg d.elems` -/
  passedEq : d.step.passed = .agg d.elems
  /-- encoding of `.agg d.elems` yields `d.bytes` -/
  enc : (Ty.arr (.scalar .u8) d.elems.length).encode width (.agg d.elems) = some d.bytes
  /-- `d.step.here` is the extern slice parameter for `d.bytes` -/
  hereEq :
    { words := [d.elems.length], passes := some (.arr (.scalar .u8) d.elems.length),
      bytes := d.bytes, exclusive := d.exclusive } =
      d.step.here
  /-- length word equals `d.elems.length` -/
  lenEq : len = d.elems.length
  /-- encoded byte length equals `d.elems.length` -/
  blen : d.bytes.length = d.elems.length
  /-- memory holds `d.bytes` at `d.addr` -/
  read : d.step.mem.readBytes d.addr d.elems.length = d.bytes
  /-- memory has required read/write access at `d.addr` -/
  access :
    (if d.exclusive then d.step.mem.writable d.addr d.elems.length
      else d.step.mem.readable d.addr d.elems.length) =
      true

/-- A byte-slice parameter's `paramView` and `externParam` hypotheses decode into
`SliceStepDecoded`. -/
private theorem params_agree_slice_decode {width : Width} {c : SysParamStepCtx width} {ex : Bool}
    {addr len : Nat}
    (viewHere :
      (paramView width c.mem .slice (.slice ex (.scalar .u8)) c.passed [addr, len]).represents =
        true)
    (hereOk : externParam width (.slice ex (.scalar .u8)) c.passed = some c.here) :
    ∃ elems bytes, SliceStepDecoded ⟨c, ex, addr, [], elems, bytes⟩ len := by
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
  have blen : bytes.length = elems.length := by
    simpa [Ty.size, Ty.shape, Scalar.bytes] using (Layout.roundTrip width _ _ _ enc).1
  have hRead : c.mem.readBytes addr elems.length = bytes := by
    rw [← blen]
    grind
  have hAccess :
    (if ex then c.mem.writable addr elems.length else c.mem.readable addr elems.length) = true := by
    rw [← blen]
    grind
  exact ⟨elems, bytes, hPassed, enc, hHere, by grind, blen, hRead, hAccess⟩

/-- Event-word agreement for a byte-slice parameter whose address word is dropped. -/
private theorem slice_step_events {width : Width} {d : SliceStepData width}
    (tailAgree :
      SysAgree width d.step.mem (d.step.pre ++ [d.addr, d.elems.length]) d.restWords d.step.tys
        d.step.classes d.step.passedRest d.step.later) :
    SysEventsOk d.step.pre (d.addr :: d.elems.length :: d.restWords)
      (.slice d.exclusive (.scalar .u8) :: d.step.tys) (.slice :: d.step.classes)
      ({ words := [d.elems.length], passes := some (.arr (.scalar .u8) d.elems.length),
         bytes := d.bytes, exclusive := d.exclusive } ::
        d.step.later) := by
  intro dropped same
  have preLen : (d.step.pre ++ [d.addr, d.elems.length]).length = d.step.pre.length + 2 := by simp
  have slots :
    sliceSlots d.step.pre.length (.slice d.exclusive (.scalar .u8) :: d.step.tys)
        (.slice :: d.step.classes) =
      (d.step.pre.length, d.exclusive) ::
        sliceSlots (d.step.pre.length + 2) d.step.tys d.step.classes := by
    simp only [sliceSlots, ParamClass.wordCount, List.singleton_append]
  rw [slots] at same
  have inD : d.step.pre.length ∈ dropped := (same _ (Nat.le_refl _)).2 (by simp)
  have outD : d.step.pre.length + 1 ∉ dropped := fun h => by
    obtain ⟨_, mem, eq⟩ := List.mem_map.1 ((same _ (by omega)).1 h)
    rcases List.mem_cons.1 mem with rfl | mem
    · simp at eq
    · have hGe := sliceSlots_ge mem
      omega
  have rest :=
    tailAgree.events dropped fun x le => by
      rw [preLen] at le ⊢
      rw [same x (by omega), List.map_cons, List.mem_cons]
      exact or_iff_right (by omega)
  simp only [preLen, keepWords, inD, ↓reduceIte, outD, List.flatMap_cons,
    List.singleton_append] at rest ⊢
  rw [rest]

/-- A value that encodes at `.arr elem n` is an aggregate of length `n`. -/
private theorem agg_of_encode_arr {width : Width} {elem : Ty} {n : Nat} {val : Val}
    {bytes : List UInt8} (h : (Ty.arr elem n).encode width val = some bytes) :
    ∃ fe, val = .agg fe ∧ fe.length = n := by
  cases val <;> simp only [Ty.encode, reduceCtorEq] at h
  split at h <;>
    first
    | exact ⟨_, rfl, ‹_›⟩
    | cases h

/-- Overwriting a prefix of `old` preserves its length `n`. -/
private theorem take_append_drop_length {α : Type} (out old : List α) {n : Nat}
    (hLen : old.length = n) :
    (out.take old.length ++ old.drop (out.take old.length).length).length = n := by
  simp only [List.length_append, List.length_take, List.length_drop, hLen]
  omega

/-- Final-state representation advances past a decoded byte-slice parameter. -/
private theorem slice_step_finals {width : Width} {d : SliceStepData width}
    (dec : SliceStepDecoded d d.elems.length)
    (tailAgree :
      SysAgree width d.step.mem (d.step.pre ++ [d.addr, d.elems.length]) d.restWords d.step.tys
        d.step.classes d.step.passedRest d.step.later) :
    SysFinalsOk width d.step.mem d.step.pre (d.addr :: d.elems.length :: d.restWords)
      (.slice d.exclusive (.scalar .u8) :: d.step.tys) (.slice :: d.step.classes)
      (d.step.here :: d.step.later) := by
  intro out written mem' h one hold
  have preLen : (d.step.pre ++ [d.addr, d.elems.length]).length = d.step.pre.length + 2 := by simp
  have preApp :
    (d.step.pre ++ [d.addr, d.elems.length]) ++ d.restWords =
      d.step.pre ++ d.addr :: d.elems.length :: d.restWords := by
    simp
  have slots :
    sliceSlots d.step.pre.length (.slice d.exclusive (.scalar .u8) :: d.step.tys)
        (.slice :: d.step.classes) =
      (d.step.pre.length, d.exclusive) ::
        sliceSlots (d.step.pre.length + 2) d.step.tys d.step.classes := by
    simp only [sliceSlots, ParamClass.wordCount, List.singleton_append]
  have at₀ :
    (d.step.pre ++ d.addr :: d.elems.length :: d.restWords)[d.step.pre.length]?.getD 0 =
      d.addr := by
    simp
  have at₁ :
    (d.step.pre ++ d.addr :: d.elems.length :: d.restWords)[d.step.pre.length + 1]?.getD 0 =
      d.elems.length := by
    simp
  rw [← dec.hereEq] at h
  rw [slots] at one hold ⊢
  cases hEx : d.exclusive with
  | false =>
    simp only [hEx, externFinals] at h
    simp only [hEx, finalsRepresent, List.map_cons, List.filter_cons, Bool.false_eq_true,
      ↓reduceIte] at one ⊢
    have ihF := tailAgree.finals out written mem' h
    simp only [preLen, preApp] at ihF
    exact ihF one fun slot mem hEx' => hold slot (List.mem_cons_of_mem _ mem) hEx'
  | true =>
    simp only [hEx, externFinals] at h
    split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
    rename_i final later' finalOk laterOk'
    rw [← h]
    have encF := ofBytes_encode finalOk
    obtain ⟨fe, rfl, feLen⟩ := agg_of_encode_arr encF
    have mine := hold _ (.head _) hEx
    simp only [List.getD_eq_getElem?_getD, at₀, at₁, dec.read, dec.blen] at mine
    have empty : (sliceSlots (d.step.pre.length + 2) d.step.tys d.step.classes).filter (·.2) = [] :=
      List.length_eq_zero_iff.1
        (by
          simp only [hEx, List.filter_cons, ↓reduceIte, List.length_cons] at one
          omega)
    simp only [finalsRepresent, List.map_cons, List.getD_eq_getElem?_getD, at₀, at₁, encF, feLen,
      ↓reduceIte, Bool.and_eq_true, beq_iff_eq]
    refine ⟨by rw [take_append_drop_length out d.bytes dec.blen, mine, dec.blen], ?_⟩
    have ihF := tailAgree.finals _ _ mem' laterOk'
    simp only [preLen, preApp] at ihF
    exact
      ihF (by simp [empty]) fun slot mem hEx' =>
        absurd mem fun hm => by simp [List.filter_eq_nil_iff.1 empty slot hm] at hEx'

/-- `SysAgree` advances past a decoded byte-slice parameter. -/
private theorem params_agree_slice_core {width : Width} {d : SliceStepData width}
    (dec : SliceStepDecoded d d.elems.length)
    (tailAgree :
      SysAgree width d.step.mem (d.step.pre ++ [d.addr, d.elems.length]) d.restWords d.step.tys
        d.step.classes d.step.passedRest d.step.later) :
    SysAgree width d.step.mem d.step.pre (d.addr :: d.elems.length :: d.restWords)
      (.slice d.exclusive (.scalar .u8) :: d.step.tys) (.slice :: d.step.classes)
      (d.step.passed :: d.step.passedRest) (d.step.here :: d.step.later) := by
  have hFinals := slice_step_finals dec tailAgree
  rw [← dec.hereEq] at hFinals
  rw [dec.passedEq, ← dec.hereEq]
  have preLen : (d.step.pre ++ [d.addr, d.elems.length]).length = d.step.pre.length + 2 := by simp
  have preApp :
    (d.step.pre ++ [d.addr, d.elems.length]) ++ d.restWords =
      d.step.pre ++ d.addr :: d.elems.length :: d.restWords := by
    simp
  have slots :
    sliceSlots d.step.pre.length (.slice d.exclusive (.scalar .u8) :: d.step.tys)
        (.slice :: d.step.classes) =
      (d.step.pre.length, d.exclusive) ::
        sliceSlots (d.step.pre.length + 2) d.step.tys d.step.classes := by
    simp only [sliceSlots, ParamClass.wordCount, List.singleton_append]
  have at₀ :
    (d.step.pre ++ d.addr :: d.elems.length :: d.restWords)[d.step.pre.length]?.getD 0 =
      d.addr := by
    simp
  have at₁ :
    (d.step.pre ++ d.addr :: d.elems.length :: d.restWords)[d.step.pre.length + 1]?.getD 0 =
      d.elems.length := by
    simp
  refine ⟨slice_step_events tailAgree, ?_, ?_, fun slot mem => ?_, hFinals⟩
  · have hb := tailAgree.bytesIn
    simp only [preLen, preApp] at hb
    rw [slots]
    cases hEx : d.exclusive <;>
      simp only [List.filter_cons, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        List.flatMap_cons, List.nil_append, List.getD_eq_getElem?_getD, at₀, at₁, dec.read]
    · exact congrArg (d.bytes ++ ·) hb
    · exact hb
  · have hs := tailAgree.spans
    simp only [preLen, preApp, List.getD_eq_getElem?_getD] at hs
    simp only [argsView, paramView, dec.enc, dec.blen, Option.toList_some, List.take_succ_cons,
      List.take_zero, List.drop_succ_cons, List.drop_zero, List.singleton_append, slots,
      List.map_cons, List.getD_eq_getElem?_getD, ParamClass.wordCount, hs, at₀, at₁]
  · rcases List.mem_cons.1 (by rwa [slots] at mem) with rfl | mem
    · have hAcc := dec.access
      cases hEx : d.exclusive <;>
        simpa only [hEx, List.getD_eq_getElem?_getD, at₀, at₁, Bool.false_eq_true, ↓reduceIte] using
          hAcc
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
  match hw : c.words with
  | [] | [_] =>
    rw [hw] at holdsHere
    cases hVal : c.val <;> rw [hVal] at holdsHere <;>
      simp [ArgHolds, ParamClass.wordCount] at holdsHere
  | addr :: len :: ws' =>
    rw [hw] at viewHere tailAgree
    simp only [ParamClass.wordCount, List.take_succ_cons, List.take_zero, List.drop_succ_cons,
      List.drop_zero] at viewHere tailAgree
    obtain ⟨elems, bytes, dec⟩ := params_agree_slice_decode viewHere hereOk
    have hLen := dec.lenEq
    subst hLen
    exact
      params_agree_slice_core (d := ⟨c, ex, addr, ws', elems, bytes⟩)
        ⟨dec.passedEq, dec.enc, dec.hereEq, rfl, dec.blen, dec.read, dec.access⟩ tailAgree

/-- System call parameters satisfy `SysAgree` by induction, mapping scalar words into the event
and dropping slice addresses while preserving their byte spans in memory. -/
private theorem params_agree {width : Width} {homeOf : Path → Option PathHome} {mem : Memory} :
    ∀ {index : Nat} {tys : List Ty} {classes : List ParamClass} {vals passed : List Val}
      {ws : List Nat} {ps : List ExternParam} (pre : List Nat),
      SysParams width homeOf mem index tys classes vals passed ws ps →
        SysAgree width mem pre ws tys classes passed ps
  | _, [], classes, vals, passed, ws, ps, pre, h => by
    have hCls : classes = [] := by simpa [paramClasses] using h.classesOk.symm
    subst hCls
    have holds := h.holds
    have extern := h.extern
    match vals, passed with
    | _ :: _, _ => cases holds
    | [], _ :: _ => cases extern
    | [], [] =>
      have hWords : ws = [] := holds
      have hExt : ps = [] := (Option.some.inj extern).symm
      rw [hWords, hExt]
      exact
        ⟨fun _ _ => rfl, rfl, rfl, by simp [sliceSlots], fun _ _ _ hFin _ _ => by
          cases hFin
          rfl⟩
  | index, ty :: tys, classes, vals, passed, ws, ps, pre, h => by
    obtain ⟨cls, classesRest, pc⟩ := paramClasses_cons_view h.classesOk
    have hClsEq := pc.classesEq
    subst hClsEq
    have holds := h.holds
    have view := h.view
    have extern := h.extern
    match vals, passed with
    | [], _ => simp [ArgsHold] at holds
    | _ :: _, [] => simp [externParams] at extern
    | v :: vals, p :: passed =>
      obtain ⟨holdsHere, holdsRest⟩ := holds
      simp only [argsView, Bool.and_eq_true] at view
      simp only [externParams] at extern
      split at extern <;> cases extern
      rename_i here later hereOk laterOk
      have tailAgree :=
        params_agree (pre ++ ws.take cls.wordCount)
          ⟨pc.tailOk, holdsRest, view.2, fun t mem => h.form t (.tail _ mem), laterOk⟩
      have tyForm := h.form ty (List.mem_cons_self ..)
      cases ty with
      | scalar
        s =>
        have stepIn :
          SysParamStepIn
            ⟨homeOf, mem, index, .scalar s, tys, cls, classesRest, v, p, passed, ws, here, later,
              pre⟩ :=
          ⟨pc.headOk, holdsHere, view.1, hereOk, tailAgree⟩
        by_cases small : s.bytes width ≤ width.bytes
        · exact params_agree_scalar_narrow stepIn rfl small
        · exact params_agree_scalar_wide stepIn rfl small
      | slice ex elem =>
        cases elem with
        | scalar s =>
          cases s with
          | u8 =>
            exact
              params_agree_slice (c :=
                ⟨homeOf, mem, index, .slice ex (.scalar .u8), tys, cls, classesRest, v, p, passed,
                  ws, here, later, pre⟩)
                ⟨pc.headOk, holdsHere, view.1, hereOk, tailAgree⟩ rfl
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

/-- Syscall buffer descriptors address exactly the slice slots and are accessible in `mem`. -/
private theorem syscall_buffers_accessible {width : Width} {c : SyscallPerformCtx width}
    (callees : Callees c.run (.call (.syscall c.number) c.sig c.args))
    (convOk : Convention.ofSig width c.sig = .ok c.conv) (lenOk : c.words.length = c.conv.argWords)
    (access :
      ∀ s ∈ sliceSlots 0 c.sig.params c.conv.params,
        (if s.2 then c.mem.writable else c.mem.readable) (c.words.getD s.1 0)
            (c.words.getD (s.1 + 1) 0) =
          true) :
    (∀ x,
        x ∈ (c.run.flat.syscalls.buffers c.number c.words).addrArgs ↔
          x ∈ (sliceSlots 0 c.sig.params c.conv.params).map Prod.fst) ∧
      (c.run.flat.syscalls.buffers c.number c.words).accessible c.words c.mem = true := by
  obtain ⟨inputsEq, outputEq, noMore⟩ :=
    callees.syscalls c.number c.sig (by simp [syscallSites]) c.conv convOk c.words lenOk
  have addrs :
    ∀ x,
      x ∈ (c.run.flat.syscalls.buffers c.number c.words).addrArgs ↔
        x ∈ (sliceSlots 0 c.sig.params c.conv.params).map Prod.fst :=
    fun x => by
    have e₁ := congrArg (List.map Prod.fst) inputsEq
    have e₂ := congrArg (List.map Prod.fst) outputEq
    simp only [List.map_map, Function.comp_def] at e₁ e₂
    simp only [SyscallBuffers.addrArgs, SyscallBuffers.writes, noMore, List.append_nil,
      List.mem_append, e₁, e₂, List.mem_map, List.mem_filter]
    exact
      ⟨by rintro (⟨a, ⟨ha, -⟩, rfl⟩ | ⟨a, ⟨ha, -⟩, rfl⟩) <;> exact ⟨a, ha, rfl⟩, fun ⟨a, ha, h⟩ =>
        if h2 : a.2 then .inr ⟨a, ⟨ha, h2⟩, h⟩ else .inl ⟨a, ⟨ha, by simp [h2]⟩, h⟩⟩
  refine ⟨addrs, ?_⟩
  simp only [SyscallBuffers.accessible, SyscallBuffers.writes, noMore, List.append_nil,
    Bool.and_eq_true, List.all_eq_true]
  refine ⟨fun buf h => ?_, fun buf h => ?_⟩
  · have m := List.mem_map_of_mem (f := fun b : Buffer => (b.addrArg, b.len)) h
    rw [inputsEq] at m
    obtain ⟨s, hs, hEq⟩ := List.mem_map.1 m
    obtain ⟨hs, hf⟩ := List.mem_filter.1 hs
    have hEx : s.2 = false := by simpa using hf
    obtain ⟨hAddr, hLen⟩ := Prod.mk.inj hEq
    simpa only [Buffer.addr, hEx, ← hAddr, ← hLen, Bool.false_eq_true, ↓reduceIte] using access s hs
  · have hMem : buf ∈ (c.run.flat.syscalls.buffers c.number c.words).output.toList := by
      simpa only [SyscallBuffers.writes, noMore, List.append_nil] using h
    have m := List.mem_map_of_mem (f := fun b : Buffer => (b.addrArg, b.len)) hMem
    rw [outputEq] at m
    obtain ⟨s, hs, hEq⟩ := List.mem_map.1 m
    obtain ⟨hs, hf⟩ := List.mem_filter.1 hs
    obtain ⟨hAddr, hLen⟩ := Prod.mk.inj hEq
    simpa only [Buffer.addr, hf, ← hAddr, ← hLen, ite_true] using access s hs

/-- Memory after writing the optional syscall output buffer. -/
private def syscallMemAfter (bufs : SyscallBuffers) (words : List Nat) (mem : Memory)
    (bytesOut : List UInt8) : Memory :=
  match bufs.output with
  | none => mem
  | some buf => mem.writeBytes (buf.addr words) (bytesOut.take buf.len)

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

/-- Cutting the syscall oracle's result word represents the Core result value. -/
private theorem syscall_result_represents {width : Width} {c : SyscallPerformCtx width}
    {d : SyscallCoreParts width} {memAfter : Memory} (dec : SyscallCoreDecoded c d) :
    resultRepresents width c.conv.result c.sig.result d.result c.words
        (((cutResults width c.sig [BitVec.ofNat width.bits d.out.answer.result]).take
              c.conv.result.wordCount).map
          (·.toNat))
        memAfter =
      true := by
  have encR := dec.encR
  rcases dec.resultCls with ⟨hRes, hty⟩ | ⟨s, sr⟩
  · rw [hty] at encR ⊢
    rw [hRes]
    simp [resultRepresents, encR, ResultClass.wordCount, Ty.size, Ty.shape, Memory.natBytes]
  · have hty : c.sig.result = .scalar s := sr.tyEq
    have hRes : c.conv.result = .words 1 (s.bytes width) := sr.resEq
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
      have sBytes : Scalar.bytes .w64 s = 4 := by rcases w32.2 with rfl | rfl <;> rfl
      have lt64 := sext32_word_lt (d.out.answer.result % 2 ^ 32) (Nat.mod_lt _ (by decide))
      simp [resultRepresents, encR, ResultClass.wordCount, resultWordsFor, cutResults, Ty.size,
        Ty.shape, hty, w32, show Width.w64.bytes = 8 from rfl, sBytes, Layout.bytesToNat_natBytes,
        show (256 : Nat) ^ 4 = 2 ^ 32 by decide, Nat.mod_mod_of_dvd _ (by decide : 2 ^ 32 ∣ 2 ^ 64),
        Nat.mod_eq_of_lt lt64]
    · have pow : (256 : Nat) ^ s.bytes width = 2 ^ (8 * s.bytes width) := by
        rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul]
      have hBits := abi_width_bits width
      have leBits : 8 * s.bytes width ≤ width.bits := by omega
      have lt : d.out.answer.result % 2 ^ (8 * s.bytes width) < 2 ^ width.bits :=
        Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.pow_pos (by decide)))
          (Nat.pow_le_pow_right (by decide) leBits)
      have lenLe : (Memory.natBytes d.out.answer.result (s.bytes width)).length ≤ width.bytes := by
        rw [Memory.natBytes_length]
        exact small
      simp [resultRepresents, encR, ResultClass.wordCount, resultWordsFor, resultWords, cutResults,
        Ty.size, Ty.shape, Layout.window, hty, small, w32, List.take_of_length_le lenLe,
        Layout.bytesToNat_natBytes, pow, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 leBits),
        Nat.mod_eq_of_lt lt]

/-- Writing the optional syscall output buffer satisfies `finalsRepresent` and preserves all bytes
outside exclusive argument spans. -/
private theorem syscall_write_ok {width : Width} {c : SyscallPerformCtx width}
    {d : SyscallCoreParts width} (dec : SyscallCoreDecoded c d)
    (agree : SysAgree width c.mem [] c.words c.sig.params c.conv.params c.passed d.externs)
    (outputEq :
      (c.run.flat.syscalls.buffers c.number c.words).output.toList.map
          (fun buf => (buf.addrArg, buf.len)) =
        ((sliceSlots 0 c.sig.params c.conv.params).filter (·.2)).map
          (fun s => (s.1, c.words.getD (s.1 + 1) 0))) :
    finalsRepresent width
          (syscallMemAfter (c.run.flat.syscalls.buffers c.number c.words) c.words c.mem
            d.out.answer.bytesOut)
          c.sig.params (argsView width c.mem c.conv.params c.sig.params c.passed c.words).spans
          d.written.finals =
        true ∧
      Untouched (calleeFree c.run)
        (argsView width c.mem c.conv.params c.sig.params c.passed c.words).spans c.mem
        (syscallMemAfter (c.run.flat.syscalls.buffers c.number c.words) c.words c.mem
          d.out.answer.bytesOut) := by
  have spans := agree.spans
  simp only [List.nil_append, List.length_nil] at spans
  refine ⟨?_, ?_, fun a _ apart => ?_⟩
  · have fin :=
      agree.finals d.out.answer.bytesOut d.written
        (syscallMemAfter (c.run.flat.syscalls.buffers c.number c.words) c.words c.mem
          d.out.answer.bytesOut)
        dec.finalsOk
    simp only [List.nil_append, List.length_nil] at fin
    rw [spans]
    refine
      fin
        (by
          rw [← List.length_map (f := fun s => (s.1, c.words.getD (s.1 + 1) 0)), ← outputEq]
          cases (c.run.flat.syscalls.buffers c.number c.words).output <;> simp)
        fun s hs ex => ?_
    have m :=
      List.mem_map_of_mem (f := fun s => (s.1, c.words.getD (s.1 + 1) 0))
        (List.mem_filter.2 ⟨hs, ex⟩)
    rw [← outputEq] at m
    cases ho : (c.run.flat.syscalls.buffers c.number c.words).output <;> simp [ho] at m
    rename_i buf
    simp only [syscallMemAfter, ho, Buffer.addr, ← m.1, List.getD_eq_getElem?_getD, m.2,
      readBytes_length]
    exact
      readBytes_writeBytes_prefix c.mem (c.words[s.1]?.getD 0) buf.len
        (d.out.answer.bytesOut.take buf.len)
        (by
          simp only [List.length_take]
          omega)
  · cases ho : (c.run.flat.syscalls.buffers c.number c.words).output with
    | none => simp [syscallMemAfter, ho]
    | some buf => simp [syscallMemAfter, ho, Memory.writeBytes]
  · cases ho : (c.run.flat.syscalls.buffers c.number c.words).output with
    | none => simp [syscallMemAfter, ho]
    | some
      buf =>
      have hMem : buf ∈ (c.run.flat.syscalls.buffers c.number c.words).output.toList := by simp [ho]
      have m := List.mem_map_of_mem (f := fun b : Buffer => (b.addrArg, b.len)) hMem
      rw [outputEq] at m
      obtain ⟨s, hs, hEq⟩ := List.mem_map.1 m
      obtain ⟨hs, hf⟩ := List.mem_filter.1 hs
      have ha : s.1 = buf.addrArg := congrArg Prod.fst hEq
      have hl : c.words.getD (s.1 + 1) 0 = buf.len := congrArg Prod.snd hEq
      rw [ha] at hl
      have hApart :=
        apart _
          (by
            rw [spans]
            exact List.mem_map_of_mem hs)
          (by simpa using hf)
      simp only [Span.contains, ha, hl, Bool.and_eq_false_iff, decide_eq_false_iff_not, Nat.not_le,
        Nat.not_lt] at hApart
      simp only [syscallMemAfter, ho, Memory.writeBytes, Buffer.addr, List.length_take]
      split <;>
        first
        | rfl
        | omega

/-- A Core system call evaluation and its `callView` preconditions unpack into
`SyscallCoreDecoded`. -/
private theorem syscall_perform_decode {width : Width} {c : SyscallPerformCtx width}
    (call : SyscallInput c.run c.number c.sig c.conv c.passed c.words c.mem c.world c.result) :
    ∃ d : SyscallCoreParts width, SyscallCoreDecoded c d := by
  have view := call.input.view
  have core := call.core
  have resultCls :=
    (syscall_result (q := ⟨c.conv, c.run.core, c.number, c.sig, c.passed, c.world, c.result⟩)
        call.short core call.input.convOk).shape
  dsimp only at resultCls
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
    · simp [paramWords, hiddenSpan, hRes]
    · simp [paramWords, hiddenSpan, sr.resEq]
  have spansEq :
    (callView width c.sig c.conv c.passed c.words c.mem).spans =
      (argsView width c.mem c.conv.params c.sig.params c.passed c.words).spans := by
    simp [callView, wordsEq, hiddenNone]
  simp only [callView, wordsEq, hiddenNone, Option.toList_none, List.append_nil, Bool.and_eq_true,
    beq_iff_eq] at view
  have encR :
    c.sig.result.encode width result =
      some (Memory.natBytes out.answer.result (c.sig.result.size width)) := by
    simp only [externResult] at hres
    rcases resultCls with ⟨-, hty⟩ | ⟨s, sr⟩
    · rw [hty] at hres ⊢
      simp only [Ty.size, Ty.shape] at hres ⊢
      exact ofBytes_encode (by simpa using hres)
    · have small : s.bytes width ≤ width.bytes := sr.small
      rw [sr.tyEq] at hres ⊢
      exact
        ofBytes_encode
          (by simpa [Ty.size, Ty.shape, show s.bytes width ≤ 2 * width.bytes by omega] using hres)
  exact
    ⟨⟨ps, out, written, result⟩, form.1, hps, hout, hwr, hResEq, resultCls, encR, spansEq, by grind,
      by grind⟩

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
  obtain ⟨inputsEq, outputEq, noMore⟩ :=
    callees.syscalls c.number c.sig (by simp [syscallSites]) c.conv call.input.convOk c.words
      dec.lenOk
  have access := agree.access
  simp only [List.nil_append, List.length_nil] at access
  obtain ⟨addrs, accessible⟩ :=
    syscall_buffers_accessible callees call.input.convOk dec.lenOk access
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
  obtain ⟨hFinals, hUntouched⟩ := syscall_write_ok dec agree outputEq
  have hResRep :=
    syscall_result_represents (memAfter :=
      syscallMemAfter (c.run.flat.syscalls.buffers c.number c.words) c.words c.mem
        d.out.answer.bytesOut)
      dec
  have hRead :
    c.run.flat.syscalls.perform c.run.flat.oracle c.world c.mem
        (BitVec.ofNat width.bits c.number :: c.words.map (BitVec.ofNat width.bits)) =
      some
        ⟨[BitVec.ofNat width.bits d.out.answer.result],
          syscallMemAfter (c.run.flat.syscalls.buffers c.number c.words) c.words c.mem
            d.out.answer.bytesOut,
          d.out.world⟩ := by
    simp [SyscallSpec.perform,
      show (c.words.map (BitVec.ofNat width.bits)).map BitVec.toNat = c.words from
          List.ext_getElem (by simp) fun _ _ _ => by
            simp [Nat.mod_eq_of_lt (call.input.bounded _ (List.getElem_mem _))],
      show (BitVec.ofNat width.bits c.number).toNat = c.number by simp [Nat.mod_eq_of_lt call.fits],
      accessible, events, bytesIn, callees.oracle, dec.oracleOut, syscallMemAfter]
    rfl
  exact
    ⟨_,
      ⟨(cutResults width c.sig [BitVec.ofNat width.bits d.out.answer.result]).take
          c.conv.result.wordCount,
        syscallMemAfter (c.run.flat.syscalls.buffers c.number c.words) c.words c.mem
          d.out.answer.bytesOut,
        d.out.world⟩,
      hRead, rfl,
      ⟨by
        rw [dec.resEq]
        exact ⟨rfl, hResRep, by rwa [dec.spansEq], by rwa [dec.spansEq]⟩, rfl, rfl,
        (cutTo_cutResults c.sig _).take _⟩⟩

end Millipede.Lower.Sim

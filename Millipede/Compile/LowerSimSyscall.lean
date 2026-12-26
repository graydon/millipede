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
@[expose] public def CutTo {bits : Nat} (width : Width) (sig : Sig) (raw out : List (Word bits)) : Prop :=
  raw.length = out.length ∧
    ∀ k x y,
      raw[k]? = some x →
        out[k]? = some y →
        x.toNat % 2 ^ (8 * min width.bytes (sig.result.size width - width.bytes * k)) =
          y.toNat % 2 ^ (8 * min width.bytes (sig.result.size width - width.bytes * k))

/-- Result words agree with themselves cut to the bytes the result carries. -/
public theorem cutTo_cutResults {width : Width} (sig : Sig)
    (raw : List (Word width.bits)) : CutTo width sig raw (cutResults width sig raw) := by
  refine ⟨by simp [cutResults], fun k x y hx hy => ?_⟩
  simp only [cutResults, List.getElem?_mapIdx, hx, Option.map_some, Option.some.injEq] at hy
  subst hy
  by_cases h32 : width.bits = 64 ∧ k = 0 ∧ (sig.result = .scalar .i32 ∨ sig.result = .scalar .u32)
  · have sz4 : sig.result.size width = 4 := by
      rcases h32.2.2 with h | h <;> simp [h, Ty.size, Ty.shape, Scalar.bytes]
    have wb8 : width.bytes = 8 := by simp [Width.bytes, h32.1]
    have w64bits : Width.w64.bits = 64 := rfl
    have lt64 : Scalar.word .w64 .i32 (x.toNat % 2 ^ 32) < 2 ^ 64 := by
      simp only [Scalar.word, w64bits]; split <;> omega
    rw [show 8 * min width.bytes (sig.result.size width - width.bytes * k) = 32 by
      simp [sz4, h32.2.1, wb8]]
    simp only [h32, and_self, ↓reduceIte, BitVec.toNat_ofNat, Scalar.word, w64bits]
    have lt32 : x.toNat % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide); split <;> omega
  · simp only [h32, ↓reduceIte, BitVec.toNat_ofNat]
    have leBits : 8 * min width.bytes (sig.result.size width - width.bytes * k) ≤ width.bits := by
      cases width.valid with
      | inl h => simp [Width.bytes, h]; omega
      | inr h => simp [Width.bytes, h]; omega
    rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 leBits), Nat.mod_mod]

/-- The first words of words that agree agree. -/
public theorem CutTo.take {bits : Nat} {width : Width} {sig : Sig} {raw out : List (Word bits)}
    (cut : CutTo width sig raw out) (n : Nat) : CutTo width sig (raw.take n) (out.take n) :=
  ⟨by simp [cut.1], fun k x y hx hy => by
    rw [List.getElem?_take] at hx hy
    split at hx <;> (try cases hx); split at hy <;> (try contradiction); exact cut.2 k x y hx hy⟩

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
    · split at h; · simp only [List.mem_singleton] at h; rw [h]; exact Nat.le_refl _
      · cases h
    · have := sliceSlots_ge h; omega

/-- A value read from bytes encodes as those bytes. -/
public theorem ofBytes_encode {width : Width} {ty : Ty} {bytes : List UInt8} {v : Val}
    (h : ty.ofBytes? width bytes = some v) : ty.encode width v = some bytes := by
  unfold Ty.ofBytes? at h;
  split at h <;>
    first
    | (split at h <;> cases h; assumption)
    | cases h

/-! ## The parameters one at a time -/

/-- What the parameters of a system call show, from the parameter numbered `index`: their
classes, the argument words `ws` as the lowered code leaves them for the values `vals`, the same
words with memory representing the passed values `passed`, each parameter a scalar or a byte
slice, and Core's view `ps` of how they cross the call. Proof-only evidence. -/
private structure SysParams (width : Width) (homeOf : Path → Option PathHome) (mem : Memory) (index : Nat)
    (tys : List Ty) (classes : List ParamClass) (vals passed : List Val) (ws : List Nat)
    (ps : List ExternParam) : Prop where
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

/-- The parameters of a system call show what `SysAgree` says, by induction on the parameters:
a scalar's word is its number, which the event records, and a slice's two words are its address,
which the event drops, and its length, whose bytes in memory are the slice's. -/
private theorem params_agree {width : Width} {homeOf : Path → Option PathHome} {mem : Memory} :
    ∀ {index : Nat} {tys : List Ty} {classes : List ParamClass} {vals passed : List Val}
      {ws : List Nat} {ps : List ExternParam} (pre : List Nat),
      SysParams width homeOf mem index tys classes vals passed ws ps →
        SysAgree width mem pre ws tys classes passed ps
  | index, [], classes, vals, passed, ws, ps, pre, h => by
    obtain ⟨classesOk, holds, -, -, extern⟩ := h
    obtain rfl : classes = [] := by simpa [paramClasses] using classesOk.symm
    cases vals with
    | cons _ _ => cases holds
    | nil =>
      cases passed with
      | cons _ _ => cases extern
      | nil =>
        obtain rfl : ws = [] := holds; obtain rfl : ps = [] := (Option.some.inj extern).symm
        exact
          ⟨fun _ _ => rfl, rfl, rfl, by simp [sliceSlots], fun _ _ _ h _ _ => by
            cases h; rfl⟩
  | index, ty :: tys, classes, vals, passed, ws, ps, pre, h => by
    obtain ⟨classesOk, holds, view, form, extern⟩ := h
    simp only [paramClasses, except_bind_ok, pure, Except.pure, Except.ok.injEq] at classesOk
    obtain ⟨cls, clsOk, classes, restOk, rfl⟩ := classesOk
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
        have ih :=
          params_agree (pre ++ ws.take cls.wordCount)
            ⟨restOk, holdsRest, view.2, fun t mem => form t (.tail _ mem), laterOk⟩
        have tyForm := form ty (List.mem_cons_self ..)
        split at tyForm
        · -- a scalar: one word (or two on 32-bit for 64-bit scalars), which the event records
          rename_i s
          obtain ⟨bytes8, -, small8⟩ := Scalar.bytes_le width s
          by_cases small : s.bytes width ≤ width.bytes
          · simp only [ParamClass.ofTy, small, ↓reduceIte, Except.ok.injEq] at clsOk
            subst clsOk
            obtain ⟨b, -, blen, take1⟩ := holdsHere
            obtain ⟨w, ws, rfl⟩ : ∃ w ws', ws = w :: ws' := by
              cases ws with
              | nil => cases take1
              | cons w ws' => exact ⟨w, ws', rfl⟩
            simp only [ParamClass.wordCount, List.take_succ_cons, List.take_zero,
              List.drop_succ_cons, List.drop_zero, List.cons.injEq, and_true] at take1 view ih
            obtain ⟨b', enc', rfl⟩ := Option.map_eq_some_iff.1 hereOk
            simp only [paramView, enc', beq_iff_eq] at view
            have b'len := (Layout.roundTrip width _ _ _ enc').1
            have wEq : w = Layout.bytesToNat b' := by
              rw [← view.1,
                Nat.mod_eq_of_lt (by simpa [take1, Nat.pow_mul, blen] using bytesToNat_lt b)]
            have words : scalarWords width b' = [w] := by
              simp [scalarWords, b'len, Ty.size, Ty.shape, small, wEq]
            have slots :
              sliceSlots pre.length (.scalar s :: tys) (.word (s.bytes width) :: classes) =
                sliceSlots (pre.length + 1) tys classes := by
              simp [sliceSlots, ParamClass.wordCount]
            have pl : (pre ++ [w]).length = pre.length + 1 := by simp
            have pa : (pre ++ [w]) ++ ws = pre ++ w :: ws := by simp
            refine
              ⟨fun dropped same => ?_, by
                simpa only [slots, ParamClass.wordCount, List.flatMap_cons, List.nil_append,
                  Bool.false_eq_true, ↓reduceIte, pl, pa] using ih.bytesIn,
                by
                simpa only [argsView, paramView, enc', slots, ParamClass.wordCount,
                  List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
                  Option.toList_none, List.nil_append, pl, pa] using ih.spans,
                by simpa only [slots, ParamClass.wordCount, pl, pa] using ih.access,
                fun out written mem' h => by
                simp only [externFinals] at h;
                simpa only [ParamClass.wordCount, finalsRepresent, slots, pl, pa] using
                  ih.finals out written mem' h⟩
            rw [slots] at same
            have out : pre.length ∉ dropped := fun h => by
              obtain ⟨_, mem, _⟩ := List.mem_map.1 ((same _ (Nat.le_refl _)).1 h);
              have := sliceSlots_ge mem; omega
            have rest :=
              ih.events dropped fun x le => by
                simpa using same x (by simp at le ⊢; omega)
            simp only [pl, keepWords, out, ↓reduceIte, words, List.flatMap_cons,
              List.singleton_append] at rest ⊢
            rw [rest]
          · simp only [ParamClass.ofTy, small, ↓reduceIte, Except.ok.injEq] at clsOk
            subst clsOk
            obtain ⟨b, -, blen, wbLt, take2⟩ := holdsHere
            obtain ⟨wlo, whi, ws, rfl⟩ : ∃ wlo whi ws', ws = wlo :: whi :: ws' := by
              rcases ws with _ | ⟨a, _ | ⟨b', rest⟩⟩ <;> simp [ParamClass.wordCount] at take2
              exact ⟨a, b', rest, rfl⟩
            simp only [ParamClass.wordCount, List.take_succ_cons, List.take_zero,
              List.cons.injEq, and_true] at take2
            simp only [ParamClass.wordCount, List.take_succ_cons, List.take_zero,
              List.drop_succ_cons, List.drop_zero] at view ih
            obtain ⟨b', enc', rfl⟩ := Option.map_eq_some_iff.1 hereOk
            have wb4 : width.bytes = 4 := by
              cases width.valid with
              | inl h => simp [Width.bytes, h]
              | inr h => simp [Width.bytes, h] at wbLt
            simp only [paramView, enc', wb4, Bool.and_eq_true, beq_iff_eq] at view
            have b'len := (Layout.roundTrip width _ _ _ enc').1
            have b8 : b.length = 8 := blen
            have wloEq : wlo = Layout.bytesToNat (b'.take 4) := by
              have lt32 : Layout.bytesToNat (b.take 4) < 2 ^ 32 := by
                have := bytesToNat_lt (b.take 4)
                simpa [List.length_take, b8, Nat.pow_mul] using this
              rw [← view.1.1.2, take2.1, show 8 * 4 = 32 by decide, Nat.mod_eq_of_lt lt32]
            have whiEq : whi = Layout.bytesToNat (b'.drop 4) := by
              have lt32 : Layout.bytesToNat (b.drop 4) < 2 ^ 32 := by
                have := bytesToNat_lt (b.drop 4)
                simpa [List.length_drop, b8, Nat.pow_mul] using this
              rw [← view.1.2, take2.2, show 8 * 4 = 32 by decide, Nat.mod_eq_of_lt lt32]
            have b'gt : ¬ b'.length ≤ 4 := by
              rw [b'len, Ty.size, Ty.shape, ← wb4]; exact small
            have words : scalarWords width b' = [wlo, whi] := by
              simp [scalarWords, wb4, b'gt, wloEq, whiEq]
            have slots :
              sliceSlots pre.length (.scalar s :: tys) (.wide :: classes) =
                sliceSlots (pre.length + 2) tys classes := by
              simp [sliceSlots, ParamClass.wordCount]
            have pl : (pre ++ [wlo, whi]).length = pre.length + 2 := by simp
            have pa : (pre ++ [wlo, whi]) ++ ws = pre ++ wlo :: whi :: ws := by simp
            refine
              ⟨fun dropped same => ?_, by
                simpa only [slots, ParamClass.wordCount, List.flatMap_cons, List.nil_append,
                  Bool.false_eq_true, ↓reduceIte, pl, pa] using ih.bytesIn,
                by
                simpa only [argsView, paramView, enc', wb4, slots, ParamClass.wordCount,
                  List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
                  Option.toList_none, List.nil_append, pl, pa] using ih.spans,
                by simpa only [slots, ParamClass.wordCount, pl, pa] using ih.access,
                fun out written mem' h => by
                simp only [externFinals] at h;
                simpa only [ParamClass.wordCount, finalsRepresent, slots, pl, pa] using
                  ih.finals out written mem' h⟩
            rw [slots] at same
            have out0 : pre.length ∉ dropped := fun h => by
              obtain ⟨_, mem, _⟩ := List.mem_map.1 ((same _ (Nat.le_refl _)).1 h);
              have := sliceSlots_ge mem; omega
            have out1 : pre.length + 1 ∉ dropped := fun h => by
              obtain ⟨_, mem, _⟩ := List.mem_map.1 ((same _ (by omega)).1 h);
              have := sliceSlots_ge mem; omega
            have rest :=
              ih.events dropped fun x le => by
                simpa using same x (by simp at le ⊢; omega)
            simp only [pl, keepWords, out0, out1, ↓reduceIte, words, List.flatMap_cons,
              List.cons_append, List.nil_append] at rest ⊢
            rw [rest]
        · rename_i ex
          simp only [ParamClass.ofTy, Ty.holdsRef, Bool.false_eq_true, ↓reduceIte,
            Except.ok.injEq] at clsOk
          subst clsOk
          obtain ⟨addr, len, ws, rfl⟩ : ∃ addr len ws', ws = addr :: len :: ws' := by
            rcases ws with _ | ⟨a, _ | ⟨b, rest⟩⟩ <;> try exact ⟨a, b, rest, rfl⟩
            all_goals
              cases v <;>
                simp only [ArgHolds, ParamClass.wordCount, List.take_nil, List.take_succ_cons,
                  List.cons.injEq, reduceCtorEq, and_false, exists_false] at holdsHere
          simp only [ParamClass.wordCount, List.take_succ_cons, List.take_zero, List.drop_succ_cons,
            List.drop_zero] at view ih
          obtain ⟨elems, rfl⟩ : ∃ elems, p = .agg elems := by
            cases p <;>
              first
              | exact ⟨_, rfl⟩
              | (simp only [paramView] at view; cases view.1)
          obtain ⟨bytes, enc, rfl⟩ := Option.map_eq_some_iff.1 hereOk
          simp only [paramView, enc, Bool.and_eq_true, beq_iff_eq, holdsBytes,
            decide_eq_true_eq] at view
          obtain ⟨⟨⟨rfl, read, access⟩, -⟩, -⟩ := view
          have blen : bytes.length = elems.length := by
            simpa [Ty.size, Ty.shape, Scalar.bytes] using (Layout.roundTrip width _ _ _ enc).1
          rw [blen] at read access
          have preLen : (pre ++ [addr, elems.length]).length = pre.length + 2 := by simp
          have preApp :
            (pre ++ [addr, elems.length]) ++ ws = pre ++ addr :: elems.length :: ws := by simp
          have slots :
            sliceSlots pre.length (.slice ex (.scalar .u8) :: tys) (.slice :: classes) =
              (pre.length, ex) :: sliceSlots (pre.length + 2) tys classes := by
            simp only [sliceSlots, ParamClass.wordCount, List.singleton_append]
          have at₀ : (pre ++ addr :: elems.length :: ws)[pre.length]?.getD 0 = addr := by simp
          have at₁ :
            (pre ++ addr :: elems.length :: ws)[pre.length + 1]?.getD 0 = elems.length := by simp
          refine
            ⟨fun dropped same => ?_, ?_, ?_, fun s mem => ?_, fun out written mem' h one hold => ?_⟩
          · rw [slots] at same
            have inD : pre.length ∈ dropped := (same _ (Nat.le_refl _)).2 (by simp)
            have outD : pre.length + 1 ∉ dropped := fun h => by
              obtain ⟨s', mem, eq⟩ := List.mem_map.1 ((same _ (by omega)).1 h)
              rcases List.mem_cons.1 mem with rfl | mem
              · simp at eq
              · have := sliceSlots_ge mem; omega
            have rest :=
              ih.events dropped fun x le => by
                rw [preLen] at le ⊢; rw [same x (by omega), List.map_cons, List.mem_cons]
                exact or_iff_right (by omega)
            simp only [preLen, keepWords, inD, ↓reduceIte, outD, List.flatMap_cons,
              List.singleton_append] at rest ⊢;
            rw [rest]
          · have hb := ih.bytesIn; simp only [preLen, preApp] at hb
            cases ex <;>
              simp only [slots, List.filter_cons, Bool.not_false, Bool.not_true, Bool.false_eq_true,
                ↓reduceIte, List.flatMap_cons, List.getD_eq_getElem?_getD, at₀, at₁, read,
                List.nil_append]
            · exact congrArg (bytes ++ ·) hb
            · exact hb
          · have hs := ih.spans; simp only [preLen, preApp, List.getD_eq_getElem?_getD] at hs
            simp only [argsView, paramView, enc, blen, Option.toList_some, List.take_succ_cons,
              List.take_zero, List.drop_succ_cons, List.drop_zero, List.singleton_append, slots,
              List.map_cons, List.getD_eq_getElem?_getD, ParamClass.wordCount, hs, at₀, at₁]
          · rcases List.mem_cons.1 (slots ▸ mem) with rfl | mem
            · cases ex <;>
                simpa only [List.getD_eq_getElem?_getD, at₀, at₁, Bool.false_eq_true, ↓reduceIte,
                  ite_true] using access
            · have ha := ih.access s; simp only [preLen, preApp] at ha; exact ha mem
          · rw [slots] at one hold ⊢; simp only [externFinals] at h
            cases ex
            · simp only [finalsRepresent, List.map_cons, List.filter_cons, Bool.false_eq_true,
                ↓reduceIte] at one ⊢
              have ihF := ih.finals out written mem' h; simp only [preLen, preApp] at ihF
              exact ihF one fun s mem ex => hold s (List.mem_cons_of_mem _ mem) ex
            · dsimp only at h; split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
              rename_i final later' finalOk laterOk'; subst h; have encF := ofBytes_encode finalOk
              obtain ⟨fe, rfl, feLen⟩ : ∃ fe, final = .agg fe ∧ fe.length = elems.length := by
                cases final <;> simp only [Ty.encode, reduceCtorEq] at encF
                split at encF <;>
                  first
                  | exact ⟨_, rfl, ‹_›⟩
                  | cases encF
              have mine := hold _ (.head _) rfl;
              simp only [List.getD_eq_getElem?_getD, at₀, at₁, read, blen] at mine
              have empty : (sliceSlots (pre.length + 2) tys classes).filter (·.2) = [] :=
                List.length_eq_zero_iff.1
                  (by
                    simp only [List.filter_cons, ↓reduceIte, List.length_cons] at one; omega)
              simp only [finalsRepresent, List.map_cons, List.getD_eq_getElem?_getD, at₀, at₁, encF,
                feLen, ↓reduceIte, Bool.and_eq_true, beq_iff_eq]
              refine
                ⟨by
                  rw [List.length_append, List.length_take, List.length_drop, blen,
                    show
                      min elems.length out.length + (elems.length - min elems.length out.length) =
                        elems.length
                      by omega,
                    mine, List.length_take],
                  ?_⟩
              have ihF := ih.finals _ _ mem' laterOk'; simp only [preLen, preApp] at ihF
              exact
                ihF (by simp [empty]) fun s mem ex =>
                  absurd mem fun hm => by simp [List.filter_eq_nil_iff.1 empty s hm] at ex
        · cases tyForm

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

/-- A system call that Core's call answers has the form `Sig.syscallForm` asks for, so its
result is `()`, which crosses the call in no word, or a scalar, which crosses it in one. -/
public theorem syscall_result {width : Width} {conv : Convention}
    (short : conv.resultWords ≤ 1) {core : Ctx} {number : Nat}
    {sig : Sig} {passed : List Val} {world : World} {r : CallResult}
    (answer : core.call (.syscall number) sig passed world = some r)
    (convOk : Convention.ofSig width sig = .ok conv) :
    sig.syscallForm = true ∧
      (conv.result = .none ∧ sig.result = .unit ∨
        ∃ s,
          sig.result = .scalar s ∧ conv.result = .words 1 (s.bytes width) ∧
            s.bytes width ≤ width.bytes) := by
  have form : sig.syscallForm = true := by
    simp only [Ctx.call, Ctx.callExtern, Bool.false_or] at answer
    split at answer <;>
      first
      | assumption
      | cases answer
  refine ⟨form, ?_⟩
  obtain ⟨-, resOk⟩ := ofSig_parts convOk
  simp only [Sig.syscallForm, Bool.and_eq_true] at form
  cases hty : sig.result with
  | unit =>
    simp only [hty, ResultClass.ofTy, Lower.Ty.holdsRef, Bool.false_eq_true, ↓reduceIte,
      Except.ok.injEq] at resOk
    exact .inl ⟨resOk.symm, rfl⟩
  | scalar s =>
    obtain ⟨bytes8, pos, small8⟩ := Scalar.bytes_le width s
    by_cases small : s.bytes width ≤ width.bytes
    · simp only [hty, ResultClass.ofTy, Lower.Ty.holdsRef, Ty.size, Ty.shape, small,
        Nat.pos_iff_ne_zero.1 pos, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at resOk
      exact .inr ⟨s, rfl, resOk.symm, small⟩
    · have le2 : s.bytes width ≤ 2 * width.bytes := by omega
      simp only [hty, ResultClass.ofTy, Lower.Ty.holdsRef, Ty.size, Ty.shape, small, le2,
        Nat.pos_iff_ne_zero.1 pos, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at resOk
      simp only [Convention.resultWords, ← resOk, ResultClass.wordCount] at short
      omega
  | _ => simp [hty] at form

private theorem buffer_at {bs : List Buffer} {S : List (Nat × Bool)} {ws : List Nat}
    {p : Nat × Bool → Bool} {buf : Buffer}
    (eq :
      bs.map (fun b => (b.addrArg, b.len)) = (S.filter p).map fun s => (s.1, ws.getD (s.1 + 1) 0))
    (mem : buf ∈ bs) : ∃ s ∈ S, p s = true ∧ s.1 = buf.addrArg ∧ ws.getD (s.1 + 1) 0 = buf.len := by
  have m := List.mem_map_of_mem (f := fun b => (b.addrArg, b.len)) mem
  rw [eq] at m; obtain ⟨s, hs, h⟩ := List.mem_map.1 m; obtain ⟨hs, hf⟩ := List.mem_filter.1 hs
  exact ⟨s, hs, hf, congrArg Prod.fst h, congrArg Prod.snd h⟩

/-- The target's model of a system call answers it as Core's call does, when the model agrees
with Core's view of the call and both answer from Core's oracle. The proof unfolds both calls,
finds by `params_agree` that they make the same event, and lays the answer's bytes over the
exclusive slice; the result word, cut to the result's bytes, is Core's result. -/
public theorem syscall_perform {width : Width} {run : Run width} {number : Nat} {sig : Sig}
    {args : List Atom} (callees : Callees run (.call (.syscall number) sig args))
    {conv : Convention} {passed : List Val} {ws : List Nat} {mem : Memory} {world : World}
    {r : CallResult} (call : SyscallInput run number sig conv passed ws mem world r) :
    ∃ raw out,
      run.flat.syscalls.perform run.flat.oracle world mem
            (BitVec.ofNat width.bits number :: ws.map (BitVec.ofNat width.bits)) =
          some raw ∧
        raw.results.length = 1 ∧ Answers run sig conv passed ws mem r raw out := by
  obtain ⟨⟨convOk, bounded, view, -⟩, ⟨homeOf, vals, holds⟩, core, fits, coreWidth, short⟩ := call
  have resultCls := (syscall_result short core convOk).2
  simp only [Ctx.call, Ctx.callExtern, coreWidth, Bool.false_or] at core
  (split at core <;> try cases core); rename_i form
  (split at core <;> try cases core); rename_i ps hps
  simp only [Bool.not_false, Bool.and_true] at core
  generalize hout :
    World.callExtern run.core.oracle world
      ⟨.syscall number, ps.flatMap (·.words),
        ps.flatMap fun p => if p.exclusive then [] else p.bytes⟩ =
    out at core
  (split at core <;> try cases core); rename_i written hwr
  (split at core <;> cases core); rename_i result hres
  have agrees := callees.syscalls number sig (by simp [syscallSites]) conv convOk ws
  simp only [Sig.syscallForm, Bool.and_eq_true, List.all_eq_true] at form
  obtain ⟨paramsOk, -⟩ := ofSig_parts convOk; obtain ⟨params, res⟩ := conv
  have ⟨wordsEq, hiddenNone⟩ :
    paramWords ⟨params, res⟩ ws = ws ∧ hiddenSpan ⟨params, res⟩ ws = none := by
    rcases resultCls with ⟨rfl, -⟩ | ⟨_, -, rfl, -⟩ <;> simp [paramWords, hiddenSpan]
  have spansEq :
    (callView width sig ⟨params, res⟩ passed ws mem).spans =
      (argsView width mem params sig.params passed ws).spans := by
    simp [callView, wordsEq, hiddenNone]
  simp only [callView, wordsEq, hiddenNone, Option.toList_none, List.append_nil, Bool.and_eq_true,
    beq_iff_eq] at view
  obtain ⟨⟨⟨lenOk, argsRep⟩, -⟩, -⟩ := view
  have agree := params_agree (pre := []) ⟨paramsOk, holds, argsRep, form.1, hps⟩
  obtain ⟨inputsEq, outputEq, noMore⟩ := agrees lenOk
  generalize hS : sliceSlots 0 sig.params params = S at inputsEq outputEq
  have spans := agree.spans; have access := agree.access;
  simp only [List.nil_append, List.length_nil, hS] at spans access
  have addrs : ∀ x, x ∈ (run.flat.syscalls.buffers number ws).addrArgs ↔ x ∈ S.map Prod.fst :=
    fun x => by
    have e₁ := congrArg (List.map Prod.fst) inputsEq;
    have e₂ := congrArg (List.map Prod.fst) outputEq
    simp only [List.map_map, Function.comp_def] at e₁ e₂
    simp only [SyscallBuffers.addrArgs, SyscallBuffers.writes, noMore, List.append_nil,
      List.mem_append, e₁, e₂, List.mem_map, List.mem_filter]
    exact
      ⟨by rintro (⟨a, ⟨ha, -⟩, rfl⟩ | ⟨a, ⟨ha, -⟩, rfl⟩) <;> exact ⟨a, ha, rfl⟩, fun ⟨a, ha, h⟩ =>
        if h2 : a.2 then .inr ⟨a, ⟨ha, h2⟩, h⟩ else .inl ⟨a, ⟨ha, by simp [h2]⟩, h⟩⟩
  have accessible : (run.flat.syscalls.buffers number ws).accessible ws mem = true := by
    simp only [SyscallBuffers.accessible, SyscallBuffers.writes, noMore, List.append_nil,
      Bool.and_eq_true, List.all_eq_true]
    refine ⟨fun buf h => ?_, fun buf h => ?_⟩
    · obtain ⟨s, hs, ex, ha, hl⟩ := buffer_at inputsEq h
      simpa only [Buffer.addr, (by simpa using ex : s.2 = false), ← ha, ← hl, Bool.false_eq_true,
        ↓reduceIte] using access s hs
    · obtain ⟨s, hs, ex, ha, hl⟩ :=
        buffer_at outputEq (by simpa [SyscallBuffers.writes, noMore] using h)
      simpa only [Buffer.addr, ex, ← ha, ← hl, ite_true] using access s hs
  let mem' : Memory :=
    match (run.flat.syscalls.buffers number ws).output with
    | none => mem
    | some buf => mem.writeBytes (buf.addr ws) (out.answer.bytesOut.take buf.len)
  have encR :
    sig.result.encode width result =
      some (Memory.natBytes out.answer.result (sig.result.size width)) := by
    simp only [externResult] at hres
    rcases resultCls with ⟨-, hty⟩ | ⟨s, hty, -, small⟩ <;> rw [hty] at hres ⊢ <;>
      simp only [Ty.size, Ty.shape] at hres ⊢
    · exact ofBytes_encode hres
    · have le2 : s.bytes width ≤ 2 * width.bytes := by omega
      exact ofBytes_encode (by simpa [le2] using hres)
  have bytesIn :
    (run.flat.syscalls.buffers number ws).inputs.flatMap
        (fun buf => mem.readBytes (buf.addr ws) buf.len) =
      ps.flatMap fun p => if p.exclusive then [] else p.bytes := by
    have sh := agree.bytesIn; simp only [List.nil_append, List.length_nil, hS] at sh
    rw [← sh];
    simpa only [List.flatMap_map, Buffer.addr] using
      congrArg (List.flatMap fun p => mem.readBytes (ws.getD p.1 0) p.2) inputsEq
  have events :
    keepWords (run.flat.syscalls.buffers number ws).addrArgs 0 ws = ps.flatMap (·.words) :=
    agree.events _ fun x _ => by simpa only [List.length_nil, hS] using addrs x
  simp only [SyscallSpec.perform,
    show (ws.map (BitVec.ofNat width.bits)).map BitVec.toNat = ws from
        List.ext_getElem (by simp) fun _ _ _ => by
          simp [Nat.mod_eq_of_lt (bounded _ (List.getElem_mem _))],
    show (BitVec.ofNat width.bits number).toNat = number by simp [Nat.mod_eq_of_lt fits],
    accessible, ↓reduceIte, events, bytesIn, callees.oracle, hout]
  refine
    ⟨_,
      ⟨(cutResults width sig [BitVec.ofNat width.bits out.answer.result]).take res.wordCount, mem',
        out.world⟩,
      rfl, rfl, ⟨⟨rfl, ?_, ?_, ?_⟩, rfl, rfl, (cutTo_cutResults sig _).take _⟩⟩
  · rcases resultCls with ⟨rfl, hty⟩ | ⟨s, hty, rfl, small⟩ <;> rw [hty] at encR ⊢
    · simp [resultRepresents, encR, ResultClass.wordCount, Ty.size, Ty.shape, Memory.natBytes]
    · by_cases w32 : width.bits = 64 ∧ (s = .i32 ∨ s = .u32)
      · have hw64 : width = .w64 := by cases width; simp only [Width.w64]; congr 1; exact w32.1
        subst hw64
        have sBytes : Scalar.bytes .w64 s = 4 := by
          rcases w32.2 with rfl | rfl <;> simp [Scalar.bytes]
        have wb8 : Width.w64.bytes = 8 := rfl
        have w64bits : Width.w64.bits = 64 := rfl
        have lt64 : Scalar.word .w64 .i32 (out.answer.result % 2 ^ 32) < 2 ^ 64 := by
          simp only [Scalar.word, w64bits]; split <;> omega
        simp [resultRepresents, encR, ResultClass.wordCount, resultWordsFor, cutResults, Ty.size,
          Ty.shape, hty, w32, wb8, sBytes, Layout.bytesToNat_natBytes,
          show (256 : Nat) ^ 4 = 2 ^ 32 by decide,
          Nat.mod_mod_of_dvd _ (by decide : 2 ^ 32 ∣ 2 ^ 64), Nat.mod_eq_of_lt lt64]
      · have pow : (256 : Nat) ^ s.bytes width = 2 ^ (8 * s.bytes width) := by
          rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul]
        have leBits : 8 * s.bytes width ≤ width.bits := by
          cases width.valid with
          | inl h => simp [Width.bytes, h] at small ⊢; omega
          | inr h => simp [Width.bytes, h] at small ⊢; omega
        have lt : out.answer.result % 2 ^ (8 * s.bytes width) < 2 ^ width.bits :=
          Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.pow_pos (by decide)))
            (Nat.pow_le_pow_right (by decide) leBits)
        simp [resultRepresents, encR, ResultClass.wordCount, resultWordsFor, resultWords,
          cutResults, Ty.size, Ty.shape, Layout.window, hty, small, w32,
          List.take_of_length_le (Memory.natBytes_length out.answer.result (s.bytes width) ▸ small),
          Layout.bytesToNat_natBytes, pow,
          Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 leBits),
          Nat.mod_eq_of_lt lt]
  · have fin := agree.finals out.answer.bytesOut written mem' hwr
    simp only [List.nil_append, List.length_nil, hS] at fin; rw [spansEq, spans]
    refine
      fin
        (by
          rw [← List.length_map (f := fun s => (s.1, ws.getD (s.1 + 1) 0)), ← outputEq];
          cases (run.flat.syscalls.buffers number ws).output <;> simp)
        fun s hs ex => ?_
    obtain ⟨buf, ho, ha, hl⟩ :
      ∃ buf,
        (run.flat.syscalls.buffers number ws).output = some buf ∧
          s.1 = buf.addrArg ∧ ws.getD (s.1 + 1) 0 = buf.len :=
      by
      have m :=
        List.mem_map_of_mem (f := fun s => (s.1, ws.getD (s.1 + 1) 0)) (List.mem_filter.2 ⟨hs, ex⟩)
      rw [← outputEq] at m;
      cases ho : (run.flat.syscalls.buffers number ws).output <;> simp [ho] at m;
      exact ⟨_, rfl, m.1, m.2⟩
    simp only [mem', ho, Buffer.addr, ← ha, ← hl, readBytes_length]
    exact
      readBytes_writeBytes_prefix _ _ _ _
        (by
          simp only [List.length_take]; omega)
  · refine
      ⟨by
        cases ho : (run.flat.syscalls.buffers number ws).output <;> simp [mem', ho]; rfl,
        fun a _ apart => ?_⟩
    cases ho : (run.flat.syscalls.buffers number ws).output with
    | none => simp [mem', ho]
    | some buf =>
      obtain ⟨s, hs, ex, ha, hl⟩ := buffer_at (buf := buf) outputEq (by simp [ho]); rw [ha] at hl
      have :=
        apart _
          (by
            rw [spansEq, spans]; exact List.mem_map_of_mem hs)
          (by simpa using ex)
      simp only [Span.contains, ha, hl, Bool.and_eq_false_iff, decide_eq_false_iff_not, Nat.not_le,
        Nat.not_lt] at this
      simp only [mem', ho, Memory.writeBytes, Buffer.addr, List.length_take];
      split <;>
        first
        | rfl
        | omega

end Millipede.Lower.Sim

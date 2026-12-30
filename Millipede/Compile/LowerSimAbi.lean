module

public import Millipede.Compile.LowerSimLet

/-!
# Shared ABI algebra for call and function lowering simulation

This module factors the target-width arithmetic, byte-window codecs, parameter-class inversion,
and two-word `wordToBytes` composition shared across `LowerSimCallArgs`, `LowerSimCallResult`,
`LowerSimFnEntry`, `LowerSimFn`, `LowerSimSyscall`, and `LowerSimCall`.

## Theorem map

- Width and scalar codec identities: `width_bytes_eq`, `abi_width_bits`, `abi_width_w32_of_wide`,
  `natBytes_mod_pow`, `natBytes_split64`, `bytesToNat_readBytes_lt_width`,
  `writeBytes_two_windows`, `resultWords_wide`, `wide_slots_of_natBytes`, `word_mod32`,
  `sext32_word_mod`, `sext32_word_lt`, `isWord32_iff`, `isWord32_and_false`, `mod_add_le`,
  `writeBytes_mod`.
- Parameter-class inversion and list decomposition: `ofTy_class`, `paramClasses_cons_view`.
- Two-word memory writer: `wordToBytes_write_two`.
-/

namespace Millipede.Lower.Sim

open Millipede.Core

/-! ## Width, scalar, and byte-window identities -/

/-- `width.bits / 8` equals `width.bytes`. -/
public theorem width_bytes_eq (width : Width) : width.bits / 8 = width.bytes := by
  rcases width.valid with h | h <;> simp [Width.bytes, h]

/-- `8 * width.bytes` equals `width.bits`. -/
public theorem abi_width_bits (width : Width) : 8 * width.bytes = width.bits := by
  rcases width.valid with h | h <;> simp [Width.bytes, h]

/-- Any scalar wider than one machine word implies a 32-bit target and a 64-bit scalar. -/
public theorem abi_width_w32_of_wide {width : Width} {s : Scalar}
    (wide : width.bytes < s.bytes width) : width = .w32 ∧ (s = .u64 ∨ s = .i64) := by
  have hw32 : width = .w32 := by
    have h32 : width.bits = 32 := by
      rcases width.valid with h | h
      · exact h
      · have := (Scalar.bytes_le width s).2.2
        have : width.bytes = 8 := by simp [Width.bytes, h]
        omega
    cases width
    subst h32
    rfl
  subst hw32
  refine ⟨rfl, ?_⟩
  cases s <;> simp [Scalar.bytes, Width.bytes, Width.w32] at wide ⊢

/-- The low `count` bytes of a number depend only on it modulo `256 ^ count`. -/
public theorem natBytes_mod_pow (x count : Nat) :
    Memory.natBytes (x % 256 ^ count) count = Memory.natBytes x count := by
  rw [← Layout.bytesToNat_natBytes]
  simpa using natBytes_bytesToNat (Memory.natBytes x count)

/-- An 8-byte little-endian encoding splits into low and high 4-byte encodings. -/
public theorem natBytes_split64 (n : Nat) :
    Memory.natBytes n 8 = Memory.natBytes (n % 2 ^ 32) 4 ++ Memory.natBytes (n / 2 ^ 32) 4 := by
  rw [natBytes_mod 32 (.inl rfl) n 4 (Nat.le_refl 4), show (2 : Nat) ^ 32 = 256 ^ 4 by decide, ←
    natBytes_add n 4 4]

/-- Reading at most one machine word of bytes decodes to a number below `2 ^ width.bits`. -/
public theorem bytesToNat_readBytes_lt_width {width : Width} (mem : Memory) (addr len : Nat)
    (le : len ≤ width.bytes) : Layout.bytesToNat (mem.readBytes addr len) < 2 ^ width.bits := by
  have wbBits := abi_width_bits width
  have hlt := bytesToNat_lt (mem.readBytes addr len)
  rw [readBytes_length, show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul] at hlt
  refine Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) ?_)
  omega

/-- Splitting a 64-bit natural number's 8-byte encoding into two 32-bit result words. -/
public theorem resultWords_wide (n : Nat) (nLt64 : n < 2 ^ 64) :
    resultWords .w32 (Memory.natBytes n 8) 2 = [n % 2 ^ 32, n / 2 ^ 32] := by
  have wb : Width.w32.bytes = 4 := rfl
  simp only [resultWords, List.range_succ, List.range_zero, List.map_nil, List.map_cons,
    Nat.mul_zero, Nat.mul_one, List.nil_append, List.singleton_append, wb, Layout.window,
    List.drop_zero, List.cons.injEq, and_true]
  rw [natBytes_split64 n]
  simp [List.take_left', List.drop_left', List.take_of_length_le, Memory.natBytes_length,
    Layout.bytesToNat_natBytes, show (256 : Nat) ^ 4 = 2 ^ 32 by decide,
    Nat.mod_eq_of_lt (show n % 2 ^ 32 < 2 ^ 32 by omega),
    Nat.mod_eq_of_lt (show n / 2 ^ 32 < 2 ^ 32 by omega)]

/-- The low and high 32-bit chunks of `Memory.natBytes n 8` recover `n % 2 ^ 32` and `n / 2 ^ 32`
in the corresponding result slots. -/
public theorem wide_slots_of_natBytes {v0 v1 : BitVec Width.w32.bits} {n : Nat} (nLt64 : n < 2 ^ 64)
    (w0 : Memory.natBytes v0.toNat 4 = Layout.window (Memory.natBytes n 8) 0 4)
    (w1 : Memory.natBytes v1.toNat 4 = Layout.window (Memory.natBytes n 8) 4 4) :
    v0 = BitVec.ofNat Width.w32.bits (n % 2 ^ 32) ∧
      v1 = BitVec.ofNat Width.w32.bits (n / 2 ^ 32) := by
  have hcut := natBytes_split64 n
  constructor
  · have hlo := congrArg Layout.bytesToNat w0
    rw [hcut, Layout.window] at hlo
    apply BitVec.eq_of_toNat_eq
    have hlt : v0.toNat < 2 ^ 32 := v0.isLt
    simpa [List.take_left', Memory.natBytes_length, Layout.bytesToNat_natBytes,
      show (256 : Nat) ^ 4 = 2 ^ 32 by decide, show Width.w32.bits = 32 from rfl,
      Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (show n % 2 ^ 32 < 2 ^ 32 by omega)] using hlo
  · have hhi := congrArg Layout.bytesToNat w1
    rw [hcut, Layout.window] at hhi
    apply BitVec.eq_of_toNat_eq
    have hlt : v1.toNat < 2 ^ 32 := v1.isLt
    simpa [List.drop_left', List.take_of_length_le, Memory.natBytes_length,
      Layout.bytesToNat_natBytes, show (256 : Nat) ^ 4 = 2 ^ 32 by decide,
      show Width.w32.bits = 32 from rfl, Nat.mod_eq_of_lt hlt,
      Nat.mod_eq_of_lt (show n / 2 ^ 32 < 2 ^ 32 by omega)] using hhi

/-- Taking a 32-bit scalar word modulo `2 ^ 32` on a 64-bit target recovers the low 32 bits. -/
public theorem word_mod32 {width : Width} (bits : width.bits = 64) {s : Scalar}
    (hs : s = .i32 ∨ s = .u32) {n : Nat} (hn : n < 2 ^ 32) :
    Scalar.word width s n % 2 ^ 32 = n := by
  rcases hs with rfl | rfl
  · simp only [Scalar.word, bits, Nat.reducePow]
    split <;> omega
  · rw [Scalar.word_of_ne width (by decide)]
    exact Nat.mod_eq_of_lt hn

/-- Sign-extending a 32-bit value to 64 bits keeps its low 32 bits unchanged. -/
public theorem sext32_word_mod {n : Nat} (hn : n < 2 ^ 32) : Scalar.word .w64 .i32 n % 2 ^ 32 = n :=
  word_mod32 rfl (.inl rfl) hn

/-- Sign-extending a 32-bit value to 64 bits stays below `2 ^ 64`. -/
public theorem sext32_word_lt (n : Nat) (hn : n < 2 ^ 32) : Scalar.word .w64 .i32 n < 2 ^ 64 := by
  simp only [Scalar.word, show Width.w64.bits = 64 from rfl]
  split <;> omega

/-- `isWord32 ty = true` holds exactly for signed and unsigned 32-bit scalars. -/
public theorem isWord32_iff {ty : Ty} :
    isWord32 ty = true ↔ ty = .scalar .i32 ∨ ty = .scalar .u32 := by
  cases ty with
  | scalar s => cases s <;> simp [isWord32]
  | _ => simp [isWord32]

/-- `cCall && isWord32 ty` evaluates to `false` when `ty` is not a C-call 32-bit scalar. -/
public theorem isWord32_and_false {cCall : Bool} {ty : Ty}
    (wc : ¬(cCall = true ∧ (ty = .scalar .i32 ∨ ty = .scalar .u32))) :
    (cCall && isWord32 ty) = false := by
  cases cCall
  · rfl
  · rw [Bool.true_and, Bool.eq_false_iff]
    intro h
    exact wc ⟨rfl, isWord32_iff.1 h⟩

/-- An address and size ending at most at `2 ^ n` still end there after reducing the address
modulo `2 ^ n`. -/
public theorem mod_add_le {a size n : Nat} (h : a + size ≤ 2 ^ n) : a % 2 ^ n + size ≤ 2 ^ n := by
  rcases Nat.eq_zero_or_pos size with rfl | pos
  · exact Nat.le_of_lt (by simpa using Nat.mod_lt a (Nat.two_pow_pos n))
  · rw [Nat.mod_eq_of_lt (by omega)]
    exact h

/-- Bytes ending below `2 ^ bits` are written identically at the address modulo `2 ^ bits`. -/
public theorem writeBytes_mod {mem : Memory} {addr n bits : Nat} {bytes : List UInt8}
    (len : bytes.length = n) (fits : addr + n ≤ 2 ^ bits) :
    mem.writeBytes (addr % 2 ^ bits) bytes = mem.writeBytes addr bytes := by
  rcases Nat.eq_zero_or_pos n with zero | pos
  · simp [List.eq_nil_of_length_eq_zero (len.trans zero), writeBytes_nil]
  · rw [Nat.mod_eq_of_lt (by omega)]

/-! ## Parameter-class inversion and list decomposition -/

/-- Facts about a parameter classified as a single word of `size` bytes. This is proof-only
evidence. -/
public structure ParamClassWord (width : Width) (ty : Ty) (cls : ParamClass) (size : Nat) :
    Prop where
  /-- the class is `.word size` -/
  clsEq : cls = .word size
  /-- the type contains no reference -/
  noRef : Lower.Ty.holdsRef ty = false
  /-- the type has `size` bytes -/
  sizeEq : ty.size width = size
  /-- the size fits in one target word -/
  small : size ≤ width.bytes
  /-- the type is passed by value -/
  byVal : Ty.isByRef ty = false

/-- Facts about a parameter classified as a two-word wide scalar. This is proof-only evidence. -/
public structure ParamClassWide (width : Width) (ty : Ty) (scalar : Scalar) : Prop where
  /-- the type is that scalar -/
  tyEq : ty = .scalar scalar
  /-- the scalar is wider than one target word -/
  wide : width.bytes < scalar.bytes width
  /-- the scalar occupies 8 bytes -/
  scalarBytes : scalar.bytes width = 8
  /-- the type contains no reference -/
  noRef : Lower.Ty.holdsRef ty = false
  /-- the type is passed by value -/
  byVal : Ty.isByRef ty = false

/-- Facts about a parameter classified as a reference. This is proof-only evidence. -/
public structure ParamClassRef (ty : Ty) (cls : ParamClass) (exclusive : Bool) (target : Ty) :
    Prop where
  /-- the class is `.ref` -/
  clsEq : cls = .ref
  /-- the type is that reference -/
  tyEq : ty = .ref exclusive target
  /-- the target type contains no reference -/
  noRef : Lower.Ty.holdsRef target = false

/-- Facts about a parameter classified as a slice. This is proof-only evidence. -/
public structure ParamClassSlice (ty : Ty) (cls : ParamClass) (exclusive : Bool) (elem : Ty) :
    Prop where
  /-- the class is `.slice` -/
  clsEq : cls = .slice
  /-- the type is that slice -/
  tyEq : ty = .slice exclusive elem
  /-- the element type contains no reference -/
  noRef : Lower.Ty.holdsRef elem = false

/-- What the class of a parameter's type says of the type. -/
public theorem ofTy_class {width : Width} {i : Nat} {ty : Ty} {cls : ParamClass}
    (h : ParamClass.ofTy width i ty = .ok cls) :
    (cls = .none ∧ ty = .unit) ∨
      (∃ size, ParamClassWord width ty cls size) ∨
      (cls = .wide ∧ ∃ s, ParamClassWide width ty s) ∨
      (∃ ex target, ParamClassRef ty cls ex target) ∨
      (∃ ex elem, ParamClassSlice ty cls ex elem) := by
  unfold ParamClass.ofTy at h
  split at h
  · cases h
    exact .inl ⟨rfl, rfl⟩
  · rename_i s
    have sLe8 := (Scalar.bytes_le width s).2.2
    by_cases hle : s.bytes width ≤ width.bytes
    · simp only [hle, ↓reduceIte, Except.ok.injEq] at h
      cases h
      exact .inr (.inl ⟨_, ⟨rfl, rfl, rfl, hle, rfl⟩⟩)
    · simp only [hle, ↓reduceIte, Except.ok.injEq] at h
      have hw48 : width.bytes = 4 ∧ s.bytes width = 8 := by
        have wb := (Scalar.bytes_le width s).1
        rcases wb with hw | hw <;> simp [hw] at hle sLe8 ⊢
        · cases s <;> simp [Scalar.bytes] at hle sLe8 ⊢ <;> omega
        · cases s <;> simp [Scalar.bytes] at hle sLe8 ⊢ <;> omega
      cases h
      exact .inr (.inr (.inl ⟨rfl, s, ⟨rfl, by omega, hw48.2, rfl, rfl⟩⟩))
  · split at h <;> cases h
    exact .inr (.inr (.inr (.inl ⟨_, _, ⟨rfl, rfl, Bool.eq_false_iff.2 ‹_›⟩⟩)))
  · split at h <;> cases h
    exact .inr (.inr (.inr (.inr ⟨_, _, ⟨rfl, rfl, Bool.eq_false_iff.2 ‹_›⟩⟩)))
  · split at h
    · cases h
    dsimp only at h
    split at h <;> cases h
    refine .inr (.inl ⟨_, ⟨rfl, Bool.eq_false_iff.2 ‹_›, rfl, by omega, ?_⟩⟩)
    have hr : ∀ a b, ty ≠ .ref a b := by assumption
    have hs : ∀ a b, ty ≠ .slice a b := by assumption
    cases ty <;>
      first
      | rfl
      | exact absurd rfl (hr _ _)
      | exact absurd rfl (hs _ _)

/-- Named decomposition of `paramClasses` on a nonempty parameter list. This is proof-only
evidence. -/
public structure ParamClassesConsView (width : Width) (i : Nat) (t : Ty) (ts : List Ty)
    (classes : List ParamClass) (head : ParamClass) (tail : List ParamClass) : Prop where
  /-- the full class list splits into `head :: tail` -/
  classesEq : classes = head :: tail
  /-- `head` classifies `t` at index `i` -/
  headOk : ParamClass.ofTy width i t = .ok head
  /-- `tail` classifies `ts` starting at `i + 1` -/
  tailOk : paramClasses width (i + 1) ts = .ok tail

/-- Decomposing `paramClasses` on a nonempty parameter list yields `ParamClassesConsView`. -/
public theorem paramClasses_cons_view {width : Width} {i : Nat} {t : Ty} {ts : List Ty}
    {classes : List ParamClass} (h : paramClasses width i (t :: ts) = .ok classes) :
    ∃ c cs, ParamClassesConsView width i t ts classes c cs := by
  simp only [paramClasses] at h
  obtain ⟨c, classOk, hAfterC⟩ := simExBind_ok h
  obtain ⟨cs, csOk, hPure⟩ := simExBind_ok hAfterC
  exact ⟨c, cs, (Except.ok.inj hPure).symm, classOk, csOk⟩

/-! ## Unified two-word `wordToBytes` writer -/

/-- Inputs for writing two consecutive `wordToBytes` chunks to memory. This is data. -/
public structure TwoWordWrite (width : Width) where
  /-- Flat execution context -/
  flat : Flat.Ctx width.bits
  /-- starting Flat state -/
  fst : Flat.State width.bits
  /-- allocator before the first `wordToBytes` -/
  alloc : Alloc
  /-- allocator between the first and second `wordToBytes` -/
  mid : Alloc
  /-- allocator after the second `wordToBytes` -/
  after : Alloc
  /-- base address slot -/
  baseSlot : Nat
  /-- starting byte offset from `baseSlot` -/
  baseOff : Nat
  /-- slot holding the first word -/
  slot0 : Nat
  /-- slot holding the second word -/
  slot1 : Nat
  /-- byte count written by the second `wordToBytes` -/
  len1 : Nat
  /-- statement lowering the first `wordToBytes` -/
  code0 : Flat.Stmt
  /-- statement lowering the second `wordToBytes` -/
  code1 : Flat.Stmt

/-- Preconditions for `wordToBytes_write_two`. This is proof-only evidence. -/
public structure TwoWordWriteIn {width : Width} (w : TwoWordWrite width) : Prop where
  /-- second chunk byte count fits in one machine word -/
  len1Le : w.len1 ≤ width.bytes
  /-- first `wordToBytes` lowers cleanly -/
  lowOk :
    wordToBytes width.bytes width.bytes (.slot w.slot0) w.baseSlot w.baseOff w.alloc =
      .ok (w.code0, w.mid)
  /-- second `wordToBytes` lowers cleanly -/
  highOk :
    wordToBytes width.bytes w.len1 (.slot w.slot1) w.baseSlot (w.baseOff + width.bytes) w.mid =
      .ok (w.code1, w.after)
  /-- base address slot was allocated before `w.alloc` -/
  baseBelow : w.baseSlot < w.alloc.nextSlot
  /-- first word slot was allocated before `w.alloc` -/
  slot0Below : w.slot0 < w.alloc.nextSlot
  /-- second word slot was allocated before `w.alloc` -/
  slot1Below : w.slot1 < w.alloc.nextSlot
  /-- combined write range fits below `2 ^ bits` -/
  fits : (w.fst.frame.slots w.baseSlot).toNat + w.baseOff + (width.bytes + w.len1) ≤ 2 ^ width.bits
  /-- combined write range is writable in `w.fst.mem` -/
  writable :
    w.fst.mem.writable ((w.fst.frame.slots w.baseSlot).toNat + w.baseOff) (width.bytes + w.len1) =
      true

/-- Two sequential `wordToBytes` stores write the concatenation of their little-endian byte slices
while preserving all slots below `w.alloc`. -/
public theorem wordToBytes_write_two {width : Width} (w : TwoWordWrite width)
    (inp : TwoWordWriteIn w) :
    ∃ fst',
      Reaches w.flat (w.code0.seq w.code1) w.fst fst' ∧
        OnlyFresh w.alloc
          { w.fst with
            mem :=
              w.fst.mem.writeBytes ((w.fst.frame.slots w.baseSlot).toNat + w.baseOff)
                (Memory.natBytes (w.fst.frame.slots w.slot0).toNat width.bytes ++
                  Memory.natBytes (w.fst.frame.slots w.slot1).toNat w.len1) }
          fst' := by
  have wb := width_bytes_eq width
  have hFits := inp.fits
  have hLen1Le := inp.len1Le
  have g1 :=
    (grows_wordToBytes width.bytes width.bytes (.slot w.slot0) w.baseSlot w.baseOff w.alloc w.code0
        w.mid inp.lowOk).slots
  obtain ⟨fst1, reach1, fresh1⟩ :=
    wordToBytes_reaches
      ⟨w.flat, w.alloc, w.mid, width.bytes, w.baseSlot, w.baseOff, .slot w.slot0, w.code0, w.fst⟩
      (by simpa [wb] using inp.lowOk)
      { bits := width.valid, small := show width.bytes ≤ width.bits / 8 by omega
        wordBelow := fun _ h => by
          cases h
          exact inp.slot0Below
        dstBelow := inp.baseBelow
        fits := by
          dsimp only
          omega
        writable := by
          simpa using writable_within inp.writable (start := 0) (len := width.bytes) (by omega) }
  dsimp only at reach1 fresh1
  have baseSame : fst1.frame.slots w.baseSlot = w.fst.frame.slots w.baseSlot :=
    fresh1.slots w.baseSlot inp.baseBelow
  have s1Same : fst1.frame.slots w.slot1 = w.fst.frame.slots w.slot1 :=
    fresh1.slots w.slot1 inp.slot1Below
  obtain ⟨fst2, reach2, fresh2⟩ :=
    wordToBytes_reaches
      ⟨w.flat, w.mid, w.after, w.len1, w.baseSlot, w.baseOff + width.bytes, .slot w.slot1, w.code1,
        fst1⟩
      (by simpa [wb] using inp.highOk)
      { bits := width.valid, small := show w.len1 ≤ width.bits / 8 by omega
        wordBelow := fun _ h => by
          cases h
          exact Nat.lt_of_lt_of_le inp.slot1Below g1
        dstBelow := Nat.lt_of_lt_of_le inp.baseBelow g1
        fits := by
          dsimp only
          rw [baseSame]
          omega
        writable := by
          dsimp only
          rw [baseSame, ← Nat.add_assoc, fresh1.mem, writable_writeBytes]
          exact writable_within inp.writable (start := width.bytes) (len := w.len1) (by omega) }
  dsimp only at reach2 fresh2
  refine
    ⟨fst2, reach1.seq reach2,
      { slots := fun m hm => by rw [fresh2.slots m (Nat.lt_of_lt_of_le hm g1), fresh1.slots m hm]
        dataAddr := fresh2.dataAddr.trans fresh1.dataAddr
        mem := by
          dsimp only
          rw [fresh2.mem, fresh1.mem, Operand.eval_slot, Operand.eval_slot, baseSame, s1Same, ←
            Nat.add_assoc,
            show
              (w.fst.frame.slots w.baseSlot).toNat + w.baseOff + width.bytes =
                (w.fst.frame.slots w.baseSlot).toNat + w.baseOff +
                  (Memory.natBytes (w.fst.frame.slots w.slot0).toNat width.bytes).length
              by simp [Memory.natBytes_length],
            writeBytes_append]
        world := fresh2.world.trans fresh1.world, cost := fresh2.cost.trans fresh1.cost }⟩

end Millipede.Lower.Sim

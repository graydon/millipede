module

public import Millipede.Format.Code
public import Std.Tactic.Do
public import Std.WP

@[expose] public section

/-!
# UTF-8 validation, decoding and encoding

This module gives three functions over byte slices `&[U8; N]`, for every `N < 2 ^ 32`, whose
contracts are stated with Lean's own UTF-8 definitions. `validate` returns
`ByteArray.validateUTF8` of the slice's bytes, which is true exactly when the bytes are
`List.utf8Encode cs` for some list of characters `cs`. `decodeAt` returns the scalar value whose
encoding starts at an index, and the length of that encoding, as `ByteArray.utf8DecodeChar?` gives
them, or `⟨0, 0⟩` when no encoding starts there. `encode` writes `String.utf8EncodeChar` of a
Unicode scalar value at a position of an output slice.

The decoder reads the first byte, which fixes the length of the form, checks that each further
byte is a continuation byte, assembles the value and rejects overlong forms, surrogates and values
above `0x10FFFF`, the steps of Lean's decoder, and its proof reads the bitwise assembly of the
value as a sum of natural numbers. `decodeSpec_eq_iff`
and `decodeSpec_len_eq_zero` state the decoder against the encoder, and `valid_none` and
`valid_some` are the step of the validator's loop, which decodes one scalar value at a time.

## Theorem map

`decodeAt.spec` rests on `decodeSpec_eq`, which reads the decoder's bitwise assembly through
`val2_eq`, `val3_eq` and `val4_eq` and the cases `ofChar?_one` to `ofChar?_four`. `validate.spec`
rests on `valid_nil`, `valid_none` and `valid_some`, which use `decodeSpec_eq_iff` and
`decodeSpec_len_eq_zero`. `encode.spec` rests on `enc_ofNat` and the write lemmas `writes1` to
`writes4`.
-/

namespace Millipede.Lib.Utf8

open Millipede Millipede.Format Std.WP

set_option experimental.vcgen true

/-- A decoded scalar value and the length of its encoding. This is data, the result of
`decodeAt`. -/
structure Decoded where
  /-- the scalar value, or 0 when no encoding starts at the index -/
  val : UInt64
  /-- the length of the encoding in bytes, or 0 when there is none -/
  len : usize
deriving Data, DecidableEq, Repr, Inhabited

/-- A character's value and the length of its encoding, or `⟨0, 0⟩`. -/
def ofChar? : Option Char → Decoded
  | some c => ⟨c.val.toUInt64, c.utf8Size.toUInt64⟩
  | none => ⟨0, 0⟩

/-- The decoding of the scalar value whose encoding starts at `i` in `B`, as Lean's
`ByteArray.utf8DecodeChar?` gives it: the value and the length of its encoding, or `Decoded.mk 0 0`. -/
def decodeSpec (B : ByteArray) (i : Nat) : Decoded :=
  ofChar? (B.utf8DecodeChar? i)

open ByteArray.utf8DecodeChar?

/-- The value of a two-byte form. -/
def val2 (w x : UInt8) : UInt64 := (w &&& 0x1f).toUInt64 <<< 6 ||| (x &&& 0x3f).toUInt64

/-- The value of a three-byte form. -/
def val3 (w x y : UInt8) : UInt64 :=
  (w &&& 0x0f).toUInt64 <<< 12 ||| (x &&& 0x3f).toUInt64 <<< 6 ||| (y &&& 0x3f).toUInt64

/-- The value of a four-byte form. -/
def val4 (w x y z : UInt8) : UInt64 :=
  (w &&& 0x07).toUInt64 <<< 18 ||| (x &&& 0x3f).toUInt64 <<< 12 ||| (y &&& 0x3f).toUInt64 <<< 6 |||
    (z &&& 0x3f).toUInt64

/-! ## The decoder against Lean's decoder -/

/-- An or of bits that do not overlap is a sum. -/
theorem orAdd (x y k : Nat) (hx : x % 2 ^ k = 0) (hy : y < 2 ^ k) : x ||| y = x + y := by
  obtain ⟨q, rfl⟩ : ∃ q, x = 2 ^ k * q := ⟨x / 2 ^ k, by rw [Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hx)]⟩
  rw [Nat.two_pow_add_eq_or_of_lt hy]

theorem or6 (x y : Nat) (hx : x % 64 = 0) (hy : y < 64) : x ||| y = x + y := orAdd x y 6 hx hy
theorem or12 (x y : Nat) (hx : x % 4096 = 0) (hy : y < 4096) : x ||| y = x + y := orAdd x y 12 hx hy
theorem or18 (x y : Nat) (hx : x % 262144 = 0) (hy : y < 262144) : x ||| y = x + y := orAdd x y 18 hx hy

/-- A mask of the low bits of a byte is a remainder. -/
theorem mask (w : UInt8) (n : Nat) (m : UInt8) (hm : m.toNat = 2 ^ n - 1) :
    (w &&& m).toNat = w.toNat % 2 ^ n := by
  rw [UInt8.toNat_and, hm, Nat.and_two_pow_sub_one_eq_mod]

theorem n2 (w x : UInt8) : (val2 w x).toNat = w.toNat % 32 * 64 + x.toNat % 64 ∧
    (assemble₂Unchecked w x).toNat = w.toNat % 32 * 64 + x.toNat % 64 := by
  have h1 := mask w 5 0x1f rfl
  have h2 := mask x 6 0x3f rfl
  simp only [val2, assemble₂Unchecked, UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt32.toNat_or,
    UInt32.toNat_shiftLeft, UInt8.toNat_toUInt64, UInt8.toNat_toUInt32, h1, h2, Nat.shiftLeft_eq, UInt64.reduceToNat, UInt32.reduceToNat, Nat.reduceMod, Nat.reducePow]
  simp (disch := omega) only [or6]
  omega

theorem n3 (w x y : UInt8) : (val3 w x y).toNat = w.toNat % 16 * 4096 + x.toNat % 64 * 64 + y.toNat % 64 ∧
    (assemble₃Unchecked w x y).toNat = w.toNat % 16 * 4096 + x.toNat % 64 * 64 + y.toNat % 64 := by
  have h1 := mask w 4 0x0f rfl
  have h2 := mask x 6 0x3f rfl
  have h3 := mask y 6 0x3f rfl
  simp only [val3, assemble₃Unchecked, UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt32.toNat_or,
    UInt32.toNat_shiftLeft, UInt8.toNat_toUInt64, UInt8.toNat_toUInt32, h1, h2, h3, Nat.shiftLeft_eq, UInt64.reduceToNat, UInt32.reduceToNat, Nat.reduceMod, Nat.reducePow]
  simp (disch := omega) only [or6, or12]
  omega

theorem n4 (w x y z : UInt8) : (val4 w x y z).toNat =
      w.toNat % 8 * 262144 + x.toNat % 64 * 4096 + y.toNat % 64 * 64 + z.toNat % 64 ∧
    (assemble₄Unchecked w x y z).toNat =
      w.toNat % 8 * 262144 + x.toNat % 64 * 4096 + y.toNat % 64 * 64 + z.toNat % 64 := by
  have h1 := mask w 3 0x07 rfl
  have h2 := mask x 6 0x3f rfl
  have h3 := mask y 6 0x3f rfl
  have h4 := mask z 6 0x3f rfl
  simp only [val4, assemble₄Unchecked, UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt32.toNat_or,
    UInt32.toNat_shiftLeft, UInt8.toNat_toUInt64, UInt8.toNat_toUInt32, h1, h2, h3, h4, Nat.shiftLeft_eq, UInt64.reduceToNat, UInt32.reduceToNat, Nat.reduceMod, Nat.reducePow]
  simp (disch := omega) only [or6, or12, or18]
  omega

theorem val2_eq (w x : UInt8) : val2 w x = (assemble₂Unchecked w x).toUInt64 := by
  rw [← UInt64.toNat_inj, UInt32.toNat_toUInt64, (n2 w x).1, (n2 w x).2]

theorem val3_eq (w x y : UInt8) : val3 w x y = (assemble₃Unchecked w x y).toUInt64 := by
  rw [← UInt64.toNat_inj, UInt32.toNat_toUInt64, (n3 w x y).1, (n3 w x y).2]

theorem val4_eq (w x y z : UInt8) : val4 w x y z = (assemble₄Unchecked w x y z).toUInt64 := by
  rw [← UInt64.toNat_inj, UInt32.toNat_toUInt64, (n4 w x y z).1, (n4 w x y z).2]

theorem asm2_le (w x : UInt8) : assemble₂Unchecked w x ≤ 0x7ff := by
  rw [UInt32.le_iff_toNat_le, (n2 w x).2]; simp; omega

theorem asm3_le (w x y : UInt8) : assemble₃Unchecked w x y ≤ 0xffff := by
  rw [UInt32.le_iff_toNat_le, (n3 w x y).2]; simp; omega

set_option maxRecDepth 8192 in
/-- A byte whose top bit is clear is an ASCII character. -/
theorem ascii_le (w : UInt8) (h : w &&& 0x80 = 0) : w.toUInt32 ≤ 0x7f := by
  have := (by decide : ∀ n, n < 256 → n.toUInt8 &&& 0x80 = 0 → n.toUInt8.toUInt32 ≤ 0x7f)
  simpa using this w.toNat w.toNat_lt (by simpa using h)

theorem ofChar?_one (w : UInt8) (h : parseFirstByte w = .done) (h0 : w &&& 0x80 = 0) :
    ofChar? (assemble₁ w h) = ⟨w.toUInt64, 1⟩ := by
  have := ascii_le w h0
  simp [assemble₁, ofChar?, Char.utf8Size, this]

theorem ofChar?_two (w x : UInt8) :
    ofChar? (assemble₂ w x) =
      if x &&& 0xc0 = 0x80 then (if val2 w x < 0x80 then ⟨0, 0⟩ else ⟨val2 w x, 2⟩) else ⟨0, 0⟩ := by
  have := asm2_le w x
  simp only [assemble₂, isInvalidContinuationByte, val2_eq]
  by_cases hx : x &&& 0xc0 = 0x80 <;>
    simp [hx, ofChar?, Char.utf8Size, UInt64.lt_iff_toNat_lt, UInt32.lt_iff_toNat_lt,
      UInt32.le_iff_toNat_le] at this ⊢
  by_cases hr : (assemble₂Unchecked w x).toNat < 128 <;> simp [hr, Char.toNat]
  repeat' split
  all_goals first | rfl | omega

theorem ofChar?_three (w x y : UInt8) :
    ofChar? (assemble₃ w x y) =
      if ¬x &&& 0xc0 = 0x80 ∨ ¬y &&& 0xc0 = 0x80 then ⟨0, 0⟩
      else if val3 w x y < 0x800 then ⟨0, 0⟩
      else if 0xd800 ≤ val3 w x y ∧ val3 w x y ≤ 0xdfff then ⟨0, 0⟩
      else ⟨val3 w x y, 3⟩ := by
  have := asm3_le w x y
  simp only [assemble₃, isInvalidContinuationByte, val3_eq]
  by_cases hx : x &&& 0xc0 = 0x80 <;> by_cases hy : y &&& 0xc0 = 0x80 <;>
    simp [hx, hy, ofChar?, Char.utf8Size, UInt64.lt_iff_toNat_lt, UInt32.lt_iff_toNat_lt,
      UInt32.le_iff_toNat_le, UInt64.le_iff_toNat_le] at this ⊢
  by_cases hr : (assemble₃Unchecked w x y).toNat < 0x800 <;>
    by_cases hs : 0xd800 ≤ (assemble₃Unchecked w x y).toNat ∧ (assemble₃Unchecked w x y).toNat ≤ 0xdfff <;>
    simp [hr, hs]
  repeat' split
  all_goals first | rfl | omega

theorem ofChar?_four (w x y z : UInt8) :
    ofChar? (assemble₄ w x y z) =
      if (¬x &&& 0xc0 = 0x80 ∨ ¬y &&& 0xc0 = 0x80) ∨ ¬z &&& 0xc0 = 0x80 then ⟨0, 0⟩
      else if val4 w x y z < 0x10000 then ⟨0, 0⟩
      else if 0x10ffff < val4 w x y z then ⟨0, 0⟩
      else ⟨val4 w x y z, 4⟩ := by
  simp only [assemble₄, isInvalidContinuationByte, val4_eq]
  by_cases hx : x &&& 0xc0 = 0x80 <;> by_cases hy : y &&& 0xc0 = 0x80 <;>
    by_cases hz : z &&& 0xc0 = 0x80 <;>
    simp [hx, hy, hz, ofChar?, Char.utf8Size, UInt64.lt_iff_toNat_lt, UInt32.lt_iff_toNat_lt,
      UInt32.le_iff_toNat_le]
  by_cases hr : (assemble₄Unchecked w x y z).toNat < 0x10000 <;>
    by_cases hs : 0x10ffff < (assemble₄Unchecked w x y z).toNat <;> simp [hr, hs]
  repeat' split
  all_goals first | rfl | omega

@[simp] theorem ofChar?_none : ofChar? none = ⟨0, 0⟩ := rfl

/-- The decoder on the bytes `w x y z` at a position with `n` bytes from it to the end. -/
def dec (n : Nat) (w x y z : UInt8) : Decoded :=
  if w &&& 0x80 = 0 then ⟨w.toUInt64, 1⟩
  else if w &&& 0xe0 = 0xc0 then
    if 1 < n then
      if x &&& 0xc0 = 0x80 then
        if val2 w x < 0x80 then ⟨0, 0⟩ else ⟨val2 w x, 2⟩
      else ⟨0, 0⟩
    else ⟨0, 0⟩
  else if w &&& 0xf0 = 0xe0 then
    if 2 < n then
      if ¬x &&& 0xc0 = 0x80 ∨ ¬y &&& 0xc0 = 0x80 then ⟨0, 0⟩
      else if val3 w x y < 0x800 then ⟨0, 0⟩
      else if 0xd800 ≤ val3 w x y ∧ val3 w x y ≤ 0xdfff then ⟨0, 0⟩
      else ⟨val3 w x y, 3⟩
    else ⟨0, 0⟩
  else if w &&& 0xf8 = 0xf0 then
    if 3 < n then
      if (¬x &&& 0xc0 = 0x80 ∨ ¬y &&& 0xc0 = 0x80) ∨ ¬z &&& 0xc0 = 0x80 then ⟨0, 0⟩
      else if val4 w x y z < 0x10000 then ⟨0, 0⟩
      else if 0x10ffff < val4 w x y z then ⟨0, 0⟩
      else ⟨val4 w x y z, 4⟩
    else ⟨0, 0⟩
  else ⟨0, 0⟩

/-- The decoder reads a byte after the first only when the slice has it. -/
theorem dec_congr {n : Nat} {w x y z x' y' z' : UInt8} (hx : 1 < n → x = x') (hy : 2 < n → y = y')
    (hz : 3 < n → z = z') : dec n w x y z = dec n w x' y' z' := by
  unfold dec
  by_cases h1 : 1 < n
  · rw [hx h1]
    by_cases h2 : 2 < n
    · rw [hy h2]
      by_cases h3 : 3 < n
      · rw [hz h3]
      · simp only [h3, ite_false]
    · simp only [h2, show ¬3 < n by omega, ite_false]
  · simp only [h1, show ¬2 < n by omega, show ¬3 < n by omega, ite_false]

/-- Lean's decoder, in the form the decoder computes it. -/
theorem decodeSpec_eq (B : ByteArray) (i : Nat) (b : Nat → UInt8) (h : i < B.size)
    (hb : ∀ k (hk : k < B.size), B[k] = b k) :
    decodeSpec B i = dec (B.size - i) (b i) (b (i + 1)) (b (i + 2)) (b (i + 3)) := by
  unfold decodeSpec ByteArray.utf8DecodeChar?
  simp only [h, ↓reduceDIte]
  split
  all_goals rename_i heq
  all_goals simp only [hb, parseFirstByte] at heq
  all_goals repeat' split at heq
  all_goals try (simp at heq; done)
  all_goals have hk : ∀ k, (k < B.size - i) = (i + k < B.size) := fun k => propext (by omega)
  all_goals simp_all [dec, apply_ite ofChar?, ofChar?_one, ofChar?_two, ofChar?_three,
    ofChar?_four]

/-! ## The decoding against the encoding -/

/-- Decoding at `i` is decoding the list from `i` on. -/
theorem decodeChar_drop (L : List UInt8) (i : Nat) :
    L.toByteArray.utf8DecodeChar? i = (L.drop i).toByteArray.utf8DecodeChar? 0 := by
  by_cases h : i ≤ L.length
  · rw [ByteArray.utf8DecodeChar?_eq_utf8DecodeChar?_extract]
    congr 1
    have e : L.toByteArray = (L.take i).toByteArray ++ (L.drop i).toByteArray := by
      rw [← List.toByteArray_append, List.take_append_drop]
    rw [e, ByteArray.extract_append_eq_right] <;>
      simp [List.size_toByteArray, ByteArray.size_append]; omega
  · have h1 : ¬i < L.toByteArray.size := by simp [List.size_toByteArray]; omega
    have h2 : ¬0 < (L.drop i).toByteArray.size := by simp [List.size_toByteArray]; omega
    simp only [ByteArray.utf8DecodeChar?, h1, h2, ↓reduceDIte]

/-- A list of bytes starts with the encoding of `c` exactly when it decodes to `c`. -/
theorem decodeChar_eq_some_iff (M : List UInt8) (c : Char) :
    M.toByteArray.utf8DecodeChar? 0 = some c ↔ String.utf8EncodeChar c <+: M := by
  constructor
  · intro h
    obtain ⟨l, hl⟩ := ByteArray.exists_of_utf8DecodeChar?_eq_some h
    have := congrArg (fun b : ByteArray => b.data.toList) hl
    simp only [List.toList_data_toByteArray, ByteArray.toList_data_append] at this
    exact ⟨_, this.symm⟩
  · rintro ⟨t, rfl⟩
    rw [List.toByteArray_append, ByteArray.utf8DecodeChar?_utf8EncodeChar_append]

theorem ofChar?_some_inj {c c' : Char} :
    ofChar? (some c) = ofChar? (some c') ↔ c = c' := by
  constructor
  · intro h
    simp only [ofChar?, Decoded.mk.injEq] at h
    exact Char.ext (UInt32.toUInt64_inj.mp h.1)
  · rintro rfl; rfl

theorem ofChar?_len_ne_zero (c : Char) : (ofChar? (some c)).len ≠ 0 := by
  have := c.utf8Size_pos
  have := c.utf8Size_le_four
  simp only [ofChar?, ne_eq, ← UInt64.toNat_inj, UInt64.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega)]; simp; omega

/-- The decoder gives `c` and the length of its encoding exactly when the bytes from `i` start
with the encoding of `c`. -/
theorem decodeSpec_eq_iff (L : List UInt8) (i : Nat) (c : Char) :
    decodeSpec L.toByteArray i = ⟨c.val.toUInt64, c.utf8Size.toUInt64⟩ ↔
      String.utf8EncodeChar c <+: L.drop i := by
  rw [← decodeChar_eq_some_iff, ← decodeChar_drop, decodeSpec]
  show _ = ofChar? (some c) ↔ _
  cases h : L.toByteArray.utf8DecodeChar? i with
  | none => simp only [ofChar?, Decoded.mk.injEq, reduceCtorEq, iff_false]; exact fun ⟨_, h2⟩ =>
      ofChar?_len_ne_zero c (by simp [ofChar?, ← h2])
  | some c' => rw [ofChar?_some_inj, Option.some.injEq]

/-- The decoder fails exactly when the bytes from `i` start with the encoding of no character. -/
theorem decodeSpec_len_eq_zero (L : List UInt8) (i : Nat) :
    (decodeSpec L.toByteArray i).len = 0 ↔ ∀ c : Char, ¬String.utf8EncodeChar c <+: L.drop i := by
  simp only [← decodeChar_eq_some_iff, ← decodeChar_drop, decodeSpec]
  cases h : L.toByteArray.utf8DecodeChar? i with
  | none => simp [ofChar?]
  | some c' => simpa using ofChar?_len_ne_zero c'

/-! ## Validation, one scalar value at a time -/

theorem valid_nil : ([] : List UInt8).toByteArray.validateUTF8 = true :=
  ByteArray.validateUTF8_eq_true_iff.mpr ByteArray.isValidUTF8_empty

/-- Bytes from `p` that start with no encoded character are not valid UTF-8. -/
theorem valid_none (L : List UInt8) (p : Nat) (hp : p < L.length)
    (h : (decodeSpec L.toByteArray p).len = 0) : (L.drop p).toByteArray.validateUTF8 = false := by
  rw [ByteArray.validateUTF8_eq_false_iff]
  rintro ⟨m, hm⟩
  rw [decodeSpec_len_eq_zero] at h
  cases m with
  | nil =>
    have := congrArg ByteArray.size hm
    simp [List.size_toByteArray, List.utf8Encode_nil] at this; omega
  | cons c m =>
    apply h c
    rw [← decodeChar_eq_some_iff, hm, List.utf8DecodeChar?_utf8Encode_cons]

/-- Bytes from `p` that start with an encoded character are valid exactly when the bytes after
it are. -/
theorem valid_some (L : List UInt8) (p : Nat) (h : (decodeSpec L.toByteArray p).len ≠ 0) :
    p + (decodeSpec L.toByteArray p).len.toNat ≤ L.length ∧
      (L.drop p).toByteArray.validateUTF8 =
        (L.drop (p + (decodeSpec L.toByteArray p).len.toNat)).toByteArray.validateUTF8 := by
  cases hc : L.toByteArray.utf8DecodeChar? p with
  | none => simp [decodeSpec, hc, ofChar?] at h
  | some c =>
    have hd : decodeSpec L.toByteArray p = ⟨c.val.toUInt64, c.utf8Size.toUInt64⟩ := by
      simp [decodeSpec, hc, ofChar?]
    obtain ⟨t, ht⟩ := (decodeSpec_eq_iff L p c).mp hd
    have h4 := c.utf8Size_le_four
    have := c.utf8Size_pos
    have hn : c.utf8Size.toUInt64.toNat = c.utf8Size := by
      simp only [Nat.toUInt64_eq]; exact UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt h4 (by decide))
    have hl := congrArg List.length ht
    simp only [List.length_append, String.length_utf8EncodeChar, List.length_drop] at hl
    rw [hd, hn]
    refine ⟨by omega, ?_⟩
    have ht' : L.drop (p + c.utf8Size) = t := by
      rw [← List.drop_drop, ← ht, ← String.length_utf8EncodeChar, List.drop_left]
    rw [ht', ← ht, List.toByteArray_append, ← List.utf8Encode_singleton]
    cases h1 : ByteArray.validateUTF8 ([c].utf8Encode ++ t.toByteArray) <;>
      cases h2 : t.toByteArray.validateUTF8 <;>
      simp_all [ByteArray.validateUTF8_eq_true_iff, ByteArray.validateUTF8_eq_false_iff,
        ByteArray.isValidUTF8_utf8Encode_singleton_append_iff]

/-! ## Encoding -/

/-- The length of the encoding of the scalar value `c`. -/
def scalarSize (c : Nat) : Nat :=
  if c < 0x80 then 1 else if c < 0x800 then 2 else if c < 0x10000 then 3 else 4

@[mp_auto] theorem scalarSize_le (c : Nat) : scalarSize c ≤ 4 := by
  unfold scalarSize; split <;> (try split) <;> (try split) <;> omega

theorem val_ofNat (c : UInt64) (h : c.toNat.isValidChar) :
    (Char.ofNat c.toNat).val.toUInt64 = c := by
  have : c.toNat < 2 ^ 32 := by omega
  simp [Char.ofNat, h, Char.ofNatAux, ← UInt64.toNat_inj]

theorem utf8Size_ofNat (c : UInt64) (h : c.toNat.isValidChar) :
    (Char.ofNat c.toNat).utf8Size = scalarSize c.toNat := by
  have hv : (Char.ofNat c.toNat).val.toNat = c.toNat := by
    rw [← UInt32.toNat_toUInt64, val_ofNat c h]
  unfold Char.utf8Size scalarSize
  simp only [UInt32.le_iff_toNat_le, hv, UInt32.toNat_ofNatLT]
  repeat' split
  all_goals omega

theorem toUInt64_lt_iff (v : UInt32) : (v.toUInt64 < 0x80 ↔ v ≤ 0x7f) ∧
    (v.toUInt64 < 0x800 ↔ v ≤ 0x7ff) ∧ (v.toUInt64 < 0x10000 ↔ v ≤ 0xffff) := by
  simp only [UInt64.lt_iff_toNat_lt, UInt32.le_iff_toNat_le, UInt32.toNat_toUInt64,
    UInt64.reduceToNat, UInt32.reduceToNat]
  omega

theorem toUInt64_shift (v : UInt32) : (v.toUInt64 >>> 6).toUInt8 = (v >>> 6).toUInt8 ∧
    (v.toUInt64 >>> 12).toUInt8 = (v >>> 12).toUInt8 ∧
    (v.toUInt64 >>> 18).toUInt8 = (v >>> 18).toUInt8 ∧ v.toUInt64.toUInt8 = v.toUInt8 := by
  simp [← UInt8.toNat_inj, UInt64.toNat_shiftRight, UInt32.toNat_shiftRight,
    Nat.shiftRight_eq_div_pow]

/-- The encoding of a scalar value, in the form the encoder computes it. -/
theorem enc_ofNat (c : UInt64) (h : c.toNat.isValidChar) :
    String.utf8EncodeChar (Char.ofNat c.toNat) =
      if c < 0x80 then [c.toUInt8]
      else if c < 0x800 then [(c >>> 6).toUInt8 &&& 0x1f ||| 0xc0, c.toUInt8 &&& 0x3f ||| 0x80]
      else if c < 0x10000 then
        [(c >>> 12).toUInt8 &&& 0x0f ||| 0xe0, (c >>> 6).toUInt8 &&& 0x3f ||| 0x80,
          c.toUInt8 &&& 0x3f ||| 0x80]
      else
        [(c >>> 18).toUInt8 &&& 0x07 ||| 0xf0, (c >>> 12).toUInt8 &&& 0x3f ||| 0x80,
          (c >>> 6).toUInt8 &&& 0x3f ||| 0x80, c.toUInt8 &&& 0x3f ||| 0x80] := by
  rw [String.utf8EncodeChar_eq_utf8EncodeCharFast, String.utf8EncodeCharFast]
  have hc := val_ofNat c h
  generalize (Char.ofNat c.toNat).val = v at hc ⊢
  subst hc
  obtain ⟨l1, l2, l3⟩ := toUInt64_lt_iff v
  obtain ⟨s1, s2, s3, s4⟩ := toUInt64_shift v
  simp only [l1, l2, l3, s1, s2, s3, s4]

theorem writes1 {N : Nat} (d : Slots UInt8 N) (p : Nat) (a : UInt8) :
    Writes d (d.setCell p (some a)) p [a] := by
  simpa using (Writes.nil d p).snoc a

theorem writes2 {N : Nat} (d : Slots UInt8 N) (p : Nat) (a b : UInt8) :
    Writes d ((d.setCell p (some a)).setCell (p + 1) (some b)) p [a, b] := by
  simpa using (writes1 d p a).snoc b

theorem writes3 {N : Nat} (d : Slots UInt8 N) (p : Nat) (a b e : UInt8) :
    Writes d (((d.setCell p (some a)).setCell (p + 1) (some b)).setCell (p + 2) (some e)) p
      [a, b, e] := by
  simpa using (writes2 d p a b).snoc e

theorem writes4 {N : Nat} (d : Slots UInt8 N) (p : Nat) (a b e f : UInt8) :
    Writes d ((((d.setCell p (some a)).setCell (p + 1) (some b)).setCell (p + 2) (some e)).setCell
      (p + 3) (some f)) p [a, b, e, f] := by
  simpa using (writes3 d p a b e).snoc f

/-! ## The functions -/

theorem bytes_size {N : Nat} (s : Slots UInt8 N) (len : Nat) :
    (Slots.bytes s len).toByteArray.size = len := by
  simp [List.size_toByteArray]

theorem bytes_get {N : Nat} (s : Slots UInt8 N) (len k : Nat)
    (h : k < (Slots.bytes s len).toByteArray.size) :
    (Slots.bytes s len).toByteArray[k] = (s.cell k).getD 0 := by
  simp [List.getElem_toByteArray, Slots.bytes]

section
variable (N : Nat) (hN : N < 2 ^ 32)
include hN

set_option mp.autoSpec false in
set_option mp.autoSafe false in
/-- The scalar value whose encoding starts at `i`, and the length of the encoding, or `⟨0, 0⟩`. -/
mp def decodeAt (s : &[UInt8; N]) (i : usize)
    ensures result = decodeSpec (Slots.bytes s s.len).toByteArray i : Decoded :=
  if i >= s.len then Decoded.mk 0 0 else
  let w := s[i]
  if w &&& 0x80 == 0 then Decoded.mk w.toUInt64 1
  else if w &&& 0xe0 == 0xc0 then
    if s.len - i <= 1 then Decoded.mk 0 0 else
    let x := s[i + 1]
    if x &&& 0xc0 != 0x80 then Decoded.mk 0 0 else
    let r := ((w &&& 0x1f).toUInt64 <<< 6) ||| (x &&& 0x3f).toUInt64
    if r < 0x80 then Decoded.mk 0 0 else Decoded.mk r 2
  else if w &&& 0xf0 == 0xe0 then
    if s.len - i <= 2 then Decoded.mk 0 0 else
    let x := s[i + 1]
    let y := s[i + 2]
    if x &&& 0xc0 != 0x80 || y &&& 0xc0 != 0x80 then Decoded.mk 0 0 else
    let r := ((w &&& 0x0f).toUInt64 <<< 12) ||| ((x &&& 0x3f).toUInt64 <<< 6) |||
      (y &&& 0x3f).toUInt64
    if r < 0x800 then Decoded.mk 0 0
    else if 0xd800 <= r && r <= 0xdfff then Decoded.mk 0 0
    else Decoded.mk r 3
  else if w &&& 0xf8 == 0xf0 then
    if s.len - i <= 3 then Decoded.mk 0 0 else
    let x := s[i + 1]
    let y := s[i + 2]
    let z := s[i + 3]
    if x &&& 0xc0 != 0x80 || y &&& 0xc0 != 0x80 || z &&& 0xc0 != 0x80 then Decoded.mk 0 0 else
    let r := ((w &&& 0x07).toUInt64 <<< 18) ||| ((x &&& 0x3f).toUInt64 <<< 12) |||
      ((y &&& 0x3f).toUInt64 <<< 6) ||| (z &&& 0x3f).toUInt64
    if r < 0x10000 then Decoded.mk 0 0
    else if 0x10ffff < r then Decoded.mk 0 0
    else Decoded.mk r 4
  else Decoded.mk 0 0

mp prove decodeAt.safe := by
  mp_safe_setup
  mp_safe_split
  all_goals simp only [decide_eq_false_iff_not, UInt64.le_iff_toNat_le, UInt64.toNat_sub, UInt64.toNat_add, UInt64.reduceToNat] at *
  all_goals have := Word.le_max
  all_goals first
    | omega
    | exact ‹∀ (k : Nat), k < _ → Slots.isFull _ k = true› _ (by omega)

mp prove decodeAt.spec := by
  intro s sl i
  apply Spec.triple_of_run
  intro _
  by_cases hi : sl ≤ i
  · have : ¬i.toNat < (Slots.bytes s sl.toNat).toByteArray.size := by
      rw [bytes_size]; rw [UInt64.le_iff_toNat_le] at hi; omega
    simp only [decodeAt, hi, ite_true, decodeSpec, ByteArray.utf8DecodeChar?, this, ↓reduceDIte]
    rfl
  have hsub : (sl - i).toNat = sl.toNat - i.toNat := UInt64.toNat_sub_of_le _ _ (by
    rw [UInt64.le_iff_toNat_le]; rw [UInt64.le_iff_toNat_le] at hi; omega)
  have e : (decodeAt N hN s sl i).run.1 = dec (sl.toNat - i.toNat) ((s.cell i.toNat).getD 0)
      ((s.cell (i + 1).toNat).getD 0) ((s.cell (i + 2).toNat).getD 0)
      ((s.cell (i + 3).toNat).getD 0) := by
    have g : ∀ k : UInt64, k.toNat < 4 → ((sl - i ≤ k) ↔ ¬k.toNat < sl.toNat - i.toNat) := by
      intro k _; rw [UInt64.le_iff_toNat_le, hsub]; omega
    simp only [decodeAt, hi, ite_false, g 1 (by decide), g 2 (by decide), g 3 (by decide), dec, val2,
      val3, val4, UInt64.reduceToNat, apply_ite Id.run, apply_ite Prod.fst, Id.run_pure, ite_not]
    rfl
  rw [e, decodeSpec_eq _ _ (fun k => (s.cell k).getD 0) (by rw [bytes_size]; rw [UInt64.le_iff_toNat_le] at hi; omega)
    (fun k hk => bytes_get s _ k hk), bytes_size]
  have hl : sl.toNat < 2 ^ 64 := sl.toNat_lt
  refine dec_congr ?_ ?_ ?_ <;> intro _ <;> congr 2 <;> simp only [UInt64.toNat_add] <;>
    simp only [UInt64.reduceToNat] <;> omega

set_option mp.autoSpec false in
/-- Whether the slice is valid UTF-8. The loop decodes one scalar value per iteration, from the
position `p`, and stops at the end or at the first failure. -/
mp def validate (s : &[UInt8; N])
    ensures result = (Slots.bytes s s.len).toByteArray.validateUTF8 : Bool := do
  let mut p := 0
  let mut ok := true
  for k in 0...<s.len do
    if p < s.len.toUInt64 then
      let d := decodeAt (&s) p.toUsize
      if d.len == 0 then
        ok := false
        p := s.len.toUInt64
      else
        p := p +% d.len.toUInt64
  ok

mp prove validate.spec := by
  intro s sl
  vcgen [validate] invariants
  · fun done _ st => st.1.toNat ≤ sl.toNat ∧ min done.length sl.toNat ≤ st.1.toNat ∧
      (Slots.bytes s sl.toNat).toByteArray.validateUTF8 =
        (st.2.1 && ((Slots.bytes s sl.toNat).drop st.1.toNat).toByteArray.validateUTF8)
  all_goals (try obtain ⟨rfl, hlt⟩ := range_split ‹List.range _ = _ ++ _ :: _›)
  all_goals simp only [List.length_append, List.length_cons, List.length_nil, List.length_range] at *
  case vc1 => simp
  case vc2 hpre p ok _ ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    rw [show p.toNat = sl.toNat by omega, List.drop_of_length_le (by simp), valid_nil,
      Bool.and_true] at h3
    exact h3.symm
  case vc3 hpre _ _ _ _ _ _ _ _ _ => exact hpre
  case vc4 =>
    rename_i p ok _ ih hp d _ hd hz _ hc
    rw [UInt64.lt_iff_toNat_lt] at hp
    subst hd
    refine ⟨Nat.le_refl _, by omega, ?_⟩
    rw [ih.2.2, valid_none _ _ (by simp; omega) hz]
    simp
  case vc5 =>
    rename_i p ok _ ih hp d _ hd hz _ hc
    rw [UInt64.lt_iff_toNat_lt] at hp
    subst hd
    obtain ⟨hle, hv⟩ := valid_some _ _ hz
    simp only [Slots.bytes_length] at hle
    have e : (p + (decodeSpec (Slots.bytes s sl.toNat).toByteArray p.toNat).len).toNat =
        p.toNat + (decodeSpec (Slots.bytes s sl.toNat).toByteArray p.toNat).len.toNat := by
      rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by have := sl.toNat_lt; omega)
    have h0 : (decodeSpec (Slots.bytes s sl.toNat).toByteArray p.toNat).len.toNat ≠ 0 := by
      intro h; exact hz (UInt64.toNat_inj.mp (h.trans UInt64.toNat_zero.symm))
    rw [e]
    exact ⟨hle, by omega, by rw [ih.2.2, hv]⟩
  case vc6 =>
    rename_i p ok _ ih hp _ _
    rw [UInt64.lt_iff_toNat_lt] at hp
    exact ⟨ih.1, by omega, ih.2.2⟩
  case vc7 =>
    rename_i p ok _ ih _ hc
    rw [Lib.Slice.ofNat_lt_iff _ (by omega)] at hc
    exact ⟨ih.1, by omega, ih.2.2⟩

set_option mp.autoSpec false in
set_option mp.autoSafe false in
/-- Write the encoding of the scalar value `c` at `pos`, and return its length. -/
mp def encode (out : &mut [UInt8; N]) (pos : usize) (c : UInt64)
    requires Nat.isValidChar c ∧ pos + scalarSize c ≤ out.len
    ensures result = (Char.ofNat c).utf8Size ∧
      Writes out out' pos (String.utf8EncodeChar (Char.ofNat c)) : UInt64 := do
  if c < 0x80 then
    out[pos] := c.toUInt8
    return 1
  if c < 0x800 then
    out[pos] := (c >>> 6).toUInt8 &&& 0x1f ||| 0xc0
    out[pos + 1] := c.toUInt8 &&& 0x3f ||| 0x80
    return 2
  if c < 0x10000 then
    out[pos] := (c >>> 12).toUInt8 &&& 0x0f ||| 0xe0
    out[pos + 1] := (c >>> 6).toUInt8 &&& 0x3f ||| 0x80
    out[pos + 2] := c.toUInt8 &&& 0x3f ||| 0x80
    return 3
  out[pos] := (c >>> 18).toUInt8 &&& 0x07 ||| 0xf0
  out[pos + 1] := (c >>> 12).toUInt8 &&& 0x3f ||| 0x80
  out[pos + 2] := (c >>> 6).toUInt8 &&& 0x3f ||| 0x80
  out[pos + 3] := c.toUInt8 &&& 0x3f ||| 0x80
  4

mp prove encode.safe := by mp_auto [scalarSize]

mp prove encode.spec := by
  intro out ol pos c
  apply Spec.triple_of_run
  intro hpre
  have hv : c.toNat.isValidChar := hpre.1.1
  have hl : ol.toNat < 2 ^ 64 := ol.toNat_lt
  have hp := hpre.1.2
  simp only [encode, utf8Size_ofNat c hv, enc_ofNat c hv, scalarSize, UInt64.lt_iff_toNat_lt,
    UInt64.reduceToNat] at hp ⊢
  have e : ∀ k : UInt64, k.toNat < 4 → pos.toNat + k.toNat < 2 ^ 64 →
      (pos + k).toNat = pos.toNat + k.toNat := fun k _ h => by
    rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt h
  by_cases h1 : c.toNat < 128
  · simp only [h1, ite_true] at hp ⊢
    exact ⟨rfl, writes1 _ _ _⟩
  by_cases h2 : c.toNat < 2048
  · simp only [h1, h2, ite_true, ite_false] at hp ⊢
    rw [e 1 (by decide) (by simp; omega)]
    exact ⟨rfl, writes2 _ _ _ _⟩
  by_cases h3 : c.toNat < 65536
  · simp only [h1, h2, h3, ite_true, ite_false] at hp ⊢
    rw [e 1 (by decide) (by simp; omega), e 2 (by decide) (by simp; omega)]
    exact ⟨rfl, writes3 _ _ _ _ _⟩
  · simp only [h1, h2, h3, ite_false] at hp ⊢
    rw [e 1 (by decide) (by simp; omega), e 2 (by decide) (by simp; omega),
      e 3 (by decide) (by simp; omega)]
    exact ⟨rfl, writes4 _ _ _ _ _ _⟩

end

end Millipede.Lib.Utf8

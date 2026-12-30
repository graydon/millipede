module

public import Millipede.Lib.Codec
import Millipede.Lib.Proof

/-!
# RFC 3629 UTF-8 validation, scalar decoding, and encoding

This module defines a pure RFC 3629 UTF-8 specification over `List UInt8` together with verified
executable implementations over slices and readers. Every specification function recurses
structurally over lists so kernel reduction and `decide` evaluate it directly.

The pure specification rejects every ill-formed byte sequence forbidden by RFC 3629: overlong
encodings (`0xC0..0xC1`, `0xE0 0x80..0x9F`, and `0xF0 0x80..0x8F`), UTF-16 surrogates
(`U+D800..U+DFFF`, encoded as `0xED 0xA0..0xBF`), scalar values above `U+10FFFF` (`0xF4 0x90..`
and `0xF5..`), truncated sequences, and non-continuation trailing bytes outside `0x80..0xBF`.

The main pure theorems are `decodeScalarSpec_encodeScalarSpec`, `encodeScalarSpec_decodeScalarSpec`,
`decodeScalarSpec_isUnicodeScalar`, `decodeScalarSpec_unique`, `isValidUtf8Spec_iff_decodeAllSpec`,
`decodeAllSpec_encodeAllSpec`, `encodeAllSpec_decodeAllSpec`, and `utf8ScalarCodec`. The verified
executable functions are `isAscii`, `nextScalar`, `countScalars`, `validateUtf8`, and
`encodeScalar`, each proved to refine its pure specification in both the success and rejection
directions.
-/

set_option experimental.vcgen true
set_option mp.autoProve false

namespace Millipede.Lib.Utf8

open Millipede
open Millipede.Lib
open Millipede.Lib.Codec

/-! ## RFC 3629 byte and scalar constants -/

/-- Highest single-byte ASCII code unit (`0x7F`, `U+007F`). -/
public abbrev asciiMax : UInt8 :=
  0x7F

/-- Lowest UTF-8 continuation byte (`0x80`). -/
public abbrev contMin : UInt8 :=
  0x80

/-- Highest UTF-8 continuation byte (`0xBF`). -/
public abbrev contMax : UInt8 :=
  0xBF

/-- Bitmask extracting the six payload bits of a continuation byte (`0x3F`). -/
public abbrev contMask : UInt8 :=
  0x3F

/-- 32-bit bitmask extracting six payload bits during encoding (`0x3F`). -/
public abbrev contMask32 : UInt32 :=
  0x3F

/-- High tag bits of a UTF-8 continuation byte (`0x80`). -/
public abbrev contTag : UInt8 :=
  0x80

/-- Lowest valid leading byte of a 2-byte UTF-8 sequence (`0xC2`), rejecting overlong `0xC0..0xC1`. -/
public abbrev lead2Min : UInt8 :=
  0xC2

/-- Highest valid leading byte of a 2-byte UTF-8 sequence (`0xDF`). -/
public abbrev lead2Max : UInt8 :=
  0xDF

/-- Bitmask extracting the five payload bits of a 2-byte leading byte (`0x1F`). -/
public abbrev lead2Mask : UInt8 :=
  0x1F

/-- High tag bits of a 2-byte leading byte (`0xC0`). -/
public abbrev lead2Tag : UInt8 :=
  0xC0

/-- Lowest leading byte of a 3-byte UTF-8 sequence (`0xE0`). -/
public abbrev lead3Min : UInt8 :=
  0xE0

/-- Highest leading byte of a 3-byte UTF-8 sequence (`0xEF`). -/
public abbrev lead3Max : UInt8 :=
  0xEF

/-- Bitmask extracting the four payload bits of a 3-byte leading byte (`0x0F`). -/
public abbrev lead3Mask : UInt8 :=
  0x0F

/-- High tag bits of a 3-byte leading byte (`0xE0`). -/
public abbrev lead3Tag : UInt8 :=
  0xE0

/-- Lowest valid second byte after `0xE0` (`0xA0`), rejecting overlong 3-byte sequences. -/
public abbrev lead3E0Min : UInt8 :=
  0xA0

/-- Leading byte introducing the surrogate boundary (`0xED`). -/
public abbrev lead3Surrogate : UInt8 :=
  0xED

/-- Highest valid second byte after `0xED` (`0x9F`), rejecting UTF-16 surrogates `U+D800..U+DFFF`. -/
public abbrev lead3EdMax : UInt8 :=
  0x9F

/-- Lowest leading byte of a 4-byte UTF-8 sequence (`0xF0`). -/
public abbrev lead4Min : UInt8 :=
  0xF0

/-- Highest valid leading byte of a 4-byte UTF-8 sequence (`0xF4`), rejecting `0xF5..0xFF`. -/
public abbrev lead4Max : UInt8 :=
  0xF4

/-- Bitmask extracting the three payload bits of a 4-byte leading byte (`0x07`). -/
public abbrev lead4Mask : UInt8 :=
  0x07

/-- High tag bits of a 4-byte leading byte (`0xF0`). -/
public abbrev lead4Tag : UInt8 :=
  0xF0

/-- Lowest valid second byte after `0xF0` (`0x90`), rejecting overlong 4-byte sequences. -/
public abbrev lead4F0Min : UInt8 :=
  0x90

/-- Highest valid second byte after `0xF4` (`0x8F`), rejecting scalars above `U+10FFFF`. -/
public abbrev lead4F4Max : UInt8 :=
  0x8F

/-- Highest Unicode scalar encoded in 1 UTF-8 byte (`U+007F`). -/
public abbrev scalar1Max : UInt32 :=
  0x7F

/-- Highest Unicode scalar encoded in 2 UTF-8 bytes (`U+07FF`). -/
public abbrev scalar2Max : UInt32 :=
  0x7FF

/-- Lowest UTF-16 surrogate code point, forbidden in UTF-8 (`U+D800`). -/
public abbrev surrogateMin : UInt32 :=
  0xD800

/-- Highest UTF-16 surrogate code point, forbidden in UTF-8 (`U+DFFF`). -/
public abbrev surrogateMax : UInt32 :=
  0xDFFF

/-- Highest Unicode scalar encoded in 3 UTF-8 bytes (`U+FFFF`). -/
public abbrev scalar3Max : UInt32 :=
  0xFFFF

/-- Highest Unicode scalar value (`U+10FFFF`). -/
public abbrev scalarMax : UInt32 :=
  0x10FFFF

/-! ## Pure RFC 3629 specification -/

/-- True when `b` is a valid UTF-8 continuation byte in `0x80..0xBF`. -/
@[expose]
public def isContByte (b : UInt8) : Bool :=
  contMin ≤ b && b ≤ contMax

/-- True when `b1` is a valid second byte for a 3-byte UTF-8 sequence starting with `b0`. -/
@[expose]
public def validLead3Second (b0 b1 : UInt8) : Bool :=
  if b0 == lead3Min then lead3E0Min ≤ b1 && b1 ≤ contMax
  else if b0 == lead3Surrogate then contMin ≤ b1 && b1 ≤ lead3EdMax else isContByte b1

/-- True when `b1` is a valid second byte for a 4-byte UTF-8 sequence starting with `b0`. -/
@[expose]
public def validLead4Second (b0 b1 : UInt8) : Bool :=
  if b0 == lead4Min then lead4F0Min ≤ b1 && b1 ≤ contMax
  else if b0 == lead4Max then contMin ≤ b1 && b1 ≤ lead4F4Max else isContByte b1

/-- Assemble the Unicode scalar value of a 2-byte UTF-8 sequence. -/
@[expose]
public def combine2 (b0 b1 : UInt8) : UInt32 :=
  ((b0 &&& lead2Mask).toUInt32 <<< 6) ||| (b1 &&& contMask).toUInt32

/-- Assemble the Unicode scalar value of a 3-byte UTF-8 sequence. -/
@[expose]
public def combine3 (b0 b1 b2 : UInt8) : UInt32 :=
  ((b0 &&& lead3Mask).toUInt32 <<< 12) ||| ((b1 &&& contMask).toUInt32 <<< 6) |||
    (b2 &&& contMask).toUInt32

/-- Assemble the Unicode scalar value of a 4-byte UTF-8 sequence. -/
@[expose]
public def combine4 (b0 b1 b2 b3 : UInt8) : UInt32 :=
  ((b0 &&& lead4Mask).toUInt32 <<< 18) ||| ((b1 &&& contMask).toUInt32 <<< 12) |||
    ((b2 &&& contMask).toUInt32 <<< 6) |||
    (b3 &&& contMask).toUInt32

/-- True when `cp` is a Unicode scalar value: at most `U+10FFFF` and not a UTF-16 surrogate. -/
@[expose]
public def isUnicodeScalar (cp : UInt32) : Bool :=
  cp ≤ scalarMax && !(surrogateMin ≤ cp && cp ≤ surrogateMax)

/-- True when every byte in `bs` is 7-bit ASCII (`0x00..0x7F`). -/
@[expose]
public def isAsciiSpec (bs : List UInt8) : Bool :=
  bs.all (· ≤ asciiMax)

/-- Decode one RFC 3629 UTF-8 scalar value from the front of `bs`, returning the scalar and
the unread tail, or `none` when `bs` is empty or begins with an ill-formed byte sequence. -/
@[expose]
public def decodeScalarSpec : List UInt8 → Option (UInt32 × List UInt8)
  | [] => none
  | b0 :: rest =>
    if b0 ≤ asciiMax then some (b0.toUInt32, rest)
    else
      if lead2Min ≤ b0 && b0 ≤ lead2Max then
        match rest with
        | b1 :: tail => if isContByte b1 then some (combine2 b0 b1, tail) else none
        | _ => none
      else
        if lead3Min ≤ b0 && b0 ≤ lead3Max then
          match rest with
          | b1 :: b2 :: tail =>
            if validLead3Second b0 b1 && isContByte b2 then some (combine3 b0 b1 b2, tail) else none
          | _ => none
        else
          if lead4Min ≤ b0 && b0 ≤ lead4Max then
            match rest with
            | b1 :: b2 :: b3 :: tail =>
              if validLead4Second b0 b1 && isContByte b2 && isContByte b3 then
                some (combine4 b0 b1 b2 b3, tail)
              else none
            | _ => none
          else none

/-- Fuel-bounded helper for `isValidUtf8Spec`, structurally recursive on `fuel` so kernel
reduction and `decide` evaluate it directly. -/
@[expose]
public def isValidUtf8Aux : Nat → List UInt8 → Bool
  | _, [] => true
  | 0, _ :: _ => false
  | fuel + 1, bs =>
    match decodeScalarSpec bs with
    | none => false
    | some (_, tail) => isValidUtf8Aux fuel tail

/-- Pure RFC 3629 UTF-8 validity predicate over a byte list. -/
@[expose]
public def isValidUtf8Spec (bs : List UInt8) : Bool :=
  isValidUtf8Aux bs.length bs

/-- Fuel-bounded helper for `decodeAllSpec`, structurally recursive on `fuel` so kernel
reduction and `decide` evaluate it directly. -/
@[expose]
public def decodeAllAux : Nat → List UInt8 → Option (List UInt32)
  | _, [] => some []
  | 0, _ :: _ => none
  | fuel + 1, bs =>
    match decodeScalarSpec bs with
    | none => none
    | some (cp, tail) =>
      match decodeAllAux fuel tail with
      | some cps => some (cp :: cps)
      | none => none

/-- Decode an entire UTF-8 byte sequence into its list of Unicode scalar values, returning `none`
if any byte sequence violates RFC 3629. -/
@[expose]
public def decodeAllSpec (bs : List UInt8) : Option (List UInt32) :=
  decodeAllAux bs.length bs

/-- Encode a Unicode scalar value `cp` into its canonical 1-to-4 byte RFC 3629 UTF-8 sequence,
returning `none` for UTF-16 surrogates (`U+D800..U+DFFF`) and values above `U+10FFFF`. -/
@[expose]
public def encodeScalarSpec (cp : UInt32) : Option (List UInt8) :=
  if cp ≤ scalar1Max then some [cp.toUInt8]
  else
    if cp ≤ scalar2Max then
      some [lead2Tag ||| (cp >>> 6).toUInt8, contTag ||| (cp &&& contMask32).toUInt8]
    else
      if surrogateMin ≤ cp && cp ≤ surrogateMax then none
      else
        if cp ≤ scalar3Max then
          some
            [lead3Tag ||| (cp >>> 12).toUInt8, contTag ||| ((cp >>> 6) &&& contMask32).toUInt8,
              contTag ||| (cp &&& contMask32).toUInt8]
        else
          if cp ≤ scalarMax then
            some
              [lead4Tag ||| (cp >>> 18).toUInt8, contTag ||| ((cp >>> 12) &&& contMask32).toUInt8,
                contTag ||| ((cp >>> 6) &&& contMask32).toUInt8,
                contTag ||| (cp &&& contMask32).toUInt8]
          else none

/-- Encode a list of Unicode scalar values into UTF-8 bytes, failing if any element is not a
valid Unicode scalar value. -/
@[expose]
public def encodeAllSpec : List UInt32 → Option (List UInt8)
  | [] => some []
  | cp :: rest =>
    match encodeScalarSpec cp, encodeAllSpec rest with
    | some enc, some tail => some (enc ++ tail)
    | _, _ => none

/-! ## Constant reduction and bit-packing arithmetic helpers -/

@[local simp]
private theorem asciiMax_toNat : asciiMax.toNat = 0x7F :=
  rfl

@[local simp]
private theorem contMin_toNat : contMin.toNat = 0x80 :=
  rfl

@[local simp]
private theorem contMax_toNat : contMax.toNat = 0xBF :=
  rfl

@[local simp]
private theorem contMask_toNat : contMask.toNat = 0x3F :=
  rfl

@[local simp]
private theorem contMask32_toNat : contMask32.toNat = 0x3F :=
  rfl

@[local simp]
private theorem contTag_toNat : contTag.toNat = 0x80 :=
  rfl

@[local simp]
private theorem lead2Min_toNat : lead2Min.toNat = 0xC2 :=
  rfl

@[local simp]
private theorem lead2Max_toNat : lead2Max.toNat = 0xDF :=
  rfl

@[local simp]
private theorem lead2Mask_toNat : lead2Mask.toNat = 0x1F :=
  rfl

@[local simp]
private theorem lead2Tag_toNat : lead2Tag.toNat = 0xC0 :=
  rfl

@[local simp]
private theorem lead3Min_toNat : lead3Min.toNat = 0xE0 :=
  rfl

@[local simp]
private theorem lead3Max_toNat : lead3Max.toNat = 0xEF :=
  rfl

@[local simp]
private theorem lead3Mask_toNat : lead3Mask.toNat = 0x0F :=
  rfl

@[local simp]
private theorem lead3Tag_toNat : lead3Tag.toNat = 0xE0 :=
  rfl

@[local simp]
private theorem lead3E0Min_toNat : lead3E0Min.toNat = 0xA0 :=
  rfl

@[local simp]
private theorem lead3Surrogate_toNat : lead3Surrogate.toNat = 0xED :=
  rfl

@[local simp]
private theorem lead3EdMax_toNat : lead3EdMax.toNat = 0x9F :=
  rfl

@[local simp]
private theorem lead4Min_toNat : lead4Min.toNat = 0xF0 :=
  rfl

@[local simp]
private theorem lead4Max_toNat : lead4Max.toNat = 0xF4 :=
  rfl

@[local simp]
private theorem lead4Mask_toNat : lead4Mask.toNat = 0x07 :=
  rfl

@[local simp]
private theorem lead4Tag_toNat : lead4Tag.toNat = 0xF0 :=
  rfl

@[local simp]
private theorem lead4F0Min_toNat : lead4F0Min.toNat = 0x90 :=
  rfl

@[local simp]
private theorem lead4F4Max_toNat : lead4F4Max.toNat = 0x8F :=
  rfl

@[local simp]
private theorem scalar1Max_toNat : scalar1Max.toNat = 0x7F :=
  rfl

@[local simp]
private theorem scalar2Max_toNat : scalar2Max.toNat = 0x7FF :=
  rfl

@[local simp]
private theorem surrogateMin_toNat : surrogateMin.toNat = 0xD800 :=
  rfl

@[local simp]
private theorem surrogateMax_toNat : surrogateMax.toNat = 0xDFFF :=
  rfl

@[local simp]
private theorem scalar3Max_toNat : scalar3Max.toNat = 0xFFFF :=
  rfl

@[local simp]
private theorem scalarMax_toNat : scalarMax.toNat = 0x10FFFF :=
  rfl

private theorem u8_and_mask_toNat (b : UInt8) (k : Nat) (hk : k ≤ 8) :
    (b &&& UInt8.ofNat (2 ^ k - 1)).toNat = b.toNat % 2 ^ k := by
  rw [UInt8.toNat_and, UInt8.toNat_ofNat']
  have hlt : 2 ^ k - 1 < 256 := by
    have : 2 ^ k ≤ 2 ^ 8 := Nat.pow_le_pow_right (by omega) hk
    omega
  rw [Nat.mod_eq_of_lt hlt, Nat.and_two_pow_sub_one_eq_mod]

private theorem u8_and_3F (b : UInt8) : (b &&& contMask).toNat = b.toNat % 64 :=
  u8_and_mask_toNat b 6 (by omega)

private theorem u8_and_1F (b : UInt8) : (b &&& lead2Mask).toNat = b.toNat % 32 :=
  u8_and_mask_toNat b 5 (by omega)

private theorem u8_and_0F (b : UInt8) : (b &&& lead3Mask).toNat = b.toNat % 16 :=
  u8_and_mask_toNat b 4 (by omega)

private theorem u8_and_07 (b : UInt8) : (b &&& lead4Mask).toNat = b.toNat % 8 :=
  u8_and_mask_toNat b 3 (by omega)

/-- Range conditions ensuring `(a <<< k) ||| b` neither overflows `UInt32` nor overlaps bits. This
is proof-only evidence. -/
private structure ShlOrBounds (a b : UInt32) (k : Nat) : Prop where
  /-- The shift count stays within 32 bits. -/
  shiftLt : k < 32
  /-- Shifting `a` left by `k` stays below `2 ^ 32`. -/
  hiBound : a.toNat < 2 ^ (32 - k)
  /-- The low operand `b` fits strictly below `2 ^ k`. -/
  loBound : b.toNat < 2 ^ k

private theorem u32_shl_or (a b : UInt32) (k : Nat) (hk : ShlOrBounds a b k) :
    ((a <<< UInt32.ofNat k) ||| b).toNat = a.toNat * 2 ^ k + b.toNat := by
  have hkLt := hk.shiftLt
  have hk' : (UInt32.ofNat k).toNat = k := by
    rw [UInt32.toNat_ofNat']
    exact Nat.mod_eq_of_lt (by omega)
  have hmul : a.toNat * 2 ^ k < 2 ^ 32 := by
    have hpow : 2 ^ (32 - k) * 2 ^ k = 2 ^ 32 := by
      rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    calc
      a.toNat * 2 ^ k < 2 ^ (32 - k) * 2 ^ k :=
        Nat.mul_lt_mul_of_pos_right hk.hiBound (Nat.two_pow_pos k)
      _ = 2 ^ 32 := hpow
  have hs : (a <<< UInt32.ofNat k).toNat = a.toNat <<< k := by
    rw [UInt32.toNat_shiftLeft, hk', Nat.mod_eq_of_lt hkLt, Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt hmul
  rw [UInt32.toNat_or, hs, ← Nat.shiftLeft_add_eq_or_of_lt hk.loBound, Nat.shiftLeft_eq]

private theorem u8_tag_or_toNat {tag x : UInt8} (k : Nat) (htag : tag.toNat % 2 ^ k = 0)
    (hx : x.toNat < 2 ^ k) : (tag ||| x).toNat = tag.toNat + x.toNat := by
  have hdiv : tag.toNat = (tag.toNat / 2 ^ k) <<< k := by
    rw [Nat.shiftLeft_eq, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero htag)]
  rw [UInt8.toNat_or, hdiv, ← Nat.shiftLeft_add_eq_or_of_lt hx, ← hdiv]

/-- Arithmetic value of `combine2 b0 b1` in `Nat`. -/
public theorem combine2_toNat (b0 b1 : UInt8) :
    (combine2 b0 b1).toNat = (b0.toNat % 32) * 64 + (b1.toNat % 64) := by
  unfold combine2
  have h0 : (b0 &&& lead2Mask).toUInt32.toNat = b0.toNat % 32 := by
    rw [UInt8.toNat_toUInt32]
    exact u8_and_1F b0
  have h1 : (b1 &&& contMask).toUInt32.toNat = b1.toNat % 64 := by
    rw [UInt8.toNat_toUInt32]
    exact u8_and_3F b1
  exact (u32_shl_or _ _ 6 ⟨by decide, by omega, by omega⟩).trans (by rw [h0, h1])

private theorem u32_or_of_shl {x y : UInt32} (k : Nat) (hdiv : x.toNat % 2 ^ k = 0)
    (hy : y.toNat < 2 ^ k) : (x ||| y).toNat = x.toNat + y.toNat := by
  have hx : x.toNat = (x.toNat / 2 ^ k) <<< k := by
    rw [Nat.shiftLeft_eq, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hdiv)]
  rw [UInt32.toNat_or, hx, ← Nat.shiftLeft_add_eq_or_of_lt hy, ← hx]

private theorem u32_cont_shl (b : UInt8) (k : UInt32) (hk : k.toNat ≤ 12) :
    ((b &&& contMask).toUInt32 <<< k).toNat = (b.toNat % 64) * 2 ^ k.toNat := by
  have h1 : (b &&& contMask).toUInt32.toNat = b.toNat % 64 := by
    rw [UInt8.toNat_toUInt32]
    exact u8_and_3F b
  have hpow : 2 ^ k.toNat ≤ 4096 := Nat.pow_le_pow_right (by omega) hk
  have hlt : (b.toNat % 64) * 2 ^ k.toNat < 2 ^ 32 := by
    have h64 : b.toNat % 64 < 64 := Nat.mod_lt b.toNat (by decide)
    exact
      Nat.lt_of_lt_of_le
        (Nat.mul_lt_mul_of_le_of_lt (Nat.le_of_lt h64) (Nat.lt_succ_of_le hpow) (by decide))
        (by decide)
  rw [UInt32.toNat_shiftLeft, Nat.mod_eq_of_lt (show k.toNat < 32 by omega), Nat.shiftLeft_eq, h1,
    Nat.mod_eq_of_lt hlt]

/-- Arithmetic value of `combine3 b0 b1 b2` in `Nat`. -/
public theorem combine3_toNat (b0 b1 b2 : UInt8) :
    (combine3 b0 b1 b2).toNat =
      (b0.toNat % 16) * 4096 + (b1.toNat % 64) * 64 + (b2.toNat % 64) := by
  unfold combine3
  have h0 : (b0 &&& lead3Mask).toUInt32.toNat = b0.toNat % 16 := by
    rw [UInt8.toNat_toUInt32]
    exact u8_and_0F b0
  have h2 : (b2 &&& contMask).toUInt32.toNat = b2.toNat % 64 := by
    rw [UInt8.toNat_toUInt32]
    exact u8_and_3F b2
  have hs1 : ((b1 &&& contMask).toUInt32 <<< 6).toNat = (b1.toNat % 64) * 64 :=
    u32_cont_shl b1 6 (by decide)
  have h01 :
    (((b0 &&& lead3Mask).toUInt32 <<< 12) ||| ((b1 &&& contMask).toUInt32 <<< 6)).toNat =
      (b0.toNat % 16) * 4096 + (b1.toNat % 64) * 64 :=
    (u32_shl_or _ _ 12 ⟨by decide, by omega, by omega⟩).trans (by rw [h0, hs1])
  rw [u32_or_of_shl 6 (by omega) (by omega), h01, h2]

/-- Arithmetic value of `combine4 b0 b1 b2 b3` in `Nat`. -/
public theorem combine4_toNat (b0 b1 b2 b3 : UInt8) :
    (combine4 b0 b1 b2 b3).toNat =
      (b0.toNat % 8) * 262144 + (b1.toNat % 64) * 4096 + (b2.toNat % 64) * 64 +
        (b3.toNat % 64) := by
  unfold combine4
  have h0 : (b0 &&& lead4Mask).toUInt32.toNat = b0.toNat % 8 := by
    rw [UInt8.toNat_toUInt32]
    exact u8_and_07 b0
  have h3 : (b3 &&& contMask).toUInt32.toNat = b3.toNat % 64 := by
    rw [UInt8.toNat_toUInt32]
    exact u8_and_3F b3
  have hs1 : ((b1 &&& contMask).toUInt32 <<< 12).toNat = (b1.toNat % 64) * 4096 :=
    u32_cont_shl b1 12 (by decide)
  have hs2 : ((b2 &&& contMask).toUInt32 <<< 6).toNat = (b2.toNat % 64) * 64 :=
    u32_cont_shl b2 6 (by decide)
  have h01 :
    (((b0 &&& lead4Mask).toUInt32 <<< 18) ||| ((b1 &&& contMask).toUInt32 <<< 12)).toNat =
      (b0.toNat % 8) * 262144 + (b1.toNat % 64) * 4096 :=
    (u32_shl_or _ _ 18 ⟨by decide, by omega, by omega⟩).trans (by rw [h0, hs1])
  have h012 :
    ((((b0 &&& lead4Mask).toUInt32 <<< 18) ||| ((b1 &&& contMask).toUInt32 <<< 12)) |||
          ((b2 &&& contMask).toUInt32 <<< 6)).toNat =
      (b0.toNat % 8) * 262144 + (b1.toNat % 64) * 4096 + (b2.toNat % 64) * 64 := by
    rw [u32_or_of_shl 12 (by omega) (by omega), h01, hs2]
  rw [u32_or_of_shl 6 (by omega) (by omega), h012, h3]

private theorem u32_shr_toUInt8_toNat (cp k : UInt32) (hk : k.toNat < 32)
    (hlt : cp.toNat / 2 ^ k.toNat < 256) : (cp >>> k).toUInt8.toNat = cp.toNat / 2 ^ k.toNat := by
  rw [UInt32.toNat_toUInt8, UInt32.toNat_shiftRight, Nat.mod_eq_of_lt hk, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt hlt]

private theorem u32_shr_and3F_toUInt8_toNat (cp k : UInt32) (hk : k.toNat < 32) :
    ((cp >>> k) &&& contMask32).toUInt8.toNat = (cp.toNat / 2 ^ k.toNat) % 64 := by
  rw [UInt32.toNat_toUInt8, UInt32.toNat_and, UInt32.toNat_shiftRight, Nat.mod_eq_of_lt hk,
    Nat.shiftRight_eq_div_pow, show contMask32.toNat = 2 ^ 6 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]

private theorem u32_and3F_toUInt8_toNat (cp : UInt32) :
    (cp &&& contMask32).toUInt8.toNat = cp.toNat % 64 := by
  rw [UInt32.toNat_toUInt8, UInt32.toNat_and, show contMask32.toNat = 2 ^ 6 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]

/-! ## Pure RFC 3629 theorems -/

/-- `encodeScalarSpec cp` succeeds iff `cp` is a Unicode scalar value. -/
public theorem encodeScalarSpec_isSome_iff (cp : UInt32) :
    (encodeScalarSpec cp).isSome = true ↔ isUnicodeScalar cp = true := by
  unfold encodeScalarSpec isUnicodeScalar
  simp only [UInt32.le_iff_toNat_le, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_true_eq, decide_eq_false_iff_not, scalar1Max_toNat, scalar2Max_toNat,
    surrogateMin_toNat, surrogateMax_toNat, scalar3Max_toNat, scalarMax_toNat]
  repeat' split
  all_goals simp
  all_goals omega

/-- Any encoded UTF-8 scalar sequence has length between 1 and 4 bytes. -/
public theorem encodeScalarSpec_length_bounds {cp : UInt32} {enc : List UInt8}
    (h : encodeScalarSpec cp = some enc) : 1 ≤ enc.length ∧ enc.length ≤ 4 := by
  unfold encodeScalarSpec at h
  repeat' split at h
  all_goals try cases h
  all_goals simp

private theorem not_le_asciiMax (b : UInt8) (h : asciiMax.toNat < b.toNat) : ¬(b ≤ asciiMax) := by
  simp only [UInt8.le_iff_toNat_le]
  omega

private theorem not_in_lead2 (b : UInt8) (h : b.toNat < lead2Min.toNat ∨ lead2Max.toNat < b.toNat) :
    ¬((lead2Min ≤ b && b ≤ lead2Max) = true) := by
  simp only [Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le]
  omega

private theorem not_in_lead3 (b : UInt8) (h : b.toNat < lead3Min.toNat ∨ lead3Max.toNat < b.toNat) :
    ¬((lead3Min ≤ b && b ≤ lead3Max) = true) := by
  simp only [Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le]
  omega

private theorem not_in_lead4 (b : UInt8) (h : b.toNat < lead4Min.toNat ∨ lead4Max.toNat < b.toNat) :
    ¬((lead4Min ≤ b && b ≤ lead4Max) = true) := by
  simp only [Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le]
  omega

/-- Alignment and width bounds for packing a UTF-8 lead-byte tag with shifted scalar payload bits.
This is proof-only evidence. -/
private structure LeadByteSpec (tag : UInt8) (bits : Nat) (shift cp : UInt32) : Prop where
  /-- The tag has zero low payload bits. -/
  tagAligned : tag.toNat % 2 ^ bits = 0
  /-- The right-shift amount stays below 32 bits. -/
  shiftLt : shift.toNat < 32
  /-- The shifted scalar fits inside the `bits` low payload bits. -/
  quotLt : cp.toNat / 2 ^ shift.toNat < 2 ^ bits
  /-- The payload width fits within one byte. -/
  bitsLe : bits ≤ 8

private theorem u8_lead_toNat (tag : UInt8) (bits : Nat) (shift cp : UInt32)
    (h : LeadByteSpec tag bits shift cp) :
    (tag ||| (cp >>> shift).toUInt8).toNat = tag.toNat + cp.toNat / 2 ^ shift.toNat := by
  have hpow : 2 ^ bits ≤ 256 := Nat.pow_le_pow_right (by omega) h.bitsLe
  have hqLt := h.quotLt
  have hlt256 : cp.toNat / 2 ^ shift.toNat < 256 := Nat.lt_of_lt_of_le hqLt hpow
  have hq : (cp >>> shift).toUInt8.toNat = cp.toNat / 2 ^ shift.toNat :=
    u32_shr_toUInt8_toNat cp shift h.shiftLt hlt256
  rw [u8_tag_or_toNat bits h.tagAligned (by omega), hq]

private theorem u8_cont_toNat (cp shift : UInt32) (h : shift.toNat < 32) :
    (contTag ||| ((cp >>> shift) &&& contMask32).toUInt8).toNat =
      contTag.toNat + (cp.toNat / 2 ^ shift.toNat) % 64 := by
  have hm : ((cp >>> shift) &&& contMask32).toUInt8.toNat = (cp.toNat / 2 ^ shift.toNat) % 64 :=
    u32_shr_and3F_toUInt8_toNat cp shift h
  rw [u8_tag_or_toNat 6 (by decide) (by omega), hm]

private theorem u8_cont0_toNat (cp : UInt32) :
    (contTag ||| (cp &&& contMask32).toUInt8).toNat = contTag.toNat + cp.toNat % 64 := by
  have hr := u32_and3F_toUInt8_toNat cp
  rw [u8_tag_or_toNat 6 (by decide) (by omega), hr]

private theorem u8_lead2_toNat (cp : UInt32) (h : cp.toNat ≤ scalar2Max.toNat) :
    (lead2Tag ||| (cp >>> 6).toUInt8).toNat = lead2Tag.toNat + cp.toNat / 64 :=
  u8_lead_toNat lead2Tag 5 6 cp
    ⟨by decide, by decide, by
      simp only [UInt32.reduceToNat, scalar2Max_toNat] at h ⊢
      omega, by decide⟩

private theorem u8_lead3_toNat (cp : UInt32) (h : cp.toNat ≤ scalar3Max.toNat) :
    (lead3Tag ||| (cp >>> 12).toUInt8).toNat = lead3Tag.toNat + cp.toNat / 4096 :=
  u8_lead_toNat lead3Tag 4 12 cp
    ⟨by decide, by decide, by
      simp only [UInt32.reduceToNat, scalar3Max_toNat] at h ⊢
      omega, by decide⟩

private theorem u8_lead4_toNat (cp : UInt32) (h : cp.toNat ≤ scalarMax.toNat) :
    (lead4Tag ||| (cp >>> 18).toUInt8).toNat = lead4Tag.toNat + cp.toNat / 262144 :=
  u8_lead_toNat lead4Tag 3 18 cp
    ⟨by decide, by decide, by
      simp only [UInt32.reduceToNat, scalarMax_toNat] at h ⊢
      omega, by decide⟩

private theorem decode_encode2 (cp : UInt32) (tail : List UInt8) (hlo : scalar1Max.toNat < cp.toNat)
    (hhi : cp.toNat ≤ scalar2Max.toNat) :
    decodeScalarSpec
        ([lead2Tag ||| (cp >>> 6).toUInt8, contTag ||| (cp &&& contMask32).toUInt8] ++ tail) =
      some (cp, tail) := by
  have hb0 := u8_lead2_toNat cp hhi
  have hb1 := u8_cont0_toNat cp
  have hn1 : ¬((lead2Tag ||| (cp >>> 6).toUInt8) ≤ asciiMax) := by
    apply not_le_asciiMax
    rw [hb0, lead2Tag_toNat, asciiMax_toNat]
    omega
  have hy2 :
    (lead2Min ≤ (lead2Tag ||| (cp >>> 6).toUInt8) && (lead2Tag ||| (cp >>> 6).toUInt8) ≤ lead2Max) =
      true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le, hb0, lead2Tag_toNat,
      lead2Min_toNat, lead2Max_toNat]
    simp only [scalar1Max_toNat, scalar2Max_toNat] at hlo hhi
    omega
  have hc1 : isContByte (contTag ||| (cp &&& contMask32).toUInt8) = true := by
    simp only [isContByte, Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le, hb1,
      contTag_toNat, contMax_toNat]
    omega
  simp only [List.cons_append, List.nil_append, decodeScalarSpec, hn1, ↓reduceIte, hy2, hc1,
    Option.some.injEq, Prod.mk.injEq, and_true]
  apply UInt32.toNat_inj.mp
  rw [combine2_toNat, hb0, hb1, lead2Tag_toNat, contTag_toNat]
  simp only [scalar2Max_toNat] at hhi
  omega

private theorem validLead3Second_iff (b0 b1 : UInt8) :
    validLead3Second b0 b1 = true ↔
      (contMin.toNat ≤ b1.toNat ∧ b1.toNat ≤ contMax.toNat) ∧
        (b0.toNat = lead3Min.toNat → lead3E0Min.toNat ≤ b1.toNat) ∧
        (b0.toNat = lead3Surrogate.toNat → b1.toNat ≤ lead3EdMax.toNat) := by
  unfold validLead3Second isContByte
  split
  · rename_i he0
    have he0' : b0.toNat = lead3Min.toNat := by
      simpa [lead3Min_toNat] using congrArg UInt8.toNat (beq_iff_eq.mp he0)
    simp only [Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le, lead3E0Min_toNat,
      contMin_toNat, contMax_toNat, lead3Min_toNat, lead3Surrogate_toNat,
      lead3EdMax_toNat] at he0' ⊢
    omega
  · split
    · rename_i hed
      have hed' : b0.toNat = lead3Surrogate.toNat := by
        simpa [lead3Surrogate_toNat] using congrArg UInt8.toNat (beq_iff_eq.mp hed)
      simp only [Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le, contMin_toNat,
        contMax_toNat, lead3Min_toNat, lead3Surrogate_toNat, lead3EdMax_toNat] at hed' ⊢
      omega
    · rename_i hne0 hned
      have hne0' : b0.toNat ≠ lead3Min.toNat := fun h =>
        hne0 (beq_iff_eq.mpr (UInt8.toNat_inj.mp (by simpa [lead3Min_toNat] using h)))
      have hned' : b0.toNat ≠ lead3Surrogate.toNat := fun h =>
        hned (beq_iff_eq.mpr (UInt8.toNat_inj.mp (by simpa [lead3Surrogate_toNat] using h)))
      simp only [Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le, contMin_toNat,
        contMax_toNat]
      omega

private theorem validLead4Second_iff (b0 b1 : UInt8) :
    validLead4Second b0 b1 = true ↔
      (contMin.toNat ≤ b1.toNat ∧ b1.toNat ≤ contMax.toNat) ∧
        (b0.toNat = lead4Min.toNat → lead4F0Min.toNat ≤ b1.toNat) ∧
        (b0.toNat = lead4Max.toNat → b1.toNat ≤ lead4F4Max.toNat) := by
  unfold validLead4Second isContByte
  split
  · rename_i hf0
    have hf0' : b0.toNat = lead4Min.toNat := by
      simpa [lead4Min_toNat] using congrArg UInt8.toNat (beq_iff_eq.mp hf0)
    simp only [Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le, lead4F0Min_toNat,
      contMin_toNat, contMax_toNat, lead4Min_toNat, lead4Max_toNat, lead4F4Max_toNat] at hf0' ⊢
    omega
  · split
    · rename_i hf4
      have hf4' : b0.toNat = lead4Max.toNat := by
        simpa [lead4Max_toNat] using congrArg UInt8.toNat (beq_iff_eq.mp hf4)
      simp only [Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le, contMin_toNat,
        contMax_toNat, lead4Min_toNat, lead4Max_toNat, lead4F4Max_toNat] at hf4' ⊢
      omega
    · rename_i hnf0 hnf4
      have hnf0' : b0.toNat ≠ lead4Min.toNat := fun h =>
        hnf0 (beq_iff_eq.mpr (UInt8.toNat_inj.mp (by simpa [lead4Min_toNat] using h)))
      have hnf4' : b0.toNat ≠ lead4Max.toNat := fun h =>
        hnf4 (beq_iff_eq.mpr (UInt8.toNat_inj.mp (by simpa [lead4Max_toNat] using h)))
      simp only [Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le, contMin_toNat,
        contMax_toNat]
      omega

private theorem isContByte_of_toNat {b : UInt8}
    (h : contMin.toNat ≤ b.toNat ∧ b.toNat ≤ contMax.toNat) : isContByte b = true := by
  simp only [isContByte, Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le]
  exact h

private theorem u32_not_le (cp c : UInt32) (h : c.toNat < cp.toNat) : ¬(cp ≤ c) :=
  mt UInt32.le_iff_toNat_le.mp (by omega)

private theorem u32_not_surrogate (cp : UInt32)
    (h : cp.toNat < surrogateMin.toNat ∨ surrogateMax.toNat < cp.toNat) :
    (surrogateMin ≤ cp && cp ≤ surrogateMax) = false := by
  simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, UInt32.le_iff_toNat_le]
  omega

/-- Range witness for a non-surrogate 3-byte UTF-8 Unicode scalar value. This is proof-only
evidence. -/
private structure Scalar3Range (cp : UInt32) : Prop where
  /-- Strictly above the 2-byte scalar ceiling `scalar2Max`. -/
  gt2Max : scalar2Max.toNat < cp.toNat
  /-- At most the 3-byte scalar ceiling `scalar3Max`. -/
  le3Max : cp.toNat ≤ scalar3Max.toNat
  /-- Outside the UTF-16 surrogate range `surrogateMin..surrogateMax`. -/
  notSurrogate : cp.toNat < surrogateMin.toNat ∨ surrogateMax.toNat < cp.toNat

private theorem decode_encode3 (cp : UInt32) (tail : List UInt8) (h : Scalar3Range cp) :
    decodeScalarSpec
        ([lead3Tag ||| (cp >>> 12).toUInt8, contTag ||| ((cp >>> 6) &&& contMask32).toUInt8,
            contTag ||| (cp &&& contMask32).toUInt8] ++
          tail) =
      some (cp, tail) := by
  have hlo := h.gt2Max
  have hhi := h.le3Max
  have hns := h.notSurrogate
  have hb0 := u8_lead3_toNat cp hhi
  have hb1 := u8_cont_toNat cp 6 (by decide)
  have hb2 := u8_cont0_toNat cp
  simp only [UInt32.reduceToNat, Nat.reducePow] at hb1
  have hn1 : ¬((lead3Tag ||| (cp >>> 12).toUInt8) ≤ asciiMax) := by
    apply not_le_asciiMax
    rw [hb0, lead3Tag_toNat, asciiMax_toNat]
    omega
  have hn2 :
    ¬((lead2Min ≤ (lead3Tag ||| (cp >>> 12).toUInt8) &&
          (lead3Tag ||| (cp >>> 12).toUInt8) ≤ lead2Max) =
        true) := by
    apply not_in_lead2
    right
    rw [hb0, lead3Tag_toNat, lead2Max_toNat]
    omega
  have hy3 :
    (lead3Min ≤ (lead3Tag ||| (cp >>> 12).toUInt8) &&
        (lead3Tag ||| (cp >>> 12).toUInt8) ≤ lead3Max) =
      true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le, hb0, lead3Tag_toNat,
      lead3Max_toNat]
    simp only [scalar3Max_toNat] at hhi
    omega
  have hv1 :
    validLead3Second (lead3Tag ||| (cp >>> 12).toUInt8)
        (contTag ||| ((cp >>> 6) &&& contMask32).toUInt8) =
      true := by
    rw [validLead3Second_iff]
    simp only [hb0, hb1, contMin_toNat, contMax_toNat, lead3Tag_toNat, lead3E0Min_toNat,
      lead3Surrogate_toNat, lead3EdMax_toNat]
    simp only [scalar2Max_toNat, scalar3Max_toNat, surrogateMin_toNat,
      surrogateMax_toNat] at hlo hhi hns
    exact ⟨⟨by omega, by omega⟩, fun _ => by omega, fun _ => by omega⟩
  have hc2 : isContByte (contTag ||| (cp &&& contMask32).toUInt8) = true := by
    refine isContByte_of_toNat ?_
    simp only [hb2, contMin_toNat, contMax_toNat]
    omega
  simp only [List.cons_append, List.nil_append, decodeScalarSpec, hn1, ↓reduceIte,
    Bool.eq_false_iff.mpr hn2, Bool.false_eq_true, hy3, hv1, hc2, Bool.and_self, Option.some.injEq,
    Prod.mk.injEq, and_true]
  apply UInt32.toNat_inj.mp
  rw [combine3_toNat, hb0, hb1, hb2, lead3Tag_toNat, contTag_toNat]
  simp only [scalar3Max_toNat] at hhi
  omega

private theorem decode_encode4 (cp : UInt32) (tail : List UInt8) (hlo : scalar3Max.toNat < cp.toNat)
    (hhi : cp.toNat ≤ scalarMax.toNat) :
    decodeScalarSpec
        ([lead4Tag ||| (cp >>> 18).toUInt8, contTag ||| ((cp >>> 12) &&& contMask32).toUInt8,
            contTag ||| ((cp >>> 6) &&& contMask32).toUInt8,
            contTag ||| (cp &&& contMask32).toUInt8] ++
          tail) =
      some (cp, tail) := by
  have hb0 := u8_lead4_toNat cp hhi
  have hb1 := u8_cont_toNat cp 12 (by decide)
  have hb2 := u8_cont_toNat cp 6 (by decide)
  have hb3 := u8_cont0_toNat cp
  simp only [UInt32.reduceToNat, Nat.reducePow] at hb1 hb2
  have hn1 : ¬((lead4Tag ||| (cp >>> 18).toUInt8) ≤ asciiMax) := by
    apply not_le_asciiMax
    rw [hb0, lead4Tag_toNat, asciiMax_toNat]
    omega
  have hn2 :
    ¬((lead2Min ≤ (lead4Tag ||| (cp >>> 18).toUInt8) &&
          (lead4Tag ||| (cp >>> 18).toUInt8) ≤ lead2Max) =
        true) := by
    apply not_in_lead2
    right
    rw [hb0, lead4Tag_toNat, lead2Max_toNat]
    omega
  have hn3 :
    ¬((lead3Min ≤ (lead4Tag ||| (cp >>> 18).toUInt8) &&
          (lead4Tag ||| (cp >>> 18).toUInt8) ≤ lead3Max) =
        true) := by
    apply not_in_lead3
    right
    rw [hb0, lead4Tag_toNat, lead3Max_toNat]
    omega
  have hy4 :
    (lead4Min ≤ (lead4Tag ||| (cp >>> 18).toUInt8) &&
        (lead4Tag ||| (cp >>> 18).toUInt8) ≤ lead4Max) =
      true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le, hb0, lead4Tag_toNat,
      lead4Max_toNat]
    simp only [scalarMax_toNat] at hhi
    omega
  have hv1 :
    validLead4Second (lead4Tag ||| (cp >>> 18).toUInt8)
        (contTag ||| ((cp >>> 12) &&& contMask32).toUInt8) =
      true := by
    rw [validLead4Second_iff]
    simp only [hb0, hb1, contMin_toNat, contMax_toNat, lead4Tag_toNat, lead4F0Min_toNat,
      lead4Max_toNat, lead4F4Max_toNat]
    simp only [scalar3Max_toNat, scalarMax_toNat] at hlo hhi
    exact ⟨⟨by omega, by omega⟩, fun _ => by omega, fun _ => by omega⟩
  have hc2 : isContByte (contTag ||| ((cp >>> 6) &&& contMask32).toUInt8) = true := by
    refine isContByte_of_toNat ?_
    simp only [hb2, contMin_toNat, contMax_toNat]
    omega
  have hc3 : isContByte (contTag ||| (cp &&& contMask32).toUInt8) = true := by
    refine isContByte_of_toNat ?_
    simp only [hb3, contMin_toNat, contMax_toNat]
    omega
  simp only [List.cons_append, List.nil_append, decodeScalarSpec, hn1, ↓reduceIte,
    Bool.eq_false_iff.mpr hn2, Bool.eq_false_iff.mpr hn3, Bool.false_eq_true, hy4, hv1, hc2, hc3,
    Bool.and_self, Option.some.injEq, Prod.mk.injEq, and_true]
  apply UInt32.toNat_inj.mp
  rw [combine4_toNat, hb0, hb1, hb2, hb3, lead4Tag_toNat, contTag_toNat]
  simp only [scalarMax_toNat] at hhi
  omega

/-- Round-trip: decoding the canonical UTF-8 encoding of `cp` followed by any `tail` returns
`(cp, tail)`. -/
public theorem decodeScalarSpec_encodeScalarSpec {cp : UInt32} {enc : List UInt8}
    (h : encodeScalarSpec cp = some enc) (tail : List UInt8) :
    decodeScalarSpec (enc ++ tail) = some (cp, tail) := by
  unfold encodeScalarSpec at h
  by_cases h1 : cp ≤ scalar1Max
  · simp only [h1, ↓reduceIte, Option.some.injEq] at h
    subst h
    have hcp : cp.toNat ≤ 0x7F := by simpa [UInt32.le_iff_toNat_le] using h1
    have hb0 : cp.toUInt8.toNat = cp.toNat := by
      rw [UInt32.toNat_toUInt8, Nat.mod_eq_of_lt (by omega)]
    have hle : cp.toUInt8 ≤ asciiMax := by
      simp [UInt8.le_iff_toNat_le, hb0]
      omega
    simp only [List.singleton_append, decodeScalarSpec, hle, ↓reduceIte, Option.some.injEq,
      Prod.mk.injEq, and_true]
    exact UInt32.toNat_inj.mp (by rw [UInt8.toNat_toUInt32, hb0])
  · simp only [h1, ↓reduceIte] at h
    have h1' : scalar1Max.toNat < cp.toNat := by
      have := mt UInt32.le_iff_toNat_le.mpr h1
      omega
    by_cases h2 : cp ≤ scalar2Max
    · simp only [h2, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact decode_encode2 cp tail h1' (UInt32.le_iff_toNat_le.mp h2)
    · simp only [h2, ↓reduceIte] at h
      have h2' : scalar2Max.toNat < cp.toNat := by
        have := mt UInt32.le_iff_toNat_le.mpr h2
        omega
      by_cases hs : surrogateMin ≤ cp && cp ≤ surrogateMax
      · simp [hs] at h
      · simp only [hs, Bool.false_eq_true, ↓reduceIte] at h
        have hs' : cp.toNat < surrogateMin.toNat ∨ surrogateMax.toNat < cp.toNat := by
          simp only [Bool.and_eq_true, decide_eq_true_eq, UInt32.le_iff_toNat_le, not_and] at hs
          omega
        by_cases h3 : cp ≤ scalar3Max
        · simp only [h3, ↓reduceIte, Option.some.injEq] at h
          subst h
          exact decode_encode3 cp tail ⟨h2', UInt32.le_iff_toNat_le.mp h3, hs'⟩
        · simp only [h3, ↓reduceIte] at h
          have h3' : scalar3Max.toNat < cp.toNat := by
            have := mt UInt32.le_iff_toNat_le.mpr h3
            omega
          by_cases h4 : cp ≤ scalarMax
          · simp only [h4, ↓reduceIte, Option.some.injEq] at h
            subst h
            exact decode_encode4 cp tail h3' (UInt32.le_iff_toNat_le.mp h4)
          · simp [h4] at h

private theorem encode_combine2 (b0 b1 : UInt8)
    (h0 : lead2Min.toNat ≤ b0.toNat ∧ b0.toNat ≤ lead2Max.toNat)
    (h1 : contMin.toNat ≤ b1.toNat ∧ b1.toNat ≤ contMax.toNat) :
    encodeScalarSpec (combine2 b0 b1) = some [b0, b1] := by
  have hcp := combine2_toNat b0 b1
  generalize combine2 b0 b1 = cp at hcp ⊢
  simp only [lead2Min_toNat, lead2Max_toNat] at h0
  simp only [contMin_toNat, contMax_toNat] at h1
  have hn1 : ¬(cp ≤ scalar1Max) := by
    apply u32_not_le
    rw [scalar1Max_toNat]
    omega
  have hy2 : cp ≤ scalar2Max := by
    rw [UInt32.le_iff_toNat_le, scalar2Max_toNat]
    omega
  unfold encodeScalarSpec
  simp only [hn1, ↓reduceIte, hy2, Option.some.injEq, List.cons.injEq, and_true]
  refine ⟨UInt8.toNat_inj.mp ?_, UInt8.toNat_inj.mp ?_⟩
  · rw [u8_lead2_toNat cp (UInt32.le_iff_toNat_le.mp hy2), lead2Tag_toNat]
    omega
  · rw [u8_cont0_toNat cp, contTag_toNat]
    omega

private theorem encode_combine3 (b0 b1 b2 : UInt8)
    (h0 : lead3Min.toNat ≤ b0.toNat ∧ b0.toNat ≤ lead3Max.toNat)
    (h1 : validLead3Second b0 b1 = true)
    (h2 : contMin.toNat ≤ b2.toNat ∧ b2.toNat ≤ contMax.toNat) :
    encodeScalarSpec (combine3 b0 b1 b2) = some [b0, b1, b2] := by
  have hb1 := (validLead3Second_iff b0 b1).mp h1
  have hcp := combine3_toNat b0 b1 b2
  generalize combine3 b0 b1 b2 = cp at hcp ⊢
  simp only [lead3Min_toNat, lead3Max_toNat] at h0
  simp only [contMin_toNat, contMax_toNat, lead3Min_toNat, lead3E0Min_toNat, lead3Surrogate_toNat,
    lead3EdMax_toNat] at hb1 h2
  have hn1 : ¬(cp ≤ scalar1Max) := by
    apply u32_not_le
    rw [scalar1Max_toNat]
    omega
  have hn2 : ¬(cp ≤ scalar2Max) := by
    apply u32_not_le
    rw [scalar2Max_toNat]
    omega
  have hns : (surrogateMin ≤ cp && cp ≤ surrogateMax) = false := by
    apply u32_not_surrogate
    rw [surrogateMin_toNat, surrogateMax_toNat]
    omega
  have hy3 : cp ≤ scalar3Max := by
    rw [UInt32.le_iff_toNat_le, scalar3Max_toNat]
    omega
  unfold encodeScalarSpec
  simp only [hn1, ↓reduceIte, hn2, hns, Bool.false_eq_true, hy3, Option.some.injEq, List.cons.injEq,
    and_true]
  refine ⟨UInt8.toNat_inj.mp ?_, UInt8.toNat_inj.mp ?_, UInt8.toNat_inj.mp ?_⟩
  · rw [u8_lead3_toNat cp (UInt32.le_iff_toNat_le.mp hy3), lead3Tag_toNat]
    omega
  · rw [u8_cont_toNat cp 6 (by decide), contTag_toNat]
    simp only [UInt32.reduceToNat]
    omega
  · rw [u8_cont0_toNat cp, contTag_toNat]
    omega

/-- Evidence that four bytes form a valid RFC 3629 4-byte UTF-8 sequence. This is proof-only
evidence. -/
private structure ValidUtf8Quad (b0 b1 b2 b3 : UInt8) : Prop where
  /-- The lead byte lies in `lead4Min..lead4Max`. -/
  leadRange : lead4Min.toNat ≤ b0.toNat ∧ b0.toNat ≤ lead4Max.toNat
  /-- The second byte satisfies the lead-specific UTF-8 bounds. -/
  secondValid : validLead4Second b0 b1 = true
  /-- The third byte is a continuation byte. -/
  thirdCont : contMin.toNat ≤ b2.toNat ∧ b2.toNat ≤ contMax.toNat
  /-- The fourth byte is a continuation byte. -/
  fourthCont : contMin.toNat ≤ b3.toNat ∧ b3.toNat ≤ contMax.toNat

private theorem encode_combine4 (b0 b1 b2 b3 : UInt8) (h : ValidUtf8Quad b0 b1 b2 b3) :
    encodeScalarSpec (combine4 b0 b1 b2 b3) = some [b0, b1, b2, b3] := by
  have hb0 := h.leadRange
  have hb1 := (validLead4Second_iff b0 b1).mp h.secondValid
  have hb2 := h.thirdCont
  have hb3 := h.fourthCont
  have hcp := combine4_toNat b0 b1 b2 b3
  generalize combine4 b0 b1 b2 b3 = cp at hcp ⊢
  simp only [lead4Min_toNat, lead4Max_toNat] at hb0
  simp only [contMin_toNat, contMax_toNat, lead4Min_toNat, lead4F0Min_toNat, lead4Max_toNat,
    lead4F4Max_toNat] at hb1 hb2 hb3
  have hn1 : ¬(cp ≤ scalar1Max) := by
    apply u32_not_le
    rw [scalar1Max_toNat]
    omega
  have hn2 : ¬(cp ≤ scalar2Max) := by
    apply u32_not_le
    rw [scalar2Max_toNat]
    omega
  have hns : (surrogateMin ≤ cp && cp ≤ surrogateMax) = false := by
    apply u32_not_surrogate
    rw [surrogateMin_toNat, surrogateMax_toNat]
    omega
  have hn3 : ¬(cp ≤ scalar3Max) := by
    apply u32_not_le
    rw [scalar3Max_toNat]
    omega
  have hy4 : cp ≤ scalarMax := by
    rw [UInt32.le_iff_toNat_le, scalarMax_toNat]
    omega
  unfold encodeScalarSpec
  simp only [hn1, ↓reduceIte, hn2, hns, Bool.false_eq_true, hn3, hy4, Option.some.injEq,
    List.cons.injEq, and_true]
  refine
    ⟨UInt8.toNat_inj.mp ?_, UInt8.toNat_inj.mp ?_, UInt8.toNat_inj.mp ?_, UInt8.toNat_inj.mp ?_⟩
  · rw [u8_lead4_toNat cp (UInt32.le_iff_toNat_le.mp hy4), lead4Tag_toNat]
    omega
  · rw [u8_cont_toNat cp 12 (by decide), contTag_toNat]
    simp only [UInt32.reduceToNat]
    omega
  · rw [u8_cont_toNat cp 6 (by decide), contTag_toNat]
    simp only [UInt32.reduceToNat]
    omega
  · rw [u8_cont0_toNat cp, contTag_toNat]
    omega

private theorem encode_decode_lead1 {b0 : UInt8} (h1 : b0 ≤ asciiMax) :
    encodeScalarSpec b0.toUInt32 = some [b0] := by
  unfold encodeScalarSpec
  have hle : b0.toUInt32 ≤ scalar1Max := by
    rw [UInt32.le_iff_toNat_le, UInt8.toNat_toUInt32]
    exact UInt8.le_iff_toNat_le.mp h1
  simp only [hle, ↓reduceIte, Option.some.injEq, List.cons.injEq, and_true]
  exact
    UInt8.toNat_inj.mp
      (by rw [UInt32.toNat_toUInt8, UInt8.toNat_toUInt32, Nat.mod_eq_of_lt b0.toNat_lt])

private theorem encode_decode_lead2 {b0 : UInt8} {rest tail : List UInt8} {cp : UInt32}
    (h2 : (lead2Min ≤ b0 && b0 ≤ lead2Max) = true)
    (h :
      (match rest with
        | b1 :: t => if isContByte b1 then some (combine2 b0 b1, t) else none
        | _ => none) =
        some (cp, tail)) :
    ∃ enc, encodeScalarSpec cp = some enc ∧ b0 :: rest = enc ++ tail := by
  cases rest with
  | nil => cases h
  | cons b1 tail' =>
    dsimp only at h
    split at h
    · rename_i hc1
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le] at h2
      simp only [isContByte, Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le] at hc1
      exact ⟨[b0, b1], encode_combine2 b0 b1 h2 hc1, rfl⟩
    · cases h

private theorem encode_decode_lead3 {b0 : UInt8} {rest tail : List UInt8} {cp : UInt32}
    (h3 : (lead3Min ≤ b0 && b0 ≤ lead3Max) = true)
    (h :
      (match rest with
        | b1 :: b2 :: t =>
          if validLead3Second b0 b1 && isContByte b2 then some (combine3 b0 b1 b2, t) else none
        | _ => none) =
        some (cp, tail)) :
    ∃ enc, encodeScalarSpec cp = some enc ∧ b0 :: rest = enc ++ tail := by
  rcases rest with _ | ⟨b1, _ | ⟨b2, tail'⟩⟩
  · cases h
  · cases h
  · dsimp only at h
    split at h
    · rename_i hc
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simp only [Bool.and_eq_true] at hc
      simp only [Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le] at h3
      simp only [isContByte, Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le] at hc
      exact ⟨[b0, b1, b2], encode_combine3 b0 b1 b2 h3 hc.1 hc.2, rfl⟩
    · cases h

private theorem encode_decode_lead4 {b0 : UInt8} {rest tail : List UInt8} {cp : UInt32}
    (h4 : (lead4Min ≤ b0 && b0 ≤ lead4Max) = true)
    (h :
      (match rest with
        | b1 :: b2 :: b3 :: t =>
          if validLead4Second b0 b1 && isContByte b2 && isContByte b3 then
            some (combine4 b0 b1 b2 b3, t)
          else none
        | _ => none) =
        some (cp, tail)) :
    ∃ enc, encodeScalarSpec cp = some enc ∧ b0 :: rest = enc ++ tail := by
  rcases rest with _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, tail'⟩⟩⟩
  · cases h
  · cases h
  · cases h
  · dsimp only at h
    split at h
    · rename_i hc
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simp only [Bool.and_eq_true] at hc
      simp only [Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le] at h4
      simp only [isContByte, Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le] at hc
      exact ⟨[b0, b1, b2, b3], encode_combine4 b0 b1 b2 b3 ⟨h4, hc.1.1, hc.1.2, hc.2⟩, rfl⟩
    · cases h

/-- Canonicality and non-malleability: every byte sequence accepted by `decodeScalarSpec` begins
with the unique canonical UTF-8 encoding of the decoded scalar value. -/
public theorem encodeScalarSpec_decodeScalarSpec {bs tail : List UInt8} {cp : UInt32}
    (h : decodeScalarSpec bs = some (cp, tail)) :
    ∃ enc, encodeScalarSpec cp = some enc ∧ bs = enc ++ tail := by
  cases bs with
  | nil => simp [decodeScalarSpec] at h
  | cons b0 rest =>
    unfold decodeScalarSpec at h
    dsimp only at h
    split at h
    · rename_i h1
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨[b0], encode_decode_lead1 h1, rfl⟩
    · split at h
      · exact encode_decode_lead2 ‹_› h
      · split at h
        · exact encode_decode_lead3 ‹_› h
        · split at h
          · exact encode_decode_lead4 ‹_› h
          · cases h

/-- Every scalar decoded by `decodeScalarSpec` is a valid Unicode scalar value. -/
public theorem decodeScalarSpec_isUnicodeScalar {bs tail : List UInt8} {cp : UInt32}
    (h : decodeScalarSpec bs = some (cp, tail)) : isUnicodeScalar cp = true := by
  obtain ⟨enc, henc, _⟩ := encodeScalarSpec_decodeScalarSpec h
  exact (encodeScalarSpec_isSome_iff cp).mp (by simp [henc])

/-- Non-malleability: two complete UTF-8 byte sequences that decode to the same scalar value are
identical. -/
public theorem decodeScalarSpec_unique {b₁ b₂ : List UInt8} {cp : UInt32}
    (h₁ : decodeScalarSpec b₁ = some (cp, [])) (h₂ : decodeScalarSpec b₂ = some (cp, [])) :
    b₁ = b₂ := by
  obtain ⟨e₁, he₁, hb₁⟩ := encodeScalarSpec_decodeScalarSpec h₁
  obtain ⟨e₂, he₂, hb₂⟩ := encodeScalarSpec_decodeScalarSpec h₂
  rw [he₁] at he₂
  injection he₂ with heq
  subst heq
  simpa using hb₁.trans hb₂.symm

/-- Every successful call to `decodeScalarSpec` consumes between 1 and 4 bytes. -/
public theorem decodeScalarSpec_length_bounds {bs tail : List UInt8} {cp : UInt32}
    (h : decodeScalarSpec bs = some (cp, tail)) :
    tail.length < bs.length ∧ bs.length ≤ tail.length + 4 := by
  obtain ⟨enc, henc, hbs⟩ := encodeScalarSpec_decodeScalarSpec h
  have hlen := encodeScalarSpec_length_bounds henc
  rw [hbs, List.length_append]
  omega

/-- Bundled `WireCodec` for a single RFC 3629 UTF-8 Unicode scalar value. -/
@[expose]
public def utf8ScalarCodec : Codec.WireCodec UInt32 where
  WellFormed cp := isUnicodeScalar cp = true
  encode cp := (encodeScalarSpec cp).getD []
  parse := decodeScalarSpec
  canonical := by
    intro bs cp tail h
    obtain ⟨enc, henc, hbs⟩ := encodeScalarSpec_decodeScalarSpec h
    simpa [henc] using hbs
  roundTrip := by
    intro cp tail hwf
    have hsome := (encodeScalarSpec_isSome_iff cp).mpr hwf
    cases henc : encodeScalarSpec cp with
    | none => simp [henc] at hsome
    | some enc => simpa [henc] using decodeScalarSpec_encodeScalarSpec henc tail

private theorem decodeAllAux_fuel_eq (f1 f2 : Nat) (bs : List UInt8) (h1 : bs.length ≤ f1)
    (h2 : bs.length ≤ f2) : decodeAllAux f1 bs = decodeAllAux f2 bs := by
  induction f1 generalizing f2 bs with
  | zero =>
    cases bs with
    | nil => cases f2 <;> rfl
    | cons _ _ => simp at h1
  | succ f1 ih =>
    cases bs with
    | nil => cases f2 <;> rfl
    | cons b0 rest =>
      cases f2 with
      | zero => simp at h2
      | succ f2 =>
        simp only [decodeAllAux]
        cases hd : decodeScalarSpec (b0 :: rest) with
        | none => rfl
        | some p =>
          rcases p with ⟨cp, tail⟩
          dsimp only
          have hlt := (decodeScalarSpec_length_bounds hd).1
          simp only [List.length_cons] at h1 h2 hlt
          rw [ih f2 tail (by omega) (by omega)]

private theorem isValidUtf8Aux_eq_isSome (f : Nat) (bs : List UInt8) :
    isValidUtf8Aux f bs = (decodeAllAux f bs).isSome := by
  induction f generalizing bs with
  | zero => cases bs <;> rfl
  | succ f ih =>
    cases bs with
    | nil => rfl
    | cons b0 rest =>
      simp only [isValidUtf8Aux, decodeAllAux]
      cases decodeScalarSpec (b0 :: rest) with
      | none => rfl
      | some p =>
        dsimp only
        rw [ih p.2]
        cases decodeAllAux f p.2 <;> rfl

/-- Step equation linking `decodeAllSpec` and `decodeScalarSpec` on non-empty input. -/
public theorem decodeAllSpec_step {bs : List UInt8} (hne : bs ≠ []) :
    decodeAllSpec bs =
      match decodeScalarSpec bs with
      | none => none
      | some (cp, tail) => (decodeAllSpec tail).map (cp :: ·) := by
  cases bs with
  | nil => exact absurd rfl hne
  | cons b0 rest =>
    unfold decodeAllSpec
    simp only [List.length_cons, decodeAllAux]
    cases hd : decodeScalarSpec (b0 :: rest) with
    | none => rfl
    | some p =>
      rcases p with ⟨cp, tail⟩
      dsimp only
      have hlt := (decodeScalarSpec_length_bounds hd).1
      simp only [List.length_cons] at hlt
      rw [decodeAllAux_fuel_eq rest.length tail.length tail (by omega) (Nat.le_refl _)]
      cases decodeAllAux tail.length tail <;> rfl

/-- Step equation linking `isValidUtf8Spec` and `decodeScalarSpec` on non-empty input. -/
public theorem isValidUtf8Spec_step {bs : List UInt8} (hne : bs ≠ []) :
    isValidUtf8Spec bs =
      match decodeScalarSpec bs with
      | none => false
      | some (_, tail) => isValidUtf8Spec tail := by
  unfold isValidUtf8Spec
  rw [isValidUtf8Aux_eq_isSome]
  change (decodeAllSpec bs).isSome = _
  rw [decodeAllSpec_step hne]
  cases decodeScalarSpec bs with
  | none => rfl
  | some p =>
    dsimp only
    rw [isValidUtf8Aux_eq_isSome]
    change (Option.map _ (decodeAllSpec p.2)).isSome = (decodeAllSpec p.2).isSome
    cases decodeAllSpec p.2 <;> rfl

/-- Equivalence between RFC 3629 validation and complete scalar decoding. -/
public theorem isValidUtf8Spec_iff_decodeAllSpec (bs : List UInt8) :
    isValidUtf8Spec bs = true ↔ (decodeAllSpec bs).isSome = true := by
  unfold isValidUtf8Spec decodeAllSpec
  rw [isValidUtf8Aux_eq_isSome]

/-- Round-trip for multi-scalar encoding followed by complete decoding. -/
public theorem decodeAllSpec_encodeAllSpec {cps : List UInt32} {bs : List UInt8}
    (h : encodeAllSpec cps = some bs) : decodeAllSpec bs = some cps := by
  induction cps generalizing bs with
  | nil =>
    simp only [encodeAllSpec, Option.some.injEq] at h
    subst h
    rfl
  | cons cp rest ih =>
    simp only [encodeAllSpec] at h
    cases henc : encodeScalarSpec cp with
    | none => simp [henc] at h
    | some enc =>
      cases htail : encodeAllSpec rest with
      | none => simp [henc, htail] at h
      | some tail =>
        simp only [henc, htail, Option.some.injEq] at h
        subst h
        have hlen := encodeScalarSpec_length_bounds henc
        have hne : enc ++ tail ≠ [] := by
          intro hnil
          have := congrArg List.length hnil
          simp only [List.length_append, List.length_nil] at this
          omega
        rw [decodeAllSpec_step hne, decodeScalarSpec_encodeScalarSpec henc tail]
        dsimp only
        rw [ih htail]
        rfl

/-- Canonicality for complete decoding: every decoded scalar list re-encodes to the exact input. -/
public theorem encodeAllSpec_decodeAllSpec {bs : List UInt8} {cps : List UInt32}
    (h : decodeAllSpec bs = some cps) : encodeAllSpec cps = some bs := by
  suffices
    ∀ n (l : List UInt8) (out : List UInt32),
      l.length ≤ n → decodeAllSpec l = some out → encodeAllSpec out = some l
    from this bs.length bs cps (Nat.le_refl _) h
  intro n
  induction n with
  | zero =>
    intro l out hl hd
    cases l with
    | nil =>
      simp only [decodeAllSpec, decodeAllAux, List.length_nil, Option.some.injEq] at hd
      subst hd
      rfl
    | cons _ _ => simp at hl
  | succ n ih =>
    intro l out hl hd
    cases l with
    | nil =>
      simp only [decodeAllSpec, decodeAllAux, List.length_nil, Option.some.injEq] at hd
      subst hd
      rfl
    | cons b0 rest =>
      have hne : b0 :: rest ≠ [] := List.cons_ne_nil b0 rest
      rw [decodeAllSpec_step hne] at hd
      cases hs : decodeScalarSpec (b0 :: rest) with
      | none => simp [hs] at hd
      | some p =>
        rcases p with ⟨cp, tail⟩
        rw [hs] at hd
        cases hrest : decodeAllSpec tail with
        | none => simp [hrest] at hd
        | some tailCps =>
          simp only [hrest, Option.map_some, Option.some.injEq] at hd
          subst hd
          have hlt := (decodeScalarSpec_length_bounds hs).1
          obtain ⟨enc, henc, heq⟩ := encodeScalarSpec_decodeScalarSpec hs
          rw [encodeAllSpec, henc, ih tail tailCps (by omega) hrest]
          dsimp only
          rw [← heq]

/-- Every 7-bit ASCII byte sequence is valid RFC 3629 UTF-8. -/
public theorem isAsciiSpec_implies_isValidUtf8Spec {bs : List UInt8} (h : isAsciiSpec bs = true) :
    isValidUtf8Spec bs = true := by
  induction bs with
  | nil => rfl
  | cons b rest
    ih =>
    simp only [isAsciiSpec, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [isValidUtf8Spec_step (List.cons_ne_nil b rest)]
    simp only [decodeScalarSpec, h.1, ↓reduceIte]
    exact ih h.2

/-! ## Pure bridge helpers for executable proofs -/

private theorem list_eq_cons1 {α : Type} (l : List α) (h : 1 ≤ l.length) : l = l[0] :: l.drop 1 :=
  match l, h with
  | _ :: _, _ => rfl

private theorem list_eq_cons2 {α : Type} (l : List α) (h : 2 ≤ l.length) :
    l = l[0] :: l[1] :: l.drop 2 :=
  match l, h with
  | _ :: _ :: _, _ => rfl

private theorem list_eq_cons3 {α : Type} (l : List α) (h : 3 ≤ l.length) :
    l = l[0] :: l[1] :: l[2] :: l.drop 3 :=
  match l, h with
  | _ :: _ :: _ :: _, _ => rfl

private theorem list_eq_cons4 {α : Type} (l : List α) (h : 4 ≤ l.length) :
    l = l[0] :: l[1] :: l[2] :: l[3] :: l.drop 4 :=
  match l, h with
  | _ :: _ :: _ :: _ :: _, _ => rfl

private theorem decodeScalarSpec_ascii {bs : List UInt8} (h1 : 1 ≤ bs.length)
    (ha : bs[0]'(by omega) ≤ asciiMax) :
    decodeScalarSpec bs = some ((bs[0]'(by omega)).toUInt32, bs.drop 1) := by
  have hres : decodeScalarSpec (bs[0] :: bs.drop 1) = some (bs[0].toUInt32, bs.drop 1) := by
    simp [decodeScalarSpec, ha]
  rwa [← list_eq_cons1 bs h1] at hres

private theorem decodeScalarSpec_invalid_lt {bs : List UInt8} (h1 : 1 ≤ bs.length)
    (h : ¬(bs[0]'(by omega) ≤ asciiMax) ∧ bs[0]'(by omega) < lead2Min) :
    decodeScalarSpec bs = none := by
  have hltN := UInt8.lt_iff_toNat_lt.mp h.2
  have h2 := lead2Min_toNat
  have h3 := lead3Min_toNat
  have h4 := lead4Min_toNat
  rw [list_eq_cons1 bs h1]
  simp [decodeScalarSpec, h.1, not_in_lead2 bs[0] (Or.inl (by omega)),
    not_in_lead3 bs[0] (Or.inl (by omega)), not_in_lead4 bs[0] (Or.inl (by omega))]

private theorem decodeScalarSpec_invalid_gt {bs : List UInt8} (h1 : 1 ≤ bs.length)
    (hgt : ¬(bs[0]'(by omega) ≤ lead4Max)) : decodeScalarSpec bs = none := by
  have hgtN : ¬(bs[0]'(by omega)).toNat ≤ lead4Max.toNat := by
    simpa only [UInt8.le_iff_toNat_le] using hgt
  have ha := asciiMax_toNat
  have h2 := lead2Max_toNat
  have h3 := lead3Max_toNat
  have h4 := lead4Max_toNat
  rw [list_eq_cons1 bs h1]
  simp [decodeScalarSpec, not_le_asciiMax bs[0] (by omega), not_in_lead2 bs[0] (Or.inr (by omega)),
    not_in_lead3 bs[0] (Or.inr (by omega)), not_in_lead4 bs[0] (Or.inr (by omega))]

private theorem lead_and_true {lo hi b : UInt8} (h : lo ≤ b ∧ b ≤ hi) :
    (lo ≤ b && b ≤ hi) = true := by
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact h

private theorem decodeScalarSpec_lead2_short {bs : List UInt8} (hbd : 1 ≤ bs.length ∧ bs.length < 2)
    (hlead : lead2Min ≤ bs[0]'(by omega) ∧ bs[0]'(by omega) ≤ lead2Max) :
    decodeScalarSpec bs = none := by
  rcases bs with _ | ⟨b0, _ | ⟨_, _⟩⟩
  · simp at hbd
  · have hloN : lead2Min.toNat ≤ b0.toNat := by simpa [UInt8.le_iff_toNat_le] using hlead.1
    have ha := asciiMax_toNat
    have h2 := lead2Min_toNat
    simp [decodeScalarSpec, not_le_asciiMax b0 (by omega)]
  · simp at hbd
    omega

private theorem decodeScalarSpec_lead2_err {bs : List UInt8} (h2 : 2 ≤ bs.length)
    (hlead : lead2Min ≤ bs[0]'(by omega) ∧ bs[0]'(by omega) ≤ lead2Max)
    (hc : isContByte (bs[1]'(by omega)) = false) : decodeScalarSpec bs = none := by
  have hloN := UInt8.le_iff_toNat_le.mp hlead.1
  have ha := asciiMax_toNat
  have hm := lead2Min_toNat
  rw [list_eq_cons2 bs h2]
  simp [decodeScalarSpec, not_le_asciiMax bs[0] (by omega), lead_and_true hlead, hc]

private theorem decodeScalarSpec_lead2_ok {bs : List UInt8} (h2 : 2 ≤ bs.length)
    (hlead : lead2Min ≤ bs[0]'(by omega) ∧ bs[0]'(by omega) ≤ lead2Max)
    (hc : isContByte (bs[1]'(by omega)) = true) :
    decodeScalarSpec bs = some (combine2 (bs[0]'(by omega)) (bs[1]'(by omega)), bs.drop 2) := by
  have hloN := UInt8.le_iff_toNat_le.mp hlead.1
  have ha := asciiMax_toNat
  have hm := lead2Min_toNat
  have hres :
    decodeScalarSpec (bs[0] :: bs[1] :: bs.drop 2) = some (combine2 bs[0] bs[1], bs.drop 2) := by
    simp [decodeScalarSpec, not_le_asciiMax bs[0] (by omega), lead_and_true hlead, hc]
  rwa [← list_eq_cons2 bs h2] at hres

private theorem decodeScalarSpec_lead3_short {bs : List UInt8} (hbd : 1 ≤ bs.length ∧ bs.length < 3)
    (hlead : lead3Min ≤ bs[0]'(by omega) ∧ bs[0]'(by omega) ≤ lead3Max) :
    decodeScalarSpec bs = none := by
  rcases bs with _ | ⟨b0, t⟩
  · simp at hbd
  · have hloN : lead3Min.toNat ≤ b0.toNat := by simpa [UInt8.le_iff_toNat_le] using hlead.1
    have ha := asciiMax_toNat
    have h2 := lead2Max_toNat
    have h3 := lead3Min_toNat
    rcases t with _ | ⟨_, _ | ⟨_, _⟩⟩
    · simp [decodeScalarSpec, not_le_asciiMax b0 (by omega), not_in_lead2 b0 (Or.inr (by omega))]
    · simp [decodeScalarSpec, not_le_asciiMax b0 (by omega), not_in_lead2 b0 (Or.inr (by omega))]
    · simp at hbd
      omega

private theorem decodeScalarSpec_lead3_err {bs : List UInt8} (h3 : 3 ≤ bs.length)
    (hlead : lead3Min ≤ bs[0]'(by omega) ∧ bs[0]'(by omega) ≤ lead3Max)
    (hc :
      (validLead3Second (bs[0]'(by omega)) (bs[1]'(by omega)) && isContByte (bs[2]'(by omega))) =
        false) :
    decodeScalarSpec bs = none := by
  have hloN := UInt8.le_iff_toNat_le.mp hlead.1
  have ha := asciiMax_toNat
  have h2 := lead2Max_toNat
  have hm := lead3Min_toNat
  rw [list_eq_cons3 bs h3]
  simp [decodeScalarSpec, not_le_asciiMax bs[0] (by omega), not_in_lead2 bs[0] (Or.inr (by omega)),
    lead_and_true hlead, hc]

private theorem decodeScalarSpec_lead3_ok {bs : List UInt8} (h3 : 3 ≤ bs.length)
    (hlead : lead3Min ≤ bs[0]'(by omega) ∧ bs[0]'(by omega) ≤ lead3Max)
    (hc :
      validLead3Second (bs[0]'(by omega)) (bs[1]'(by omega)) = true ∧
        isContByte (bs[2]'(by omega)) = true) :
    decodeScalarSpec bs =
      some (combine3 (bs[0]'(by omega)) (bs[1]'(by omega)) (bs[2]'(by omega)), bs.drop 3) := by
  have hloN := UInt8.le_iff_toNat_le.mp hlead.1
  have ha := asciiMax_toNat
  have h2 := lead2Max_toNat
  have hm := lead3Min_toNat
  have hres :
    decodeScalarSpec (bs[0] :: bs[1] :: bs[2] :: bs.drop 3) =
      some (combine3 bs[0] bs[1] bs[2], bs.drop 3) := by
    simp [decodeScalarSpec, not_le_asciiMax bs[0] (by omega),
      not_in_lead2 bs[0] (Or.inr (by omega)), lead_and_true hlead, hc.1, hc.2]
  rwa [← list_eq_cons3 bs h3] at hres

private theorem decodeScalarSpec_lead4_short {bs : List UInt8} (hbd : 1 ≤ bs.length ∧ bs.length < 4)
    (hlead : lead4Min ≤ bs[0]'(by omega) ∧ bs[0]'(by omega) ≤ lead4Max) :
    decodeScalarSpec bs = none := by
  rcases bs with _ | ⟨b0, t⟩
  · simp at hbd
  · have hloN : lead4Min.toNat ≤ b0.toNat := by simpa [UInt8.le_iff_toNat_le] using hlead.1
    have ha := asciiMax_toNat
    have h2 := lead2Max_toNat
    have h3 := lead3Max_toNat
    have h4 := lead4Min_toNat
    rcases t with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩
    · simp [decodeScalarSpec, not_le_asciiMax b0 (by omega), not_in_lead2 b0 (Or.inr (by omega)),
        not_in_lead3 b0 (Or.inr (by omega))]
    · simp [decodeScalarSpec, not_le_asciiMax b0 (by omega), not_in_lead2 b0 (Or.inr (by omega)),
        not_in_lead3 b0 (Or.inr (by omega))]
    · simp [decodeScalarSpec, not_le_asciiMax b0 (by omega), not_in_lead2 b0 (Or.inr (by omega)),
        not_in_lead3 b0 (Or.inr (by omega))]
    · simp at hbd
      omega

private theorem decodeScalarSpec_lead4_err {bs : List UInt8} (h4 : 4 ≤ bs.length)
    (hlead : lead4Min ≤ bs[0]'(by omega) ∧ bs[0]'(by omega) ≤ lead4Max)
    (hc :
      (validLead4Second (bs[0]'(by omega)) (bs[1]'(by omega)) && isContByte (bs[2]'(by omega)) &&
          isContByte (bs[3]'(by omega))) =
        false) :
    decodeScalarSpec bs = none := by
  have hloN := UInt8.le_iff_toNat_le.mp hlead.1
  have ha := asciiMax_toNat
  have h2 := lead2Max_toNat
  have h3 := lead3Max_toNat
  have hm := lead4Min_toNat
  rw [list_eq_cons4 bs h4]
  simp [decodeScalarSpec, not_le_asciiMax bs[0] (by omega), not_in_lead2 bs[0] (Or.inr (by omega)),
    not_in_lead3 bs[0] (Or.inr (by omega)), lead_and_true hlead, hc]

/-- Evidence that the three trailing bytes of a 4-byte UTF-8 sequence are valid. This is proof-only
evidence. -/
private structure Lead4TailValid (bs : List UInt8) (h4 : 4 ≤ bs.length) : Prop where
  /-- The second byte satisfies the lead-4 second-byte restriction. -/
  secondValid : validLead4Second (bs[0]'(by omega)) (bs[1]'(by omega)) = true
  /-- The third byte is a valid continuation byte. -/
  thirdCont : isContByte (bs[2]'(by omega)) = true
  /-- The fourth byte is a valid continuation byte. -/
  fourthCont : isContByte (bs[3]'(by omega)) = true

private theorem decodeScalarSpec_lead4_ok {bs : List UInt8} (h4 : 4 ≤ bs.length)
    (hlead : lead4Min ≤ bs[0]'(by omega) ∧ bs[0]'(by omega) ≤ lead4Max)
    (hc : Lead4TailValid bs h4) :
    decodeScalarSpec bs =
      some
        (combine4 (bs[0]'(by omega)) (bs[1]'(by omega)) (bs[2]'(by omega)) (bs[3]'(by omega)),
          bs.drop 4) := by
  have hloN := UInt8.le_iff_toNat_le.mp hlead.1
  have ha := asciiMax_toNat
  have h2 := lead2Max_toNat
  have h3 := lead3Max_toNat
  have hm := lead4Min_toNat
  have hres :
    decodeScalarSpec (bs[0] :: bs[1] :: bs[2] :: bs[3] :: bs.drop 4) =
      some (combine4 bs[0] bs[1] bs[2] bs[3], bs.drop 4) := by
    simp [decodeScalarSpec, not_le_asciiMax bs[0] (by omega),
      not_in_lead2 bs[0] (Or.inr (by omega)), not_in_lead3 bs[0] (Or.inr (by omega)),
      lead_and_true hlead, hc.secondValid, hc.thirdCont, hc.fourthCont]
  rwa [← list_eq_cons4 bs h4] at hres

/-! ## Executable `mp def` implementations -/

-- Check whether every byte of `s` is 7-bit ASCII (`0x00..0x7F`).
public mp def isAscii (s : &[UInt8]) ensures result = isAsciiSpec s.toList : Bool := do
  let mut ok := true
  for b in s
      invariant pref _ => ok' = isAsciiSpec (s.toList.take pref.length) do
    if b > asciiMax then
      ok := false
  return ok

mp prove isAscii by
  mp_vc [isAscii.Post, Codec.range_usize_length, Span.start]
  case loop_entry.b => simp [isAsciiSpec]
  case loop_step.b.then =>
    have hlt : pref.length < s.toList.length := by omega
    have hfb : decide (s.toList[pref.length]'hlt ≤ asciiMax) = false := by
      simp only [decide_eq_false_iff_not, UInt8.le_iff_toNat_le, asciiMax_toNat,
        ← ‹b = pref.length›]
      omega
    simp only [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some, isAsciiSpec,
      List.all_append, List.all_cons, List.all_nil, Bool.and_true, hfb, Bool.and_false]
  case loop_step.b.else =>
    have hlt : pref.length < s.toList.length := by omega
    have htb : decide (s.toList[pref.length]'hlt ≤ asciiMax) = true := by
      simp only [decide_eq_true_eq, UInt8.le_iff_toNat_le, asciiMax_toNat, ← ‹b = pref.length›]
      omega
    simp only [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some, isAsciiSpec,
      List.all_append, List.all_cons, List.all_nil, Bool.and_true, htb]
    exact hinv
  case loop_exit.b =>
    rw [List.take_length] at hinv
    exact hinv
  all_goals mp_arith [Span.start]

-- Check whether `b` is a valid UTF-8 continuation byte (`0x80..0xBF`).
private mp def checkCont (b : UInt8) ensures result = isContByte (UInt8.ofNat b) : Bool :=
  contMin ≤ b && b ≤ contMax

mp prove checkCont by
  mp_vcgen
  all_goals try exact trivial
  all_goals
    unfold checkCont.Post isContByte
    simp only [UInt8.ofNat_toNat, UInt8.le_iff_toNat_le, contMin_toNat, contMax_toNat,
      decide_eq_true_eq] at *
    all_goals simp_all
    all_goals omega

-- Check whether `b1` is a valid second byte after 3-byte leading byte `b0`.
private mp def checkLead3Second (b0 b1 : UInt8) ensures
  result = validLead3Second (UInt8.ofNat b0) (UInt8.ofNat b1) : Bool := do
  if b0 == lead3Min then
    return lead3E0Min ≤ b1 && b1 ≤ contMax
  else if b0 == lead3Surrogate then
    return contMin ≤ b1 && b1 ≤ lead3EdMax
  else
    return checkCont b1

mp prove checkLead3Second by
  mp_vcgen
  all_goals try exact trivial
  all_goals
    unfold checkLead3Second.Post validLead3Second isContByte
    simp only [checkCont.Post, isContByte, UInt8.ofNat_toNat, UInt8.le_iff_toNat_le,
      ← UInt8.toNat_inj, lead3Min_toNat, lead3E0Min_toNat, lead3Surrogate_toNat, lead3EdMax_toNat,
      contMin_toNat, contMax_toNat, decide_eq_true_eq, beq_iff_eq] at *
    try split
    all_goals try split
    all_goals simp_all
    all_goals omega

-- Check whether `b1` is a valid second byte after 4-byte leading byte `b0`.
private mp def checkLead4Second (b0 b1 : UInt8) ensures
  result = validLead4Second (UInt8.ofNat b0) (UInt8.ofNat b1) : Bool := do
  if b0 == lead4Min then
    return lead4F0Min ≤ b1 && b1 ≤ contMax
  else if b0 == lead4Max then
    return contMin ≤ b1 && b1 ≤ lead4F4Max
  else
    return checkCont b1

mp prove checkLead4Second by
  mp_vcgen
  all_goals try exact trivial
  all_goals
    unfold checkLead4Second.Post validLead4Second isContByte
    simp only [checkCont.Post, isContByte, UInt8.ofNat_toNat, UInt8.le_iff_toNat_le,
      ← UInt8.toNat_inj, lead4Min_toNat, lead4F0Min_toNat, lead4Max_toNat, lead4F4Max_toNat,
      contMin_toNat, contMax_toNat, decide_eq_true_eq, beq_iff_eq] at *
    try split
    all_goals try split
    all_goals simp_all
    all_goals omega

private theorem cont_of_post {b : UInt8} {r v : Bool} (hp : checkCont.Post b r) (hb : r = v) :
    isContByte b = v := by simpa only [checkCont.Post, UInt8.ofNat_toNat, hb] using hp.symm

private theorem lead3_of_post {b0 b1 : UInt8} {r v : Bool} (hp : checkLead3Second.Post b0 b1 r)
    (hb : r = v) : validLead3Second b0 b1 = v := by
  simpa only [checkLead3Second.Post, UInt8.ofNat_toNat, hb] using hp.symm

private theorem lead4_of_post {b0 b1 : UInt8} {r v : Bool} (hp : checkLead4Second.Post b0 b1 r)
    (hb : r = v) : validLead4Second b0 b1 = v := by
  simpa only [checkLead4Second.Post, UInt8.ofNat_toNat, hb] using hp.symm

-- Decode one RFC 3629 UTF-8 Unicode scalar value from `cur`, leaving `cur` unchanged on error.
public mp def nextScalar (cur : &mut Reader UInt8) ensures
  (∀ cp, result = ok cp → decodeScalarSpec cur.bytes = some (cp, cur'.bytes)) ∧
    (result = err () → decodeScalarSpec cur.bytes = none ∧ cur'.lo = cur.lo ∧ cur'.hi = cur.hi) :
  Result Unit UInt32 := do
  if cur.len == 0 then
    return err ()
  let b0 := cur[0]
  if b0 ≤ asciiMax then
    cur.advance 1
    return ok b0.toUInt32
  else if b0 < lead2Min then
    return err ()
  else if b0 ≤ lead2Max then
    if cur.len < 2 then
      return err ()
    let b1 := cur[1]
    if !checkCont b1 then
      return err ()
    cur.advance 2
    return ok (((b0 &&& lead2Mask).toUInt32 <<< 6) ||| (b1 &&& contMask).toUInt32)
  else if b0 ≤ lead3Max then
    if cur.len < 3 then
      return err ()
    let b1 := cur[1]
    let b2 := cur[2]
    if !checkLead3Second b0 b1 then
      return err ()
    if !checkCont b2 then
      return err ()
    cur.advance 3
    return ok
        (((b0 &&& lead3Mask).toUInt32 <<< 12) ||| ((b1 &&& contMask).toUInt32 <<< 6) |||
          (b2 &&& contMask).toUInt32)
  else if b0 ≤ lead4Max then
    if cur.len < 4 then
      return err ()
    let b1 := cur[1]
    let b2 := cur[2]
    let b3 := cur[3]
    if !checkLead4Second b0 b1 then
      return err ()
    if !checkCont b2 then
      return err ()
    if !checkCont b3 then
      return err ()
    cur.advance 4
    return ok
        (((b0 &&& lead4Mask).toUInt32 <<< 18) ||| ((b1 &&& contMask).toUInt32 <<< 12) |||
          ((b2 &&& contMask).toUInt32 <<< 6) |||
          (b3 &&& contMask).toUInt32)
  else
    return err ()

private theorem nextScalar_err {d : Slice UInt8} {w : Window 0 d.toList.length}
    (h : decodeScalarSpec (Window.rest d w) = none) :
    (∀ cp,
        (err () : Result Unit UInt32) = ok cp →
          decodeScalarSpec (Window.rest d w) = some (cp, Window.rest d w)) ∧
      (True → decodeScalarSpec (Window.rest d w) = none) :=
  ⟨(fun _ h => by cases h), fun _ => h⟩

private theorem rest_lo_lt {d : Slice UInt8} (w : Window 0 d.toList.length) {k : Nat}
    (hk : k < w.hi - w.lo) : w.lo + k < d.toList.length := by
  have := w.inside
  omega

private theorem cur_elem0 {d : Slice UInt8} (w : Window 0 d.toList.length) (h : 0 < w.hi - w.lo) :
    d.toList[w.lo]'(by
          have := w.inside
          omega) =
      (Window.rest d w)[0]'(by
          rw [Window.rest_length_of_slice]
          exact h) := by
  have he :=
    Codec.reader_elem_eq d w 0
      (by
        simp only [Window.len]
        exact h)
  simpa only [Slice.toVector, Vector.getElem_mk, List.getElem_toArray, Nat.add_zero] using he

private theorem cur_elem_k {d : Slice UInt8} (w : Window 0 d.toList.length) (k : Nat)
    (h : k < w.hi - w.lo) :
    d.toList[w.lo + k]'(rest_lo_lt w h) =
      (Window.rest d w)[k]'(by
          rw [Window.rest_length_of_slice]
          exact h) := by
  have he :=
    Codec.reader_elem_eq d w k
      (by
        simp only [Window.len]
        exact h)
  simpa only [Slice.toVector, Vector.getElem_mk, List.getElem_toArray] using he

private theorem rest_len_ge {d : Slice UInt8} (w : Window 0 d.toList.length) {k : Nat}
    (h : k ≤ w.hi - w.lo) : k ≤ (Window.rest d w).length := by
  rw [Window.rest_length_of_slice]
  exact h

private theorem rest_len_lt {d : Slice UInt8} (w : Window 0 d.toList.length) {k : Nat}
    (h : w.hi - w.lo < k) : (Window.rest d w).length < k := by
  rw [Window.rest_length_of_slice]
  exact h

private theorem rest_lead_bounds {d : Slice UInt8} (w : Window 0 d.toList.length) {lo hi : UInt8}
    (hpos : 0 < w.hi - w.lo)
    (h :
      lo.toNat ≤ (d.toList[w.lo]'(rest_lo_lt w hpos)).toNat ∧
        (d.toList[w.lo]'(rest_lo_lt w hpos)).toNat ≤ hi.toNat) :
    lo ≤ (Window.rest d w)[0]'(rest_len_ge w hpos) ∧
      (Window.rest d w)[0]'(rest_len_ge w hpos) ≤ hi := by
  rw [← cur_elem0 w hpos]
  exact ⟨UInt8.le_iff_toNat_le.mpr h.1, UInt8.le_iff_toNat_le.mpr h.2⟩

private theorem rest_lead2 {d : Slice UInt8} (w : Window 0 d.toList.length) (hpos : 0 < w.hi - w.lo)
    (h :
      lead2Min.toNat ≤ (d.toList[w.lo]'(rest_lo_lt w hpos)).toNat ∧
        (d.toList[w.lo]'(rest_lo_lt w hpos)).toNat ≤ lead2Max.toNat) :
    lead2Min ≤ (Window.rest d w)[0]'(rest_len_ge w hpos) ∧
      (Window.rest d w)[0]'(rest_len_ge w hpos) ≤ lead2Max :=
  rest_lead_bounds w hpos h

private theorem rest_lead3 {d : Slice UInt8} (w : Window 0 d.toList.length) (hpos : 0 < w.hi - w.lo)
    (h :
      lead3Min.toNat ≤ (d.toList[w.lo]'(rest_lo_lt w hpos)).toNat ∧
        (d.toList[w.lo]'(rest_lo_lt w hpos)).toNat ≤ lead3Max.toNat) :
    lead3Min ≤ (Window.rest d w)[0]'(rest_len_ge w hpos) ∧
      (Window.rest d w)[0]'(rest_len_ge w hpos) ≤ lead3Max :=
  rest_lead_bounds w hpos h

private theorem rest_lead4 {d : Slice UInt8} (w : Window 0 d.toList.length) (hpos : 0 < w.hi - w.lo)
    (h :
      lead4Min.toNat ≤ (d.toList[w.lo]'(rest_lo_lt w hpos)).toNat ∧
        (d.toList[w.lo]'(rest_lo_lt w hpos)).toNat ≤ lead4Max.toNat) :
    lead4Min ≤ (Window.rest d w)[0]'(rest_len_ge w hpos) ∧
      (Window.rest d w)[0]'(rest_len_ge w hpos) ≤ lead4Max :=
  rest_lead_bounds w hpos h

private theorem cur_cont_eq {d : Slice UInt8} (w : Window 0 d.toList.length) {k : Nat} {r v : Bool}
    (hk : k < w.hi - w.lo) (h : checkCont.Post (d.toList[w.lo + k]'(rest_lo_lt w hk)) r ∧ r = v) :
    isContByte ((Window.rest d w)[k]'(rest_len_ge w hk)) = v := by
  rw [← cur_elem_k w k hk]
  exact cont_of_post h.1 h.2

/-- Evidence for an ASCII 1-byte success transition in `nextScalar`. This is proof-only evidence. -/
private structure NextScalarAsciiOk (d : Slice UInt8) (cur : Window 0 d.toList.length)
    (x : Window cur.lo cur.hi) (hpos : 0 < cur.hi - cur.lo) : Prop where
  /-- The updated window advances `cur.lo` by 1. -/
  loEq : x.lo = cur.lo + 1
  /-- The updated window preserves `cur.hi`. -/
  hiEq : x.hi = cur.hi
  /-- The leading byte is 7-bit ASCII. -/
  leAscii : (d.toList[cur.lo]'(rest_lo_lt cur hpos)).toNat ≤ asciiMax.toNat

private theorem nextScalar_ascii_ok {d : Slice UInt8} (cur : Window 0 d.toList.length)
    (x : Window cur.lo cur.hi) (hpos : 0 < cur.hi - cur.lo) (h : NextScalarAsciiOk d cur x hpos) :
    nextScalar.Post d cur (ok (d.toList[cur.lo]'(rest_lo_lt cur hpos)).toUInt32) x := by
  unfold nextScalar.Post
  apply Codec.reader_ok_branch
  have h0 := cur_elem0 cur hpos
  have ha : (Window.rest d cur)[0]'(rest_len_ge cur hpos) ≤ asciiMax := by
    rw [← h0]
    exact UInt8.le_iff_toNat_le.mpr h.leAscii
  rw [Window.rest_advance d cur x 1 h.loEq h.hiEq, decodeScalarSpec_ascii (rest_len_ge cur hpos) ha,
    ← h0]

private theorem rest_lo0_lt {d : Slice UInt8} (w : Window 0 d.toList.length) (h : 0 < w.hi - w.lo) :
    w.lo < d.toList.length := by
  have := w.inside
  omega

/-- Evidence for a 2-byte UTF-8 success transition in `nextScalar`. This is proof-only evidence. -/
private structure NextScalarLead2Ok (d : Slice UInt8) (cur : Window 0 d.toList.length)
    (x : Window cur.lo cur.hi) : Prop where
  /-- At least two bytes remain in `cur`. -/
  lenGe : 2 ≤ cur.hi - cur.lo
  /-- The updated window advances `cur.lo` by 2. -/
  loEq : x.lo = cur.lo + 2
  /-- The updated window preserves `cur.hi`. -/
  hiEq : x.hi = cur.hi
  /-- The lead byte lies in `lead2Min..lead2Max`. -/
  leadRange :
    lead2Min.toNat ≤ (d.toList[cur.lo]'(rest_lo0_lt cur (by omega))).toNat ∧
      (d.toList[cur.lo]'(rest_lo0_lt cur (by omega))).toNat ≤ lead2Max.toNat
  /-- The second byte is a valid continuation byte. -/
  secondOk : isContByte (d.toList[cur.lo + 1]'(rest_lo_lt cur (k := 1) (by omega))) = true

private theorem nextScalar_lead2_ok {d : Slice UInt8} {cur : Window 0 d.toList.length}
    {x : Window cur.lo cur.hi} (h : NextScalarLead2Ok d cur x) :
    nextScalar.Post d cur
      (ok
        (combine2 (d.toList[cur.lo]'(rest_lo0_lt cur (Nat.lt_of_lt_of_le (by decide) h.lenGe)))
          (d.toList[cur.lo +
              1]'(rest_lo_lt cur (k := 1) (Nat.lt_of_lt_of_le (by decide) h.lenGe)))))
      x := by
  unfold nextScalar.Post
  have hlen := h.lenGe
  apply Codec.reader_ok_branch
  rw [Window.rest_advance d cur x 2 h.loEq h.hiEq,
    decodeScalarSpec_lead2_ok (rest_len_ge cur hlen) (rest_lead2 cur (by omega) h.leadRange)
      (by
        rw [← cur_elem_k cur 1 (by omega)]
        exact h.secondOk),
    ← cur_elem0 cur (by omega), ← cur_elem_k cur 1 (by omega)]

private theorem nextScalar_invalid_lt {d : Slice UInt8} (cur : Window 0 d.toList.length)
    (hpos : 0 < cur.hi - cur.lo)
    (h :
      asciiMax.toNat < (d.toList[cur.lo]'(rest_lo0_lt cur hpos)).toNat ∧
        (d.toList[cur.lo]'(rest_lo0_lt cur hpos)).toNat < lead2Min.toNat) :
    nextScalar.Post d cur (err ()) cur.start := by
  unfold nextScalar.Post
  have h0 := cur_elem0 cur hpos
  refine
    Codec.reader_err_branch
      ⟨decodeScalarSpec_invalid_lt (rest_len_ge cur hpos) ⟨?_, ?_⟩, Window.start_lo cur,
        Window.start_hi cur⟩
  · rw [← h0]
    exact mt UInt8.le_iff_toNat_le.mp (by omega)
  · rw [← h0]
    exact UInt8.lt_iff_toNat_lt.mpr h.2

private theorem nextScalar_invalid_gt {d : Slice UInt8} (cur : Window 0 d.toList.length)
    (hpos : 0 < cur.hi - cur.lo)
    (hgt : lead4Max.toNat < (d.toList[cur.lo]'(rest_lo0_lt cur hpos)).toNat) :
    nextScalar.Post d cur (err ()) cur.start := by
  unfold nextScalar.Post
  have h0 := cur_elem0 cur hpos
  refine
    Codec.reader_err_branch
      ⟨decodeScalarSpec_invalid_gt (rest_len_ge cur hpos) ?_, Window.start_lo cur,
        Window.start_hi cur⟩
  rw [← h0]
  exact mt UInt8.le_iff_toNat_le.mp (by omega)

/-- Evidence for a 3-byte UTF-8 success transition in `nextScalar`. This is proof-only evidence. -/
private structure NextScalarLead3Ok (d : Slice UInt8) (cur : Window 0 d.toList.length)
    (x : Window cur.lo cur.hi) : Prop where
  /-- At least three bytes remain in `cur`. -/
  lenGe : 3 ≤ cur.hi - cur.lo
  /-- The updated window advances `cur.lo` by 3. -/
  loEq : x.lo = cur.lo + 3
  /-- The updated window preserves `cur.hi`. -/
  hiEq : x.hi = cur.hi
  /-- The lead byte lies in `lead3Min..lead3Max`. -/
  leadRange :
    lead3Min.toNat ≤ (d.toList[cur.lo]'(rest_lo0_lt cur (by omega))).toNat ∧
      (d.toList[cur.lo]'(rest_lo0_lt cur (by omega))).toNat ≤ lead3Max.toNat
  /-- The second byte satisfies `validLead3Second`. -/
  secondOk :
    validLead3Second (d.toList[cur.lo]'(rest_lo0_lt cur (by omega)))
        (d.toList[cur.lo + 1]'(rest_lo_lt cur (k := 1) (by omega))) =
      true
  /-- The third byte is a valid continuation byte. -/
  thirdOk : isContByte (d.toList[cur.lo + 2]'(rest_lo_lt cur (k := 2) (by omega))) = true

private theorem nextScalar_lead3_ok {d : Slice UInt8} {cur : Window 0 d.toList.length}
    {x : Window cur.lo cur.hi} (h : NextScalarLead3Ok d cur x) :
    nextScalar.Post d cur
      (ok
        (combine3 (d.toList[cur.lo]'(rest_lo0_lt cur (Nat.lt_of_lt_of_le (by decide) h.lenGe)))
          (d.toList[cur.lo + 1]'(rest_lo_lt cur (k := 1) (Nat.lt_of_lt_of_le (by decide) h.lenGe)))
          (d.toList[cur.lo +
              2]'(rest_lo_lt cur (k := 2) (Nat.lt_of_lt_of_le (by decide) h.lenGe)))))
      x := by
  unfold nextScalar.Post
  have hlen := h.lenGe
  apply Codec.reader_ok_branch
  rw [Window.rest_advance d cur x 3 h.loEq h.hiEq,
    decodeScalarSpec_lead3_ok (rest_len_ge cur hlen) (rest_lead3 cur (by omega) h.leadRange)
      ⟨by
        rw [← cur_elem0 cur (by omega), ← cur_elem_k cur 1 (by omega)]
        exact h.secondOk, by
        rw [← cur_elem_k cur 2 (by omega)]
        exact h.thirdOk⟩,
    ← cur_elem0 cur (by omega), ← cur_elem_k cur 1 (by omega), ← cur_elem_k cur 2 (by omega)]

/-- Evidence for a 4-byte UTF-8 success transition in `nextScalar`. This is proof-only evidence. -/
private structure NextScalarLead4Ok (d : Slice UInt8) (cur : Window 0 d.toList.length)
    (x : Window cur.lo cur.hi) : Prop where
  /-- At least four bytes remain in `cur`. -/
  lenGe : 4 ≤ cur.hi - cur.lo
  /-- The updated window advances `cur.lo` by 4. -/
  loEq : x.lo = cur.lo + 4
  /-- The updated window preserves `cur.hi`. -/
  hiEq : x.hi = cur.hi
  /-- The lead byte lies in `lead4Min..lead4Max`. -/
  leadRange :
    lead4Min.toNat ≤ (d.toList[cur.lo]'(rest_lo0_lt cur (by omega))).toNat ∧
      (d.toList[cur.lo]'(rest_lo0_lt cur (by omega))).toNat ≤ lead4Max.toNat
  /-- The second byte satisfies `validLead4Second`. -/
  secondOk :
    validLead4Second (d.toList[cur.lo]'(rest_lo0_lt cur (by omega)))
        (d.toList[cur.lo + 1]'(rest_lo_lt cur (k := 1) (by omega))) =
      true
  /-- The third byte is a valid continuation byte. -/
  thirdOk : isContByte (d.toList[cur.lo + 2]'(rest_lo_lt cur (k := 2) (by omega))) = true
  /-- The fourth byte is a valid continuation byte. -/
  fourthOk : isContByte (d.toList[cur.lo + 3]'(rest_lo_lt cur (k := 3) (by omega))) = true

private theorem nextScalar_lead4_ok {d : Slice UInt8} {cur : Window 0 d.toList.length}
    {x : Window cur.lo cur.hi} (h : NextScalarLead4Ok d cur x) :
    nextScalar.Post d cur
      (ok
        (combine4 (d.toList[cur.lo]'(rest_lo0_lt cur (Nat.lt_of_lt_of_le (by decide) h.lenGe)))
          (d.toList[cur.lo + 1]'(rest_lo_lt cur (k := 1) (Nat.lt_of_lt_of_le (by decide) h.lenGe)))
          (d.toList[cur.lo + 2]'(rest_lo_lt cur (k := 2) (Nat.lt_of_lt_of_le (by decide) h.lenGe)))
          (d.toList[cur.lo +
              3]'(rest_lo_lt cur (k := 3) (Nat.lt_of_lt_of_le (by decide) h.lenGe)))))
      x := by
  unfold nextScalar.Post
  have hlen := h.lenGe
  apply Codec.reader_ok_branch
  rw [Window.rest_advance d cur x 4 h.loEq h.hiEq,
    decodeScalarSpec_lead4_ok (rest_len_ge cur hlen) (rest_lead4 cur (by omega) h.leadRange)
      ⟨by
        rw [← cur_elem0 cur (by omega), ← cur_elem_k cur 1 (by omega)]
        exact h.secondOk, by
        rw [← cur_elem_k cur 2 (by omega)]
        exact h.thirdOk, by
        rw [← cur_elem_k cur 3 (by omega)]
        exact h.fourthOk⟩,
    ← cur_elem0 cur (by omega), ← cur_elem_k cur 1 (by omega), ← cur_elem_k cur 2 (by omega), ←
    cur_elem_k cur 3 (by omega)]

private theorem nextScalar_lead3_err_b1 {d : Slice UInt8} {cur : Window 0 d.toList.length}
    (h3 : 3 ≤ cur.hi - cur.lo)
    (hlead :
      lead3Min.toNat ≤ (d.toList[cur.lo]'(rest_lo0_lt cur (by omega))).toNat ∧
        (d.toList[cur.lo]'(rest_lo0_lt cur (by omega))).toNat ≤ lead3Max.toNat)
    (hbad :
      validLead3Second (d.toList[cur.lo]'(rest_lo0_lt cur (by omega)))
          (d.toList[cur.lo + 1]'(rest_lo_lt cur (k := 1) (by omega))) =
        false) :
    nextScalar.Post d cur (err ()) cur.start := by
  unfold nextScalar.Post
  refine
    Codec.reader_err_branch
      ⟨decodeScalarSpec_lead3_err (rest_len_ge cur h3) (rest_lead3 cur (by omega) hlead) ?_,
        Window.start_lo cur, Window.start_hi cur⟩
  rw [← cur_elem0 cur (by omega), ← cur_elem_k cur 1 (by omega), hbad]
  rfl

private theorem nextScalar_lead3_err_b2 {d : Slice UInt8} {cur : Window 0 d.toList.length}
    (h3 : 3 ≤ cur.hi - cur.lo)
    (hlead :
      lead3Min.toNat ≤ (d.toList[cur.lo]'(rest_lo0_lt cur (by omega))).toNat ∧
        (d.toList[cur.lo]'(rest_lo0_lt cur (by omega))).toNat ≤ lead3Max.toNat)
    (hbad : isContByte (d.toList[cur.lo + 2]'(rest_lo_lt cur (k := 2) (by omega))) = false) :
    nextScalar.Post d cur (err ()) cur.start := by
  unfold nextScalar.Post
  refine
    Codec.reader_err_branch
      ⟨decodeScalarSpec_lead3_err (rest_len_ge cur h3) (rest_lead3 cur (by omega) hlead) ?_,
        Window.start_lo cur, Window.start_hi cur⟩
  rw [← cur_elem_k cur 2 (by omega), hbad, Bool.and_false]

private theorem nextScalar_lead4_err_b1 {d : Slice UInt8} {cur : Window 0 d.toList.length}
    (h4 : 4 ≤ cur.hi - cur.lo)
    (hlead :
      lead4Min.toNat ≤ (d.toList[cur.lo]'(rest_lo0_lt cur (by omega))).toNat ∧
        (d.toList[cur.lo]'(rest_lo0_lt cur (by omega))).toNat ≤ lead4Max.toNat)
    (hbad :
      validLead4Second (d.toList[cur.lo]'(rest_lo0_lt cur (by omega)))
          (d.toList[cur.lo + 1]'(rest_lo_lt cur (k := 1) (by omega))) =
        false) :
    nextScalar.Post d cur (err ()) cur.start := by
  unfold nextScalar.Post
  refine
    Codec.reader_err_branch
      ⟨decodeScalarSpec_lead4_err (rest_len_ge cur h4) (rest_lead4 cur (by omega) hlead) ?_,
        Window.start_lo cur, Window.start_hi cur⟩
  rw [← cur_elem0 cur (by omega), ← cur_elem_k cur 1 (by omega), hbad]
  rfl

private theorem nextScalar_lead4_err_b2 {d : Slice UInt8} {cur : Window 0 d.toList.length}
    (h4 : 4 ≤ cur.hi - cur.lo)
    (hlead :
      lead4Min.toNat ≤ (d.toList[cur.lo]'(rest_lo0_lt cur (by omega))).toNat ∧
        (d.toList[cur.lo]'(rest_lo0_lt cur (by omega))).toNat ≤ lead4Max.toNat)
    (hbad : isContByte (d.toList[cur.lo + 2]'(rest_lo_lt cur (k := 2) (by omega))) = false) :
    nextScalar.Post d cur (err ()) cur.start := by
  unfold nextScalar.Post
  refine
    Codec.reader_err_branch
      ⟨decodeScalarSpec_lead4_err (rest_len_ge cur h4) (rest_lead4 cur (by omega) hlead) ?_,
        Window.start_lo cur, Window.start_hi cur⟩
  rw [← cur_elem_k cur 2 (by omega), hbad]
  simp

private theorem nextScalar_lead4_err_b3 {d : Slice UInt8} {cur : Window 0 d.toList.length}
    (h4 : 4 ≤ cur.hi - cur.lo)
    (hlead :
      lead4Min.toNat ≤ (d.toList[cur.lo]'(rest_lo0_lt cur (by omega))).toNat ∧
        (d.toList[cur.lo]'(rest_lo0_lt cur (by omega))).toNat ≤ lead4Max.toNat)
    (hbad : isContByte (d.toList[cur.lo + 3]'(rest_lo_lt cur (k := 3) (by omega))) = false) :
    nextScalar.Post d cur (err ()) cur.start := by
  unfold nextScalar.Post
  refine
    Codec.reader_err_branch
      ⟨decodeScalarSpec_lead4_err (rest_len_ge cur h4) (rest_lead4 cur (by omega) hlead) ?_,
        Window.start_lo cur, Window.start_hi cur⟩
  rw [← cur_elem_k cur 3 (by omega), hbad, Bool.and_false]

private theorem nextScalar_post_err {d : Slice UInt8} (cur : Window 0 d.toList.length)
    (hnone : decodeScalarSpec (Window.rest d cur) = none) :
    nextScalar.Post d cur (err ()) cur.start :=
  Codec.reader_err_branch ⟨hnone, Window.start_lo cur, Window.start_hi cur⟩

private theorem nextScalar_lead2_short {d : Slice UInt8} (cur : Window 0 d.toList.length)
    (hbd : 1 ≤ cur.hi - cur.lo ∧ cur.hi - cur.lo < 2)
    (hlead :
      lead2Min.toNat ≤ (d.toList[cur.lo]'(rest_lo0_lt cur (by omega))).toNat ∧
        (d.toList[cur.lo]'(rest_lo0_lt cur (by omega))).toNat ≤ lead2Max.toNat) :
    nextScalar.Post d cur (err ()) cur.start :=
  nextScalar_post_err cur
    (decodeScalarSpec_lead2_short ⟨rest_len_ge cur hbd.1, rest_len_lt cur hbd.2⟩
      (rest_lead2 cur (by omega) hlead))

private theorem nextScalar_lead2_err {d : Slice UInt8} (cur : Window 0 d.toList.length)
    (h2 : 2 ≤ cur.hi - cur.lo)
    (hlead :
      lead2Min.toNat ≤ (d.toList[cur.lo]'(rest_lo0_lt cur (by omega))).toNat ∧
        (d.toList[cur.lo]'(rest_lo0_lt cur (by omega))).toNat ≤ lead2Max.toNat)
    (hbad : isContByte (d.toList[cur.lo + 1]'(rest_lo_lt cur (k := 1) (by omega))) = false) :
    nextScalar.Post d cur (err ()) cur.start := by
  refine
    nextScalar_post_err cur
      (decodeScalarSpec_lead2_err (rest_len_ge cur h2) (rest_lead2 cur (by omega) hlead) ?_)
  rw [← cur_elem_k cur 1 (by omega)]
  exact hbad

private theorem nextScalar_lead3_short {d : Slice UInt8} (cur : Window 0 d.toList.length)
    (hbd : 1 ≤ cur.hi - cur.lo ∧ cur.hi - cur.lo < 3)
    (hlead :
      lead3Min.toNat ≤ (d.toList[cur.lo]'(rest_lo0_lt cur (by omega))).toNat ∧
        (d.toList[cur.lo]'(rest_lo0_lt cur (by omega))).toNat ≤ lead3Max.toNat) :
    nextScalar.Post d cur (err ()) cur.start :=
  nextScalar_post_err cur
    (decodeScalarSpec_lead3_short ⟨rest_len_ge cur hbd.1, rest_len_lt cur hbd.2⟩
      (rest_lead3 cur (by omega) hlead))

private theorem nextScalar_lead4_short {d : Slice UInt8} (cur : Window 0 d.toList.length)
    (hbd : 1 ≤ cur.hi - cur.lo ∧ cur.hi - cur.lo < 4)
    (hlead :
      lead4Min.toNat ≤ (d.toList[cur.lo]'(rest_lo0_lt cur (by omega))).toNat ∧
        (d.toList[cur.lo]'(rest_lo0_lt cur (by omega))).toNat ≤ lead4Max.toNat) :
    nextScalar.Post d cur (err ()) cur.start :=
  nextScalar_post_err cur
    (decodeScalarSpec_lead4_short ⟨rest_len_ge cur hbd.1, rest_len_lt cur hbd.2⟩
      (rest_lead4 cur (by omega) hlead))

private theorem nextScalar_empty {d : Slice UInt8} (cur : Window 0 d.toList.length)
    (h0 : cur.lo = cur.hi) : nextScalar.Post d cur (err ()) cur.start :=
  nextScalar_post_err cur (by simp [Window.rest_empty d cur h0, decodeScalarSpec])

mp prove nextScalar by
  mp_vcgen
  all_goals try exact trivial
  all_goals
    try
      fail_if_success unfold nextScalar.Post
      try simp only [decide_eq_true_eq, beq_iff_eq] at *
      mp_step [nextScalar.Pre, Span.start]
      mp_frame
      all_goals try mp_arith [Span.start]
  all_goals
    try simp only [decide_eq_true_eq, beq_iff_eq] at *
    mp_step [Span.start]
  case' post.then => refine nextScalar_empty cur ?_
  case' post.else.then => refine nextScalar_ascii_ok cur x ?_ ⟨‹_›, ‹_›, ?_⟩
  case' post.else.else.then => refine nextScalar_invalid_lt cur ?_ ⟨?_, ?_⟩
  case' post.else.else.else.then.then => refine nextScalar_lead2_short cur ⟨?_, ?_⟩ ⟨?_, ?_⟩
  case' post.else.else.else.then.else.then =>
    refine nextScalar_lead2_err cur ?_ ⟨?_, ?_⟩ (cont_of_post h_checkCont h_then_2)
  case' post.else.else.else.then.else.else =>
    refine nextScalar_lead2_ok ⟨?_, ‹_›, ‹_›, ⟨?_, ?_⟩, cont_of_post h_checkCont h_else_5⟩
  case' post.else.else.else.else.then.then => refine nextScalar_lead3_short cur ⟨?_, ?_⟩ ⟨?_, ?_⟩
  case' post.else.else.else.else.then.else.then =>
    refine nextScalar_lead3_err_b1 ?_ ⟨?_, ?_⟩ (lead3_of_post h_checkLead3Second h_then_2)
  case' post.else.else.else.else.then.else.else.then =>
    refine nextScalar_lead3_err_b2 ?_ ⟨?_, ?_⟩ (cont_of_post h_checkCont h_then_2)
  case'
    post.else.else.else.else.then.else.else.else =>
    have hb1 := lead3_of_post h_checkLead3Second h_else_6
    refine nextScalar_lead3_ok ⟨?_, ‹_›, ‹_›, ⟨?_, ?_⟩, hb1, cont_of_post h_checkCont h_else_7⟩
  case' post.else.else.else.else.else.then.then =>
    refine nextScalar_lead4_short cur ⟨?_, ?_⟩ ⟨?_, ?_⟩
  case' post.else.else.else.else.else.then.else.then =>
    refine nextScalar_lead4_err_b1 ?_ ⟨?_, ?_⟩ (lead4_of_post h_checkLead4Second h_then_2)
  case' post.else.else.else.else.else.then.else.else.then =>
    refine nextScalar_lead4_err_b2 ?_ ⟨?_, ?_⟩ (cont_of_post h_checkCont h_then_2)
  case' post.else.else.else.else.else.then.else.else.else.then =>
    refine nextScalar_lead4_err_b3 ?_ ⟨?_, ?_⟩ (cont_of_post h_checkCont_2 h_then_2)
  case'
    post.else.else.else.else.else.then.else.else.else.else =>
    have hb1 := lead4_of_post h_checkLead4Second h_else_7
    have hb2 := cont_of_post h_checkCont h_else_8
    refine
      nextScalar_lead4_ok ⟨?_, ‹_›, ‹_›, ⟨?_, ?_⟩, hb1, hb2, cont_of_post h_checkCont_2 h_else_9⟩
  case' post.else.else.else.else.else.else => refine nextScalar_invalid_gt cur ?_ ?_
  all_goals
    try
      simp only [asciiMax_toNat, lead2Min_toNat, lead2Max_toNat, lead3Min_toNat, lead3Max_toNat,
        lead4Min_toNat, lead4Max_toNat]
    omega

/-- Loop invariant for `countScalars`, relating the remaining reader bytes and counter to
`decodeAllSpec`. This is proof-only evidence. -/
private structure CountScalarsInv (src rem : List UInt8) (count steps : Nat) (valid : Bool) :
    Prop where
  /-- The counted scalars plus remaining bytes never exceed the source length. -/
  countLe : count + rem.length ≤ src.length
  /-- While valid, either no bytes remain or each step consumed at least one byte. -/
  stepBound : valid = true → rem.length = 0 ∨ rem.length + steps ≤ src.length
  /-- While valid, `decodeAllSpec src` agrees in length with `count` plus `decodeAllSpec rem`. -/
  okMap :
    valid = true →
      (decodeAllSpec src).map List.length = (decodeAllSpec rem).map (fun cps => count + cps.length)
  /-- Once marked invalid, `decodeAllSpec src` is `none`. -/
  errNone : valid = false → decodeAllSpec src = none

private theorem countScalarsInv_step_ok {src rem rem' : List UInt8} {cp : UInt32}
    {count steps : Nat} (hinv : CountScalarsInv src rem count steps true) (hpos : 0 < rem.length)
    (hdec : decodeScalarSpec rem = some (cp, rem')) :
    CountScalarsInv src rem' (count + 1) (steps + 1) true := by
  have hcnt := hinv.countLe
  have hne : rem ≠ [] := List.ne_nil_of_length_pos hpos
  have hlt := (decodeScalarSpec_length_bounds hdec).1
  refine ⟨by omega, fun _ => ?_, fun _ => ?_, fun h => by cases h⟩
  · rcases hinv.stepBound rfl with h0 | hle
    · omega
    · right
      omega
  · have hstep := decodeAllSpec_step hne
    rw [hdec] at hstep
    have hm := hinv.okMap rfl
    rw [hstep] at hm
    cases hrem_dec : decodeAllSpec rem' with
    | none => simpa [hrem_dec] using hm
    | some cps =>
      simp only [hrem_dec, Option.map_some, List.length_cons] at hm ⊢
      rw [hm]
      congr 1
      omega

private theorem countScalarsInv_step_err {src rem : List UInt8} {count steps : Nat}
    (hinv : CountScalarsInv src rem count steps true) (hpos : 0 < rem.length)
    (hnone : decodeScalarSpec rem = none) : CountScalarsInv src rem count (steps + 1) false := by
  have hne : rem ≠ [] := List.ne_nil_of_length_pos hpos
  have hstep := decodeAllSpec_step hne
  rw [hnone] at hstep
  have hm := hinv.okMap rfl
  rw [hstep, Option.map_none] at hm
  have hsrc_none : decodeAllSpec src = none := by
    cases hd : decodeAllSpec src with
    | none => rfl
    | some _ => simp [hd] at hm
  exact ⟨hinv.countLe, (fun h => by cases h), (fun h => by cases h), fun _ => hsrc_none⟩

-- Count the Unicode scalar values in `s`, returning `err ()` if `s` is not valid RFC 3629 UTF-8.
public mp def countScalars (s : &[UInt8]) ensures
  (∀ n, result = ok n → ∃ cps, decodeAllSpec s.toList = some cps ∧ n = cps.length) ∧
    (result = err () → decodeAllSpec s.toList = none) :
  Result Unit usize := do
  let mut r := s.reader
  let mut count : usize := 0
  let mut valid := true
  for _ in 0...<min s.len sizeMax
      invariant pref _ => CountScalarsInv s.toList (Window.rest s r') count' pref.length valid' do
    if valid then
      if r.len > 0 then
        match nextScalar (&mut r) with
        | ok _ =>
          count := count + 1
        | err _ =>
          valid := false
  if valid then
    return ok count
  else
    return err ()

private theorem slice_reborrow_sub0 {s x : Slice UInt8}
    (h :
      if 0 + 0 = 0 ∧ s.toList.length - 0 = s.toList.length then x.toList = s.toVector.toList
      else x.toList = (s.toVector.toList.drop (0 + 0)).take (s.toList.length - 0)) :
    x.toList = s.toList := by
  simpa only [Nat.zero_add, Nat.sub_zero, and_self, ↓reduceIte, Slice.toList_toVector] using h

private theorem countScalarsInv_step_done {src rem : List UInt8} {count steps steps' : Nat}
    {valid : Bool} (hinv : CountScalarsInv src rem count steps valid) (hge : src.length ≤ steps) :
    CountScalarsInv src rem count steps' valid := by
  refine ⟨hinv.countLe, fun hv => Or.inl ?_, hinv.okMap, hinv.errNone⟩
  rcases hinv.stepBound hv with h0 | hle
  · exact h0
  · omega

private theorem countScalarsInv_step_false {src rem : List UInt8} {count steps : Nat} {valid : Bool}
    (hinv : CountScalarsInv src rem count steps valid) (hvf : valid = false) :
    CountScalarsInv src rem count (steps + 1) valid := by
  subst hvf
  exact ⟨hinv.countLe, (fun h => by cases h), (fun h => by cases h), hinv.errNone⟩

private theorem countScalars_exit_ok {s : Slice UInt8} {r' : Window 0 s.toList.length}
    {count steps : Nat} (hge : s.toList.length ≤ steps)
    (hinv : CountScalarsInv s.toList (Window.rest s r') count steps true) :
    ∃ cps, decodeAllSpec s.toList = some cps ∧ count = cps.length := by
  have hlen0 : (Window.rest s r').length = 0 := by
    rcases hinv.stepBound rfl with h0 | hle
    · exact h0
    · omega
  have hm := hinv.okMap rfl
  rw [List.eq_nil_of_length_eq_zero hlen0] at hm
  simp only [decodeAllSpec, decodeAllAux, List.length_nil, Option.map_some, Nat.add_zero] at hm
  obtain ⟨cps, hcps, hlen⟩ := Option.map_eq_some_iff.mp hm
  exact ⟨cps, hcps, hlen.symm⟩

private theorem countScalarsInv_step_zero {src rem : List UInt8} {count steps : Nat} {valid : Bool}
    (hinv : CountScalarsInv src rem count steps valid) (h0 : rem.length = 0) :
    CountScalarsInv src rem count (steps + 1) valid :=
  ⟨hinv.countLe, fun _ => Or.inl h0, hinv.okMap, hinv.errNone⟩

/-- Evidence connecting a `nextScalar` success call on a reborrowed slice back to `countScalars`'s
reader window. This is proof-only evidence. -/
private structure CountScalarCallOk (s : Slice UInt8) (r' w : Window 0 s.toList.length) : Prop where
  /-- The remaining reader window is non-empty. -/
  posLen : 0 < r'.hi - r'.lo
  /-- A reborrowed slice `x` and windows witness a succeeding `decodeScalarSpec` step. -/
  stepOk :
    ∃ (x : Slice UInt8) (w_in : Window 0 x.toList.length) (w_out : Window w_in.lo w_in.hi) (cp :
      UInt32),
      x.toList = s.toList ∧
        (w_in.lo = r'.lo ∧ w_in.hi = r'.hi) ∧
        (w.lo = w_out.lo ∧ w.hi = w_out.hi) ∧
        decodeScalarSpec (Window.rest x w_in) = some (cp, Window.rest x w_out)

private theorem countScalars_call_ok {s : Slice UInt8} {r' w : Window 0 s.toList.length}
    {count steps : Nat} (hc : CountScalarCallOk s r' w)
    (hinv : CountScalarsInv s.toList (Window.rest s r') count steps true) :
    CountScalarsInv s.toList (Window.rest s w) (count + 1) (steps + 1) true := by
  obtain ⟨x, w_in, h1⟩ := hc.stepOk
  obtain ⟨w_out, cp, h2⟩ := h1
  obtain ⟨hslice, hin, h3⟩ := h2
  obtain ⟨hout, hp⟩ := h3
  simp only [Window.rest, hslice] at hp
  rw [← hout.1, ← hout.2, hin.1, hin.2] at hp
  have hpos : 0 < (Window.rest s r').length := by
    rw [Window.rest_length_of_slice]
    exact hc.posLen
  exact countScalarsInv_step_ok hinv hpos hp

/-- Evidence connecting a `nextScalar` error call on a reborrowed slice back to `countScalars`'s
reader window. This is proof-only evidence. -/
private structure CountScalarCallErr (s : Slice UInt8) (r' w : Window 0 s.toList.length) :
    Prop where
  /-- The remaining reader window is non-empty. -/
  posLen : 0 < r'.hi - r'.lo
  /-- A reborrowed slice `x` and windows witness a failing `decodeScalarSpec` step. -/
  stepErr :
    ∃ (x : Slice UInt8) (w_in : Window 0 x.toList.length) (w_out : Window w_in.lo w_in.hi),
      x.toList = s.toList ∧
        (w_in.lo = r'.lo ∧ w_in.hi = r'.hi) ∧
        (w.lo = w_out.lo ∧ w.hi = w_out.hi) ∧
        decodeScalarSpec (Window.rest x w_in) = none ∧ w_out.lo = w_in.lo ∧ w_out.hi = w_in.hi

private theorem countScalars_call_err {s : Slice UInt8} {r' w : Window 0 s.toList.length}
    {count steps : Nat} (hc : CountScalarCallErr s r' w)
    (hinv : CountScalarsInv s.toList (Window.rest s r') count steps true) :
    CountScalarsInv s.toList (Window.rest s w) count (steps + 1) false := by
  obtain ⟨x, w_in, h1⟩ := hc.stepErr
  obtain ⟨w_out, hslice, h2⟩ := h1
  obtain ⟨hin, hout, h3⟩ := h2
  obtain ⟨hnone, hlo, hhi⟩ := h3
  simp only [Window.rest, hslice] at hnone
  have hw1 : w.lo = r'.lo := hout.1.trans (hlo.trans hin.1)
  have hw2 : w.hi = r'.hi := hout.2.trans (hhi.trans hin.2)
  rw [hin.1, hin.2] at hnone
  have hpos : 0 < (Window.rest s r').length := by
    rw [Window.rest_length_of_slice]
    exact hc.posLen
  simpa [Window.rest, hw1, hw2] using countScalarsInv_step_err hinv hpos hnone

mp prove countScalars by
  mp_vcgen
  all_goals try exact trivial
  all_goals try exact ⟨by omega, s.bounded⟩
  case loop_entry =>
    rcases ‹x.lo = 0 ∧ x.hi = s.toList.length - 0› with ⟨hlo, hhi⟩
    exact
      ⟨by simp [hlo, hhi], fun _ => Or.inr (by simp [hlo, hhi]), fun _ => by simp [hlo, hhi],
        fun h => by cases h⟩
  case loop_step.then =>
    have hsp := Range.split_usize hsplit
    have h := of_decide_eq_true h_then
    simp only [hsp.1] at h
    exact countScalarsInv_step_done hinv (by omega)
  case loop_step.else.then.then =>
    have hx := slice_reborrow_sub0 ‹_›
    rw [hx]
    exact r'.inside
  case obligation.loop_step.else.then.then.ok =>
    have hrlen := Window.rest_length_of_slice s r'
    have hcnt := hinv.countLe
    mp_arith [Window.rest]
  case loop_step.else.then.then.ok =>
    simpa [h_then, List.length_append, List.length_singleton] using
      countScalars_call_ok
        ⟨of_decide_eq_true h_then_2, _, _, _, _, slice_reborrow_sub0 ‹_›, ‹_›, ‹_›,
          h_nextScalar.1 _ ‹_›⟩
        (by simpa [h_then] using hinv)
  case loop_step.else.then.then.err =>
    obtain ⟨hnone, hlo, hhi⟩ := h_nextScalar.2 ‹_›
    simpa [List.length_append, List.length_singleton] using
      countScalars_call_err
        ⟨of_decide_eq_true h_then_2, _, _, _, slice_reborrow_sub0 ‹_›, ‹_›, ‹_›, hnone, hlo, hhi⟩
        (by simpa [h_then] using hinv)
  case
    loop_step.else.then.else =>
    have hle : ¬(0 < r'.hi - r'.lo) := fun h => h_else_2 (decide_eq_true h)
    have hlen0 : (Window.rest s r').length = 0 := by
      rw [Window.rest_length_of_slice]
      omega
    simpa [List.length_append, List.length_singleton] using countScalarsInv_step_zero hinv hlen0
  case loop_step.else.else =>
    simpa [List.length_append, List.length_singleton] using
      countScalarsInv_step_false hinv (Bool.eq_false_iff.mpr h_else_2)
  case loop_exit.then =>
    unfold countScalars.Post
    simp only [Range.toList, List.length_map, List.length_range', Scalar.toNat, id_eq] at hinv
    have hbd := s.bounded
    simp only [sizeMax_eq] at hbd
    exact Codec.reader_ok_branch (countScalars_exit_ok hbd (by simpa [h_then] using hinv))
  case loop_exit.else => exact Codec.reader_err_branch (hinv.errNone (Bool.eq_false_iff.mpr h_else))
  all_goals mp_arith

-- Validate whether `s` is well-formed RFC 3629 UTF-8.
public mp def validateUtf8 (s : &[UInt8]) ensures result = isValidUtf8Spec s.toList : Bool := do
  match countScalars s with
  | ok _ =>
    return true
  | err _ =>
    return false

mp prove validateUtf8 by
  mp_vcgen
  all_goals try exact trivial
  all_goals try exact ⟨by omega, s.bounded⟩
  case post.countScalars_ok =>
    unfold validateUtf8.Post
    obtain ⟨cps, hcps, _⟩ := h_countScalars.1 _ ‹_›
    rw [Codec.slice_reborrow_eq ‹_›] at hcps
    simp [(isValidUtf8Spec_iff_decodeAllSpec s.toList).mpr (by simp [hcps])]
  case post.countScalars_err =>
    unfold validateUtf8.Post
    have hnone := h_countScalars.2 ‹_›
    rw [Codec.slice_reborrow_eq ‹_›] at hnone
    have hinv : isValidUtf8Spec s.toList = false :=
      Bool.eq_false_iff.mpr fun h => by
        have hs := (isValidUtf8Spec_iff_decodeAllSpec s.toList).mp h
        simp [hnone] at hs
    simp [hinv]
  all_goals mp_arith

-- Check whether `cp` lies in the UTF-16 surrogate range `U+D800..U+DFFF`.
private mp def checkSurrogate (cp : UInt32) ensures
  result = (surrogateMin ≤ UInt32.ofNat cp && UInt32.ofNat cp ≤ surrogateMax) : Bool :=
  surrogateMin ≤ cp && cp ≤ surrogateMax

mp prove checkSurrogate by
  mp_vcgen
  all_goals try exact trivial
  all_goals
    unfold checkSurrogate.Post
    simp only [UInt32.ofNat_toNat, UInt32.le_iff_toNat_le, surrogateMin_toNat, surrogateMax_toNat,
      decide_eq_true_eq] at *
    all_goals simp_all
    all_goals omega

-- Encode a Unicode scalar value `cp` into the front of `dst`, returning the number of bytes
-- written (`1..4`) on success, or `err ()` (leaving `dst` unchanged) when `cp` is not a Unicode
-- scalar value or `dst` has insufficient space.
public mp def encodeScalar (cp : UInt32) (dst : &mut [UInt8]) ensures
  (∀ n,
      result = ok n →
        ∃ enc,
          encodeScalarSpec (UInt32.ofNat cp) = some enc ∧
            n = enc.length ∧ n ≤ dst.len ∧ dst'.toList.take n = enc) ∧
    (result = err () →
      (encodeScalarSpec (UInt32.ofNat cp) = none ∨
          ∃ enc, encodeScalarSpec (UInt32.ofNat cp) = some enc ∧ dst.len < enc.length) ∧
        dst'.toList = dst.toList) :
  Result Unit usize := do
  if cp ≤ scalar1Max then
    if dst.len < 1 then
      return err ()
    dst[0] := cp.toUInt8
    return ok 1
  else if cp ≤ scalar2Max then
    if dst.len < 2 then
      return err ()
    dst[0] := lead2Tag ||| (cp >>> 6).toUInt8
    dst[1] := contTag ||| (cp &&& contMask32).toUInt8
    return ok 2
  else if checkSurrogate cp then
    return err ()
  else if cp ≤ scalar3Max then
    if dst.len < 3 then
      return err ()
    dst[0] := lead3Tag ||| (cp >>> 12).toUInt8
    dst[1] := contTag ||| ((cp >>> 6) &&& contMask32).toUInt8
    dst[2] := contTag ||| (cp &&& contMask32).toUInt8
    return ok 3
  else if cp ≤ scalarMax then
    if dst.len < 4 then
      return err ()
    dst[0] := lead4Tag ||| (cp >>> 18).toUInt8
    dst[1] := contTag ||| ((cp >>> 12) &&& contMask32).toUInt8
    dst[2] := contTag ||| ((cp >>> 6) &&& contMask32).toUInt8
    dst[3] := contTag ||| (cp &&& contMask32).toUInt8
    return ok 4
  else
    return err ()

private theorem nat_and_63_lt (n : Nat) : n &&& 63 < 256 :=
  Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

private theorem not_256_le_and_63 (n : Nat) : ¬(256 ≤ n &&& 63) :=
  Nat.not_le.mpr (nat_and_63_lt n)

private theorem encodeScalar_err_short {cp : UInt32} {dst : Slice UInt8} (k : Nat)
    (henc : ∃ enc, encodeScalarSpec cp = some enc ∧ enc.length = k)
    (hshort : dst.toList.length < k) : encodeScalar.Post cp dst (err ()) dst.toVector := by
  obtain ⟨enc, he, hlen⟩ := henc
  exact
    Codec.reader_err_branch
      ⟨Or.inr
          ⟨enc, by simpa [UInt32.ofNat_toNat] using he, by simpa [Slice.len, hlen] using hshort⟩,
        Slice.toList_toVector dst⟩

private theorem encodeScalar_err_invalid {cp : UInt32} {dst : Slice UInt8}
    (hnone : encodeScalarSpec cp = none) : encodeScalar.Post cp dst (err ()) dst.toVector :=
  Codec.reader_err_branch
    ⟨Or.inl (by simpa [UInt32.ofNat_toNat] using hnone), Slice.toList_toVector dst⟩

/-- Evidence for the success arm of `encodeScalar`. This is proof-only evidence. -/
private structure EncodeScalarOk (cp : UInt32) (dst : Slice UInt8)
    (dst' : Vector UInt8 dst.toList.length) (k : usize) (enc : List UInt8) : Prop where
  /-- The specification encodes `cp` to `enc`. -/
  specEq : encodeScalarSpec cp = some enc
  /-- The returned length equals `enc.length`. -/
  lenEq : k = enc.length
  /-- The returned length fits in `dst`. -/
  lenLe : k ≤ dst.toList.length
  /-- The written prefix of `dst'` equals `enc`. -/
  takeEq : dst'.toList.take k = enc

private theorem encodeScalar_ok_branch {cp : UInt32} {dst : Slice UInt8}
    {dst' : Vector UInt8 dst.toList.length} {k : usize} {enc : List UInt8}
    (h : EncodeScalarOk cp dst dst' k enc) : encodeScalar.Post cp dst (ok k) dst' :=
  Codec.reader_ok_branch
    ⟨enc, by simpa [UInt32.ofNat_toNat] using h.specEq, h.lenEq, by simpa [Slice.len] using h.lenLe,
      h.takeEq⟩

private theorem encodeScalarSpec_eq1 {cp : UInt32} (h1 : cp ≤ scalar1Max) :
    encodeScalarSpec cp = some [cp.toUInt8] := by simp only [encodeScalarSpec, h1, ↓reduceIte]

private theorem encodeScalarSpec_eq2 {cp : UInt32} (h1 : ¬(cp ≤ scalar1Max))
    (h2 : cp ≤ scalar2Max) :
    encodeScalarSpec cp =
      some [lead2Tag ||| (cp >>> 6).toUInt8, contTag ||| (cp &&& contMask32).toUInt8] := by
  simp only [encodeScalarSpec, h1, h2, ↓reduceIte]

private theorem encodeScalarSpec_eq3 {cp : UInt32} (h1 : ¬(cp ≤ scalar1Max))
    (h2 : ¬(cp ≤ scalar2Max)) (hsur : (surrogateMin ≤ cp && cp ≤ surrogateMax) = false)
    (h3 : cp ≤ scalar3Max) :
    encodeScalarSpec cp =
      some
        [lead3Tag ||| (cp >>> 12).toUInt8, contTag ||| ((cp >>> 6) &&& contMask32).toUInt8,
          contTag ||| (cp &&& contMask32).toUInt8] := by
  simp only [encodeScalarSpec, h1, h2, hsur, Bool.false_eq_true, h3, ↓reduceIte]

/-- Branch guard witnessing that `cp` falls in the 4-byte UTF-8 range `U+10000..U+10FFFF`. This
is proof-only evidence. -/
private structure Scalar4Guard (cp : UInt32) : Prop where
  /-- Strictly above `scalar1Max`. -/
  gt1 : ¬(cp ≤ scalar1Max)
  /-- Strictly above `scalar2Max`. -/
  gt2 : ¬(cp ≤ scalar2Max)
  /-- Not a UTF-16 surrogate. -/
  notSurrogate : (surrogateMin ≤ cp && cp ≤ surrogateMax) = false
  /-- Strictly above `scalar3Max`. -/
  gt3 : ¬(cp ≤ scalar3Max)
  /-- At most `scalarMax`. -/
  leMax : cp ≤ scalarMax

private theorem encodeScalarSpec_eq4 {cp : UInt32} (h : Scalar4Guard cp) :
    encodeScalarSpec cp =
      some
        [lead4Tag ||| (cp >>> 18).toUInt8, contTag ||| ((cp >>> 12) &&& contMask32).toUInt8,
          contTag ||| ((cp >>> 6) &&& contMask32).toUInt8,
          contTag ||| (cp &&& contMask32).toUInt8] := by
  simp only [encodeScalarSpec, h.gt1, h.gt2, h.notSurrogate, Bool.false_eq_true, h.gt3, h.leMax,
    ↓reduceIte]

private theorem take_set1 {n : Nat} (v : Vector UInt8 n) (b0 : UInt8) (h : 1 ≤ n) :
    (v.set 0 b0 (by omega)).toList.take 1 = [b0] := by
  rw [Proof.take_set_succ (pos := 0) v b0 (by omega)]
  rfl

private theorem take_set2 {n : Nat} (v : Vector UInt8 n) (b0 b1 : UInt8) (h : 2 ≤ n) :
    ((v.set 0 b0 (by omega)).set 1 b1 (by omega)).toList.take 2 = [b0, b1] := by
  rw [Proof.take_set_succ (pos := 1) _ b1 (by omega),
    Proof.take_set_succ (pos := 0) v b0 (by omega)]
  rfl

private theorem take_set3 {n : Nat} (v : Vector UInt8 n) (b0 b1 b2 : UInt8) (h : 3 ≤ n) :
    (((v.set 0 b0 (by omega)).set 1 b1 (by omega)).set 2 b2 (by omega)).toList.take 3 =
      [b0, b1, b2] := by
  rw [Proof.take_set_succ (pos := 2) _ b2 (by omega),
    Proof.take_set_succ (pos := 1) _ b1 (by omega), Proof.take_set_succ (pos := 0) v b0 (by omega)]
  rfl

private theorem take_set4 {n : Nat} (v : Vector UInt8 n) (b0 b1 b2 b3 : UInt8) (h : 4 ≤ n) :
    ((((v.set 0 b0 (by omega)).set 1 b1 (by omega)).set 2 b2 (by omega)).set 3 b3
            (by omega)).toList.take
        4 =
      [b0, b1, b2, b3] := by
  rw [Proof.take_set_succ (pos := 3) _ b3 (by omega),
    Proof.take_set_succ (pos := 2) _ b2 (by omega), Proof.take_set_succ (pos := 1) _ b1 (by omega),
    Proof.take_set_succ (pos := 0) v b0 (by omega)]
  rfl

mp prove encodeScalar by
  mp_vcgen
  all_goals try exact trivial
  all_goals
    try
      fail_if_success unfold encodeScalar.Post
      try simp only [decide_eq_true_eq] at *
      mp_step [encodeScalar.Pre, checkSurrogate.Post, Span.start, UInt32.ofNat_toNat,
        UInt32.toNat_shiftRight, UInt32.toNat_and, Nat.shiftRight_eq_div_pow, Nat.reduceMod,
        Nat.reducePow, contMask32_toNat, nat_and_63_lt, not_256_le_and_63, scalar1Max_toNat,
        scalar2Max_toNat, surrogateMin_toNat, surrogateMax_toNat, scalar3Max_toNat, scalarMax_toNat]
      first
      | done
      | contradiction
      | omega
  all_goals
    simp only [decide_eq_true_eq] at *
    try
      (have hsur : (surrogateMin ≤ cp && cp ≤ surrogateMax) = false := by
          simp_all [checkSurrogate.Post])
  case post.then.then =>
    exact encodeScalar_err_short 1 ⟨_, encodeScalarSpec_eq1 h_then, rfl⟩ h_then_2
  case post.then.else =>
    exact
      encodeScalar_ok_branch ⟨encodeScalarSpec_eq1 h_then, rfl, by omega, take_set1 _ _ (by omega)⟩
  case post.else.then.then =>
    exact encodeScalar_err_short 2 ⟨_, encodeScalarSpec_eq2 h_else h_then, rfl⟩ h_then_2
  case post.else.then.else =>
    exact
      encodeScalar_ok_branch
        ⟨encodeScalarSpec_eq2 h_else h_then, rfl, by omega, take_set2 _ _ _ (by omega)⟩
  case
    post.else.else.then =>
    have hsur : (surrogateMin ≤ cp && cp ≤ surrogateMax) = true := by simp_all [checkSurrogate.Post]
    exact encodeScalar_err_invalid (by simp [encodeScalarSpec, h_else, h_else_2, hsur])
  case post.else.else.else.then.then =>
    exact
      encodeScalar_err_short 3 ⟨_, encodeScalarSpec_eq3 h_else h_else_2 hsur h_then, rfl⟩ h_then_2
  case post.else.else.else.then.else =>
    exact
      encodeScalar_ok_branch
        ⟨encodeScalarSpec_eq3 h_else h_else_2 hsur h_then, rfl, by omega,
          take_set3 _ _ _ _ (by omega)⟩
  case post.else.else.else.else.then.then =>
    exact
      encodeScalar_err_short 4
        ⟨_, encodeScalarSpec_eq4 ⟨h_else, h_else_2, hsur, h_else_4, h_then⟩, rfl⟩ h_then_2
  case post.else.else.else.else.then.else =>
    exact
      encodeScalar_ok_branch
        ⟨encodeScalarSpec_eq4 ⟨h_else, h_else_2, hsur, h_else_4, h_then⟩, rfl, by omega,
          take_set4 _ _ _ _ _ (by omega)⟩
  case post.else.else.else.else.else =>
    exact
      encodeScalar_err_invalid
        (by simp [encodeScalarSpec, h_else, h_else_2, hsur, h_else_4, h_else_5])

end Millipede.Lib.Utf8

mp unit

module

public import Millipede.Lib.Codec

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
public abbrev asciiMax : UInt8 := 0x7F
/-- Lowest UTF-8 continuation byte (`0x80`). -/
public abbrev contMin : UInt8 := 0x80
/-- Highest UTF-8 continuation byte (`0xBF`). -/
public abbrev contMax : UInt8 := 0xBF
/-- Bitmask extracting the six payload bits of a continuation byte (`0x3F`). -/
public abbrev contMask : UInt8 := 0x3F
/-- 32-bit bitmask extracting six payload bits during encoding (`0x3F`). -/
public abbrev contMask32 : UInt32 := 0x3F
/-- High tag bits of a UTF-8 continuation byte (`0x80`). -/
public abbrev contTag : UInt8 := 0x80

/-- Lowest valid leading byte of a 2-byte UTF-8 sequence (`0xC2`), rejecting overlong `0xC0..0xC1`. -/
public abbrev lead2Min : UInt8 := 0xC2
/-- Highest valid leading byte of a 2-byte UTF-8 sequence (`0xDF`). -/
public abbrev lead2Max : UInt8 := 0xDF
/-- Bitmask extracting the five payload bits of a 2-byte leading byte (`0x1F`). -/
public abbrev lead2Mask : UInt8 := 0x1F
/-- High tag bits of a 2-byte leading byte (`0xC0`). -/
public abbrev lead2Tag : UInt8 := 0xC0

/-- Lowest leading byte of a 3-byte UTF-8 sequence (`0xE0`). -/
public abbrev lead3Min : UInt8 := 0xE0
/-- Highest leading byte of a 3-byte UTF-8 sequence (`0xEF`). -/
public abbrev lead3Max : UInt8 := 0xEF
/-- Bitmask extracting the four payload bits of a 3-byte leading byte (`0x0F`). -/
public abbrev lead3Mask : UInt8 := 0x0F
/-- High tag bits of a 3-byte leading byte (`0xE0`). -/
public abbrev lead3Tag : UInt8 := 0xE0
/-- Lowest valid second byte after `0xE0` (`0xA0`), rejecting overlong 3-byte sequences. -/
public abbrev lead3E0Min : UInt8 := 0xA0
/-- Leading byte introducing the surrogate boundary (`0xED`). -/
public abbrev lead3Surrogate : UInt8 := 0xED
/-- Highest valid second byte after `0xED` (`0x9F`), rejecting UTF-16 surrogates `U+D800..U+DFFF`. -/
public abbrev lead3EdMax : UInt8 := 0x9F

/-- Lowest leading byte of a 4-byte UTF-8 sequence (`0xF0`). -/
public abbrev lead4Min : UInt8 := 0xF0
/-- Highest valid leading byte of a 4-byte UTF-8 sequence (`0xF4`), rejecting `0xF5..0xFF`. -/
public abbrev lead4Max : UInt8 := 0xF4
/-- Bitmask extracting the three payload bits of a 4-byte leading byte (`0x07`). -/
public abbrev lead4Mask : UInt8 := 0x07
/-- High tag bits of a 4-byte leading byte (`0xF0`). -/
public abbrev lead4Tag : UInt8 := 0xF0
/-- Lowest valid second byte after `0xF0` (`0x90`), rejecting overlong 4-byte sequences. -/
public abbrev lead4F0Min : UInt8 := 0x90
/-- Highest valid second byte after `0xF4` (`0x8F`), rejecting scalars above `U+10FFFF`. -/
public abbrev lead4F4Max : UInt8 := 0x8F

/-- Highest Unicode scalar encoded in 1 UTF-8 byte (`U+007F`). -/
public abbrev scalar1Max : UInt32 := 0x7F
/-- Highest Unicode scalar encoded in 2 UTF-8 bytes (`U+07FF`). -/
public abbrev scalar2Max : UInt32 := 0x7FF
/-- Lowest UTF-16 surrogate code point, forbidden in UTF-8 (`U+D800`). -/
public abbrev surrogateMin : UInt32 := 0xD800
/-- Highest UTF-16 surrogate code point, forbidden in UTF-8 (`U+DFFF`). -/
public abbrev surrogateMax : UInt32 := 0xDFFF
/-- Highest Unicode scalar encoded in 3 UTF-8 bytes (`U+FFFF`). -/
public abbrev scalar3Max : UInt32 := 0xFFFF
/-- Highest Unicode scalar value (`U+10FFFF`). -/
public abbrev scalarMax : UInt32 := 0x10FFFF

/-! ## Pure RFC 3629 specification -/

/-- True when `b` is a valid UTF-8 continuation byte in `0x80..0xBF`. -/
@[expose] public def isContByte (b : UInt8) : Bool :=
  contMin ≤ b && b ≤ contMax

/-- True when `b1` is a valid second byte for a 3-byte UTF-8 sequence starting with `b0`. -/
@[expose] public def validLead3Second (b0 b1 : UInt8) : Bool :=
  if b0 == lead3Min then lead3E0Min ≤ b1 && b1 ≤ contMax
  else if b0 == lead3Surrogate then contMin ≤ b1 && b1 ≤ lead3EdMax
  else isContByte b1

/-- True when `b1` is a valid second byte for a 4-byte UTF-8 sequence starting with `b0`. -/
@[expose] public def validLead4Second (b0 b1 : UInt8) : Bool :=
  if b0 == lead4Min then lead4F0Min ≤ b1 && b1 ≤ contMax
  else if b0 == lead4Max then contMin ≤ b1 && b1 ≤ lead4F4Max
  else isContByte b1

/-- Assemble the Unicode scalar value of a 2-byte UTF-8 sequence. -/
@[expose] public def combine2 (b0 b1 : UInt8) : UInt32 :=
  ((b0 &&& lead2Mask).toUInt32 <<< 6) ||| (b1 &&& contMask).toUInt32

/-- Assemble the Unicode scalar value of a 3-byte UTF-8 sequence. -/
@[expose] public def combine3 (b0 b1 b2 : UInt8) : UInt32 :=
  ((b0 &&& lead3Mask).toUInt32 <<< 12) |||
    ((b1 &&& contMask).toUInt32 <<< 6) |||
    (b2 &&& contMask).toUInt32

/-- Assemble the Unicode scalar value of a 4-byte UTF-8 sequence. -/
@[expose] public def combine4 (b0 b1 b2 b3 : UInt8) : UInt32 :=
  ((b0 &&& lead4Mask).toUInt32 <<< 18) |||
    ((b1 &&& contMask).toUInt32 <<< 12) |||
    ((b2 &&& contMask).toUInt32 <<< 6) |||
    (b3 &&& contMask).toUInt32

/-- True when `cp` is a Unicode scalar value: at most `U+10FFFF` and not a UTF-16 surrogate. -/
@[expose] public def isUnicodeScalar (cp : UInt32) : Bool :=
  cp ≤ scalarMax && !(surrogateMin ≤ cp && cp ≤ surrogateMax)

/-- True when every byte in `bs` is 7-bit ASCII (`0x00..0x7F`). -/
@[expose] public def isAsciiSpec (bs : List UInt8) : Bool :=
  bs.all (· ≤ asciiMax)

/-- Decode one RFC 3629 UTF-8 scalar value from the front of `bs`, returning the scalar and
the unread tail, or `none` when `bs` is empty or begins with an ill-formed byte sequence. -/
@[expose] public def decodeScalarSpec : List UInt8 → Option (UInt32 × List UInt8)
  | [] => none
  | b0 :: rest =>
    if b0 ≤ asciiMax then
      some (b0.toUInt32, rest)
    else if lead2Min ≤ b0 && b0 ≤ lead2Max then
      match rest with
      | b1 :: tail => if isContByte b1 then some (combine2 b0 b1, tail) else none
      | _ => none
    else if lead3Min ≤ b0 && b0 ≤ lead3Max then
      match rest with
      | b1 :: b2 :: tail =>
        if validLead3Second b0 b1 && isContByte b2 then some (combine3 b0 b1 b2, tail) else none
      | _ => none
    else if lead4Min ≤ b0 && b0 ≤ lead4Max then
      match rest with
      | b1 :: b2 :: b3 :: tail =>
        if validLead4Second b0 b1 && isContByte b2 && isContByte b3 then
          some (combine4 b0 b1 b2 b3, tail)
        else none
      | _ => none
    else
      none

/-- Fuel-bounded helper for `isValidUtf8Spec`, structurally recursive on `fuel` so kernel
reduction and `decide` evaluate it directly. -/
@[expose] public def isValidUtf8Aux : Nat → List UInt8 → Bool
  | _, [] => true
  | 0, _ :: _ => false
  | fuel + 1, bs =>
    match decodeScalarSpec bs with
    | none => false
    | some (_, tail) => isValidUtf8Aux fuel tail

/-- Pure RFC 3629 UTF-8 validity predicate over a byte list. -/
@[expose] public def isValidUtf8Spec (bs : List UInt8) : Bool :=
  isValidUtf8Aux bs.length bs

/-- Fuel-bounded helper for `decodeAllSpec`, structurally recursive on `fuel` so kernel
reduction and `decide` evaluate it directly. -/
@[expose] public def decodeAllAux : Nat → List UInt8 → Option (List UInt32)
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
@[expose] public def decodeAllSpec (bs : List UInt8) : Option (List UInt32) :=
  decodeAllAux bs.length bs

/-- Encode a Unicode scalar value `cp` into its canonical 1-to-4 byte RFC 3629 UTF-8 sequence,
returning `none` for UTF-16 surrogates (`U+D800..U+DFFF`) and values above `U+10FFFF`. -/
@[expose] public def encodeScalarSpec (cp : UInt32) : Option (List UInt8) :=
  if cp ≤ scalar1Max then
    some [cp.toUInt8]
  else if cp ≤ scalar2Max then
    some [lead2Tag ||| (cp >>> 6).toUInt8, contTag ||| (cp &&& contMask32).toUInt8]
  else if surrogateMin ≤ cp && cp ≤ surrogateMax then
    none
  else if cp ≤ scalar3Max then
    some [lead3Tag ||| (cp >>> 12).toUInt8, contTag ||| ((cp >>> 6) &&& contMask32).toUInt8,
      contTag ||| (cp &&& contMask32).toUInt8]
  else if cp ≤ scalarMax then
    some [lead4Tag ||| (cp >>> 18).toUInt8, contTag ||| ((cp >>> 12) &&& contMask32).toUInt8,
      contTag ||| ((cp >>> 6) &&& contMask32).toUInt8, contTag ||| (cp &&& contMask32).toUInt8]
  else
    none

/-- Encode a list of Unicode scalar values into UTF-8 bytes, failing if any element is not a
valid Unicode scalar value. -/
@[expose] public def encodeAllSpec : List UInt32 → Option (List UInt8)
  | [] => some []
  | cp :: rest =>
    match encodeScalarSpec cp, encodeAllSpec rest with
    | some enc, some tail => some (enc ++ tail)
    | _, _ => none

/-! ## Constant reduction and bit-packing arithmetic helpers -/

@[local simp] private theorem asciiMax_toNat : asciiMax.toNat = 0x7F := rfl
@[local simp] private theorem contMin_toNat : contMin.toNat = 0x80 := rfl
@[local simp] private theorem contMax_toNat : contMax.toNat = 0xBF := rfl
@[local simp] private theorem contMask_toNat : contMask.toNat = 0x3F := rfl
@[local simp] private theorem contMask32_toNat : contMask32.toNat = 0x3F := rfl
@[local simp] private theorem contTag_toNat : contTag.toNat = 0x80 := rfl
@[local simp] private theorem lead2Min_toNat : lead2Min.toNat = 0xC2 := rfl
@[local simp] private theorem lead2Max_toNat : lead2Max.toNat = 0xDF := rfl
@[local simp] private theorem lead2Mask_toNat : lead2Mask.toNat = 0x1F := rfl
@[local simp] private theorem lead2Tag_toNat : lead2Tag.toNat = 0xC0 := rfl
@[local simp] private theorem lead3Min_toNat : lead3Min.toNat = 0xE0 := rfl
@[local simp] private theorem lead3Max_toNat : lead3Max.toNat = 0xEF := rfl
@[local simp] private theorem lead3Mask_toNat : lead3Mask.toNat = 0x0F := rfl
@[local simp] private theorem lead3Tag_toNat : lead3Tag.toNat = 0xE0 := rfl
@[local simp] private theorem lead3E0Min_toNat : lead3E0Min.toNat = 0xA0 := rfl
@[local simp] private theorem lead3Surrogate_toNat : lead3Surrogate.toNat = 0xED := rfl
@[local simp] private theorem lead3EdMax_toNat : lead3EdMax.toNat = 0x9F := rfl
@[local simp] private theorem lead4Min_toNat : lead4Min.toNat = 0xF0 := rfl
@[local simp] private theorem lead4Max_toNat : lead4Max.toNat = 0xF4 := rfl
@[local simp] private theorem lead4Mask_toNat : lead4Mask.toNat = 0x07 := rfl
@[local simp] private theorem lead4Tag_toNat : lead4Tag.toNat = 0xF0 := rfl
@[local simp] private theorem lead4F0Min_toNat : lead4F0Min.toNat = 0x90 := rfl
@[local simp] private theorem lead4F4Max_toNat : lead4F4Max.toNat = 0x8F := rfl
@[local simp] private theorem scalar1Max_toNat : scalar1Max.toNat = 0x7F := rfl
@[local simp] private theorem scalar2Max_toNat : scalar2Max.toNat = 0x7FF := rfl
@[local simp] private theorem surrogateMin_toNat : surrogateMin.toNat = 0xD800 := rfl
@[local simp] private theorem surrogateMax_toNat : surrogateMax.toNat = 0xDFFF := rfl
@[local simp] private theorem scalar3Max_toNat : scalar3Max.toNat = 0xFFFF := rfl
@[local simp] private theorem scalarMax_toNat : scalarMax.toNat = 0x10FFFF := rfl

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

private theorem u32_shl6_or (a b : UInt32) (ha : a.toNat < 2 ^ 26) (hb : b.toNat < 64) :
    ((a <<< 6) ||| b).toNat = a.toNat * 64 + b.toNat := by
  have hs : (a <<< 6).toNat = a.toNat <<< 6 := by
    rw [UInt32.toNat_shiftLeft]; simp only [Nat.shiftLeft_eq]; simp; omega
  rw [UInt32.toNat_or, hs, ← Nat.shiftLeft_add_eq_or_of_lt (hb : b.toNat < 2 ^ 6),
    Nat.shiftLeft_eq]

private theorem u32_shl12_or (a b : UInt32) (ha : a.toNat < 2 ^ 20) (hb : b.toNat < 4096) :
    ((a <<< 12) ||| b).toNat = a.toNat * 4096 + b.toNat := by
  have hs : (a <<< 12).toNat = a.toNat <<< 12 := by
    rw [UInt32.toNat_shiftLeft]; simp only [Nat.shiftLeft_eq]; simp; omega
  rw [UInt32.toNat_or, hs, ← Nat.shiftLeft_add_eq_or_of_lt (hb : b.toNat < 2 ^ 12),
    Nat.shiftLeft_eq]

private theorem u32_shl18_or (a b : UInt32) (ha : a.toNat < 2 ^ 14) (hb : b.toNat < 262144) :
    ((a <<< 18) ||| b).toNat = a.toNat * 262144 + b.toNat := by
  have hs : (a <<< 18).toNat = a.toNat <<< 18 := by
    rw [UInt32.toNat_shiftLeft]; simp only [Nat.shiftLeft_eq]; simp; omega
  rw [UInt32.toNat_or, hs, ← Nat.shiftLeft_add_eq_or_of_lt (hb : b.toNat < 2 ^ 18),
    Nat.shiftLeft_eq]

private theorem u8_tag_or_toNat (tag : UInt8) (k : Nat) (x : UInt8)
    (htag : tag.toNat % 2 ^ k = 0) (hx : x.toNat < 2 ^ k) :
    (tag ||| x).toNat = tag.toNat + x.toNat := by
  have hdiv : tag.toNat = (tag.toNat / 2 ^ k) <<< k := by
    rw [Nat.shiftLeft_eq, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero htag)]
  rw [UInt8.toNat_or, hdiv, ← Nat.shiftLeft_add_eq_or_of_lt hx, ← hdiv]

/-- Arithmetic value of `combine2 b0 b1` in `Nat`. -/
public theorem combine2_toNat (b0 b1 : UInt8) :
    (combine2 b0 b1).toNat = (b0.toNat % 32) * 64 + (b1.toNat % 64) := by
  unfold combine2
  have h0 : (b0 &&& lead2Mask).toUInt32.toNat = b0.toNat % 32 := by
    rw [UInt8.toNat_toUInt32]; exact u8_and_1F b0
  have h1 : (b1 &&& contMask).toUInt32.toNat = b1.toNat % 64 := by
    rw [UInt8.toNat_toUInt32]; exact u8_and_3F b1
  rw [u32_shl6_or _ _ (by omega) (by omega), h0, h1]

/-- Arithmetic value of `combine3 b0 b1 b2` in `Nat`. -/
public theorem combine3_toNat (b0 b1 b2 : UInt8) :
    (combine3 b0 b1 b2).toNat =
      (b0.toNat % 16) * 4096 + (b1.toNat % 64) * 64 + (b2.toNat % 64) := by
  unfold combine3
  have h0 : (b0 &&& lead3Mask).toUInt32.toNat = b0.toNat % 16 := by
    rw [UInt8.toNat_toUInt32]; exact u8_and_0F b0
  have h1 : (b1 &&& contMask).toUInt32.toNat = b1.toNat % 64 := by
    rw [UInt8.toNat_toUInt32]; exact u8_and_3F b1
  have h2 : (b2 &&& contMask).toUInt32.toNat = b2.toNat % 64 := by
    rw [UInt8.toNat_toUInt32]; exact u8_and_3F b2
  have h01 : (((b0 &&& lead3Mask).toUInt32 <<< 12) ||| ((b1 &&& contMask).toUInt32 <<< 6)).toNat =
      (b0.toNat % 16) * 4096 + (b1.toNat % 64) * 64 := by
    have hs1 : ((b1 &&& contMask).toUInt32 <<< 6).toNat = (b1.toNat % 64) * 64 := by
      rw [UInt32.toNat_shiftLeft]; simp only [Nat.shiftLeft_eq]; rw [h1]; simp; omega
    rw [u32_shl12_or _ _ (by omega) (by omega), h0, hs1]
  have hdiv : (((b0 &&& lead3Mask).toUInt32 <<< 12) |||
      ((b1 &&& contMask).toUInt32 <<< 6)).toNat =
      (((b0.toNat % 16) * 64 + (b1.toNat % 64)) <<< 6) := by
    rw [h01, Nat.shiftLeft_eq]; omega
  rw [UInt32.toNat_or, hdiv, ← Nat.shiftLeft_add_eq_or_of_lt (by omega : _ < 2 ^ 6), ← hdiv, h01,
    h2]

/-- Arithmetic value of `combine4 b0 b1 b2 b3` in `Nat`. -/
public theorem combine4_toNat (b0 b1 b2 b3 : UInt8) :
    (combine4 b0 b1 b2 b3).toNat =
      (b0.toNat % 8) * 262144 + (b1.toNat % 64) * 4096 + (b2.toNat % 64) * 64 + (b3.toNat % 64) := by
  unfold combine4
  have h0 : (b0 &&& lead4Mask).toUInt32.toNat = b0.toNat % 8 := by
    rw [UInt8.toNat_toUInt32]; exact u8_and_07 b0
  have h1 : (b1 &&& contMask).toUInt32.toNat = b1.toNat % 64 := by
    rw [UInt8.toNat_toUInt32]; exact u8_and_3F b1
  have h2 : (b2 &&& contMask).toUInt32.toNat = b2.toNat % 64 := by
    rw [UInt8.toNat_toUInt32]; exact u8_and_3F b2
  have h3 : (b3 &&& contMask).toUInt32.toNat = b3.toNat % 64 := by
    rw [UInt8.toNat_toUInt32]; exact u8_and_3F b3
  have hs1 : ((b1 &&& contMask).toUInt32 <<< 12).toNat = (b1.toNat % 64) * 4096 := by
    rw [UInt32.toNat_shiftLeft]; simp only [Nat.shiftLeft_eq]; rw [h1]; simp; omega
  have hs2 : ((b2 &&& contMask).toUInt32 <<< 6).toNat = (b2.toNat % 64) * 64 := by
    rw [UInt32.toNat_shiftLeft]; simp only [Nat.shiftLeft_eq]; rw [h2]; simp; omega
  have h01 : (((b0 &&& lead4Mask).toUInt32 <<< 18) ||| ((b1 &&& contMask).toUInt32 <<< 12)).toNat =
      (b0.toNat % 8) * 262144 + (b1.toNat % 64) * 4096 := by
    rw [u32_shl18_or _ _ (by omega) (by omega), h0, hs1]
  have h012 : ((((b0 &&& lead4Mask).toUInt32 <<< 18) ||| ((b1 &&& contMask).toUInt32 <<< 12)) |||
      ((b2 &&& contMask).toUInt32 <<< 6)).toNat =
      (b0.toNat % 8) * 262144 + (b1.toNat % 64) * 4096 + (b2.toNat % 64) * 64 := by
    have hd : (((b0 &&& lead4Mask).toUInt32 <<< 18) ||| ((b1 &&& contMask).toUInt32 <<< 12)).toNat =
        (((b0.toNat % 8) * 64 + (b1.toNat % 64)) <<< 12) := by
      rw [h01, Nat.shiftLeft_eq]; omega
    rw [UInt32.toNat_or, hd, ← Nat.shiftLeft_add_eq_or_of_lt (by omega : _ < 2 ^ 12), ← hd, h01,
      hs2]
  have hd2 : ((((b0 &&& lead4Mask).toUInt32 <<< 18) ||| ((b1 &&& contMask).toUInt32 <<< 12)) |||
      ((b2 &&& contMask).toUInt32 <<< 6)).toNat =
      (((b0.toNat % 8) * 4096 + (b1.toNat % 64) * 64 + (b2.toNat % 64)) <<< 6) := by
    rw [h012, Nat.shiftLeft_eq]; omega
  rw [UInt32.toNat_or, hd2, ← Nat.shiftLeft_add_eq_or_of_lt (by omega : _ < 2 ^ 6), ← hd2, h012, h3]

private theorem u32_shr_toUInt8_toNat (cp k : UInt32) (hk : k.toNat < 32)
    (hlt : cp.toNat / 2 ^ k.toNat < 256) :
    (cp >>> k).toUInt8.toNat = cp.toNat / 2 ^ k.toNat := by
  rw [UInt32.toNat_toUInt8, UInt32.toNat_shiftRight, Nat.mod_eq_of_lt hk,
    Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hlt]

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
  simp only [UInt32.le_iff_toNat_le, Bool.and_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff, decide_eq_true_eq, decide_eq_false_iff_not,
    scalar1Max_toNat, scalar2Max_toNat, surrogateMin_toNat, surrogateMax_toNat,
    scalar3Max_toNat, scalarMax_toNat]
  split
  · simp; omega
  · split
    · simp; omega
    · split
      · simp; omega
      · split
        · simp; omega
        · split
          · simp; omega
          · simp; omega

/-- Any encoded UTF-8 scalar sequence has length between 1 and 4 bytes. -/
public theorem encodeScalarSpec_length_bounds {cp : UInt32} {enc : List UInt8}
    (h : encodeScalarSpec cp = some enc) : 1 ≤ enc.length ∧ enc.length ≤ 4 := by
  unfold encodeScalarSpec at h
  split at h
  · injection h with h; subst h; simp
  · split at h
    · injection h with h; subst h; simp
    · split at h
      · cases h
      · split at h
        · injection h with h; subst h; simp
        · split at h
          · injection h with h; subst h; simp
          · cases h

private theorem decode_encode2 (cp : UInt32) (tail : List UInt8)
    (hlo : 0x7F < cp.toNat) (hhi : cp.toNat ≤ 0x7FF) :
    decodeScalarSpec ([lead2Tag ||| (cp >>> 6).toUInt8,
      contTag ||| (cp &&& contMask32).toUInt8] ++ tail) = some (cp, tail) := by
  have hb0 : (lead2Tag ||| (cp >>> 6).toUInt8).toNat = 0xC0 + cp.toNat / 64 := by
    have hq : (cp >>> 6).toUInt8.toNat = cp.toNat / 64 := by
      simpa using u32_shr_toUInt8_toNat cp 6 (by decide) (by change cp.toNat / 64 < 256; omega)
    rw [u8_tag_or_toNat lead2Tag 5 _ (by decide) (by omega), hq]; rfl
  have hb1 : (contTag ||| (cp &&& contMask32).toUInt8).toNat = 0x80 + cp.toNat % 64 := by
    have hr := u32_and3F_toUInt8_toNat cp
    rw [u8_tag_or_toNat contTag 6 _ (by decide) (by omega), hr]; rfl
  have hn1 : ¬ ((lead2Tag ||| (cp >>> 6).toUInt8) ≤ asciiMax) := by
    rw [UInt8.le_iff_toNat_le, hb0]; simp; omega
  have hy2 : (lead2Min ≤ (lead2Tag ||| (cp >>> 6).toUInt8) &&
      (lead2Tag ||| (cp >>> 6).toUInt8) ≤ lead2Max) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le, hb0,
      lead2Min_toNat, lead2Max_toNat]; omega
  have hc1 : isContByte (contTag ||| (cp &&& contMask32).toUInt8) = true := by
    simp only [isContByte, Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le, hb1,
      contMin_toNat, contMax_toNat]; omega
  simp only [List.cons_append, List.nil_append, decodeScalarSpec, hn1, ↓reduceIte, hy2, hc1,
    Option.some.injEq, Prod.mk.injEq, and_true]
  apply UInt32.toNat_inj.mp
  rw [combine2_toNat, hb0, hb1]; omega

private theorem decode_encode3 (cp : UInt32) (tail : List UInt8)
    (hlo : 0x7FF < cp.toNat) (hhi : cp.toNat ≤ 0xFFFF)
    (hns : cp.toNat < 0xD800 ∨ 0xDFFF < cp.toNat) :
    decodeScalarSpec ([lead3Tag ||| (cp >>> 12).toUInt8,
      contTag ||| ((cp >>> 6) &&& contMask32).toUInt8,
      contTag ||| (cp &&& contMask32).toUInt8] ++ tail) = some (cp, tail) := by
  have hb0 : (lead3Tag ||| (cp >>> 12).toUInt8).toNat = 0xE0 + cp.toNat / 4096 := by
    have hq : (cp >>> 12).toUInt8.toNat = cp.toNat / 4096 := by
      simpa using u32_shr_toUInt8_toNat cp 12 (by decide) (by change cp.toNat / 4096 < 256; omega)
    rw [u8_tag_or_toNat lead3Tag 4 _ (by decide) (by omega), hq]; rfl
  have hb1 : (contTag ||| ((cp >>> 6) &&& contMask32).toUInt8).toNat =
      0x80 + (cp.toNat / 64) % 64 := by
    have hm : ((cp >>> 6) &&& contMask32).toUInt8.toNat = (cp.toNat / 64) % 64 := by
      simpa using u32_shr_and3F_toUInt8_toNat cp 6 (by decide)
    rw [u8_tag_or_toNat contTag 6 _ (by decide) (by omega), hm]; rfl
  have hb2 : (contTag ||| (cp &&& contMask32).toUInt8).toNat = 0x80 + cp.toNat % 64 := by
    have hr := u32_and3F_toUInt8_toNat cp
    rw [u8_tag_or_toNat contTag 6 _ (by decide) (by omega), hr]; rfl
  have hn1 : ¬ ((lead3Tag ||| (cp >>> 12).toUInt8) ≤ asciiMax) := by
    rw [UInt8.le_iff_toNat_le, hb0]; simp; omega
  have hn2 : ¬ ((lead2Min ≤ (lead3Tag ||| (cp >>> 12).toUInt8) &&
      (lead3Tag ||| (cp >>> 12).toUInt8) ≤ lead2Max) = true) := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le, hb0,
      lead2Min_toNat, lead2Max_toNat]; omega
  have hy3 : (lead3Min ≤ (lead3Tag ||| (cp >>> 12).toUInt8) &&
      (lead3Tag ||| (cp >>> 12).toUInt8) ≤ lead3Max) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le, hb0,
      lead3Min_toNat, lead3Max_toNat]; omega
  have hv1 : validLead3Second (lead3Tag ||| (cp >>> 12).toUInt8)
      (contTag ||| ((cp >>> 6) &&& contMask32).toUInt8) = true := by
    unfold validLead3Second isContByte
    split
    · rename_i he0
      have he0' : 0xE0 + cp.toNat / 4096 = 0xE0 := by
        have := congrArg UInt8.toNat (beq_iff_eq.mp he0); rw [hb0] at this; exact this
      simp only [Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le, hb1,
        lead3E0Min_toNat, contMax_toNat]; omega
    · split
      · rename_i hed
        have hed' : 0xE0 + cp.toNat / 4096 = 0xED := by
          have := congrArg UInt8.toNat (beq_iff_eq.mp hed); rw [hb0] at this; exact this
        simp only [Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le, hb1,
          contMin_toNat, lead3EdMax_toNat]; omega
      · simp only [Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le, hb1,
          contMin_toNat, contMax_toNat]; omega
  have hc2 : isContByte (contTag ||| (cp &&& contMask32).toUInt8) = true := by
    simp only [isContByte, Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le, hb2,
      contMin_toNat, contMax_toNat]; omega
  simp only [List.cons_append, List.nil_append, decodeScalarSpec, hn1, ↓reduceIte,
    Bool.eq_false_iff.mpr hn2, Bool.false_eq_true, hy3, hv1, hc2, Bool.and_self,
    Option.some.injEq, Prod.mk.injEq, and_true]
  apply UInt32.toNat_inj.mp
  rw [combine3_toNat, hb0, hb1, hb2]; omega

private theorem decode_encode4 (cp : UInt32) (tail : List UInt8)
    (hlo : 0xFFFF < cp.toNat) (hhi : cp.toNat ≤ 0x10FFFF) :
    decodeScalarSpec ([lead4Tag ||| (cp >>> 18).toUInt8,
      contTag ||| ((cp >>> 12) &&& contMask32).toUInt8,
      contTag ||| ((cp >>> 6) &&& contMask32).toUInt8,
      contTag ||| (cp &&& contMask32).toUInt8] ++ tail) = some (cp, tail) := by
  have hb0 : (lead4Tag ||| (cp >>> 18).toUInt8).toNat = 0xF0 + cp.toNat / 262144 := by
    have hq : (cp >>> 18).toUInt8.toNat = cp.toNat / 262144 := by
      simpa using u32_shr_toUInt8_toNat cp 18 (by decide) (by change cp.toNat / 262144 < 256; omega)
    rw [u8_tag_or_toNat lead4Tag 3 _ (by decide) (by omega), hq]; rfl
  have hb1 : (contTag ||| ((cp >>> 12) &&& contMask32).toUInt8).toNat =
      0x80 + (cp.toNat / 4096) % 64 := by
    have hm : ((cp >>> 12) &&& contMask32).toUInt8.toNat = (cp.toNat / 4096) % 64 := by
      simpa using u32_shr_and3F_toUInt8_toNat cp 12 (by decide)
    rw [u8_tag_or_toNat contTag 6 _ (by decide) (by omega), hm]; rfl
  have hb2 : (contTag ||| ((cp >>> 6) &&& contMask32).toUInt8).toNat =
      0x80 + (cp.toNat / 64) % 64 := by
    have hm : ((cp >>> 6) &&& contMask32).toUInt8.toNat = (cp.toNat / 64) % 64 := by
      simpa using u32_shr_and3F_toUInt8_toNat cp 6 (by decide)
    rw [u8_tag_or_toNat contTag 6 _ (by decide) (by omega), hm]; rfl
  have hb3 : (contTag ||| (cp &&& contMask32).toUInt8).toNat = 0x80 + cp.toNat % 64 := by
    have hr := u32_and3F_toUInt8_toNat cp
    rw [u8_tag_or_toNat contTag 6 _ (by decide) (by omega), hr]; rfl
  have hn1 : ¬ ((lead4Tag ||| (cp >>> 18).toUInt8) ≤ asciiMax) := by
    rw [UInt8.le_iff_toNat_le, hb0]; simp; omega
  have hn2 : ¬ ((lead2Min ≤ (lead4Tag ||| (cp >>> 18).toUInt8) &&
      (lead4Tag ||| (cp >>> 18).toUInt8) ≤ lead2Max) = true) := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le, hb0,
      lead2Min_toNat, lead2Max_toNat]; omega
  have hn3 : ¬ ((lead3Min ≤ (lead4Tag ||| (cp >>> 18).toUInt8) &&
      (lead4Tag ||| (cp >>> 18).toUInt8) ≤ lead3Max) = true) := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le, hb0,
      lead3Min_toNat, lead3Max_toNat]; omega
  have hy4 : (lead4Min ≤ (lead4Tag ||| (cp >>> 18).toUInt8) &&
      (lead4Tag ||| (cp >>> 18).toUInt8) ≤ lead4Max) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le, hb0,
      lead4Min_toNat, lead4Max_toNat]; omega
  have hv1 : validLead4Second (lead4Tag ||| (cp >>> 18).toUInt8)
      (contTag ||| ((cp >>> 12) &&& contMask32).toUInt8) = true := by
    unfold validLead4Second isContByte
    split
    · rename_i hf0
      have hf0' : 0xF0 + cp.toNat / 262144 = 0xF0 := by
        have := congrArg UInt8.toNat (beq_iff_eq.mp hf0); rw [hb0] at this; exact this
      simp only [Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le, hb1,
        lead4F0Min_toNat, contMax_toNat]; omega
    · split
      · rename_i hf4
        have hf4' : 0xF0 + cp.toNat / 262144 = 0xF4 := by
          have := congrArg UInt8.toNat (beq_iff_eq.mp hf4); rw [hb0] at this; exact this
        simp only [Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le, hb1,
          contMin_toNat, lead4F4Max_toNat]; omega
      · simp only [Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le, hb1,
          contMin_toNat, contMax_toNat]; omega
  have hc2 : isContByte (contTag ||| ((cp >>> 6) &&& contMask32).toUInt8) = true := by
    simp only [isContByte, Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le, hb2,
      contMin_toNat, contMax_toNat]; omega
  have hc3 : isContByte (contTag ||| (cp &&& contMask32).toUInt8) = true := by
    simp only [isContByte, Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le, hb3,
      contMin_toNat, contMax_toNat]; omega
  simp only [List.cons_append, List.nil_append, decodeScalarSpec, hn1, ↓reduceIte,
    Bool.eq_false_iff.mpr hn2, Bool.eq_false_iff.mpr hn3, Bool.false_eq_true, hy4,
    hv1, hc2, hc3, Bool.and_self, Option.some.injEq, Prod.mk.injEq, and_true]
  apply UInt32.toNat_inj.mp
  rw [combine4_toNat, hb0, hb1, hb2, hb3]; omega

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
    have hle : cp.toUInt8 ≤ asciiMax := by simp [UInt8.le_iff_toNat_le, hb0]; omega
    simp only [List.singleton_append, decodeScalarSpec, hle, ↓reduceIte, Option.some.injEq,
      Prod.mk.injEq, and_true]
    exact UInt32.toNat_inj.mp (by rw [UInt8.toNat_toUInt32, hb0])
  · simp only [h1, ↓reduceIte] at h
    have h1' : 0x7F < cp.toNat := by
      have := mt UInt32.le_iff_toNat_le.mpr h1; simp at this; omega
    by_cases h2 : cp ≤ scalar2Max
    · simp only [h2, ↓reduceIte, Option.some.injEq] at h; subst h
      exact decode_encode2 cp tail h1' (by simpa [UInt32.le_iff_toNat_le] using h2)
    · simp only [h2, ↓reduceIte] at h
      have h2' : 0x7FF < cp.toNat := by
        have := mt UInt32.le_iff_toNat_le.mpr h2; simp at this; omega
      by_cases hs : surrogateMin ≤ cp && cp ≤ surrogateMax
      · simp [hs] at h
      · simp only [hs, Bool.false_eq_true, ↓reduceIte] at h
        have hs' : cp.toNat < 0xD800 ∨ 0xDFFF < cp.toNat := by
          simp only [Bool.and_eq_true, decide_eq_true_eq, UInt32.le_iff_toNat_le,
            surrogateMin_toNat, surrogateMax_toNat, not_and] at hs
          omega
        by_cases h3 : cp ≤ scalar3Max
        · simp only [h3, ↓reduceIte, Option.some.injEq] at h; subst h
          exact decode_encode3 cp tail h2' (by simpa [UInt32.le_iff_toNat_le] using h3) hs'
        · simp only [h3, ↓reduceIte] at h
          have h3' : 0xFFFF < cp.toNat := by
            have := mt UInt32.le_iff_toNat_le.mpr h3; simp at this; omega
          by_cases h4 : cp ≤ scalarMax
          · simp only [h4, ↓reduceIte, Option.some.injEq] at h; subst h
            exact decode_encode4 cp tail h3' (by simpa [UInt32.le_iff_toNat_le] using h4)
          · simp [h4] at h

private theorem encode_combine2 (b0 b1 : UInt8)
    (h0 : 0xC2 ≤ b0.toNat ∧ b0.toNat ≤ 0xDF) (h1 : 0x80 ≤ b1.toNat ∧ b1.toNat ≤ 0xBF) :
    encodeScalarSpec (combine2 b0 b1) = some [b0, b1] := by
  have hcp := combine2_toNat b0 b1
  generalize combine2 b0 b1 = cp at hcp ⊢
  have hn1 : ¬ (cp ≤ scalar1Max) := by simp [UInt32.le_iff_toNat_le]; omega
  have hy2 : cp ≤ scalar2Max := by simp [UInt32.le_iff_toNat_le]; omega
  unfold encodeScalarSpec
  simp only [hn1, ↓reduceIte, hy2, Option.some.injEq, List.cons.injEq, and_true]
  constructor
  · apply UInt8.toNat_inj.mp
    have hhi : (cp >>> 6).toUInt8.toNat = cp.toNat / 64 := by
      simpa using u32_shr_toUInt8_toNat cp 6 (by decide) (by change cp.toNat / 64 < 256; omega)
    rw [u8_tag_or_toNat lead2Tag 5 _ (by decide) (by omega), hhi]; simp; omega
  · apply UInt8.toNat_inj.mp
    have hlo := u32_and3F_toUInt8_toNat cp
    rw [u8_tag_or_toNat contTag 6 _ (by decide) (by omega), hlo]; simp; omega

private theorem encode_combine3 (b0 b1 b2 : UInt8)
    (h0 : 0xE0 ≤ b0.toNat ∧ b0.toNat ≤ 0xEF)
    (h1 : validLead3Second b0 b1 = true) (h2 : 0x80 ≤ b2.toNat ∧ b2.toNat ≤ 0xBF) :
    encodeScalarSpec (combine3 b0 b1 b2) = some [b0, b1, b2] := by
  have hb1 : (0x80 ≤ b1.toNat ∧ b1.toNat ≤ 0xBF) ∧
      (b0.toNat = 0xE0 → 0xA0 ≤ b1.toNat) ∧ (b0.toNat = 0xED → b1.toNat ≤ 0x9F) := by
    unfold validLead3Second isContByte at h1
    split at h1
    · rename_i he0
      have he0' : b0.toNat = 0xE0 := by simpa using congrArg UInt8.toNat (beq_iff_eq.mp he0)
      simp only [Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le,
        lead3E0Min_toNat, contMax_toNat] at h1
      omega
    · split at h1
      · rename_i hed
        have hed' : b0.toNat = 0xED := by simpa using congrArg UInt8.toNat (beq_iff_eq.mp hed)
        simp only [Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le,
          contMin_toNat, lead3EdMax_toNat] at h1
        omega
      · rename_i hne0 hned
        have hne0' : b0.toNat ≠ 0xE0 := fun h => hne0 (beq_iff_eq.mpr (UInt8.toNat_inj.mp h))
        have hned' : b0.toNat ≠ 0xED := fun h => hned (beq_iff_eq.mpr (UInt8.toNat_inj.mp h))
        simp only [Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le,
          contMin_toNat, contMax_toNat] at h1
        omega
  have hcp := combine3_toNat b0 b1 b2
  generalize combine3 b0 b1 b2 = cp at hcp ⊢
  have hn1 : ¬ (cp ≤ scalar1Max) := by simp [UInt32.le_iff_toNat_le]; omega
  have hn2 : ¬ (cp ≤ scalar2Max) := by simp [UInt32.le_iff_toNat_le]; omega
  have hns : ¬ ((surrogateMin ≤ cp && cp ≤ surrogateMax) = true) := by
    simp [UInt32.le_iff_toNat_le]; omega
  have hy3 : cp ≤ scalar3Max := by simp [UInt32.le_iff_toNat_le]; omega
  unfold encodeScalarSpec
  simp only [hn1, ↓reduceIte, hn2, Bool.eq_false_iff.mpr hns, Bool.false_eq_true, hy3,
    Option.some.injEq, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_⟩
  · apply UInt8.toNat_inj.mp
    have hhi : (cp >>> 12).toUInt8.toNat = cp.toNat / 4096 := by
      simpa using u32_shr_toUInt8_toNat cp 12 (by decide) (by change cp.toNat / 4096 < 256; omega)
    rw [u8_tag_or_toNat lead3Tag 4 _ (by decide) (by omega), hhi]; simp; omega
  · apply UInt8.toNat_inj.mp
    have hm : ((cp >>> 6) &&& contMask32).toUInt8.toNat = (cp.toNat / 64) % 64 := by
      simpa using u32_shr_and3F_toUInt8_toNat cp 6 (by decide)
    rw [u8_tag_or_toNat contTag 6 _ (by decide) (by omega), hm]; simp; omega
  · apply UInt8.toNat_inj.mp
    have hlo := u32_and3F_toUInt8_toNat cp
    rw [u8_tag_or_toNat contTag 6 _ (by decide) (by omega), hlo]; simp; omega

private theorem encode_combine4 (b0 b1 b2 b3 : UInt8)
    (h0 : 0xF0 ≤ b0.toNat ∧ b0.toNat ≤ 0xF4)
    (h1 : validLead4Second b0 b1 = true)
    (h2 : 0x80 ≤ b2.toNat ∧ b2.toNat ≤ 0xBF)
    (h3 : 0x80 ≤ b3.toNat ∧ b3.toNat ≤ 0xBF) :
    encodeScalarSpec (combine4 b0 b1 b2 b3) = some [b0, b1, b2, b3] := by
  have hb1 : (0x80 ≤ b1.toNat ∧ b1.toNat ≤ 0xBF) ∧
      (b0.toNat = 0xF0 → 0x90 ≤ b1.toNat) ∧ (b0.toNat = 0xF4 → b1.toNat ≤ 0x8F) := by
    unfold validLead4Second isContByte at h1
    split at h1
    · rename_i hf0
      have hf0' : b0.toNat = 0xF0 := by simpa using congrArg UInt8.toNat (beq_iff_eq.mp hf0)
      simp only [Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le,
        lead4F0Min_toNat, contMax_toNat] at h1
      omega
    · split at h1
      · rename_i hf4
        have hf4' : b0.toNat = 0xF4 := by simpa using congrArg UInt8.toNat (beq_iff_eq.mp hf4)
        simp only [Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le,
          contMin_toNat, lead4F4Max_toNat] at h1
        omega
      · rename_i hnf0 hnf4
        have hnf0' : b0.toNat ≠ 0xF0 := fun h => hnf0 (beq_iff_eq.mpr (UInt8.toNat_inj.mp h))
        have hnf4' : b0.toNat ≠ 0xF4 := fun h => hnf4 (beq_iff_eq.mpr (UInt8.toNat_inj.mp h))
        simp only [Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le,
          contMin_toNat, contMax_toNat] at h1
        omega
  have hcp := combine4_toNat b0 b1 b2 b3
  generalize combine4 b0 b1 b2 b3 = cp at hcp ⊢
  have hn1 : ¬ (cp ≤ scalar1Max) := by simp [UInt32.le_iff_toNat_le]; omega
  have hn2 : ¬ (cp ≤ scalar2Max) := by simp [UInt32.le_iff_toNat_le]; omega
  have hns : ¬ ((surrogateMin ≤ cp && cp ≤ surrogateMax) = true) := by
    simp [UInt32.le_iff_toNat_le]; omega
  have hn3 : ¬ (cp ≤ scalar3Max) := by simp [UInt32.le_iff_toNat_le]; omega
  have hy4 : cp ≤ scalarMax := by simp [UInt32.le_iff_toNat_le]; omega
  unfold encodeScalarSpec
  simp only [hn1, ↓reduceIte, hn2, Bool.eq_false_iff.mpr hns, Bool.false_eq_true, hn3, hy4,
    Option.some.injEq, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply UInt8.toNat_inj.mp
    have hhi : (cp >>> 18).toUInt8.toNat = cp.toNat / 262144 := by
      simpa using u32_shr_toUInt8_toNat cp 18 (by decide) (by change cp.toNat / 262144 < 256; omega)
    rw [u8_tag_or_toNat lead4Tag 3 _ (by decide) (by omega), hhi]; simp; omega
  · apply UInt8.toNat_inj.mp
    have hm1 : ((cp >>> 12) &&& contMask32).toUInt8.toNat = (cp.toNat / 4096) % 64 := by
      simpa using u32_shr_and3F_toUInt8_toNat cp 12 (by decide)
    rw [u8_tag_or_toNat contTag 6 _ (by decide) (by omega), hm1]; simp; omega
  · apply UInt8.toNat_inj.mp
    have hm2 : ((cp >>> 6) &&& contMask32).toUInt8.toNat = (cp.toNat / 64) % 64 := by
      simpa using u32_shr_and3F_toUInt8_toNat cp 6 (by decide)
    rw [u8_tag_or_toNat contTag 6 _ (by decide) (by omega), hm2]; simp; omega
  · apply UInt8.toNat_inj.mp
    have hlo := u32_and3F_toUInt8_toNat cp
    rw [u8_tag_or_toNat contTag 6 _ (by decide) (by omega), hlo]; simp; omega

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
      refine ⟨[b0], ?_, rfl⟩
      unfold encodeScalarSpec
      have hle : b0.toUInt32 ≤ scalar1Max := by
        rw [UInt32.le_iff_toNat_le, UInt8.toNat_toUInt32]
        exact UInt8.le_iff_toNat_le.mp h1
      simp only [hle, ↓reduceIte, Option.some.injEq, List.cons.injEq, and_true]
      exact UInt8.toNat_inj.mp (by rw [UInt32.toNat_toUInt8, UInt8.toNat_toUInt32, Nat.mod_eq_of_lt b0.toNat_lt])
    · split at h
      · rename_i h2
        cases rest with
        | nil => cases h
        | cons b1 tail' =>
          dsimp only at h
          split at h
          · rename_i hc1
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            simp only [Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le,
              lead2Min_toNat, lead2Max_toNat] at h2
            simp only [isContByte, Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le,
              contMin_toNat, contMax_toNat] at hc1
            exact ⟨[b0, b1], encode_combine2 b0 b1 h2 hc1, rfl⟩
          · cases h
      · split at h
        · rename_i h3
          cases rest with
          | nil => cases h
          | cons b1 rest2 =>
            cases rest2 with
            | nil => cases h
            | cons b2 tail' =>
              dsimp only at h
              split at h
              · rename_i hc
                simp only [Option.some.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, rfl⟩
                simp only [Bool.and_eq_true] at hc
                simp only [Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le,
                  lead3Min_toNat, lead3Max_toNat] at h3
                simp only [isContByte, Bool.and_eq_true, decide_eq_true_eq,
                  UInt8.le_iff_toNat_le, contMin_toNat, contMax_toNat] at hc
                exact ⟨[b0, b1, b2], encode_combine3 b0 b1 b2 h3 hc.1 hc.2, rfl⟩
              · cases h
        · split at h
          · rename_i h4
            cases rest with
            | nil => cases h
            | cons b1 rest2 =>
              cases rest2 with
              | nil => cases h
              | cons b2 rest3 =>
                cases rest3 with
                | nil => cases h
                | cons b3 tail' =>
                  dsimp only at h
                  split at h
                  · rename_i hc
                    simp only [Option.some.injEq, Prod.mk.injEq] at h
                    rcases h with ⟨rfl, rfl⟩
                    simp only [Bool.and_eq_true] at hc
                    simp only [Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le,
                      lead4Min_toNat, lead4Max_toNat] at h4
                    simp only [isContByte, Bool.and_eq_true, decide_eq_true_eq,
                      UInt8.le_iff_toNat_le, contMin_toNat, contMax_toNat] at hc
                    exact ⟨[b0, b1, b2, b3], encode_combine4 b0 b1 b2 b3 h4 hc.1.1 hc.1.2 hc.2, rfl⟩
                  · cases h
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
  rw [hbs, List.length_append]; omega

/-- Bundled `WireCodec` for a single RFC 3629 UTF-8 Unicode scalar value. -/
@[expose] public def utf8ScalarCodec : Codec.WireCodec UInt32 where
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
    | some enc =>
      simpa [henc] using decodeScalarSpec_encodeScalarSpec henc tail

private theorem decodeAllAux_fuel_eq (f1 f2 : Nat) (bs : List UInt8)
    (h1 : bs.length ≤ f1) (h2 : bs.length ≤ f2) :
    decodeAllAux f1 bs = decodeAllAux f2 bs := by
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
    subst h; rfl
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
  suffices ∀ n (l : List UInt8) (out : List UInt32), l.length ≤ n →
      decodeAllSpec l = some out → encodeAllSpec out = some l from
    this bs.length bs cps (Nat.le_refl _) h
  intro n
  induction n with
  | zero =>
    intro l out hl hd
    cases l with
    | nil =>
      simp only [decodeAllSpec, decodeAllAux, List.length_nil, Option.some.injEq] at hd
      subst hd; rfl
    | cons _ _ => simp at hl
  | succ n ih =>
    intro l out hl hd
    cases l with
    | nil =>
      simp only [decodeAllSpec, decodeAllAux, List.length_nil, Option.some.injEq] at hd
      subst hd; rfl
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
public theorem isAsciiSpec_implies_isValidUtf8Spec {bs : List UInt8}
    (h : isAsciiSpec bs = true) : isValidUtf8Spec bs = true := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    simp only [isAsciiSpec, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [isValidUtf8Spec_step (List.cons_ne_nil b rest)]
    simp only [decodeScalarSpec, h.1, ↓reduceIte]
    exact ih h.2

/-! ## Pure bridge helpers for executable proofs -/

private theorem reader_get_eq (d : Slice UInt8) (w : Window 0 d.len) (i : Nat) (hi : i < w.len) :
    d.toVector[w.lo + i]'(by
        have := w.inside; simp only [Window.len, Slice.len] at *; omega) =
      (Window.rest d w)[i]'(by rw [Window.rest_length_of_slice]; exact hi) := by
  have := w.inside
  simp [Window.rest, Slice.toVector, List.getElem_take, List.getElem_drop]

private theorem list_eq_cons1 {α : Type} (l : List α) (h : 1 ≤ l.length) :
    l = l[0] :: l.drop 1 := by
  cases l with
  | nil => simp at h
  | cons _ _ => rfl

private theorem list_eq_cons2 {α : Type} (l : List α) (h : 2 ≤ l.length) :
    l = l[0] :: l[1] :: l.drop 2 := by
  cases l with
  | nil => simp at h
  | cons a t =>
    cases t with
    | nil => simp at h
    | cons b u => rfl

private theorem list_eq_cons3 {α : Type} (l : List α) (h : 3 ≤ l.length) :
    l = l[0] :: l[1] :: l[2] :: l.drop 3 := by
  cases l with
  | nil => simp at h
  | cons a t =>
    cases t with
    | nil => simp at h
    | cons b u =>
      cases u with
      | nil => simp at h
      | cons c v => rfl

private theorem list_eq_cons4 {α : Type} (l : List α) (h : 4 ≤ l.length) :
    l = l[0] :: l[1] :: l[2] :: l[3] :: l.drop 4 := by
  cases l with
  | nil => simp at h
  | cons a t =>
    cases t with
    | nil => simp at h
    | cons b u =>
      cases u with
      | nil => simp at h
      | cons c v =>
        cases v with
        | nil => simp at h
        | cons d w => rfl

private theorem reader_vec_eq (d : Slice UInt8) (w : Window 0 d.len) (i : Nat)
    (hi : i < w.hi - w.lo) (hb : 0 + w.start.lo + i < d.toList.length) :
    d.toVector[0 + w.start.lo + i]'hb =
      (Window.rest d w)[i]'(by rw [Window.rest_length_of_slice]; exact hi) := by
  have := w.inside
  simp [Window.rest, Window.start_lo, Slice.toVector, List.getElem_take, List.getElem_drop]

private theorem reader_rest_advance {d : Slice UInt8} {w : Window 0 d.len}
    {w' : Window w.lo w.hi} {k : Nat}
    (h : w'.lo = w.start.lo + k ∧ w'.hi = w.start.hi) :
    Window.rest d w' = (Window.rest d w).drop k :=
  Window.rest_advance d w w' k (by simpa [Window.start_lo] using h.1)
    (by simpa [Window.start_hi] using h.2)

private theorem decodeScalarSpec_lead2_short {bs : List UInt8}
    (h1 : 1 ≤ bs.length) (h2 : bs.length < 2)
    (hlo : lead2Min ≤ bs[0]!) (hhi : bs[0]! ≤ lead2Max) :
    decodeScalarSpec bs = none := by
  cases bs with
  | nil => simp at h1
  | cons b0 t =>
    cases t with
    | nil =>
      simp only [List.getElem!_cons_zero] at hlo hhi
      have h0 : ¬ (b0 ≤ asciiMax) := by
        have := UInt8.le_iff_toNat_le.mp hlo
        simp only [UInt8.le_iff_toNat_le, asciiMax_toNat, lead2Min_toNat] at *; omega
      have h2b : (lead2Min ≤ b0 && b0 ≤ lead2Max) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hlo, hhi⟩
      simp [decodeScalarSpec, h0, h2b]
    | cons _ _ => simp at h2; omega

private theorem decodeScalarSpec_lead2_err {bs : List UInt8} (h2 : 2 ≤ bs.length)
    (hlo : lead2Min ≤ bs[0]'(by omega)) (hhi : bs[0]'(by omega) ≤ lead2Max)
    (hc : isContByte (bs[1]'(by omega)) = false) :
    decodeScalarSpec bs = none := by
  have h0 : ¬ (bs[0]'(by omega) ≤ asciiMax) := by
    have := UInt8.le_iff_toNat_le.mp hlo
    simp only [UInt8.le_iff_toNat_le, asciiMax_toNat, lead2Min_toNat] at *; omega
  have h2b : (lead2Min ≤ bs[0]'(by omega) && bs[0]'(by omega) ≤ lead2Max) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hlo, hhi⟩
  rw [list_eq_cons2 bs h2]
  simp [decodeScalarSpec, h0, h2b, hc]

private theorem decodeScalarSpec_lead2_ok {bs : List UInt8} (h2 : 2 ≤ bs.length)
    (hlo : lead2Min ≤ bs[0]'(by omega)) (hhi : bs[0]'(by omega) ≤ lead2Max)
    (hc : isContByte (bs[1]'(by omega)) = true) :
    decodeScalarSpec bs = some (combine2 (bs[0]'(by omega)) (bs[1]'(by omega)), bs.drop 2) := by
  have h0 : ¬ (bs[0]'(by omega) ≤ asciiMax) := by
    have := UInt8.le_iff_toNat_le.mp hlo
    simp only [UInt8.le_iff_toNat_le, asciiMax_toNat, lead2Min_toNat] at *; omega
  have h2b : (lead2Min ≤ bs[0]'(by omega) && bs[0]'(by omega) ≤ lead2Max) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hlo, hhi⟩
  have hcons := list_eq_cons2 bs h2
  have hres : decodeScalarSpec (bs[0] :: bs[1] :: bs.drop 2) =
      some (combine2 bs[0] bs[1], bs.drop 2) := by
    simp [decodeScalarSpec, h0, h2b, hc]
  rwa [← hcons] at hres

private theorem decodeScalarSpec_lead3_short {bs : List UInt8}
    (h1 : 1 ≤ bs.length) (h3 : bs.length < 3)
    (hlo : lead3Min ≤ bs[0]!) (hhi : bs[0]! ≤ lead3Max) :
    decodeScalarSpec bs = none := by
  cases bs with
  | nil => simp at h1
  | cons b0 t =>
    simp only [List.getElem!_cons_zero] at hlo hhi
    have h0 : ¬ (b0 ≤ asciiMax) := by
      have := UInt8.le_iff_toNat_le.mp hlo
      simp only [UInt8.le_iff_toNat_le, asciiMax_toNat, lead3Min_toNat] at *; omega
    have h2 : ¬ ((lead2Min ≤ b0 && b0 ≤ lead2Max) = true) := by
      have := UInt8.le_iff_toNat_le.mp hlo
      simp only [Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le,
        lead2Min_toNat, lead2Max_toNat, lead3Min_toNat] at *; omega
    have h3b : (lead3Min ≤ b0 && b0 ≤ lead3Max) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hlo, hhi⟩
    cases t with
    | nil => simp [decodeScalarSpec, h0, h2, h3b]
    | cons _ t2 =>
      cases t2 with
      | nil => simp [decodeScalarSpec, h0, h2, h3b]
      | cons _ _ => simp at h3; omega

private theorem decodeScalarSpec_lead3_err {bs : List UInt8} (h3 : 3 ≤ bs.length)
    (hlo : lead3Min ≤ bs[0]'(by omega)) (hhi : bs[0]'(by omega) ≤ lead3Max)
    (hc : (validLead3Second (bs[0]'(by omega)) (bs[1]'(by omega)) &&
      isContByte (bs[2]'(by omega))) = false) :
    decodeScalarSpec bs = none := by
  have h0 : ¬ (bs[0]'(by omega) ≤ asciiMax) := by
    have := UInt8.le_iff_toNat_le.mp hlo
    simp only [UInt8.le_iff_toNat_le, asciiMax_toNat, lead3Min_toNat] at *; omega
  have h2 : ¬ ((lead2Min ≤ bs[0]'(by omega) && bs[0]'(by omega) ≤ lead2Max) = true) := by
    have := UInt8.le_iff_toNat_le.mp hlo
    simp only [Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le,
      lead2Min_toNat, lead2Max_toNat, lead3Min_toNat] at *; omega
  have h3b : (lead3Min ≤ bs[0]'(by omega) && bs[0]'(by omega) ≤ lead3Max) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hlo, hhi⟩
  rw [list_eq_cons3 bs h3]
  simp [decodeScalarSpec, h0, h2, h3b, hc]

private theorem decodeScalarSpec_lead3_ok {bs : List UInt8} (h3 : 3 ≤ bs.length)
    (hlo : lead3Min ≤ bs[0]'(by omega)) (hhi : bs[0]'(by omega) ≤ lead3Max)
    (hc1 : validLead3Second (bs[0]'(by omega)) (bs[1]'(by omega)) = true)
    (hc2 : isContByte (bs[2]'(by omega)) = true) :
    decodeScalarSpec bs =
      some (combine3 (bs[0]'(by omega)) (bs[1]'(by omega)) (bs[2]'(by omega)), bs.drop 3) := by
  have h0 : ¬ (bs[0]'(by omega) ≤ asciiMax) := by
    have := UInt8.le_iff_toNat_le.mp hlo
    simp only [UInt8.le_iff_toNat_le, asciiMax_toNat, lead3Min_toNat] at *; omega
  have h2 : ¬ ((lead2Min ≤ bs[0]'(by omega) && bs[0]'(by omega) ≤ lead2Max) = true) := by
    have := UInt8.le_iff_toNat_le.mp hlo
    simp only [Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le,
      lead2Min_toNat, lead2Max_toNat, lead3Min_toNat] at *; omega
  have h3b : (lead3Min ≤ bs[0]'(by omega) && bs[0]'(by omega) ≤ lead3Max) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hlo, hhi⟩
  have hcons := list_eq_cons3 bs h3
  have hres : decodeScalarSpec (bs[0] :: bs[1] :: bs[2] :: bs.drop 3) =
      some (combine3 bs[0] bs[1] bs[2], bs.drop 3) := by
    simp [decodeScalarSpec, h0, h2, h3b, hc1, hc2]
  rwa [← hcons] at hres

private theorem decodeScalarSpec_lead4_short {bs : List UInt8}
    (h1 : 1 ≤ bs.length) (h4 : bs.length < 4)
    (hlo : lead4Min ≤ bs[0]!) (hhi : bs[0]! ≤ lead4Max) :
    decodeScalarSpec bs = none := by
  cases bs with
  | nil => simp at h1
  | cons b0 t =>
    simp only [List.getElem!_cons_zero] at hlo hhi
    have h0 : ¬ (b0 ≤ asciiMax) := by
      have := UInt8.le_iff_toNat_le.mp hlo
      simp only [UInt8.le_iff_toNat_le, asciiMax_toNat, lead4Min_toNat] at *; omega
    have h2 : ¬ ((lead2Min ≤ b0 && b0 ≤ lead2Max) = true) := by
      have := UInt8.le_iff_toNat_le.mp hlo
      simp only [Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le,
        lead2Min_toNat, lead2Max_toNat, lead4Min_toNat] at *; omega
    have h3 : ¬ ((lead3Min ≤ b0 && b0 ≤ lead3Max) = true) := by
      have := UInt8.le_iff_toNat_le.mp hlo
      simp only [Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le,
        lead3Min_toNat, lead3Max_toNat, lead4Min_toNat] at *; omega
    have h4b : (lead4Min ≤ b0 && b0 ≤ lead4Max) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hlo, hhi⟩
    cases t with
    | nil => simp [decodeScalarSpec, h0, h2, h3, h4b]
    | cons _ t2 =>
      cases t2 with
      | nil => simp [decodeScalarSpec, h0, h2, h3, h4b]
      | cons _ t3 =>
        cases t3 with
        | nil => simp [decodeScalarSpec, h0, h2, h3, h4b]
        | cons _ _ => simp at h4; omega

private theorem decodeScalarSpec_lead4_err {bs : List UInt8} (h4 : 4 ≤ bs.length)
    (hlo : lead4Min ≤ bs[0]'(by omega)) (hhi : bs[0]'(by omega) ≤ lead4Max)
    (hc : (validLead4Second (bs[0]'(by omega)) (bs[1]'(by omega)) &&
      isContByte (bs[2]'(by omega)) && isContByte (bs[3]'(by omega))) = false) :
    decodeScalarSpec bs = none := by
  have h0 : ¬ (bs[0]'(by omega) ≤ asciiMax) := by
    have := UInt8.le_iff_toNat_le.mp hlo
    simp only [UInt8.le_iff_toNat_le, asciiMax_toNat, lead4Min_toNat] at *; omega
  have h2 : ¬ ((lead2Min ≤ bs[0]'(by omega) && bs[0]'(by omega) ≤ lead2Max) = true) := by
    have := UInt8.le_iff_toNat_le.mp hlo
    simp only [Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le,
      lead2Min_toNat, lead2Max_toNat, lead4Min_toNat] at *; omega
  have h3 : ¬ ((lead3Min ≤ bs[0]'(by omega) && bs[0]'(by omega) ≤ lead3Max) = true) := by
    have := UInt8.le_iff_toNat_le.mp hlo
    simp only [Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le,
      lead3Min_toNat, lead3Max_toNat, lead4Min_toNat] at *; omega
  have h4b : (lead4Min ≤ bs[0]'(by omega) && bs[0]'(by omega) ≤ lead4Max) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hlo, hhi⟩
  rw [list_eq_cons4 bs h4]
  simp [decodeScalarSpec, h0, h2, h3, h4b, hc]

private theorem decodeScalarSpec_lead4_ok {bs : List UInt8} (h4 : 4 ≤ bs.length)
    (hlo : lead4Min ≤ bs[0]'(by omega)) (hhi : bs[0]'(by omega) ≤ lead4Max)
    (hc1 : validLead4Second (bs[0]'(by omega)) (bs[1]'(by omega)) = true)
    (hc2 : isContByte (bs[2]'(by omega)) = true)
    (hc3 : isContByte (bs[3]'(by omega)) = true) :
    decodeScalarSpec bs =
      some (combine4 (bs[0]'(by omega)) (bs[1]'(by omega)) (bs[2]'(by omega)) (bs[3]'(by omega)),
        bs.drop 4) := by
  have h0 : ¬ (bs[0]'(by omega) ≤ asciiMax) := by
    have := UInt8.le_iff_toNat_le.mp hlo
    simp only [UInt8.le_iff_toNat_le, asciiMax_toNat, lead4Min_toNat] at *; omega
  have h2 : ¬ ((lead2Min ≤ bs[0]'(by omega) && bs[0]'(by omega) ≤ lead2Max) = true) := by
    have := UInt8.le_iff_toNat_le.mp hlo
    simp only [Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le,
      lead2Min_toNat, lead2Max_toNat, lead4Min_toNat] at *; omega
  have h3 : ¬ ((lead3Min ≤ bs[0]'(by omega) && bs[0]'(by omega) ≤ lead3Max) = true) := by
    have := UInt8.le_iff_toNat_le.mp hlo
    simp only [Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le,
      lead3Min_toNat, lead3Max_toNat, lead4Min_toNat] at *; omega
  have h4b : (lead4Min ≤ bs[0]'(by omega) && bs[0]'(by omega) ≤ lead4Max) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hlo, hhi⟩
  have hcons := list_eq_cons4 bs h4
  have hres : decodeScalarSpec (bs[0] :: bs[1] :: bs[2] :: bs[3] :: bs.drop 4) =
      some (combine4 bs[0] bs[1] bs[2] bs[3], bs.drop 4) := by
    simp [decodeScalarSpec, h0, h2, h3, h4b, hc1, hc2, hc3]
  rwa [← hcons] at hres

private theorem slice_toVector_toList {α : Type} (s : Slice α) :
    s.toVector.toList = s.toList := by
  simp [Slice.toVector]

private theorem reader_rest_get0_bang {d1 d2 : Slice UInt8} {w1 : Window 0 d1.len}
    {w2 : Window 0 d2.len} (hx : d1.toList = d2.toList)
    (hlo : w1.lo = w2.lo) (hhi : w1.hi = w2.hi) (hpos : 0 < w2.hi - w2.lo)
    (hb : 0 + w2.start.lo + 0 < d2.toList.length) :
    (Window.rest d1 w1)[0]! = d2.toVector[0 + w2.start.lo + 0]'hb := by
  have hrest : Window.rest d1 w1 = Window.rest d2 w2 := by simp [Window.rest, hx, hlo, hhi]
  rw [hrest, getElem!_pos _ _ (by rw [Window.rest_length_of_slice]; omega)]
  exact (reader_vec_eq d2 w2 0 hpos hb).symm

private theorem reader_get0_bang (d : Slice UInt8) (w : Window 0 d.len) (h : 1 ≤ w.hi - w.lo)
    (hb : w.lo < d.toList.length) :
    (Window.rest d w)[0]! = d.toVector[w.lo]'hb := by
  have hlen : 0 < (Window.rest d w).length := by rw [Window.rest_length_of_slice]; omega
  rw [getElem!_pos (Window.rest d w) 0 hlen]
  have hget := reader_get_eq d w 0 (by simp [Window.len]; omega)
  simpa only [Nat.add_zero] using hget.symm

private theorem decodeScalarSpec_ascii {bs : List UInt8} (h1 : 1 ≤ bs.length)
    (ha : bs[0]'(by omega) ≤ asciiMax) :
    decodeScalarSpec bs = some ((bs[0]'(by omega)).toUInt32, bs.drop 1) := by
  have hcons := list_eq_cons1 bs h1
  have hres : decodeScalarSpec (bs[0] :: bs.drop 1) = some (bs[0].toUInt32, bs.drop 1) := by
    simp [decodeScalarSpec, ha]
  rwa [← hcons] at hres

private theorem decodeScalarSpec_invalid_lt {bs : List UInt8} (h1 : 1 ≤ bs.length)
    (h0 : ¬ (bs[0]'(by omega) ≤ asciiMax)) (hlt : bs[0]'(by omega) < lead2Min) :
    decodeScalarSpec bs = none := by
  have hltN := UInt8.lt_iff_toNat_lt.mp hlt
  simp only [lead2Min_toNat] at hltN
  have h2 : ¬ ((lead2Min ≤ bs[0]'(by omega) && bs[0]'(by omega) ≤ lead2Max) = true) := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le, lead2Min_toNat]; omega
  have h3 : ¬ ((lead3Min ≤ bs[0]'(by omega) && bs[0]'(by omega) ≤ lead3Max) = true) := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le, lead3Min_toNat]; omega
  have h4 : ¬ ((lead4Min ≤ bs[0]'(by omega) && bs[0]'(by omega) ≤ lead4Max) = true) := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le, lead4Min_toNat]; omega
  rw [list_eq_cons1 bs h1]
  simp [decodeScalarSpec, h0, h2, h3, h4]

private theorem decodeScalarSpec_invalid_gt {bs : List UInt8} (h1 : 1 ≤ bs.length)
    (hgt : ¬ (bs[0]'(by omega) ≤ lead4Max)) :
    decodeScalarSpec bs = none := by
  have hgtN : ¬ (bs[0]'(by omega)).toNat ≤ 244 := by
    simpa only [UInt8.le_iff_toNat_le, lead4Max_toNat] using hgt
  have h0 : ¬ (bs[0]'(by omega) ≤ asciiMax) := by
    simp only [UInt8.le_iff_toNat_le, asciiMax_toNat]; omega
  have h2 : ¬ ((lead2Min ≤ bs[0]'(by omega) && bs[0]'(by omega) ≤ lead2Max) = true) := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le, lead2Max_toNat]; omega
  have h3 : ¬ ((lead3Min ≤ bs[0]'(by omega) && bs[0]'(by omega) ≤ lead3Max) = true) := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le, lead3Max_toNat]; omega
  have h4 : ¬ ((lead4Min ≤ bs[0]'(by omega) && bs[0]'(by omega) ≤ lead4Max) = true) := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le, lead4Max_toNat]; omega
  rw [list_eq_cons1 bs h1]
  simp [decodeScalarSpec, h0, h2, h3, h4]

private theorem reader_cons1 (d : Slice UInt8) (w : Window 0 d.len) (h : 1 ≤ w.len) :
    Window.rest d w =
      d.toVector[w.lo]'(by have := w.inside; simp only [Window.len, Slice.len] at *; omega) ::
        (Window.rest d w).drop 1 := by
  have hlen : 1 ≤ (Window.rest d w).length := by rw [Window.rest_length_of_slice]; exact h
  have hget := reader_get_eq d w 0 h
  simp only [Nat.add_zero] at hget
  rw [hget]
  exact list_eq_cons1 (Window.rest d w) hlen

/-! ## Executable `mp def` implementations -/

-- Check whether every byte of `s` is 7-bit ASCII (`0x00..0x7F`).
public mp def isAscii (s : &[UInt8]) ensures result = isAsciiSpec s.toList : Bool := do
  let mut ok := true
  for b in s invariant pref _ => ok' = isAsciiSpec (s.toList.take pref.length) do
    if b > asciiMax then
      ok := false
  return ok

mp prove isAscii by
  mp_vcgen
  all_goals try exact trivial
  all_goals try have hsp := Range.split_usize hsplit
  case loop_limit.b =>
    have := s.bounded
    simp only [Scalar.toNat_usize, sizeMax_eq] at *
    omega
  case loop_entry.b => simp [isAsciiSpec]
  case loop_step.b.then =>
    have hlt : pref.length < s.toList.length := by have := hsp.2; omega
    have hgt : ¬ (s.toVector[b]'(by omega) ≤ asciiMax) := by
      simp only [Nat.zero_add, decide_eq_true_eq, UInt8.le_iff_toNat_le,
        UInt8.lt_iff_toNat_lt, asciiMax_toNat] at h_then ⊢
      omega
    have hbi : s.toVector[b]'(by omega) = s.toList[pref.length]'(by omega) := by
      simp [Slice.toVector, hsp.1]
    rw [hbi] at hgt
    have hfb : decide (s.toList[pref.length] ≤ asciiMax) = false := decide_eq_false hgt
    simp only [List.length_append, List.length_singleton, List.take_add_one,
      List.getElem?_eq_getElem hlt, Option.toList_some, isAsciiSpec, List.all_append,
      List.all_cons, List.all_nil, Bool.and_true, hfb, Bool.and_false]
  case loop_step.b.else =>
    have hlt : pref.length < s.toList.length := by have := hsp.2; omega
    have hle : s.toVector[b]'(by omega) ≤ asciiMax := by
      simp only [Nat.zero_add, decide_eq_true_eq, UInt8.le_iff_toNat_le,
        UInt8.lt_iff_toNat_lt, asciiMax_toNat] at h_else ⊢
      omega
    have hbi : s.toVector[b]'(by omega) = s.toList[pref.length]'(by omega) := by
      simp [Slice.toVector, hsp.1]
    rw [hbi] at hle
    have htb : decide (s.toList[pref.length] ≤ asciiMax) = true := decide_eq_true hle
    simp only [List.length_append, List.length_singleton, List.take_add_one,
      List.getElem?_eq_getElem hlt, Option.toList_some, isAsciiSpec, List.all_append,
      List.all_cons, List.all_nil, Bool.and_true, htb]
    exact hinv
  case loop_exit.b =>
    unfold isAscii.Post
    rw [range_usize_length, List.take_length] at hinv
    exact hinv
  all_goals
    have := s.bounded
    simp only [sizeMax_eq] at *
    try dsimp only at *
    omega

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
private mp def checkLead3Second (b0 b1 : UInt8)
    ensures result = validLead3Second (UInt8.ofNat b0) (UInt8.ofNat b1) : Bool := do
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
private mp def checkLead4Second (b0 b1 : UInt8)
    ensures result = validLead4Second (UInt8.ofNat b0) (UInt8.ofNat b1) : Bool := do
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

private theorem eq_false_of_bang {b : Bool} (h : (!b) = true) : b = false := by
  cases b <;> simp_all

private theorem eq_true_of_not_bang {b : Bool} (h : ¬ (!b) = true) : b = true := by
  cases b <;> simp_all

private theorem decodeScalarSpec_lead2_short' {bs : List UInt8}
    (h1 : 1 ≤ bs.length) (h2 : bs.length < 2)
    (hlo : lead2Min ≤ bs[0]'(by omega)) (hhi : bs[0]'(by omega) ≤ lead2Max) :
    decodeScalarSpec bs = none :=
  decodeScalarSpec_lead2_short h1 h2 (by rwa [getElem!_pos _ _ (by omega)])
    (by rwa [getElem!_pos _ _ (by omega)])

private theorem decodeScalarSpec_lead3_short' {bs : List UInt8}
    (h1 : 1 ≤ bs.length) (h3 : bs.length < 3)
    (hlo : lead3Min ≤ bs[0]'(by omega)) (hhi : bs[0]'(by omega) ≤ lead3Max) :
    decodeScalarSpec bs = none :=
  decodeScalarSpec_lead3_short h1 h3 (by rwa [getElem!_pos _ _ (by omega)])
    (by rwa [getElem!_pos _ _ (by omega)])

private theorem decodeScalarSpec_lead4_short' {bs : List UInt8}
    (h1 : 1 ≤ bs.length) (h4 : bs.length < 4)
    (hlo : lead4Min ≤ bs[0]'(by omega)) (hhi : bs[0]'(by omega) ≤ lead4Max) :
    decodeScalarSpec bs = none :=
  decodeScalarSpec_lead4_short h1 h4 (by rwa [getElem!_pos _ _ (by omega)])
    (by rwa [getElem!_pos _ _ (by omega)])

private theorem nextScalar_err_branch {d : Slice UInt8} {w : Window 0 d.len}
    (hnone : decodeScalarSpec (Window.rest d w) = none) :
    (∀ cp, (err () : Result Unit UInt32) = ok cp →
        decodeScalarSpec (Window.rest d w) = some (cp, Window.rest d w.start)) ∧
      ((err () : Result Unit UInt32) = err () →
        decodeScalarSpec (Window.rest d w) = none ∧ w.start.lo = w.lo ∧ w.start.hi = w.hi) :=
  ⟨(fun _ h => by cases h), fun _ => ⟨hnone, Window.start_lo w, Window.start_hi w⟩⟩

private theorem nextScalar_ok_branch {d : Slice UInt8} {w : Window 0 d.len}
    {w' : Window w.lo w.hi} {cp : UInt32} {k : Nat}
    (hadv : w'.lo = w.start.lo + k ∧ w'.hi = w.start.hi)
    (hdec : decodeScalarSpec (Window.rest d w) = some (cp, (Window.rest d w).drop k)) :
    (∀ c, (ok cp : Result Unit UInt32) = ok c →
        decodeScalarSpec (Window.rest d w) = some (c, Window.rest d w')) ∧
      ((ok cp : Result Unit UInt32) = err () →
        decodeScalarSpec (Window.rest d w) = none ∧ w'.lo = w.lo ∧ w'.hi = w.hi) := by
  constructor
  · intro c hc; injection hc with hc; subst hc
    rw [reader_rest_advance hadv]; exact hdec
  · intro h; cases h

private theorem cont_false_of_post {b : UInt8} {r : Bool}
    (hp : checkCont.Post b r) (hb : (!r) = true) : isContByte b = false := by
  simp only [checkCont.Post, UInt8.ofNat_toNat] at hp; rw [← hp]; exact eq_false_of_bang hb

private theorem cont_true_of_post {b : UInt8} {r : Bool}
    (hp : checkCont.Post b r) (hb : ¬(!r) = true) : isContByte b = true := by
  simp only [checkCont.Post, UInt8.ofNat_toNat] at hp; rw [← hp]; exact eq_true_of_not_bang hb

private theorem lead3_false_of_post {b0 b1 : UInt8} {r : Bool}
    (hp : checkLead3Second.Post b0 b1 r) (hb : (!r) = true) : validLead3Second b0 b1 = false := by
  simp only [checkLead3Second.Post, UInt8.ofNat_toNat] at hp; rw [← hp]; exact eq_false_of_bang hb

private theorem lead3_true_of_post {b0 b1 : UInt8} {r : Bool}
    (hp : checkLead3Second.Post b0 b1 r) (hb : ¬(!r) = true) : validLead3Second b0 b1 = true := by
  simp only [checkLead3Second.Post, UInt8.ofNat_toNat] at hp; rw [← hp]; exact eq_true_of_not_bang hb

private theorem lead4_false_of_post {b0 b1 : UInt8} {r : Bool}
    (hp : checkLead4Second.Post b0 b1 r) (hb : (!r) = true) : validLead4Second b0 b1 = false := by
  simp only [checkLead4Second.Post, UInt8.ofNat_toNat] at hp; rw [← hp]; exact eq_false_of_bang hb

private theorem lead4_true_of_post {b0 b1 : UInt8} {r : Bool}
    (hp : checkLead4Second.Post b0 b1 r) (hb : ¬(!r) = true) : validLead4Second b0 b1 = true := by
  simp only [checkLead4Second.Post, UInt8.ofNat_toNat] at hp; rw [← hp]; exact eq_true_of_not_bang hb

private theorem le_lead2Min_of_not_lt {b : UInt8} (h : ¬ b < lead2Min) : lead2Min ≤ b := by
  simp only [UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt, lead2Min_toNat] at h ⊢; omega

private theorem le_lead3Min_of_not_le {b : UInt8} (h : ¬ b ≤ lead2Max) : lead3Min ≤ b := by
  simp only [UInt8.le_iff_toNat_le, lead2Max_toNat, lead3Min_toNat] at h ⊢; omega

private theorem le_lead4Min_of_not_le {b : UInt8} (h : ¬ b ≤ lead3Max) : lead4Min ≤ b := by
  simp only [UInt8.le_iff_toNat_le, lead3Max_toNat, lead4Min_toNat] at h ⊢; omega

-- Decode one RFC 3629 UTF-8 Unicode scalar value from `cur`, leaving `cur` unchanged on error.
public mp def nextScalar (cur : &mut Reader UInt8)
    ensures (∀ cp, result = ok cp → decodeScalarSpec cur.bytes = some (cp, cur'.bytes)) ∧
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
    return ok (((b0 &&& lead3Mask).toUInt32 <<< 12) |||
      ((b1 &&& contMask).toUInt32 <<< 6) ||| (b2 &&& contMask).toUInt32)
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
    return ok (((b0 &&& lead4Mask).toUInt32 <<< 18) |||
      ((b1 &&& contMask).toUInt32 <<< 12) |||
      ((b2 &&& contMask).toUInt32 <<< 6) ||| (b3 &&& contMask).toUInt32)
  else
    return err ()

mp prove nextScalar by
  mp_vcgen
  all_goals try exact trivial
  all_goals
    try (
      fail_if_success unfold nextScalar.Post
      have _hlo := Window.start_lo cur
      have _hhi := Window.start_hi cur
      have _hin := cur.inside
      have _hbd := cur_data.bounded
      first
        | grind [Scalar.toNat_usize, Scalar.bound_usize, sizeMax_eq]
        | (exfalso; grind [Scalar.toNat_usize, Scalar.bound_usize, sizeMax_eq]))
  case post.then =>
    have := cur.inside
    exact nextScalar_err_branch (by
      have hempty := Window.rest_empty cur_data cur (by simp only [Window.start_lo, Window.start_hi, beq_iff_eq] at *; omega)
      simp [hempty, decodeScalarSpec])
  case post.else.then =>
    have := Window.rest_length_of_slice cur_data cur; have := cur.inside
    have hpos : 1 ≤ (Window.rest cur_data cur).length := by simp only [Window.start_lo, Window.start_hi, beq_iff_eq] at *; omega
    have h0 := reader_vec_eq cur_data cur 0 (by omega) (by simp only [Window.start_lo] at *; omega)
    exact nextScalar_ok_branch (by assumption) (by rw [decodeScalarSpec_ascii hpos (by rw [← h0]; exact of_decide_eq_true h_then), h0])
  case post.else.else.then =>
    have := Window.rest_length_of_slice cur_data cur; have := cur.inside
    have hpos : 1 ≤ (Window.rest cur_data cur).length := by simp only [Window.start_lo, Window.start_hi, beq_iff_eq] at *; omega
    have h0 := reader_vec_eq cur_data cur 0 (by omega) (by simp only [Window.start_lo] at *; omega)
    exact nextScalar_err_branch (decodeScalarSpec_invalid_lt hpos (by rw [← h0]; exact fun h => h_else_2 (decide_eq_true h)) (by rw [← h0]; exact of_decide_eq_true h_then))
  case post.else.else.else.then.then =>
    have := Window.rest_length_of_slice cur_data cur; have := cur.inside
    have hpos : 1 ≤ (Window.rest cur_data cur).length := by simp only [Window.start_lo, Window.start_hi, beq_iff_eq] at *; omega
    have hlt : (Window.rest cur_data cur).length < 2 := by have := of_decide_eq_true h_then_2; simp only [Window.start_lo, Window.start_hi] at *; omega
    have h0 := reader_vec_eq cur_data cur 0 (by omega) (by simp only [Window.start_lo] at *; omega)
    exact nextScalar_err_branch (decodeScalarSpec_lead2_short' hpos hlt (by rw [← h0]; exact le_lead2Min_of_not_lt (fun h => h_else_3 (decide_eq_true h))) (by rw [← h0]; exact of_decide_eq_true h_then))
  case post.else.else.else.then.else.then =>
    have := Window.rest_length_of_slice cur_data cur; have := cur.inside
    have h2 : 2 ≤ (Window.rest cur_data cur).length := by simp only [Window.start_lo, Window.start_hi] at *; omega
    have h0 := reader_vec_eq cur_data cur 0 (by omega) (by simp only [Window.start_lo] at *; omega)
    have h1 := reader_vec_eq cur_data cur 1 (by omega) (by simp only [Window.start_lo] at *; omega)
    exact nextScalar_err_branch (decodeScalarSpec_lead2_err h2 (by rw [← h0]; exact le_lead2Min_of_not_lt (fun h => h_else_3 (decide_eq_true h))) (by rw [← h0]; exact of_decide_eq_true h_then) (by rw [← h1]; exact cont_false_of_post h_checkCont h_then_2))
  case post.else.else.else.then.else.else =>
    have := Window.rest_length_of_slice cur_data cur; have := cur.inside
    have h2 : 2 ≤ (Window.rest cur_data cur).length := by simp only [Window.start_lo, Window.start_hi] at *; omega
    have h0 := reader_vec_eq cur_data cur 0 (by omega) (by simp only [Window.start_lo] at *; omega)
    have h1 := reader_vec_eq cur_data cur 1 (by omega) (by simp only [Window.start_lo] at *; omega)
    exact nextScalar_ok_branch (by assumption) (by rw [decodeScalarSpec_lead2_ok h2 (by rw [← h0]; exact le_lead2Min_of_not_lt (fun h => h_else_3 (decide_eq_true h))) (by rw [← h0]; exact of_decide_eq_true h_then) (by rw [← h1]; exact cont_true_of_post h_checkCont h_else_5), combine2, h0, h1])
  case post.else.else.else.else.then.then =>
    have := Window.rest_length_of_slice cur_data cur; have := cur.inside
    have hpos : 1 ≤ (Window.rest cur_data cur).length := by simp only [Window.start_lo, Window.start_hi, beq_iff_eq] at *; omega
    have hlt : (Window.rest cur_data cur).length < 3 := by have := of_decide_eq_true h_then_2; simp only [Window.start_lo, Window.start_hi] at *; omega
    have h0 := reader_vec_eq cur_data cur 0 (by omega) (by simp only [Window.start_lo] at *; omega)
    exact nextScalar_err_branch (decodeScalarSpec_lead3_short' hpos hlt (by rw [← h0]; exact le_lead3Min_of_not_le (fun h => h_else_4 (decide_eq_true h))) (by rw [← h0]; exact of_decide_eq_true h_then))
  case post.else.else.else.else.then.else.then =>
    have := Window.rest_length_of_slice cur_data cur; have := cur.inside
    have h3 : 3 ≤ (Window.rest cur_data cur).length := by simp only [Window.start_lo, Window.start_hi] at *; omega
    have h0 := reader_vec_eq cur_data cur 0 (by omega) (by simp only [Window.start_lo] at *; omega)
    have h1 := reader_vec_eq cur_data cur 1 (by omega) (by simp only [Window.start_lo] at *; omega)
    exact nextScalar_err_branch (decodeScalarSpec_lead3_err h3 (by rw [← h0]; exact le_lead3Min_of_not_le (fun h => h_else_4 (decide_eq_true h))) (by rw [← h0]; exact of_decide_eq_true h_then) (by rw [← h0, ← h1, lead3_false_of_post h_checkLead3Second h_then_2]; rfl))
  case post.else.else.else.else.then.else.else.then =>
    have := Window.rest_length_of_slice cur_data cur; have := cur.inside
    have h3 : 3 ≤ (Window.rest cur_data cur).length := by simp only [Window.start_lo, Window.start_hi] at *; omega
    have h0 := reader_vec_eq cur_data cur 0 (by omega) (by simp only [Window.start_lo] at *; omega)
    have h2 := reader_vec_eq cur_data cur 2 (by omega) (by simp only [Window.start_lo] at *; omega)
    exact nextScalar_err_branch (decodeScalarSpec_lead3_err h3 (by rw [← h0]; exact le_lead3Min_of_not_le (fun h => h_else_4 (decide_eq_true h))) (by rw [← h0]; exact of_decide_eq_true h_then) (by rw [← h2, cont_false_of_post h_checkCont h_then_2, Bool.and_false]))
  case post.else.else.else.else.then.else.else.else =>
    have := Window.rest_length_of_slice cur_data cur; have := cur.inside
    have h3 : 3 ≤ (Window.rest cur_data cur).length := by simp only [Window.start_lo, Window.start_hi] at *; omega
    have h0 := reader_vec_eq cur_data cur 0 (by omega) (by simp only [Window.start_lo] at *; omega)
    have h1 := reader_vec_eq cur_data cur 1 (by omega) (by simp only [Window.start_lo] at *; omega)
    have h2 := reader_vec_eq cur_data cur 2 (by omega) (by simp only [Window.start_lo] at *; omega)
    exact nextScalar_ok_branch (by assumption) (by rw [decodeScalarSpec_lead3_ok h3 (by rw [← h0]; exact le_lead3Min_of_not_le (fun h => h_else_4 (decide_eq_true h))) (by rw [← h0]; exact of_decide_eq_true h_then) (by rw [← h0, ← h1]; exact lead3_true_of_post h_checkLead3Second h_else_6) (by rw [← h2]; exact cont_true_of_post h_checkCont h_else_7), combine3, h0, h1, h2])
  case post.else.else.else.else.else.then.then =>
    have := Window.rest_length_of_slice cur_data cur; have := cur.inside
    have hpos : 1 ≤ (Window.rest cur_data cur).length := by simp only [Window.start_lo, Window.start_hi, beq_iff_eq] at *; omega
    have hlt : (Window.rest cur_data cur).length < 4 := by have := of_decide_eq_true h_then_2; simp only [Window.start_lo, Window.start_hi] at *; omega
    have h0 := reader_vec_eq cur_data cur 0 (by omega) (by simp only [Window.start_lo] at *; omega)
    exact nextScalar_err_branch (decodeScalarSpec_lead4_short' hpos hlt (by rw [← h0]; exact le_lead4Min_of_not_le (fun h => h_else_5 (decide_eq_true h))) (by rw [← h0]; exact of_decide_eq_true h_then))
  case post.else.else.else.else.else.then.else.then =>
    have := Window.rest_length_of_slice cur_data cur; have := cur.inside
    have h4 : 4 ≤ (Window.rest cur_data cur).length := by simp only [Window.start_lo, Window.start_hi] at *; omega
    have h0 := reader_vec_eq cur_data cur 0 (by omega) (by simp only [Window.start_lo] at *; omega)
    have h1 := reader_vec_eq cur_data cur 1 (by omega) (by simp only [Window.start_lo] at *; omega)
    exact nextScalar_err_branch (decodeScalarSpec_lead4_err h4 (by rw [← h0]; exact le_lead4Min_of_not_le (fun h => h_else_5 (decide_eq_true h))) (by rw [← h0]; exact of_decide_eq_true h_then) (by rw [← h0, ← h1, lead4_false_of_post h_checkLead4Second h_then_2]; rfl))
  case post.else.else.else.else.else.then.else.else.then =>
    have := Window.rest_length_of_slice cur_data cur; have := cur.inside
    have h4 : 4 ≤ (Window.rest cur_data cur).length := by simp only [Window.start_lo, Window.start_hi] at *; omega
    have h0 := reader_vec_eq cur_data cur 0 (by omega) (by simp only [Window.start_lo] at *; omega)
    have h2 := reader_vec_eq cur_data cur 2 (by omega) (by simp only [Window.start_lo] at *; omega)
    exact nextScalar_err_branch (decodeScalarSpec_lead4_err h4 (by rw [← h0]; exact le_lead4Min_of_not_le (fun h => h_else_5 (decide_eq_true h))) (by rw [← h0]; exact of_decide_eq_true h_then) (by rw [← h2, cont_false_of_post h_checkCont h_then_2]; simp))
  case post.else.else.else.else.else.then.else.else.else.then =>
    have := Window.rest_length_of_slice cur_data cur; have := cur.inside
    have h4 : 4 ≤ (Window.rest cur_data cur).length := by simp only [Window.start_lo, Window.start_hi] at *; omega
    have h0 := reader_vec_eq cur_data cur 0 (by omega) (by simp only [Window.start_lo] at *; omega)
    have h3 := reader_vec_eq cur_data cur 3 (by omega) (by simp only [Window.start_lo] at *; omega)
    exact nextScalar_err_branch (decodeScalarSpec_lead4_err h4 (by rw [← h0]; exact le_lead4Min_of_not_le (fun h => h_else_5 (decide_eq_true h))) (by rw [← h0]; exact of_decide_eq_true h_then) (by rw [← h3, cont_false_of_post h_checkCont_2 h_then_2, Bool.and_false]))
  case post.else.else.else.else.else.then.else.else.else.else =>
    have := Window.rest_length_of_slice cur_data cur; have := cur.inside
    have h4 : 4 ≤ (Window.rest cur_data cur).length := by simp only [Window.start_lo, Window.start_hi] at *; omega
    have h0 := reader_vec_eq cur_data cur 0 (by omega) (by simp only [Window.start_lo] at *; omega)
    have h1 := reader_vec_eq cur_data cur 1 (by omega) (by simp only [Window.start_lo] at *; omega)
    have h2 := reader_vec_eq cur_data cur 2 (by omega) (by simp only [Window.start_lo] at *; omega)
    have h3 := reader_vec_eq cur_data cur 3 (by omega) (by simp only [Window.start_lo] at *; omega)
    exact nextScalar_ok_branch (by assumption) (by rw [decodeScalarSpec_lead4_ok h4 (by rw [← h0]; exact le_lead4Min_of_not_le (fun h => h_else_5 (decide_eq_true h))) (by rw [← h0]; exact of_decide_eq_true h_then) (by rw [← h0, ← h1]; exact lead4_true_of_post h_checkLead4Second h_else_7) (by rw [← h2]; exact cont_true_of_post h_checkCont h_else_8) (by rw [← h3]; exact cont_true_of_post h_checkCont_2 h_else_9), combine4, h0, h1, h2, h3])
  case post.else.else.else.else.else.else =>
    have := Window.rest_length_of_slice cur_data cur; have := cur.inside
    have hpos : 1 ≤ (Window.rest cur_data cur).length := by simp only [Window.start_lo, Window.start_hi, beq_iff_eq] at *; omega
    have h0 := reader_vec_eq cur_data cur 0 (by omega) (by simp only [Window.start_lo] at *; omega)
    exact nextScalar_err_branch (decodeScalarSpec_invalid_gt hpos (by rw [← h0]; exact fun h => h_else_6 (decide_eq_true h)))

/-- Loop invariant for `countScalars`, relating the remaining reader bytes and counter to
`decodeAllSpec`. -/
private def CountScalarsInv (src rem : List UInt8) (count steps : Nat) (valid : Bool) : Prop :=
  count + rem.length ≤ src.length ∧
    (valid = true → rem.length = 0 ∨ rem.length + steps ≤ src.length) ∧
    (valid = true →
      (decodeAllSpec src).map List.length = (decodeAllSpec rem).map (fun cps => count + cps.length)) ∧
    (valid = false → decodeAllSpec src = none)

private theorem countScalarsInv_step_ok {src rem rem' : List UInt8} {cp : UInt32}
    {count steps : Nat}
    (hinv : CountScalarsInv src rem count steps true)
    (hpos : 0 < rem.length)
    (hdec : decodeScalarSpec rem = some (cp, rem')) :
    CountScalarsInv src rem' (count + 1) (steps + 1) true := by
  rcases hinv with ⟨hcnt, hsteps, hmap, _⟩
  have hne : rem ≠ [] := List.ne_nil_of_length_pos hpos
  have hlt := (decodeScalarSpec_length_bounds hdec).1
  refine ⟨by omega, fun _ => ?_, fun _ => ?_, fun h => by cases h⟩
  · rcases hsteps rfl with h0 | hle
    · omega
    · right; omega
  · have hstep := decodeAllSpec_step hne
    rw [hdec] at hstep
    have hm := hmap rfl
    rw [hstep] at hm
    cases hrem_dec : decodeAllSpec rem' with
    | none => simpa [hrem_dec] using hm
    | some cps =>
      simp only [hrem_dec, Option.map_some, List.length_cons] at hm ⊢
      rw [hm]; congr 1; omega

private theorem countScalarsInv_step_err {src rem : List UInt8} {count steps : Nat}
    (hinv : CountScalarsInv src rem count steps true)
    (hpos : 0 < rem.length)
    (hnone : decodeScalarSpec rem = none) :
    CountScalarsInv src rem count (steps + 1) false := by
  rcases hinv with ⟨hcnt, _, hmap, _⟩
  have hne : rem ≠ [] := List.ne_nil_of_length_pos hpos
  have hstep := decodeAllSpec_step hne
  rw [hnone] at hstep
  have hm := hmap rfl
  rw [hstep, Option.map_none] at hm
  have hsrc_none : decodeAllSpec src = none := by
    cases hd : decodeAllSpec src with
    | none => rfl
    | some _ => simp [hd] at hm
  exact ⟨hcnt, (fun h => by cases h), (fun h => by cases h), fun _ => hsrc_none⟩

-- Count the Unicode scalar values in `s`, returning `err ()` if `s` is not valid RFC 3629 UTF-8.
public mp def countScalars (s : &[UInt8])
    ensures (∀ n, result = ok n → ∃ cps, decodeAllSpec s.toList = some cps ∧ n = cps.length) ∧
      (result = err () → decodeAllSpec s.toList = none) : Result Unit usize := do
  let mut r := s.reader
  let mut count : usize := 0
  let mut valid := true
  for _ in 0...<min s.len sizeMax
      invariant pref _ =>
        CountScalarsInv s.toList (Window.rest s r') count' pref.length valid' do
    if valid then
      if r.len > 0 then
        match nextScalar (&mut r) with
        | ok _ => count := count + 1
        | err _ => valid := false
  if valid then
    return ok count
  else
    return err ()

mp prove countScalars by
  mp_vcgen
  all_goals try exact trivial
  all_goals try exact ⟨by omega, s.bounded⟩
  case loop_entry =>
    rcases ‹x.lo = 0 ∧ x.hi = s.toList.length - 0› with ⟨hlo, hhi⟩
    refine ⟨by simp [hlo, hhi], fun _ => Or.inr (by simp [hlo, hhi]),
      fun _ => by simp [hlo, hhi], fun h => by cases h⟩
  case loop_step.then =>
    have hsp := Range.split_usize hsplit
    have hge : s.toList.length ≤ pref.length := by
      have h := of_decide_eq_true h_then; simp only [hsp.1] at h; omega
    rcases hinv with ⟨hcnt, hsteps, hmap, hfalse⟩
    refine ⟨hcnt, fun hv => Or.inl (by rcases hsteps hv with h0 | hle <;> omega), hmap, hfalse⟩
  case loop_step.else.then.then =>
    have hx : x.toList = s.toList := by
      have h := ‹if _ then x.toList = _ else _›
      simp only [Nat.sub_zero, and_self, ↓reduceIte, slice_toVector_toList] at h; exact h
    rw [hx]; exact r'.inside
  case obligation.loop_step.else.then.then.ok =>
    have hb := s.bounded
    have hrlen := Window.rest_length_of_slice s r'
    have hpos : 0 < r'.hi - r'.lo := of_decide_eq_true h_then_2
    have hcnt := hinv.1
    simp only [Window.rest, Slice.len, Scalar.toNat, id_eq, Scalar.bound, sizeMax_eq] at *
    exfalso; omega
  case loop_step.else.then.then.ok =>
    have hx : x.toList = s.toList := by
      have h := ‹if _ then x.toList = _ else _›
      simp only [Nat.sub_zero, and_self, ↓reduceIte, slice_toVector_toList] at h; exact h
    have hp := h_nextScalar.1 _ (by assumption)
    simp only [Window.rest, hx] at hp
    rcases ‹_ = r'.lo ∧ _ = r'.hi› with ⟨hwr1, hwr2⟩
    rcases ‹w.lo = _ ∧ w.hi = _› with ⟨hwb1, hwb2⟩
    rw [← hwb1, ← hwb2, hwr1, hwr2] at hp
    have hinv_t : CountScalarsInv s.toList (Window.rest s r') count' pref.length true := by
      simpa [h_then] using hinv
    have hpos : 0 < (Window.rest s r').length := by
      rw [Window.rest_length_of_slice]; exact of_decide_eq_true h_then_2
    simpa [h_then, List.length_append, List.length_singleton] using
      countScalarsInv_step_ok hinv_t hpos (by simpa [Window.rest] using hp)
  case loop_step.else.then.then.err =>
    have hx : x.toList = s.toList := by
      have h := ‹if _ then x.toList = _ else _›
      simp only [Nat.sub_zero, and_self, ↓reduceIte, slice_toVector_toList] at h; exact h
    rcases h_nextScalar.2 (by assumption) with ⟨hp, hlo, hhi⟩
    simp only [Window.rest, hx] at hp
    rcases ‹_ = r'.lo ∧ _ = r'.hi› with ⟨hwr1, hwr2⟩
    rcases ‹w.lo = _ ∧ w.hi = _› with ⟨hwb1, hwb2⟩
    rw [hlo] at hwb1; rw [hhi] at hwb2
    rw [hwr1] at hwb1; rw [hwr2] at hwb2; rw [hwr1, hwr2] at hp
    have hinv_t : CountScalarsInv s.toList (Window.rest s r') count' pref.length true := by
      simpa [h_then] using hinv
    have hpos : 0 < (Window.rest s r').length := by
      rw [Window.rest_length_of_slice]; exact of_decide_eq_true h_then_2
    simpa [hwb1, hwb2, List.length_append, List.length_singleton] using
      countScalarsInv_step_err hinv_t hpos (by simpa [Window.rest] using hp)
  case loop_step.else.then.else =>
    have hle : ¬ (0 < r'.hi - r'.lo) := fun h => h_else_2 (decide_eq_true h)
    have hlen0 : (Window.rest s r').length = 0 := by rw [Window.rest_length_of_slice]; omega
    rcases hinv with ⟨hcnt, _, hmap, hfalse⟩
    exact ⟨hcnt, fun _ => Or.inl hlen0, hmap, hfalse⟩
  case loop_step.else.else =>
    have hvf : valid' = false := Bool.eq_false_iff.mpr h_else_2
    rcases hinv with ⟨hcnt, _, _, hfalse⟩
    exact ⟨hcnt, (fun h => by rw [hvf] at h; cases h), (fun h => by rw [hvf] at h; cases h), hfalse⟩
  case loop_exit.then =>
    unfold countScalars.Post
    have hb := s.bounded
    rcases hinv with ⟨_, hsteps, hmap, _⟩
    have hlen0 : (List.take (r'.hi - r'.lo) (List.drop r'.lo s.toList)).length = 0 := by
      rcases hsteps h_then with h0 | hle
      · exact h0
      · simp only [Range.toList, List.length_map, List.length_range', Scalar.toNat, id_eq,
          sizeMax_eq] at hle hb; omega
    have hempty : List.take (r'.hi - r'.lo) (List.drop r'.lo s.toList) = [] :=
      List.eq_nil_of_length_eq_zero hlen0
    have hm := hmap h_then
    rw [hempty] at hm
    simp only [decodeAllSpec, decodeAllAux, List.length_nil, Option.map_some, Nat.add_zero] at hm
    constructor
    · intro n hn; injection hn with hn; subst hn
      obtain ⟨cps, hcps, hlen⟩ := Option.map_eq_some_iff.mp hm
      exact ⟨cps, hcps, hlen.symm⟩
    · intro h; cases h
  case loop_exit.else =>
    unfold countScalars.Post
    exact ⟨(fun _ h => by cases h), fun _ => hinv.2.2.2 (Bool.eq_false_iff.mpr h_else)⟩
  all_goals
    try have := s.bounded
    try have := r'.inside
    try have := (‹Window _ _› : Window _ _).inside
    mp_split_hyps
    try simp only [Nat.add_zero, Nat.sub_zero, Scalar.toNat_usize, sizeMax_eq,
      decide_eq_true_eq, and_self, ↓reduceIte, slice_toVector_toList] at *
    first
      | (simp_all only []; done)
      | contradiction
      | (exfalso; omega)
      | omega
      | (focus (repeat' apply And.intro); all_goals omega)
      | grind [Slice.bounded, Window.inside, Scalar.toNat_usize, Scalar.bound_usize,
          sizeMax_eq, slice_toVector_toList]

-- Validate whether `s` is well-formed RFC 3629 UTF-8.
public mp def validateUtf8 (s : &[UInt8])
    ensures result = isValidUtf8Spec s.toList : Bool := do
  match countScalars s with
  | ok _ => return true
  | err _ => return false

mp prove validateUtf8 by
  mp_vcgen
  all_goals try exact trivial
  case post.countScalars_ok =>
    unfold validateUtf8.Post
    have hx : x.toList = s.toList := by
      have h := ‹if _ then x.toList = _ else _›
      rw [if_pos ⟨rfl, rfl⟩, slice_toVector_toList] at h; exact h
    obtain ⟨cps, hcps, _⟩ := h_countScalars.1 _ (by assumption)
    rw [hx] at hcps
    have hvalid := (isValidUtf8Spec_iff_decodeAllSpec s.toList).mpr (by simp [hcps])
    simp [hvalid]
  case post.countScalars_err =>
    unfold validateUtf8.Post
    have hx : x.toList = s.toList := by
      have h := ‹if _ then x.toList = _ else _›
      rw [if_pos ⟨rfl, rfl⟩, slice_toVector_toList] at h; exact h
    have hnone := h_countScalars.2 (by assumption)
    rw [hx] at hnone
    have hinv : isValidUtf8Spec s.toList = false :=
      Bool.eq_false_iff.mpr fun h => by
        have hs := (isValidUtf8Spec_iff_decodeAllSpec s.toList).mp h
        simp [hnone] at hs
    simp [hinv]
  all_goals
    try have := s.bounded
    mp_split_hyps
    try simp only [sizeMax_eq] at *
    first | contradiction | (exfalso; omega) | omega | (focus (repeat' apply And.intro); all_goals omega)

-- Check whether `cp` lies in the UTF-16 surrogate range `U+D800..U+DFFF`.
private mp def checkSurrogate (cp : UInt32)
    ensures result = (surrogateMin ≤ UInt32.ofNat cp && UInt32.ofNat cp ≤ surrogateMax) : Bool :=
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
public mp def encodeScalar (cp : UInt32) (dst : &mut [UInt8])
    ensures
      (∀ n, result = ok n →
        ∃ enc, encodeScalarSpec (UInt32.ofNat cp) = some enc ∧ n = enc.length ∧ n ≤ dst.len ∧
          dst'.toList.take n = enc) ∧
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

/-- Helper lemma proving `dst'.toList.take 1 = [b0]` after one write. -/
private theorem take_one_set0 {n : Nat} (v : Vector UInt8 n) (b0 : UInt8) (h : 1 ≤ n) :
    (v.set 0 b0 (by omega)).toList.take 1 = [b0] := by
  apply List.ext_getElem (by simp; omega)
  intro i hi _
  simp only [List.length_take, Vector.length_toList] at hi
  match i with
  | 0 => simp [Vector.toList_set]

/-- Helper lemma proving `dst'.toList.take 2 = [b0, b1]` after two writes. -/
private theorem take_two_set01 {n : Nat} (v : Vector UInt8 n) (b0 b1 : UInt8) (h : 2 ≤ n) :
    ((v.set 0 b0 (by omega)).set 1 b1 (by omega)).toList.take 2 = [b0, b1] := by
  apply List.ext_getElem (by simp; omega)
  intro i hi _
  simp only [List.length_take, Vector.length_toList] at hi
  match i with
  | 0 => simp [Vector.toList_set]
  | 1 => simp [Vector.toList_set]

/-- Helper lemma proving `dst'.toList.take 3 = [b0, b1, b2]` after three writes. -/
private theorem take_three_set012 {n : Nat} (v : Vector UInt8 n) (b0 b1 b2 : UInt8) (h : 3 ≤ n) :
    (((v.set 0 b0 (by omega)).set 1 b1 (by omega)).set 2 b2 (by omega)).toList.take 3 =
      [b0, b1, b2] := by
  apply List.ext_getElem (by simp; omega)
  intro i hi _
  simp only [List.length_take, Vector.length_toList] at hi
  match i with
  | 0 => simp [Vector.toList_set]
  | 1 => simp [Vector.toList_set]
  | 2 => simp [Vector.toList_set]

/-- Helper lemma proving `dst'.toList.take 4 = [b0, b1, b2, b3]` after four writes. -/
private theorem take_four_set0123 {n : Nat} (v : Vector UInt8 n) (b0 b1 b2 b3 : UInt8)
    (h : 4 ≤ n) :
    ((((v.set 0 b0 (by omega)).set 1 b1 (by omega)).set 2 b2 (by omega)).set 3 b3
        (by omega)).toList.take 4 = [b0, b1, b2, b3] := by
  apply List.ext_getElem (by simp; omega)
  intro i hi _
  simp only [List.length_take, Vector.length_toList] at hi
  match i with
  | 0 => simp [Vector.toList_set]
  | 1 => simp [Vector.toList_set]
  | 2 => simp [Vector.toList_set]
  | 3 => simp [Vector.toList_set]

private theorem nat_and_63_lt (n : Nat) : n &&& 63 < 256 :=
  Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

private theorem encodeScalar_err_short {cp : UInt32} {dst : Slice UInt8} (enc : List UInt8)
    (henc : encodeScalarSpec cp = some enc) (hshort : dst.toList.length < enc.length) :
    encodeScalar.Post cp dst (err ()) dst.toVector := by
  unfold encodeScalar.Post
  refine ⟨(fun _ h => by cases h), fun _ =>
    ⟨Or.inr ⟨enc, by simpa [UInt32.ofNat_toNat] using henc, by simpa [Slice.len] using hshort⟩,
     by simp [Slice.toVector]⟩⟩

private theorem encodeScalar_err_invalid {cp : UInt32} {dst : Slice UInt8}
    (hnone : encodeScalarSpec cp = none) :
    encodeScalar.Post cp dst (err ()) dst.toVector := by
  unfold encodeScalar.Post
  refine ⟨(fun _ h => by cases h), fun _ =>
    ⟨Or.inl (by simpa [UInt32.ofNat_toNat] using hnone), by simp [Slice.toVector]⟩⟩

private theorem encodeScalar_ok_branch {cp : UInt32} {dst : Slice UInt8}
    {dst' : Vector UInt8 dst.toList.length} (enc : List UInt8) {k : usize}
    (henc : encodeScalarSpec cp = some enc) (hlen : k = enc.length)
    (hfit : k ≤ dst.toList.length) (htake : dst'.toList.take k = enc) :
    encodeScalar.Post cp dst (ok k) dst' := by
  unfold encodeScalar.Post
  refine ⟨fun n hn => by
    injection hn with hn; subst hn
    exact ⟨enc, by simpa [UInt32.ofNat_toNat] using henc, hlen, by simpa [Slice.len] using hfit, htake⟩,
    fun h => by cases h⟩

mp prove encodeScalar by
  mp_vcgen
  all_goals try exact trivial
  case post.then.then =>
    simp only [decide_eq_true_eq] at *
    exact encodeScalar_err_short [cp.toUInt8] (by simp [encodeScalarSpec, h_then]) h_then_2
  case post.then.else =>
    simp only [decide_eq_true_eq] at *
    exact encodeScalar_ok_branch [cp.toUInt8] (by simp [encodeScalarSpec, h_then]) rfl
      (by omega) (take_one_set0 _ _ (by omega))
  case post.else.then.then =>
    simp only [decide_eq_true_eq] at *
    exact encodeScalar_err_short
      [lead2Tag ||| (cp >>> 6).toUInt8, contTag ||| (cp &&& contMask32).toUInt8]
      (by simp [encodeScalarSpec, h_else, h_then]) h_then_2
  case post.else.then.else =>
    simp only [decide_eq_true_eq] at *
    exact encodeScalar_ok_branch
      [lead2Tag ||| (cp >>> 6).toUInt8, contTag ||| (cp &&& contMask32).toUInt8]
      (by simp [encodeScalarSpec, h_else, h_then]) rfl
      (by omega) (take_two_set01 _ _ _ (by omega))
  case post.else.else.then =>
    simp only [decide_eq_true_eq] at *
    have hsur : (surrogateMin ≤ cp && cp ≤ surrogateMax) = true := by simp_all [checkSurrogate.Post]
    exact encodeScalar_err_invalid (by simp [encodeScalarSpec, h_else, h_else_2, hsur])
  case post.else.else.else.then.then =>
    simp only [decide_eq_true_eq] at *
    have hsur : (surrogateMin ≤ cp && cp ≤ surrogateMax) = false := by simp_all [checkSurrogate.Post]
    exact encodeScalar_err_short
      [lead3Tag ||| (cp >>> 12).toUInt8, contTag ||| ((cp >>> 6) &&& contMask32).toUInt8,
        contTag ||| (cp &&& contMask32).toUInt8]
      (by simp [encodeScalarSpec, h_else, h_else_2, hsur, h_then]) h_then_2
  case post.else.else.else.then.else =>
    simp only [decide_eq_true_eq] at *
    have hsur : (surrogateMin ≤ cp && cp ≤ surrogateMax) = false := by simp_all [checkSurrogate.Post]
    exact encodeScalar_ok_branch
      [lead3Tag ||| (cp >>> 12).toUInt8, contTag ||| ((cp >>> 6) &&& contMask32).toUInt8,
        contTag ||| (cp &&& contMask32).toUInt8]
      (by simp [encodeScalarSpec, h_else, h_else_2, hsur, h_then]) rfl
      (by omega) (take_three_set012 _ _ _ _ (by omega))
  case post.else.else.else.else.then.then =>
    simp only [decide_eq_true_eq] at *
    have hsur : (surrogateMin ≤ cp && cp ≤ surrogateMax) = false := by simp_all [checkSurrogate.Post]
    exact encodeScalar_err_short
      [lead4Tag ||| (cp >>> 18).toUInt8, contTag ||| ((cp >>> 12) &&& contMask32).toUInt8,
        contTag ||| ((cp >>> 6) &&& contMask32).toUInt8, contTag ||| (cp &&& contMask32).toUInt8]
      (by simp [encodeScalarSpec, h_else, h_else_2, hsur, h_else_4, h_then]) h_then_2
  case post.else.else.else.else.then.else =>
    simp only [decide_eq_true_eq] at *
    have hsur : (surrogateMin ≤ cp && cp ≤ surrogateMax) = false := by simp_all [checkSurrogate.Post]
    exact encodeScalar_ok_branch
      [lead4Tag ||| (cp >>> 18).toUInt8, contTag ||| ((cp >>> 12) &&& contMask32).toUInt8,
        contTag ||| ((cp >>> 6) &&& contMask32).toUInt8, contTag ||| (cp &&& contMask32).toUInt8]
      (by simp [encodeScalarSpec, h_else, h_else_2, hsur, h_else_4, h_then]) rfl
      (by omega) (take_four_set0123 _ _ _ _ _ (by omega))
  case post.else.else.else.else.else =>
    simp only [decide_eq_true_eq] at *
    have hsur : (surrogateMin ≤ cp && cp ≤ surrogateMax) = false := by simp_all [checkSurrogate.Post]
    exact encodeScalar_err_invalid
      (by simp [encodeScalarSpec, h_else, h_else_2, hsur, h_else_4, h_else_5])
  all_goals
    try have := dst.bounded
    mp_split_hyps
    try simp only [encodeScalar.Pre, checkSurrogate.Post, Scalar.toNat, sizeMax_eq,
      UInt32.ofNat_toNat, UInt32.le_iff_toNat_le, UInt32.toNat_shiftRight, UInt32.toNat_and,
      UInt32.reduceToNat, Nat.shiftRight_eq_div_pow, Nat.reduceMod, Nat.reducePow,
      contMask32_toNat, nat_and_63_lt,
      scalar1Max_toNat, scalar2Max_toNat, surrogateMin_toNat, surrogateMax_toNat,
      scalar3Max_toNat, scalarMax_toNat, decide_eq_true_eq] at *
    first | contradiction | omega | simp_all

end Millipede.Lib.Utf8

mp unit

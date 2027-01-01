module

public import Millipede.Lib.Codec
import Millipede.Lib.Proof

/-!
# Verified ASCII decimal and hexadecimal formatting and parsing

This module defines pure specifications and `WireCodec` instances for canonical unsigned 64-bit
decimal (`UInt64`), canonical signed 64-bit decimal (`Int64`), and fixed-width lowercase
hexadecimal (`UInt8`, `UInt64`, and byte sequences), together with verified executable
implementations over slices.

Every specification recurses structurally over lists or explicit fuel so kernel reduction and
`decide` evaluate it directly. Canonical decimal rejects empty input, leading zeros (`"00"`,
`"01"`), `'+'` prefixes, `"-0"`, non-digits, and values outside the target integer range, while
handling `INT64_MIN` (`-9223372036854775808`) without overflow. Lowercase hexadecimal rejects odd
lengths and any byte outside `'0'..'9'` and `'a'..'f'`.

The main pure theorems are `parseDecU64Spec_formatDecU64Spec`, `formatDecU64Spec_parseDecU64Spec`,
`parseDecU64Spec_unique`, `formatDecU64Spec_injective`, `parseDecI64Spec_formatDecI64Spec`,
`formatDecI64Spec_parseDecI64Spec`, `parseDecI64Spec_unique`, `formatDecI64Spec_injective`,
`parseHexBytesSpec_formatHexBytesSpec`, `formatHexBytesSpec_parseHexBytesSpec`,
`parseHexBytesSpec_unique`, `formatHexBytesSpec_injective`, `parseHexU64Spec_formatHexU64Spec`,
and `formatHexU64Spec_parseHexU64Spec`, together with the bundled `WireCodec` instances
`decU64DelimCodec`, `decU64Codec`, `decI64DelimCodec`, `decI64Codec`, `hexByteCodec`,
`hexU64Codec`, `hexBytesDelimCodec`, and `hexBytesCodec`. The verified executable functions are
`formatDecU64`, `parseDecU64`, `formatDecI64`, `parseDecI64`, `encodeHex`, and `decodeHex`.
-/

set_option experimental.vcgen true
set_option mp.autoProve false

namespace Millipede.Lib.Fmt

open Millipede
open Millipede.Lib
open Millipede.Lib.Codec

/-! ## ASCII and integer range constants -/

/-- ASCII digit `'0'` (`0x30`). -/
public abbrev asciiZero : UInt8 :=
  0x30

/-- ASCII digit `'9'` (`0x39`). -/
public abbrev asciiNine : UInt8 :=
  0x39

/-- ASCII minus sign `'-'` (`0x2D`). -/
public abbrev asciiMinus : UInt8 :=
  0x2D

/-- ASCII lowercase `'a'` (`0x61`). -/
public abbrev asciiLowerA : UInt8 :=
  0x61

/-- ASCII lowercase `'f'` (`0x66`). -/
public abbrev asciiLowerF : UInt8 :=
  0x66

/-- ASCII line feed `'\n'` (`0x0A`), default delimiter for line-framed decimal and hex codecs. -/
public abbrev newlineByte : UInt8 :=
  0x0A

/-- Decimal radix (`10`). -/
public abbrev decBase : UInt64 :=
  10

/-- Maximum byte length of a canonical unsigned 64-bit decimal (`18446744073709551615`). -/
public abbrev maxDecU64Len : usize :=
  20

/-- Maximum byte length of a canonical signed 64-bit decimal (`-9223372036854775808`). -/
public abbrev maxDecI64Len : usize :=
  20

/-- Quotient `(2^64 - 1) / 10`, used for overflow-free decimal accumulation. -/
public abbrev u64MaxDiv10 : UInt64 :=
  1844674407370955161

/-- Remainder `(2^64 - 1) % 10`, used for overflow-free decimal accumulation. -/
public abbrev u64MaxMod10 : UInt64 :=
  5

/-- Maximum magnitude of a non-negative `Int64` (`2^63 - 1`). -/
public abbrev i64MaxMag : UInt64 :=
  9223372036854775807

/-- Magnitude of `INT64_MIN` (`2^63`). -/
public abbrev i64MinMag : UInt64 :=
  9223372036854775808

/-- Bitmask extracting the low 4-bit nibble of a byte (`0x0F`). -/
public abbrev hexNibbleMask : UInt8 :=
  0x0F

/-- Fixed byte length of a 64-bit hexadecimal encoding (`16`). -/
public abbrev hexU64Len : Nat :=
  16

/-! ## Pure decimal specifications -/

/-- True when `b` is an ASCII decimal digit `'0'..'9'`. -/
@[expose]
public def isAsciiDigit (b : UInt8) : Bool :=
  asciiZero ≤ b && b ≤ asciiNine

/-- Convert a decimal digit `0..9` to its ASCII byte `'0'..'9'`. -/
@[expose]
public def decDigitByte (d : Nat) : UInt8 :=
  UInt8.ofNat (48 + d)

/-- Parse a single ASCII decimal digit `'0'..'9'` into its numeric value `0..9`. -/
@[expose]
public def parseDecDigitSpec (b : UInt8) : Option Nat :=
  if isAsciiDigit b then some (b.toNat - 48) else none

/-- Fuel-bounded decimal digit extractor prepending canonical big-endian digits of `n` onto `acc`.
Structurally recursive on `fuel` so kernel reduction and `decide` evaluate it directly. -/
@[expose]
public def formatDecNatAux : Nat → Nat → List UInt8 → List UInt8
  | 0, _, acc => acc
  | fuel + 1, n, acc =>
    let acc' := decDigitByte (n % 10) :: acc
    if n < 10 then acc' else formatDecNatAux fuel (n / 10) acc'

/-- Format a `UInt64` as its canonical ASCII decimal byte list (no leading zeros except `"0"`). -/
@[expose]
public def formatDecU64Spec (x : UInt64) : List UInt8 :=
  formatDecNatAux 20 x.toNat []

/-- Accumulate ASCII decimal digits into `acc`, returning `none` on any non-digit or overflow
beyond `2^64 - 1`. -/
@[expose]
public def parseDecDigitsAux (acc : Nat) : List UInt8 → Option UInt64
  | [] => some (UInt64.ofNat acc)
  | b :: rest =>
    match parseDecDigitSpec b with
    | none => none
    | some d =>
      let next := acc * 10 + d
      if next < 2 ^ 64 then parseDecDigitsAux next rest else none

/-- Parse a canonical ASCII unsigned 64-bit decimal byte list into a `UInt64`. Rejects empty input,
leading zeros (`"00"`, `"01"`), non-digits, and values strictly greater than `2^64 - 1`. -/
@[expose]
public def parseDecU64Spec : List UInt8 → Option UInt64
  | [] => none
  | [b] =>
    match parseDecDigitSpec b with
    | some d => some (UInt64.ofNat d)
    | none => none
  | b :: rest =>
    match parseDecDigitSpec b with
    | some d => if d == 0 then none else parseDecDigitsAux d rest
    | none => none

/-- Format an `Int64` as its canonical ASCII signed decimal byte list (no leading zeros, no `'+'`,
no `"-0"`, handling `INT64_MIN = -9223372036854775808` without overflow). -/
@[expose]
public def formatDecI64Spec (x : Int64) : List UInt8 :=
  if x < 0 then asciiMinus :: formatDecU64Spec (0 - x.toUInt64) else formatDecU64Spec x.toUInt64

/-- Parse a canonical ASCII signed 64-bit decimal byte list into an `Int64`. Rejects empty input,
`"-0"`, `'+'` prefixes, leading zeros, non-digits, and values outside `[-2^63, 2^63 - 1]`. -/
@[expose]
public def parseDecI64Spec : List UInt8 → Option Int64
  | [] => none
  | b :: rest =>
    if b == asciiMinus then
      match parseDecU64Spec rest with
      | none => none
      | some mag => if 0 < mag && mag ≤ i64MinMag then some (0 - mag).toInt64 else none
    else
      match parseDecU64Spec (b :: rest) with
      | none => none
      | some mag => if mag ≤ i64MaxMag then some mag.toInt64 else none

/-! ## Pure lowercase hexadecimal specifications -/

/-- Convert a 4-bit nibble `0..15` to its lowercase ASCII hex digit `'0'..'9'` or `'a'..'f'`. -/
@[expose]
public def hexNibbleByte (n : UInt8) : UInt8 :=
  if n < 10 then UInt8.ofNat (48 + n.toNat) else UInt8.ofNat (87 + n.toNat)

/-- True when `b` is a lowercase ASCII hexadecimal digit (`'0'..'9'` or `'a'..'f'`). -/
@[expose]
public def isLowerHexDigit (b : UInt8) : Bool :=
  (asciiZero ≤ b && b ≤ asciiNine) || (asciiLowerA ≤ b && b ≤ asciiLowerF)

/-- Parse a single lowercase ASCII hexadecimal digit (`'0'..'9'` or `'a'..'f'`) into `0..15`. -/
@[expose]
public def parseHexNibbleSpec (b : UInt8) : Option UInt8 :=
  if asciiZero ≤ b && b ≤ asciiNine then some (b - asciiZero)
  else if asciiLowerA ≤ b && b ≤ asciiLowerF then some (b - asciiLowerA + 10) else none

/-- Format a single byte as two lowercase ASCII hexadecimal digits (high nibble first). -/
@[expose]
public def formatHexByteSpec (b : UInt8) : List UInt8 :=
  [hexNibbleByte (b >>> 4), hexNibbleByte (b &&& hexNibbleMask)]

/-- Parse two lowercase ASCII hexadecimal digits into one byte. -/
@[expose]
public def parseHexByteSpec (hi lo : UInt8) : Option UInt8 :=
  match parseHexNibbleSpec hi, parseHexNibbleSpec lo with
  | some h, some l => some ((h <<< 4) ||| l)
  | _, _ => none

/-- Format a byte list as a lowercase ASCII hexadecimal byte list of length `2 * bs.length`. -/
@[expose]
public def formatHexBytesSpec : List UInt8 → List UInt8
  | [] => []
  | b :: rest => formatHexByteSpec b ++ formatHexBytesSpec rest

/-- Parse an even-length lowercase ASCII hexadecimal byte list into its decoded bytes. -/
@[expose]
public def parseHexBytesSpec : List UInt8 → Option (List UInt8)
  | [] => some []
  | [_] => none
  | hi :: lo :: rest =>
    match parseHexByteSpec hi lo, parseHexBytesSpec rest with
    | some b, some tail => some (b :: tail)
    | _, _ => none

/-- Format a `UInt64` as 16 fixed-width lowercase big-endian ASCII hexadecimal digits. -/
@[expose]
public def formatHexU64Spec (x : UInt64) : List UInt8 :=
  formatHexBytesSpec (encodeBE 8 x.toNat)

/-- Parse 16 fixed-width lowercase big-endian ASCII hexadecimal digits into a `UInt64`. -/
@[expose]
public def parseHexU64Spec (bs : List UInt8) : Option UInt64 :=
  if bs.length == hexU64Len then
    match parseHexBytesSpec bs with
    | some bytes => some (UInt64.ofNat (decodeBE bytes))
    | none => none
  else none

/-! ## Constant reduction helpers -/

@[local simp]
private theorem asciiZero_toNat : asciiZero.toNat = 48 :=
  rfl

@[local simp]
private theorem asciiNine_toNat : asciiNine.toNat = 57 :=
  rfl

@[local simp]
private theorem asciiMinus_toNat : asciiMinus.toNat = 45 :=
  rfl

@[local simp]
private theorem asciiLowerA_toNat : asciiLowerA.toNat = 97 :=
  rfl

@[local simp]
private theorem asciiLowerF_toNat : asciiLowerF.toNat = 102 :=
  rfl

@[local simp]
private theorem decBase_toNat : decBase.toNat = 10 :=
  rfl

@[local simp]
private theorem u64MaxDiv10_toNat : u64MaxDiv10.toNat = 1844674407370955161 :=
  rfl

@[local simp]
private theorem u64MaxMod10_toNat : u64MaxMod10.toNat = 5 :=
  rfl

@[local simp]
private theorem i64MaxMag_toNat : i64MaxMag.toNat = 9223372036854775807 :=
  rfl

@[local simp]
private theorem i64MinMag_toNat : i64MinMag.toNat = 9223372036854775808 :=
  rfl

@[local simp]
private theorem hexNibbleMask_toNat : hexNibbleMask.toNat = 15 :=
  rfl

/-! ## Pure decimal theorems -/

private theorem decDigitByte_toNat {d : Nat} (hd : d < 10) : (decDigitByte d).toNat = 48 + d := by
  simp [decDigitByte, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega : 48 + d < 256)]

private theorem isAsciiDigit_decDigitByte {d : Nat} (hd : d < 10) :
    isAsciiDigit (decDigitByte d) = true := by
  simp only [isAsciiDigit, Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le,
    decDigitByte_toNat hd, asciiZero_toNat, asciiNine_toNat]
  omega

private theorem parseDecDigitSpec_decDigitByte {d : Nat} (hd : d < 10) :
    parseDecDigitSpec (decDigitByte d) = some d := by
  simp [parseDecDigitSpec, isAsciiDigit_decDigitByte hd, decDigitByte_toNat hd]

private theorem decDigitByte_of_parseDecDigitSpec {b : UInt8} {d : Nat}
    (h : parseDecDigitSpec b = some d) : d < 10 ∧ decDigitByte d = b := by
  unfold parseDecDigitSpec isAsciiDigit at h
  split at h
  · rename_i hd
    injection h with h
    subst h
    simp only [Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le, asciiZero_toNat,
      asciiNine_toNat] at hd
    refine ⟨by omega, UInt8.toNat_inj.mp ?_⟩
    rw [decDigitByte_toNat (by omega)]
    omega
  · cases h

private theorem formatDecNatAux_acc (fuel n : Nat) (acc : List UInt8) :
    formatDecNatAux fuel n acc = formatDecNatAux fuel n [] ++ acc := by
  induction fuel generalizing n acc with
  | zero => rfl
  | succ fuel ih =>
    simp only [formatDecNatAux]
    split
    · rfl
    · rw [ih (n / 10) (decDigitByte (n % 10) :: acc), ih (n / 10) [decDigitByte (n % 10)],
        List.append_assoc]
      rfl

private theorem formatDecNatAux_step (fuel n : Nat) (hge : 10 ≤ n) :
    formatDecNatAux (fuel + 1) n [] =
      formatDecNatAux fuel (n / 10) [] ++ [decDigitByte (n % 10)] := by
  have hnot : ¬(n < 10) := by omega
  simp only [formatDecNatAux, hnot, ↓reduceIte]
  exact formatDecNatAux_acc fuel (n / 10) [decDigitByte (n % 10)]

private theorem formatDecNatAux_fuel_eq (f1 f2 n : Nat) (hf1 : 1 ≤ f1 ∧ n < 10 ^ f1)
    (hf2 : 1 ≤ f2 ∧ n < 10 ^ f2) : formatDecNatAux f1 n [] = formatDecNatAux f2 n [] := by
  induction f1 generalizing f2 n with
  | zero => omega
  | succ f1 ih =>
    cases f2 with
    | zero => omega
    | succ f2 =>
      by_cases hlt : n < 10
      · simp [formatDecNatAux, hlt]
      · have hge : 10 ≤ n := by omega
        rw [formatDecNatAux_step f1 n hge, formatDecNatAux_step f2 n hge]
        congr 1
        have hp1 : 10 ^ (f1 + 1) = 10 ^ f1 * 10 := Nat.pow_succ 10 f1
        have hp2 : 10 ^ (f2 + 1) = 10 ^ f2 * 10 := Nat.pow_succ 10 f2
        cases f1 with
        | zero =>
          simp at hp1
          omega
        | succ f1' =>
          cases f2 with
          | zero =>
            simp at hp2
            omega
          | succ f2' => exact ih (f2' + 1) (n / 10) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩

private theorem formatDecNatAux_step20 {n : Nat} (hge : 10 ≤ n) (hlt : n < 10 ^ 20) :
    formatDecNatAux 20 n [] = formatDecNatAux 20 (n / 10) [] ++ [decDigitByte (n % 10)] := by
  rw [formatDecNatAux_step 19 n hge]
  congr 1
  have hp20 : 10 ^ 20 = 10 ^ 19 * 10 := Nat.pow_succ 10 19
  exact formatDecNatAux_fuel_eq 19 20 (n / 10) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩

private theorem formatDecNatAux_len_bounds (fuel n : Nat) (hf : 1 ≤ fuel) (h : n < 10 ^ fuel) :
    1 ≤ (formatDecNatAux fuel n []).length ∧ (formatDecNatAux fuel n []).length ≤ fuel := by
  induction fuel generalizing n with
  | zero => omega
  | succ fuel ih =>
    by_cases hlt : n < 10
    · simp [formatDecNatAux, hlt]
    · have hge : 10 ≤ n := by omega
      rw [formatDecNatAux_step fuel n hge, List.length_append, List.length_singleton]
      have hp : 10 ^ (fuel + 1) = 10 ^ fuel * 10 := Nat.pow_succ 10 fuel
      cases fuel with
      | zero =>
        simp at hp
        omega
      | succ f' =>
        have hrec := ih (n / 10) (by omega) (by omega)
        omega

private theorem formatDecNatAux_all_digits (fuel n : Nat) (acc : List UInt8)
    (hacc : acc.all isAsciiDigit = true) :
    (formatDecNatAux fuel n acc).all isAsciiDigit = true := by
  induction fuel generalizing n acc with
  | zero => exact hacc
  | succ fuel ih =>
    simp only [formatDecNatAux]
    have hacc' : (decDigitByte (n % 10) :: acc).all isAsciiDigit = true := by
      simp [isAsciiDigit_decDigitByte (Nat.mod_lt n (by omega)), hacc]
    split
    · exact hacc'
    · exact ih (n / 10) _ hacc'

private theorem formatDecNatAux_head_nonzero (fuel n : Nat) (hpos : 0 < n) (hlt : n < 10 ^ fuel) :
    ∃ b rest, formatDecNatAux fuel n [] = b :: rest ∧ b ≠ asciiZero := by
  induction fuel generalizing n with
  | zero =>
    simp at hlt
    omega
  | succ fuel ih =>
    by_cases h10 : n < 10
    · refine ⟨decDigitByte n, [], ?_, ?_⟩
      · simp [formatDecNatAux, h10, Nat.mod_eq_of_lt h10]
      · intro heq
        have hnat := congrArg UInt8.toNat heq
        rw [decDigitByte_toNat h10, asciiZero_toNat] at hnat
        omega
    · have hge : 10 ≤ n := by omega
      rw [formatDecNatAux_step fuel n hge]
      have hp : 10 ^ (fuel + 1) = 10 ^ fuel * 10 := Nat.pow_succ 10 fuel
      obtain ⟨b, rest, hres⟩ := ih (n / 10) (by omega) (by omega)
      exact ⟨b, rest ++ [decDigitByte (n % 10)], by simp [hres.1], hres.2⟩

/-- Every canonical unsigned 64-bit decimal has length between 1 and 20 bytes. -/
public theorem formatDecU64Spec_length_bounds (x : UInt64) :
    1 ≤ (formatDecU64Spec x).length ∧ (formatDecU64Spec x).length ≤ 20 := by
  have hx : x.toNat < 10 ^ 20 := Nat.lt_trans x.toNat_lt (by decide)
  exact formatDecNatAux_len_bounds 20 x.toNat (by omega) hx

/-- Values up to `i64MinMag` (`2^63`) format to at most 19 decimal digits. -/
public theorem formatDecU64Spec_length_le_19 {x : UInt64} (hx : x ≤ i64MinMag) :
    (formatDecU64Spec x).length ≤ 19 := by
  have hnat : x.toNat < 10 ^ 19 := by
    have := UInt64.le_iff_toNat_le.mp hx
    simp only [i64MinMag_toNat] at this
    omega
  have heq : formatDecU64Spec x = formatDecNatAux 19 x.toNat [] :=
    formatDecNatAux_fuel_eq 20 19 x.toNat ⟨by omega, Nat.lt_trans hnat (by decide)⟩ ⟨by omega, hnat⟩
  rw [heq]
  exact (formatDecNatAux_len_bounds 19 x.toNat (by omega) hnat).2

/-- Every byte produced by `formatDecU64Spec` is an ASCII decimal digit `'0'..'9'`. -/
public theorem formatDecU64Spec_all_digits (x : UInt64) :
    (formatDecU64Spec x).all isAsciiDigit = true :=
  formatDecNatAux_all_digits 20 x.toNat [] rfl

private theorem parseDecDigitsAux_append_singleton (acc : Nat) (bs : List UInt8) (b : UInt8)
    (hacc : acc < 2 ^ 64) :
    parseDecDigitsAux acc (bs ++ [b]) =
      match parseDecDigitsAux acc bs with
      | none => none
      | some u =>
        match parseDecDigitSpec b with
        | none => none
        | some d =>
          let next := u.toNat * 10 + d
          if next < 2 ^ 64 then some (UInt64.ofNat next) else none := by
  induction bs generalizing acc with
  | nil =>
    simp only [List.nil_append, parseDecDigitsAux]
    have hu : (UInt64.ofNat acc).toNat = acc := UInt64.toNat_ofNat_of_lt' hacc
    cases hb : parseDecDigitSpec b with
    | none => rfl
    | some d =>
      dsimp only
      rw [hu]
  | cons c rest ih =>
    simp only [List.cons_append, parseDecDigitsAux]
    cases hc : parseDecDigitSpec c with
    | none => rfl
    | some d =>
      dsimp only
      split
      · rename_i hlt
        exact ih (acc * 10 + d) hlt
      · rfl

private theorem parseDecU64Spec_append_digit {b0 : UInt8} {rest0 : List UInt8} {n : Nat}
    (hne : b0 ≠ asciiZero) (h64 : n < 2 ^ 64)
    (hrec : parseDecU64Spec (b0 :: rest0) = some (UInt64.ofNat (n / 10))) :
    parseDecU64Spec ((b0 :: rest0) ++ [decDigitByte (n % 10)]) = some (UInt64.ofNat n) := by
  have hq64 : n / 10 < 2 ^ 64 := by omega
  cases rest0 with
  | nil =>
    simp only [parseDecU64Spec] at hrec
    cases hd0 : parseDecDigitSpec b0 with
    | none => simp [hd0] at hrec
    | some d0 =>
      simp only [hd0, Option.some.injEq] at hrec
      have ⟨hd0lt, hb0eq⟩ := decDigitByte_of_parseDecDigitSpec hd0
      have hd0ne : d0 ≠ 0 := by
        intro hz
        subst hz
        exact hne hb0eq.symm
      have hq : d0 = n / 10 := by
        have hnat := congrArg UInt64.toNat hrec
        have hd064 : d0 < 2 ^ 64 := by omega
        rw [UInt64.toNat_ofNat_of_lt' hd064, UInt64.toNat_ofNat_of_lt' hq64] at hnat
        exact hnat
      have hd0b : (d0 == 0) = false := beq_false_of_ne hd0ne
      simp only [List.singleton_append, parseDecU64Spec, hd0, hd0b, Bool.false_eq_true, ↓reduceIte,
        parseDecDigitsAux, parseDecDigitSpec_decDigitByte (Nat.mod_lt n (by omega))]
      have hrecomb : d0 * 10 + n % 10 = n := by omega
      simp [hrecomb, h64]
  | cons b1 rest1 =>
    simp only [parseDecU64Spec] at hrec
    cases hd0 : parseDecDigitSpec b0 with
    | none => simp [hd0] at hrec
    | some d0 =>
      simp only [hd0] at hrec
      split at hrec
      · cases hrec
      · rename_i hd0ne
        have ⟨hd0lt, _⟩ := decDigitByte_of_parseDecDigitSpec hd0
        simp only [List.cons_append, parseDecU64Spec, hd0, hd0ne]
        rw [show b1 :: (rest1 ++ [decDigitByte (n % 10)]) = (b1 :: rest1) ++ [decDigitByte (n % 10)]
            from rfl,
          parseDecDigitsAux_append_singleton d0 (b1 :: rest1) _ (by omega), hrec]
        simp only [parseDecDigitSpec_decDigitByte (Nat.mod_lt n (by omega)),
          UInt64.toNat_ofNat_of_lt' hq64]
        have hrecomb : n / 10 * 10 + n % 10 = n := by omega
        simp [hrecomb, h64]

private theorem parseDecU64Spec_formatDecNatAux (fuel n : Nat) (h1 : 1 ≤ fuel) (h10 : n < 10 ^ fuel)
    (h64 : n < 2 ^ 64) : parseDecU64Spec (formatDecNatAux fuel n []) = some (UInt64.ofNat n) := by
  induction fuel generalizing n with
  | zero => omega
  | succ fuel ih =>
    by_cases hlt : n < 10
    · simp only [formatDecNatAux, hlt, ↓reduceIte, Nat.mod_eq_of_lt hlt, parseDecU64Spec,
        parseDecDigitSpec_decDigitByte hlt]
    · have hge : 10 ≤ n := by omega
      have hpos : 0 < n / 10 := by omega
      have hp : 10 ^ (fuel + 1) = 10 ^ fuel * 10 := Nat.pow_succ 10 fuel
      cases fuel with
      | zero =>
        simp at hp
        omega
      | succ f' =>
        have hrec := ih (n / 10) (by omega) (by omega) (by omega)
        obtain ⟨b0, rest0, h0⟩ := formatDecNatAux_head_nonzero (f' + 1) (n / 10) hpos (by omega)
        rw [formatDecNatAux_step (f' + 1) n hge, h0.1]
        rw [h0.1] at hrec
        exact parseDecU64Spec_append_digit h0.2 h64 hrec

/-- Round-trip: parsing the canonical decimal encoding of `x` recovers `x`. -/
public theorem parseDecU64Spec_formatDecU64Spec (x : UInt64) :
    parseDecU64Spec (formatDecU64Spec x) = some x := by
  have hx10 : x.toNat < 10 ^ 20 := Nat.lt_trans x.toNat_lt (by decide)
  simpa [formatDecU64Spec, UInt64.ofNat_toNat] using
    parseDecU64Spec_formatDecNatAux 20 x.toNat (by omega) hx10 x.toNat_lt

private theorem formatDecNatAux_parseDecDigitsAux {x : UInt64} (acc : Nat) (bs : List UInt8)
    (hacc : 0 < acc ∧ acc < 2 ^ 64) (h : parseDecDigitsAux acc bs = some x) :
    formatDecNatAux 20 x.toNat [] = formatDecNatAux 20 acc [] ++ bs := by
  induction bs generalizing acc with
  | nil =>
    simp only [parseDecDigitsAux, Option.some.injEq] at h
    subst h
    simp [UInt64.toNat_ofNat_of_lt' hacc.2]
  | cons b rest ih =>
    simp only [parseDecDigitsAux] at h
    cases hd : parseDecDigitSpec b with
    | none => simp [hd] at h
    | some d =>
      simp only [hd] at h
      split at h
      · rename_i hlt
        have ⟨hdlt, hbeq⟩ := decDigitByte_of_parseDecDigitSpec hd
        have hih := ih (acc * 10 + d) ⟨by omega, hlt⟩ h
        have h10 : acc * 10 + d < 10 ^ 20 := Nat.lt_trans hlt (by decide)
        have hstep := formatDecNatAux_step20 (by omega : 10 ≤ acc * 10 + d) h10
        have hdiv : (acc * 10 + d) / 10 = acc := by omega
        have hmod : (acc * 10 + d) % 10 = d := by omega
        rw [hdiv, hmod, hbeq] at hstep
        rw [hih, hstep, List.append_assoc]
        rfl
      · cases h

/-- Canonicality and non-malleability: every byte sequence accepted by `parseDecU64Spec` equals
the canonical decimal encoding of the parsed `UInt64`. -/
public theorem formatDecU64Spec_parseDecU64Spec {bs : List UInt8} {x : UInt64}
    (h : parseDecU64Spec bs = some x) : formatDecU64Spec x = bs := by
  cases bs with
  | nil => simp [parseDecU64Spec] at h
  | cons b rest =>
    cases rest with
    | nil =>
      simp only [parseDecU64Spec] at h
      cases hd : parseDecDigitSpec b with
      | none => simp [hd] at h
      | some d =>
        simp only [hd, Option.some.injEq] at h
        subst h
        have ⟨hdlt, hbeq⟩ := decDigitByte_of_parseDecDigitSpec hd
        have hd64 : d < 2 ^ 64 := by omega
        have hnat : (UInt64.ofNat d).toNat = d := UInt64.toNat_ofNat_of_lt' hd64
        simp [formatDecU64Spec, formatDecNatAux, hnat, hdlt, Nat.mod_eq_of_lt hdlt, hbeq]
    | cons b1 rest1 =>
      simp only [parseDecU64Spec] at h
      cases hd : parseDecDigitSpec b with
      | none => simp [hd] at h
      | some d =>
        simp only [hd] at h
        split at h
        · cases h
        · rename_i hdne
          have ⟨hdlt, hbeq⟩ := decDigitByte_of_parseDecDigitSpec hd
          have hpos : 0 < d := by
            have : d ≠ 0 := fun hz => hdne (beq_iff_eq.mpr hz)
            omega
          have heq := formatDecNatAux_parseDecDigitsAux d (b1 :: rest1) ⟨hpos, by omega⟩ h
          have hfmtD : formatDecNatAux 20 d [] = [b] := by
            simp [formatDecNatAux, hdlt, Nat.mod_eq_of_lt hdlt, hbeq]
          simpa [formatDecU64Spec, hfmtD] using heq

/-- Uniqueness: two byte lists that parse to the same `UInt64` are identical. -/
public theorem parseDecU64Spec_unique {b₁ b₂ : List UInt8} {x : UInt64}
    (h₁ : parseDecU64Spec b₁ = some x) (h₂ : parseDecU64Spec b₂ = some x) : b₁ = b₂ := by
  rw [← formatDecU64Spec_parseDecU64Spec h₁, ← formatDecU64Spec_parseDecU64Spec h₂]

/-- Injectivity of canonical unsigned decimal formatting. -/
public theorem formatDecU64Spec_injective : Function.Injective formatDecU64Spec := by
  intro a b h
  have h1 := parseDecU64Spec_formatDecU64Spec a
  have h2 := parseDecU64Spec_formatDecU64Spec b
  rw [h, h2] at h1
  exact Option.some.inj h1.symm

/-! ## Pure signed decimal theorems -/

private theorem i64_toInt_eq_toBitVec (x : Int64) : x.toInt = x.toBitVec.toInt :=
  rfl

private theorem i64_toInt_eq (x : Int64) :
    x.toInt =
      if 2 ^ 63 ≤ x.toUInt64.toNat then (x.toUInt64.toNat : Int) - 2 ^ 64
      else (x.toUInt64.toNat : Int) := by
  change x.toBitVec.toInt = _
  rw [BitVec.toInt_eq_msb_cond, BitVec.msb_eq_decide]
  simp only [decide_eq_true_eq]
  rfl

private theorem i64_toUInt64_neg_bounds {x : Int64} (hx : x < 0) :
    0 < (0 - x.toUInt64) ∧ (0 - x.toUInt64) ≤ i64MinMag := by
  have hlt : x.toInt < 0 := Int64.lt_iff_toInt_lt.mp hx
  have hi := i64_toInt_eq x
  have hlt2 : x.toUInt64.toNat < 2 ^ 64 := x.toUInt64.toNat_lt
  have hneg : 2 ^ 63 ≤ x.toUInt64.toNat := by split at hi <;> omega
  have hsub : (0 - x.toUInt64).toNat = 2 ^ 64 - x.toUInt64.toNat := by
    rw [UInt64.toNat_sub]
    simp only [UInt64.toNat_zero, Nat.add_zero]
    exact Nat.mod_eq_of_lt (by omega)
  constructor
  · rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_zero, hsub]
    omega
  · rw [UInt64.le_iff_toNat_le, hsub, i64MinMag_toNat]
    omega

private theorem i64_toUInt64_nonneg_bounds {x : Int64} (hx : ¬(x < 0)) :
    x.toUInt64 ≤ i64MaxMag := by
  have hge : 0 ≤ x.toInt := by
    have := mt Int64.lt_iff_toInt_lt.mpr hx
    simp only [Int64.toInt_zero] at this
    omega
  have hi := i64_toInt_eq x
  have hlt2 : x.toUInt64.toNat < 2 ^ 64 := x.toUInt64.toNat_lt
  have hlt : x.toUInt64.toNat < 2 ^ 63 := by split at hi <;> omega
  rw [UInt64.le_iff_toNat_le, i64MaxMag_toNat]
  omega

private theorem i64_of_neg_mag_lt_zero {mag : UInt64} (hpos : 0 < mag) (hle : mag ≤ i64MinMag) :
    (0 - mag).toInt64 < 0 := by
  have hp : 0 < mag.toNat := by simpa [UInt64.lt_iff_toNat_lt] using hpos
  have hl : mag.toNat ≤ 2 ^ 63 := by simpa [UInt64.le_iff_toNat_le] using hle
  have hsub : (0 - mag).toNat = 2 ^ 64 - mag.toNat := by
    rw [UInt64.toNat_sub]
    simp only [UInt64.toNat_zero, Nat.add_zero]
    exact Nat.mod_eq_of_lt (by omega)
  have hi := i64_toInt_eq (0 - mag).toInt64
  have htu : (0 - mag).toInt64.toUInt64.toNat = 2 ^ 64 - mag.toNat := hsub
  rw [htu] at hi
  rw [Int64.lt_iff_toInt_lt, Int64.toInt_zero, hi]
  split <;> omega

private theorem i64_of_nonneg_mag_ge_zero {mag : UInt64} (hle : mag ≤ i64MaxMag) :
    ¬(mag.toInt64 < 0) := by
  have hl : mag.toNat < 2 ^ 63 := by
    have := UInt64.le_iff_toNat_le.mp hle
    simp only [i64MaxMag_toNat] at this
    omega
  have hi := i64_toInt_eq mag.toInt64
  have htu : mag.toInt64.toUInt64.toNat = mag.toNat := rfl
  rw [htu] at hi
  rw [Int64.lt_iff_toInt_lt, Int64.toInt_zero, hi]
  split <;> omega

private theorem u64_sub_sub_zero (u : UInt64) : (0 : UInt64) - (0 - u) = u := by
  apply UInt64.toNat_inj.mp
  by_cases hu : u.toNat = 0
  · have h0 : u = 0 := UInt64.toNat_inj.mp hu
    subst h0
    rfl
  · have hlt := u.toNat_lt
    have h1 : (0 - u).toNat = 2 ^ 64 - u.toNat := by
      rw [UInt64.toNat_sub]
      simp only [UInt64.toNat_zero, Nat.add_zero]
      exact Nat.mod_eq_of_lt (by omega)
    rw [UInt64.toNat_sub, UInt64.toNat_zero, Nat.add_zero, h1,
      show 2 ^ 64 - (2 ^ 64 - u.toNat) = u.toNat by omega]
    exact Nat.mod_eq_of_lt (by omega)

private theorem i64_toUInt64_toInt64 (x : Int64) : x.toUInt64.toInt64 = x :=
  Int64.toBitVec_inj.mp rfl

private theorem u64_toInt64_toUInt64 (u : UInt64) : u.toInt64.toUInt64 = u :=
  UInt64.toBitVec_inj.mp rfl

private theorem formatDecU64Spec_head_ne_minus (u : UInt64) :
    ∃ b rest, formatDecU64Spec u = b :: rest ∧ b ≠ asciiMinus := by
  have hall := formatDecU64Spec_all_digits u
  have hlen := (formatDecU64Spec_length_bounds u).1
  cases h : formatDecU64Spec u with
  | nil => simp [h] at hlen
  | cons b rest =>
    rw [h] at hall
    simp only [List.all_cons, Bool.and_eq_true, isAsciiDigit, decide_eq_true_eq,
      UInt8.le_iff_toNat_le, asciiZero_toNat, asciiNine_toNat] at hall
    refine ⟨b, rest, rfl, fun heq => ?_⟩
    have := congrArg UInt8.toNat heq
    rw [asciiMinus_toNat] at this
    omega

/-- Every canonical signed 64-bit decimal has length between 1 and 20 bytes. -/
public theorem formatDecI64Spec_length_bounds (x : Int64) :
    1 ≤ (formatDecI64Spec x).length ∧ (formatDecI64Spec x).length ≤ 20 := by
  unfold formatDecI64Spec
  split
  · rename_i hneg
    have hle := formatDecU64Spec_length_le_19 (i64_toUInt64_neg_bounds hneg).2
    simp only [List.length_cons]
    omega
  · rename_i hnn
    have h1 := (formatDecU64Spec_length_bounds x.toUInt64).1
    have hle1 : x.toUInt64 ≤ i64MinMag := by
      rw [UInt64.le_iff_toNat_le, i64MinMag_toNat]
      have := UInt64.le_iff_toNat_le.mp (i64_toUInt64_nonneg_bounds hnn)
      simp only [i64MaxMag_toNat] at this
      omega
    have hle := formatDecU64Spec_length_le_19 hle1
    omega

/-- Every byte produced by `formatDecI64Spec` is either `'-'` or an ASCII decimal digit. -/
public theorem formatDecI64Spec_all_chars (x : Int64) :
    (formatDecI64Spec x).all (fun b => b == asciiMinus || isAsciiDigit b) = true := by
  unfold formatDecI64Spec
  split
  · simp only [List.all_cons, beq_self_eq_true, Bool.true_or, Bool.true_and]
    exact
      List.all_eq_true.mpr fun b hb => by
        have hd := List.all_eq_true.mp (formatDecU64Spec_all_digits (0 - x.toUInt64)) b hb
        simp [hd]
  · exact
      List.all_eq_true.mpr fun b hb => by
        have hd := List.all_eq_true.mp (formatDecU64Spec_all_digits x.toUInt64) b hb
        simp [hd]

/-- Round-trip: parsing the canonical signed decimal encoding of `x` recovers `x`. -/
public theorem parseDecI64Spec_formatDecI64Spec (x : Int64) :
    parseDecI64Spec (formatDecI64Spec x) = some x := by
  unfold formatDecI64Spec
  split
  · rename_i hneg
    have ⟨hpos, hle⟩ := i64_toUInt64_neg_bounds hneg
    simp only [parseDecI64Spec, beq_self_eq_true, ↓reduceIte, parseDecU64Spec_formatDecU64Spec,
      decide_eq_true hpos, decide_eq_true hle, Bool.and_self, u64_sub_sub_zero,
      i64_toUInt64_toInt64]
  · rename_i hnn
    have hle := i64_toUInt64_nonneg_bounds hnn
    obtain ⟨b, rest, hres⟩ := formatDecU64Spec_head_ne_minus x.toUInt64
    have hnb : (b == asciiMinus) = false := beq_false_of_ne hres.2
    rw [hres.1]
    simp only [parseDecI64Spec, hnb, Bool.false_eq_true, ↓reduceIte]
    rw [← hres.1, parseDecU64Spec_formatDecU64Spec]
    simp [hle]

/-- Canonicality and non-malleability for signed 64-bit decimal parsing. -/
public theorem formatDecI64Spec_parseDecI64Spec {bs : List UInt8} {x : Int64}
    (h : parseDecI64Spec bs = some x) : formatDecI64Spec x = bs := by
  cases bs with
  | nil => simp [parseDecI64Spec] at h
  | cons b rest =>
    simp only [parseDecI64Spec] at h
    split at h
    · rename_i hm
      have hbeq : b = asciiMinus := beq_iff_eq.mp hm
      subst hbeq
      cases hp : parseDecU64Spec rest with
      | none => simp [hp] at h
      | some mag =>
        simp only [hp] at h
        split at h
        · rename_i hbd
          injection h with h
          subst h
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hbd
          have hlt := i64_of_neg_mag_lt_zero hbd.1 hbd.2
          simp only [formatDecI64Spec, hlt, ↓reduceIte, u64_toInt64_toUInt64, u64_sub_sub_zero,
            formatDecU64Spec_parseDecU64Spec hp]
        · cases h
    · cases hp : parseDecU64Spec (b :: rest) with
      | none => simp [hp] at h
      | some mag =>
        simp only [hp] at h
        split at h
        · rename_i hle
          injection h with h
          subst h
          have hnn := i64_of_nonneg_mag_ge_zero hle
          simp only [formatDecI64Spec, hnn, ↓reduceIte, u64_toInt64_toUInt64,
            formatDecU64Spec_parseDecU64Spec hp]
        · cases h

/-- Uniqueness: two byte lists that parse to the same `Int64` are identical. -/
public theorem parseDecI64Spec_unique {b₁ b₂ : List UInt8} {x : Int64}
    (h₁ : parseDecI64Spec b₁ = some x) (h₂ : parseDecI64Spec b₂ = some x) : b₁ = b₂ := by
  rw [← formatDecI64Spec_parseDecI64Spec h₁, ← formatDecI64Spec_parseDecI64Spec h₂]

/-- Injectivity of canonical signed decimal formatting. -/
public theorem formatDecI64Spec_injective : Function.Injective formatDecI64Spec := by
  intro a b h
  have h1 := parseDecI64Spec_formatDecI64Spec a
  have h2 := parseDecI64Spec_formatDecI64Spec b
  rw [h, h2] at h1
  exact Option.some.inj h1.symm

/-! ## Pure lowercase hexadecimal theorems -/

private theorem hexNibbleByte_toNat {n : UInt8} (hn : n.toNat < 16) :
    (hexNibbleByte n).toNat = if n.toNat < 10 then 48 + n.toNat else 87 + n.toNat := by
  unfold hexNibbleByte
  have hcmp : (n < 10) ↔ (n.toNat < 10) := UInt8.lt_iff_toNat_lt
  split
  · rename_i hlt
    have hlt' : n.toNat < 10 := hcmp.mp hlt
    simp [hlt', Nat.mod_eq_of_lt (by omega : 48 + n.toNat < 256)]
  · rename_i hge
    have hge' : ¬(n.toNat < 10) := fun h => hge (hcmp.mpr h)
    simp [hge', Nat.mod_eq_of_lt (by omega : 87 + n.toNat < 256)]

private theorem isLowerHexDigit_hexNibbleByte {n : UInt8} (hn : n.toNat < 16) :
    isLowerHexDigit (hexNibbleByte n) = true := by
  have ht := hexNibbleByte_toNat hn
  unfold isLowerHexDigit
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le,
    asciiZero_toNat, asciiNine_toNat, asciiLowerA_toNat, asciiLowerF_toNat, ht]
  split <;> omega

private theorem u8_sub_toNat {a b : UInt8} (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat := by
  have ha := a.toNat_lt
  rw [UInt8.toNat_sub]
  have h1 : 256 - b.toNat + a.toNat = 256 + (a.toNat - b.toNat) := by omega
  rw [show UInt8.size - b.toNat + a.toNat = 256 + (a.toNat - b.toNat) from h1]
  change (256 + (a.toNat - b.toNat)) % 256 = a.toNat - b.toNat
  omega

private theorem parseHexNibbleSpec_hexNibbleByte {n : UInt8} (hn : n.toNat < 16) :
    parseHexNibbleSpec (hexNibbleByte n) = some n := by
  have ht := hexNibbleByte_toNat hn
  unfold parseHexNibbleSpec
  by_cases hlt : n.toNat < 10
  · simp only [hlt, ↓reduceIte] at ht
    have hc : (asciiZero ≤ hexNibbleByte n && hexNibbleByte n ≤ asciiNine) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le, ht, asciiZero_toNat,
        asciiNine_toNat]
      omega
    simp only [hc, ↓reduceIte, Option.some.injEq]
    apply UInt8.toNat_inj.mp
    rw [u8_sub_toNat (by simp [ht]), ht, asciiZero_toNat]
    omega
  · simp only [hlt, ↓reduceIte] at ht
    have hc1 : (asciiZero ≤ hexNibbleByte n && hexNibbleByte n ≤ asciiNine) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, UInt8.le_iff_toNat_le, ht,
        asciiZero_toNat, asciiNine_toNat]
      omega
    have hc2 : (asciiLowerA ≤ hexNibbleByte n && hexNibbleByte n ≤ asciiLowerF) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le, ht, asciiLowerA_toNat,
        asciiLowerF_toNat]
      omega
    have hgeA : asciiLowerA.toNat ≤ (hexNibbleByte n).toNat := by
      rw [ht, asciiLowerA_toNat]
      omega
    simp only [hc1, Bool.false_eq_true, ↓reduceIte, hc2, Option.some.injEq]
    apply UInt8.toNat_inj.mp
    rw [UInt8.toNat_add, u8_sub_toNat hgeA, ht, asciiLowerA_toNat]
    simp only [UInt8.reduceToNat]
    omega

private theorem hexNibbleByte_of_parseHexNibbleSpec {b n : UInt8}
    (h : parseHexNibbleSpec b = some n) : n.toNat < 16 ∧ hexNibbleByte n = b := by
  unfold parseHexNibbleSpec at h
  split at h
  · rename_i hdig
    injection h with h
    subst h
    simp only [Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le, asciiZero_toNat,
      asciiNine_toNat] at hdig
    have hge0 : asciiZero.toNat ≤ b.toNat := by
      rw [asciiZero_toNat]
      omega
    have hsub : (b - asciiZero).toNat = b.toNat - 48 := u8_sub_toNat hge0
    refine ⟨by omega, UInt8.toNat_inj.mp ?_⟩
    rw [hexNibbleByte_toNat (by omega), ite_eq_left (by omega), hsub]
    omega
  · split at h
    · rename_i hhex
      injection h with h
      subst h
      simp only [Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le, asciiLowerA_toNat,
        asciiLowerF_toNat] at hhex
      have hgeA : asciiLowerA.toNat ≤ b.toNat := by
        rw [asciiLowerA_toNat]
        omega
      have hval : (b - asciiLowerA + 10).toNat = b.toNat - 97 + 10 := by
        rw [UInt8.toNat_add, u8_sub_toNat hgeA, asciiLowerA_toNat]
        simp only [UInt8.reduceToNat]
        exact Nat.mod_eq_of_lt (by omega)
      refine ⟨by omega, UInt8.toNat_inj.mp ?_⟩
      rw [hexNibbleByte_toNat (by omega), ite_eq_right (by omega), hval]
      omega
    · cases h

private theorem parseHexNibbleSpec_isSome_iff (b : UInt8) :
    (parseHexNibbleSpec b).isSome = isLowerHexDigit b := by
  unfold parseHexNibbleSpec isLowerHexDigit
  split
  · rename_i h
    simp [h]
  · rename_i h1
    split
    · rename_i h2
      simp [h2]
    · rename_i h2
      simp [Bool.eq_false_iff.mpr h1, Bool.eq_false_iff.mpr h2]

private theorem u8_shr4_toNat (b : UInt8) : (b >>> 4).toNat = b.toNat / 16 := by
  rw [UInt8.toNat_shiftRight]
  simp [Nat.shiftRight_eq_div_pow]

private theorem u8_and0F_toNat (b : UInt8) : (b &&& hexNibbleMask).toNat = b.toNat % 16 := by
  rw [UInt8.toNat_and, hexNibbleMask_toNat, show (15 : Nat) = 2 ^ 4 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

private theorem u8_combine_nibbles {h l : UInt8} (hh : h.toNat < 16) (hl : l.toNat < 16) :
    (((h <<< 4) ||| l).toNat = h.toNat * 16 + l.toNat) := by
  have hs : (h <<< 4).toNat = h.toNat <<< 4 := by
    rw [UInt8.toNat_shiftLeft]
    simp only [Nat.shiftLeft_eq]
    simp
    omega
  rw [UInt8.toNat_or, hs, ← Nat.shiftLeft_add_eq_or_of_lt (hl : l.toNat < 2 ^ 4), Nat.shiftLeft_eq]

/-- Round-trip for single-byte lowercase hex formatting and parsing. -/
public theorem parseHexByteSpec_formatHexByteSpec (b : UInt8) :
    parseHexByteSpec (hexNibbleByte (b >>> 4)) (hexNibbleByte (b &&& hexNibbleMask)) = some b := by
  have hh : (b >>> 4).toNat < 16 := by
    rw [u8_shr4_toNat]
    have := b.toNat_lt
    omega
  have hl : (b &&& hexNibbleMask).toNat < 16 := by
    rw [u8_and0F_toNat]
    omega
  simp only [parseHexByteSpec, parseHexNibbleSpec_hexNibbleByte hh,
    parseHexNibbleSpec_hexNibbleByte hl, Option.some.injEq]
  apply UInt8.toNat_inj.mp
  rw [u8_combine_nibbles hh hl, u8_shr4_toNat, u8_and0F_toNat]
  omega

/-- Canonicality for single-byte lowercase hex parsing. -/
public theorem formatHexByteSpec_parseHexByteSpec {hi lo b : UInt8}
    (h : parseHexByteSpec hi lo = some b) : formatHexByteSpec b = [hi, lo] := by
  unfold parseHexByteSpec at h
  cases hh : parseHexNibbleSpec hi with
  | none => simp [hh] at h
  | some hn =>
    cases hl : parseHexNibbleSpec lo with
    | none => simp [hh, hl] at h
    | some ln =>
      simp only [hh, hl, Option.some.injEq] at h
      subst h
      have ⟨hhlt, hhi⟩ := hexNibbleByte_of_parseHexNibbleSpec hh
      have ⟨hllt, hlo⟩ := hexNibbleByte_of_parseHexNibbleSpec hl
      have hcomb := u8_combine_nibbles hhlt hllt
      have hsh : ((hn <<< 4) ||| ln) >>> 4 = hn := by
        apply UInt8.toNat_inj.mp
        rw [u8_shr4_toNat, hcomb]
        omega
      have han : ((hn <<< 4) ||| ln) &&& hexNibbleMask = ln := by
        apply UInt8.toNat_inj.mp
        rw [u8_and0F_toNat, hcomb]
        omega
      simp [formatHexByteSpec, hsh, han, hhi, hlo]

/-- Length of `formatHexBytesSpec bs` is always `2 * bs.length`. -/
public theorem formatHexBytesSpec_length (bs : List UInt8) :
    (formatHexBytesSpec bs).length = 2 * bs.length := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    simp [formatHexBytesSpec, formatHexByteSpec, ih]
    omega

/-- `formatHexBytesSpec` distributes over list append. -/
public theorem formatHexBytesSpec_append (a b : List UInt8) :
    formatHexBytesSpec (a ++ b) = formatHexBytesSpec a ++ formatHexBytesSpec b := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp [formatHexBytesSpec, ih, List.append_assoc]

/-- Every byte produced by `formatHexBytesSpec` is a lowercase ASCII hex digit. -/
public theorem formatHexBytesSpec_all_hex (bs : List UInt8) :
    (formatHexBytesSpec bs).all isLowerHexDigit = true := by
  induction bs with
  | nil => rfl
  | cons b rest
    ih =>
    have hh : (b >>> 4).toNat < 16 := by
      rw [u8_shr4_toNat]
      have := b.toNat_lt
      omega
    have hl : (b &&& hexNibbleMask).toNat < 16 := by
      rw [u8_and0F_toNat]
      omega
    simp [formatHexBytesSpec, formatHexByteSpec, isLowerHexDigit_hexNibbleByte hh,
      isLowerHexDigit_hexNibbleByte hl, ih]

/-- Round-trip: parsing the lowercase hex encoding of `bs` recovers `bs`. -/
public theorem parseHexBytesSpec_formatHexBytesSpec (bs : List UInt8) :
    parseHexBytesSpec (formatHexBytesSpec bs) = some bs := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    simp only [formatHexBytesSpec, formatHexByteSpec, List.cons_append, List.nil_append,
      parseHexBytesSpec, parseHexByteSpec_formatHexByteSpec, ih]

/-- Canonicality: every byte list accepted by `parseHexBytesSpec` equals the lowercase hex
encoding of the decoded bytes. -/
public theorem formatHexBytesSpec_parseHexBytesSpec {bs out : List UInt8}
    (h : parseHexBytesSpec bs = some out) : formatHexBytesSpec out = bs := by
  match bs with
  | [] =>
    simp only [parseHexBytesSpec, Option.some.injEq] at h
    subst h
    rfl
  | [_] => simp [parseHexBytesSpec] at h
  | hi :: lo :: rest =>
    simp only [parseHexBytesSpec] at h
    cases hb : parseHexByteSpec hi lo with
    | none => simp [hb] at h
    | some b =>
      cases hr : parseHexBytesSpec rest with
      | none => simp [hb, hr] at h
      | some tail =>
        simp only [hb, hr, Option.some.injEq] at h
        subst h
        simp [formatHexBytesSpec, formatHexByteSpec_parseHexByteSpec hb,
          formatHexBytesSpec_parseHexBytesSpec hr]

/-- `parseHexBytesSpec bs` succeeds iff `bs` has even length and every byte is a lowercase hex
digit. -/
public theorem parseHexBytesSpec_isSome_iff (bs : List UInt8) :
    (parseHexBytesSpec bs).isSome = true ↔ bs.length % 2 = 0 ∧ bs.all isLowerHexDigit = true := by
  match bs with
  | [] => simp [parseHexBytesSpec]
  | [_] => simp [parseHexBytesSpec]
  | hi :: lo :: rest =>
    have ih := parseHexBytesSpec_isSome_iff rest
    simp only [parseHexBytesSpec, List.length_cons, List.all_cons, Bool.and_eq_true]
    have hmod : (rest.length + 1 + 1) % 2 = rest.length % 2 := by omega
    rw [hmod]
    have hhi := parseHexNibbleSpec_isSome_iff hi
    have hlo := parseHexNibbleSpec_isSome_iff lo
    cases hh : parseHexNibbleSpec hi with
    | none =>
      simp only [hh, Option.isSome_none] at hhi
      simp [parseHexByteSpec, hh, hhi.symm]
    | some _ =>
      simp only [hh, Option.isSome_some] at hhi
      cases hl : parseHexNibbleSpec lo with
      | none =>
        simp only [hl, Option.isSome_none] at hlo
        simp [parseHexByteSpec, hh, hl, hlo.symm]
      | some _ =>
        simp only [hl, Option.isSome_some] at hlo
        simp only [parseHexByteSpec, hh, hl, hhi.symm, hlo.symm, true_and]
        cases hr : parseHexBytesSpec rest with
        | none =>
          simp only [hr, Option.isSome_none, Bool.false_eq_true, false_iff] at ih ⊢
          exact ih
        | some _ =>
          simp only [hr, Option.isSome_some, true_iff] at ih ⊢
          exact ih

/-- Uniqueness for `parseHexBytesSpec`. -/
public theorem parseHexBytesSpec_unique {b₁ b₂ out : List UInt8}
    (h₁ : parseHexBytesSpec b₁ = some out) (h₂ : parseHexBytesSpec b₂ = some out) : b₁ = b₂ := by
  rw [← formatHexBytesSpec_parseHexBytesSpec h₁, ← formatHexBytesSpec_parseHexBytesSpec h₂]

/-- Injectivity of `formatHexBytesSpec`. -/
public theorem formatHexBytesSpec_injective : Function.Injective formatHexBytesSpec := by
  intro a b h
  have h1 := parseHexBytesSpec_formatHexBytesSpec a
  have h2 := parseHexBytesSpec_formatHexBytesSpec b
  rw [h, h2] at h1
  exact Option.some.inj h1.symm

/-- `formatHexU64Spec x` always has length 16. -/
public theorem formatHexU64Spec_length (x : UInt64) : (formatHexU64Spec x).length = hexU64Len := by
  unfold formatHexU64Spec hexU64Len
  rw [formatHexBytesSpec_length, show (encodeBE 8 x.toNat).length = 8 from Parser.length_fmtBE 8 _]

/-- Round-trip for 16-digit fixed-width lowercase hexadecimal `UInt64` formatting and parsing. -/
public theorem parseHexU64Spec_formatHexU64Spec (x : UInt64) :
    parseHexU64Spec (formatHexU64Spec x) = some x := by
  unfold parseHexU64Spec formatHexU64Spec
  have hlen : (formatHexBytesSpec (encodeBE 8 x.toNat)).length = hexU64Len := by
    rw [formatHexBytesSpec_length,
      show (encodeBE 8 x.toNat).length = 8 from Parser.length_fmtBE 8 _]
  have hmod : x.toNat % 256 ^ 8 = x.toNat := Nat.mod_eq_of_lt (by simpa using x.toNat_lt)
  simp only [hlen, beq_self_eq_true, ↓reduceIte, parseHexBytesSpec_formatHexBytesSpec,
    decodeBE_encodeBE, hmod, UInt64.ofNat_toNat]

/-- Canonicality for 16-digit fixed-width lowercase hexadecimal `UInt64` parsing. -/
public theorem formatHexU64Spec_parseHexU64Spec {bs : List UInt8} {x : UInt64}
    (h : parseHexU64Spec bs = some x) : formatHexU64Spec x = bs := by
  unfold parseHexU64Spec at h
  split at h
  · rename_i hlen
    have hlen' : bs.length = 16 := beq_iff_eq.mp hlen
    cases hp : parseHexBytesSpec bs with
    | none => simp [hp] at h
    | some bytes =>
      simp only [hp, Option.some.injEq] at h
      subst h
      have hfmt := formatHexBytesSpec_parseHexBytesSpec hp
      have hblen : bytes.length = 8 := by
        have hfl := formatHexBytesSpec_length bytes
        rw [hfmt] at hfl
        omega
      have hlt : decodeBE bytes < 2 ^ 64 := by
        have := decodeBE_lt bytes
        rw [hblen] at this
        exact this
      unfold formatHexU64Spec
      rw [UInt64.toNat_ofNat_of_lt' hlt, ← hblen, Parser.encodeBE_decodeBE bytes, hfmt]
  · cases h

/-! ## Bundled `WireCodec` instances -/

private theorem splitByte_eq_some_append {delim : UInt8} {bs pref tail : List UInt8}
    (h : Parser.splitByte delim bs = some (pref, tail)) : bs = pref ++ delim :: tail := by
  induction bs generalizing pref with
  | nil => simp [Parser.splitByte] at h
  | cons b rest ih =>
    simp only [Parser.splitByte] at h
    split at h
    · rename_i hd
      have hbeq : b = delim := beq_iff_eq.mp hd
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simp [hbeq]
    · cases hs : Parser.splitByte delim rest with
      | none => simp [hs] at h
      | some p =>
        rcases p with ⟨p', t'⟩
        simp only [hs, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        simp [ih hs]

/-- Generic builder lifting a canonical whole-buffer `(fmt, parse)` codec to a delimiter-framed
`Codec.WireCodec`, given that `delim` never appears in formatted outputs. -/
@[expose]
public def delimWireCodec {T : Type} (delim : UInt8) (fmt : T → List UInt8)
    (parseFull : List UInt8 → Option T) (hround : ∀ v, parseFull (fmt v) = some v)
    (hcan : ∀ bs v, parseFull bs = some v → fmt v = bs)
    (hnodelim : ∀ v, (fmt v).all (· != delim) = true) : Codec.WireCodec T
    where
  WellFormed _ := True
  encode v := fmt v ++ [delim]
  parse bs :=
    match Parser.splitByte delim bs with
    | none => none
    | some (pref, tail) =>
      match parseFull pref with
      | none => none
      | some v => some (v, tail)
  canonical := by
    intro bs v tail h
    cases hs : Parser.splitByte delim bs with
    | none => simp [hs] at h
    | some p =>
      rcases p with ⟨pref, rest⟩
      simp only [hs] at h
      cases hp : parseFull pref with
      | none => simp [hp] at h
      | some v' =>
        simp only [hp, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        have happ := splitByte_eq_some_append hs
        dsimp only
        rw [happ, hcan pref v' hp, List.append_assoc]
        rfl
  roundTrip := by
    intro v tail _
    simp only [List.append_assoc, List.singleton_append,
      Parser.splitByte_append delim (fmt v) tail (hnodelim v), hround v]

/-- Delimiter-framed `WireCodec` for canonical unsigned 64-bit decimal, parameterized by any
non-digit delimiter byte `sep`. -/
@[expose]
public def decU64DelimCodec (sep : UInt8) (hsep : isAsciiDigit sep = false) :
    Codec.WireCodec UInt64 :=
  delimWireCodec sep formatDecU64Spec parseDecU64Spec parseDecU64Spec_formatDecU64Spec
    (fun _ _ h => formatDecU64Spec_parseDecU64Spec h)
    (fun x =>
      List.all_eq_true.mpr fun b hb => by
        have hd := List.all_eq_true.mp (formatDecU64Spec_all_digits x) b hb
        exact
          bne_iff_ne.mpr fun heq => by
            rw [heq, hsep] at hd
            cases hd)

/-- LF-delimited (`'\n'`) `WireCodec` for canonical unsigned 64-bit decimal. -/
@[expose]
public def decU64Codec : Codec.WireCodec UInt64 :=
  decU64DelimCodec newlineByte (by decide)

/-- Delimiter-framed `WireCodec` for canonical signed 64-bit decimal, parameterized by any
delimiter byte `sep` that is neither an ASCII digit nor `'-'`. -/
@[expose]
public def decI64DelimCodec (sep : UInt8) (hsep : isAsciiDigit sep = false ∧ sep ≠ asciiMinus) :
    Codec.WireCodec Int64 :=
  delimWireCodec sep formatDecI64Spec parseDecI64Spec parseDecI64Spec_formatDecI64Spec
    (fun _ _ h => formatDecI64Spec_parseDecI64Spec h)
    (fun x =>
      List.all_eq_true.mpr fun b hb => by
        have hc := List.all_eq_true.mp (formatDecI64Spec_all_chars x) b hb
        exact
          bne_iff_ne.mpr fun heq => by
            rw [heq] at hc
            simp only [Bool.or_eq_true, beq_iff_eq, hsep.1] at hc
            rcases hc with h1 | h2
            · exact hsep.2 h1
            · cases h2)

/-- LF-delimited (`'\n'`) `WireCodec` for canonical signed 64-bit decimal. -/
@[expose]
public def decI64Codec : Codec.WireCodec Int64 :=
  decI64DelimCodec newlineByte (by decide)

/-- Fixed-width 2-byte lowercase hexadecimal `WireCodec` for `UInt8`. -/
@[expose]
public def hexByteCodec : Codec.WireCodec UInt8 where
  WellFormed _ := True
  encode := formatHexByteSpec
  parse
    | hi :: lo :: tail =>
      match parseHexByteSpec hi lo with
      | some b => some (b, tail)
      | none => none
    | _ => none
  canonical := by
    intro bs b tail h
    cases bs with
    | nil => cases h
    | cons hi rest =>
      cases rest with
      | nil => cases h
      | cons lo rest' =>
        dsimp only at h
        cases hp : parseHexByteSpec hi lo with
        | none => simp [hp] at h
        | some b' =>
          simp only [hp, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          simp [formatHexByteSpec_parseHexByteSpec hp]
  roundTrip := by
    intro b tail _
    simp [formatHexByteSpec, parseHexByteSpec_formatHexByteSpec]

/-- Fixed-width 16-byte big-endian lowercase hexadecimal `WireCodec` for `UInt64`. -/
@[expose]
public def hexU64Codec : Codec.WireCodec UInt64 where
  WellFormed _ := True
  encode := formatHexU64Spec
  parse bs :=
    match Parser.take hexU64Len bs with
    | none => none
    | some (pref, tail) =>
      match parseHexU64Spec pref with
      | none => none
      | some x => some (x, tail)
  canonical := by
    intro bs x tail h
    cases ht : Parser.take hexU64Len bs with
    | none => simp [ht] at h
    | some p =>
      rcases p with ⟨pref, rest⟩
      simp only [ht] at h
      cases hp : parseHexU64Spec pref with
      | none => simp [hp] at h
      | some x' =>
        simp only [hp, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        have ⟨_, hpref, htail⟩ := (Parser.take_eq_some hexU64Len bs pref rest).mp ht
        rw [formatHexU64Spec_parseHexU64Spec hp, hpref, htail, List.take_append_drop]
  roundTrip := by
    intro x tail _
    rw [Parser.take_append hexU64Len (formatHexU64Spec x) tail (formatHexU64Spec_length x)]
    simp [parseHexU64Spec_formatHexU64Spec]

/-- Delimiter-framed `WireCodec` for lowercase hexadecimal byte sequences, parameterized by any
non-hex delimiter byte `sep`. -/
@[expose]
public def hexBytesDelimCodec (sep : UInt8) (hsep : isLowerHexDigit sep = false) :
    Codec.WireCodec (List UInt8) :=
  delimWireCodec sep formatHexBytesSpec parseHexBytesSpec parseHexBytesSpec_formatHexBytesSpec
    (fun _ _ h => formatHexBytesSpec_parseHexBytesSpec h)
    (fun bs =>
      List.all_eq_true.mpr fun b hb => by
        have hh := List.all_eq_true.mp (formatHexBytesSpec_all_hex bs) b hb
        exact
          bne_iff_ne.mpr fun heq => by
            rw [heq, hsep] at hh
            cases hh)

/-- LF-delimited (`'\n'`) `WireCodec` for lowercase hexadecimal byte sequences. -/
@[expose]
public def hexBytesCodec : Codec.WireCodec (List UInt8) :=
  hexBytesDelimCodec newlineByte (by decide)

/-! ## Pure bridge helpers for executable proofs -/

private theorem slice_toVector_mem {α : Type} (s : Slice α) (k : Nat) (hk : k < s.toList.length) :
    s.toVector[k]'hk ∈ s.toList := by simp [Slice.toVector]

private theorem parseDecU64Spec_eq_tail {bs : List UInt8} (hpos : 0 < bs.length) {d : Nat}
    (hd : parseDecDigitSpec (bs[0]'hpos) = some d) (hne : d ≠ 0) :
    parseDecU64Spec bs = parseDecDigitsAux d (bs.drop 1) := by
  cases bs with
  | nil => simp at hpos
  | cons b rest =>
    simp only [List.getElem_cons_zero] at hd
    cases rest with
    | nil => simp [parseDecU64Spec, parseDecDigitsAux, hd]
    | cons b1 rest1 =>
      have hnz : (d == 0) = false := beq_false_of_ne hne
      simp [parseDecU64Spec, hd, hnz]

private theorem dec_mod10_byte (v : UInt64) :
    (v % 10).toUInt8 + asciiZero = decDigitByte (v.toNat % 10) := by
  apply UInt8.toNat_inj.mp
  have hm : (v % 10).toNat = v.toNat % 10 := by
    rw [UInt64.toNat_mod]
    rfl
  rw [UInt8.toNat_add, UInt64.toNat_toUInt8, hm, decDigitByte_toNat (Nat.mod_lt _ (by omega)),
    asciiZero_toNat]
  change (v.toNat % 10 % 256 + 48) % 256 = 48 + v.toNat % 10
  omega

private theorem u8_hi_nibble_eq (b : UInt8) : (b.toUInt64 >>> 4).toUInt8 = b >>> 4 := by
  apply UInt8.toNat_inj.mp
  rw [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, UInt8.toNat_toUInt64, u8_shr4_toNat]
  simp only [UInt64.reduceToNat, Nat.reduceMod, Nat.shiftRight_eq_div_pow, Nat.reducePow]
  have := b.toNat_lt
  exact Nat.mod_eq_of_lt (by omega)

/-! ## Executable unsigned decimal `mp def`s -/

/-- Active-extraction invariant for `formatDecRev` while `isDone = false`. This is proof-only
evidence. -/
private structure FormatDecRevRunning (orig cur len steps : Nat) (buf : List UInt8) : Prop where
  /-- one digit has been extracted per loop step -/
  stepsEq : steps = len
  /-- once at least one digit has been extracted, the remaining value is positive -/
  posAfterStep : 0 < steps → 1 ≤ cur
  /-- the remaining value fits in the remaining fuel digits -/
  remBound : cur < 10 ^ (20 - steps)
  /-- combining extracted digits with the remaining value recovers `formatDecNatAux 20 orig []` -/
  digitsEq : formatDecNatAux 20 orig [] = formatDecNatAux (20 - steps) cur (buf.take len).reverse

/-- Loop invariant for `formatDecRev`, tracking reverse-order digit extraction into a 20-byte
scratch array against `formatDecNatAux`. This is proof-only evidence. -/
private structure FormatDecRevInv (orig cur len : Nat) (isDone : Bool) (steps : Nat)
    (buf : List UInt8) : Prop where
  /-- extracted digit count never exceeds steps taken -/
  lenLe : len ≤ steps
  /-- steps taken never exceed the 20-digit buffer -/
  stepsLe : steps ≤ 20
  /-- invariant while extraction is still running -/
  running : isDone = false → FormatDecRevRunning orig cur len steps buf
  /-- invariant once extraction has finished -/
  finished : isDone = true → 1 ≤ len ∧ formatDecNatAux 20 orig [] = (buf.take len).reverse

private theorem formatDecRevInv_step_done {orig cur len steps : Nat} {buf : List UInt8}
    (hinv : FormatDecRevInv orig cur len true steps buf) (hlt : steps < 20) :
    FormatDecRevInv orig cur len true (steps + 1) buf := by
  have hle := hinv.lenLe
  exact ⟨by omega, by omega, (fun h => by cases h), hinv.finished⟩

private theorem formatDecRevInv_step_last {orig cur len steps : Nat} {buf : Vector UInt8 20}
    (hinv : FormatDecRevInv orig cur len false steps buf.toList) (hlt : steps < 20)
    (hc : cur < 10) :
    FormatDecRevInv orig cur (len + 1) true (steps + 1)
      (buf.set len (decDigitByte (cur % 10))
          (by
            have := hinv.lenLe
            omega)).toList := by
  have hle := hinv.lenLe
  have hrun := hinv.running rfl
  have hseq := hrun.stepsEq
  have hfmt := hrun.digitsEq
  refine ⟨by omega, by omega, (fun h => by cases h), fun _ => ⟨by omega, ?_⟩⟩
  rw [Proof.take_set_succ (pos := len) buf _ (by omega), List.reverse_append,
    List.reverse_singleton, List.singleton_append]
  have hfuel : 20 - steps = (20 - (steps + 1)) + 1 := by omega
  rw [hfmt, hfuel, formatDecNatAux, ite_eq_left hc]

private theorem formatDecRevInv_step_cont {orig cur len steps : Nat} {buf : Vector UInt8 20}
    (hinv : FormatDecRevInv orig cur len false steps buf.toList) (hlt : steps < 20)
    (hge : 10 ≤ cur) :
    FormatDecRevInv orig (cur / 10) (len + 1) false (steps + 1)
      (buf.set len (decDigitByte (cur % 10))
          (by
            have := hinv.lenLe
            omega)).toList := by
  have hle := hinv.lenLe
  have hrun := hinv.running rfl
  have hseq := hrun.stepsEq
  have hpow := hrun.remBound
  have hfmt := hrun.digitsEq
  refine ⟨by omega, by omega, fun _ => ⟨by omega, fun _ => by omega, ?_, ?_⟩, fun h => by cases h⟩
  · have hp : 10 ^ (20 - steps) = 10 ^ (20 - (steps + 1)) * 10 := by
      rw [show 20 - steps = (20 - (steps + 1)) + 1 by omega, Nat.pow_succ]
    omega
  · rw [Proof.take_set_succ (pos := len) buf _ (by omega), List.reverse_append,
      List.reverse_singleton, List.singleton_append]
    have hfuel : 20 - steps = (20 - (steps + 1)) + 1 := by omega
    rw [hfmt, hfuel, formatDecNatAux, ite_eq_right (by omega : ¬(cur < 10))]

-- Extract the canonical decimal digits of `x` in reverse order into `tmp[0..<result]`.
private mp def formatDecRev (x : UInt64) (tmp : &mut Arr UInt8 20) ensures
  1 ≤ result ∧
    result ≤ maxDecU64Len ∧ (tmp'.toList.take result).reverse = formatDecU64Spec (UInt64.ofNat x) :
  usize := do
  let mut v : UInt64 := x
  let mut len : usize := 0
  let mut isDone : Bool := false
  for _ in 0...<maxDecU64Len
      invariant pref _ => FormatDecRevInv x.toNat v'.toNat len' isDone' pref.length tmp'.toList do
    if !isDone then
      let d : UInt8 := (v % decBase).toUInt8 + '0'
      tmp[len] := d
      len := len + 1
      if v < decBase then
        isDone := true
      else
        v := v / decBase
  return len

mp prove formatDecRev by
  mp_vc [formatDecRev.Post, range_usize_length]
  case loop_entry =>
    have hx10 : x.toNat < 10 ^ 20 := Nat.lt_trans x.toNat_lt (by decide)
    exact
      ⟨Nat.le_refl 0, by decide, fun _ => ⟨rfl, fun h => by simp at h, hx10, rfl⟩, fun h => by
        cases h⟩
  case
    loop_step.then.then =>
    have hinvF : FormatDecRevInv x.toNat v'.toNat len' false pref.length tmp'.toList := by
      simpa [‹isDone' = false›] using hinv
    simp only [dec_mod10_byte v']
    exact formatDecRevInv_step_last hinvF (by omega) (by omega)
  case
    loop_step.then.else =>
    have hinvF : FormatDecRevInv x.toNat v'.toNat len' false pref.length tmp'.toList := by
      simpa [‹isDone' = false›] using hinv
    have hdiv : (v' / 10).toNat = v'.toNat / 10 := by
      rw [UInt64.toNat_div]
      rfl
    simp only [‹isDone' = false›, dec_mod10_byte v', hdiv]
    exact formatDecRevInv_step_cont hinvF (by omega) (by omega)
  case loop_step.else =>
    have htd : isDone' = true := by cases isDone' <;> simp_all
    have hinvT : FormatDecRevInv x.toNat v'.toNat len' true pref.length tmp'.toList := by
      simpa [htd] using hinv
    simp only [htd]
    exact formatDecRevInv_step_done hinvT (by omega)
  case loop_exit =>
    have hle := hinv.lenLe
    cases isDone' with
    | false =>
      have hrun := hinv.running rfl
      have h1 := hrun.posAfterStep (by omega)
      have hpow := hrun.remBound
      simp at hpow
      omega
    | true =>
      rcases hinv.finished rfl with ⟨h1, hfmt⟩
      exact ⟨h1, hle, by simpa [formatDecU64Spec, UInt64.ofNat_toNat] using hfmt.symm⟩
  all_goals
    try have _hlen := hinv.lenLe
    try have _hsteps := hinv.stepsLe
    mp_arith [UInt64.toNat_mod, UInt64.toNat_toUInt8, UInt64.reduceToNat, UInt8.reduceToNat]

private theorem reverse_take_append {α : Type} (l : List α) (n i : Nat) (hn : n ≤ l.length)
    (hi : i < n) :
    ((l.take n).reverse).take (i + 1) =
      ((l.take n).reverse).take i ++ [l[n - 1 - i]'(by omega)] := by
  have hlen : ((l.take n).reverse).length = n := by
    simp only [List.length_reverse, List.length_take]
    omega
  rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some]
  congr 2
  rw [List.getElem_reverse, List.getElem_take]
  simp only [List.length_take, Nat.min_eq_left hn]

private theorem formatDecU64_loop_step {m n i plen : Nat} {dst' : Vector UInt8 m}
    {tmp : Vector UInt8 20} (hbd : i = plen ∧ plen < n ∧ n ≤ 20 ∧ n ≤ m)
    (hinv : dst'.toList.take (min plen n) = ((tmp.toList.take n).reverse).take (min plen n)) :
    (dst'.set (0 + i) (tmp[n - 1 - i]'(by omega)) (by omega)).toList.take (min (plen + 1) n) =
      ((tmp.toList.take n).reverse).take (min (plen + 1) n) := by
  have hlt20 : n ≤ tmp.toList.length := by
    simp only [Vector.length_toList]
    omega
  have hget : tmp[n - 1 - i]'(by omega) = tmp.toList[n - 1 - plen]'(by omega) := by simp [hbd.1]
  have hrev := reverse_take_append tmp.toList n plen hlt20 hbd.2.1
  have hmin1 : min plen n = plen := Nat.min_eq_left (by omega)
  have hmin2 : min (plen + 1) n = plen + 1 := Nat.min_eq_left (by omega)
  rw [hmin1] at hinv
  simp only [hmin2, Nat.zero_add, hget]
  have hset := Proof.take_set_succ (pos := i) dst' (tmp.toList[n - 1 - plen]'(by omega)) (by omega)
  rw [show i + 1 = plen + 1 by omega] at hset
  rw [hset, congrArg (fun k => List.take k dst'.toList) hbd.1, hinv, hrev]

private theorem formatDecU64_loop_skip {m : Nat} {dst' : Vector UInt8 m} {tmp : Vector UInt8 20}
    {n plen : Nat} (hge : n ≤ plen)
    (hinv : dst'.toList.take (min plen n) = ((tmp.toList.take n).reverse).take (min plen n)) :
    dst'.toList.take (min (plen + 1) n) =
      ((tmp.toList.take n).reverse).take (min (plen + 1) n) := by
  rw [Nat.min_eq_right hge] at hinv
  rw [Nat.min_eq_right (by omega)]
  exact hinv

-- Format `x` as canonical ASCII unsigned decimal into `dst`, returning the number of bytes
-- written (`1..20`), or `err ()` (leaving `dst` unchanged) if `dst` is too small.
public mp def formatDecU64 (x : UInt64) (dst : &mut [UInt8]) ensures
  (∀ n,
      result = ok n →
        n = (formatDecU64Spec (UInt64.ofNat x)).length ∧
          1 ≤ n ∧
          n ≤ maxDecU64Len ∧ n ≤ dst.len ∧ dst'.toList.take n = formatDecU64Spec (UInt64.ofNat x)) ∧
    (result = err () →
      dst.len < (formatDecU64Spec (UInt64.ofNat x)).length ∧ dst'.toList = dst.toList) :
  Result Unit usize := do
  let mut tmp : Arr UInt8 20 := .replicate _ 0
  let n := formatDecRev x (&mut tmp)
  if dst.len < n then
    return err ()
  for i in 0...<maxDecU64Len
      invariant pref _ =>
      dst'.toList.take (min pref.length n) =
        ((tmp.toList.take n).reverse).take (min pref.length n) do
    if i < n then
      dst[i] := tmp[n - 1 - i]
  return ok n

mp prove formatDecU64 by
  mp_vcgen
  all_goals try exact trivial
  all_goals try have hsp := Range.split_usize hsplit
  case post.then =>
    unfold formatDecU64.Post
    rcases h_formatDecRev with ⟨_, hle20, hrev⟩
    have hlen := congrArg List.length hrev
    simp only [List.length_reverse, List.length_take, Vector.length_toList, Nat.min_eq_left hle20,
      UInt64.ofNat_toNat] at hlen
    exact
      Codec.reader_err_branch
        ⟨by
          simp only [Slice.len, UInt64.ofNat_toNat]
          have := of_decide_eq_true h_then
          omega, Slice.toList_toVector dst⟩
  case loop_entry.i.else => simp
  case loop_step.i.else.then =>
    rcases h_formatDecRev with ⟨_, hle20, _⟩
    have := of_decide_eq_true h_then
    simp only [List.length_append, List.length_singleton]
    exact formatDecU64_loop_step ⟨hsp.1, by omega, hle20, by mp_arith⟩ hinv
  case loop_step.i.else.else =>
    simp only [List.length_append, List.length_singleton]
    exact formatDecU64_loop_skip (by mp_arith) hinv
  case loop_exit.i.else =>
    unfold formatDecU64.Post
    rw [range_usize_length] at hinv
    rcases h_formatDecRev with ⟨h1, hle20, hrev⟩
    have hlen := congrArg List.length hrev
    simp only [List.length_reverse, List.length_take, Vector.length_toList,
      Nat.min_eq_left hle20] at hlen
    rw [Nat.min_eq_right hle20, hrev] at hinv
    exact
      Codec.reader_ok_branch
        ⟨hlen, h1, hle20, by
          simp only [Slice.len]
          mp_arith, by rw [hinv, List.take_of_length_le (by omega)]⟩
  all_goals
    rcases h_formatDecRev with ⟨_, _hle20, _⟩
    mp_arith [Span.start]

-- Check whether `b` is an ASCII decimal digit (`'0'..'9'`).
private mp def checkDecDigit (b : UInt8) ensures result = isAsciiDigit (UInt8.ofNat b) : Bool :=
  '0' ≤ b && b ≤ '9'

mp prove checkDecDigit by
  mp_vcgen
  all_goals try exact trivial
  all_goals
    unfold checkDecDigit.Post isAsciiDigit
    simp only [UInt8.ofNat_toNat, UInt8.le_iff_toNat_le, asciiZero_toNat, asciiNine_toNat,
      decide_eq_true_eq] at *
    all_goals simp_all
    all_goals omega

-- Check whether `acc * 10 + d < 2^64` without overflow for a decimal digit `d < 10`.
private mp def canAppendDecDigit (acc d : UInt64) requires d < 10 ensures
  result = decide (acc * 10 + d < 2 ^ 64) : Bool := do
  if acc > u64MaxDiv10 then
    return false
  if acc == u64MaxDiv10 then
    return d ≤ u64MaxMod10
  return true

mp prove
  canAppendDecDigit by
  mp_vc [canAppendDecDigit.Pre, canAppendDecDigit.Post, u64MaxDiv10_toNat, u64MaxMod10_toNat]
  case post.then =>
    symm
    rw [decide_eq_false_iff_not]
    omega
  case
    post.else.then =>
    have heq : acc.toNat = 1844674407370955161 := by
      simpa [u64MaxDiv10_toNat] using congrArg UInt64.toNat h_then
    by_cases hle : d.toNat ≤ 5
    · simp [hle, decide_eq_true (by omega : acc.toNat * 10 + d.toNat < 2 ^ 64)]
    · simp [hle, decide_eq_false (by omega : ¬(acc.toNat * 10 + d.toNat < 2 ^ 64))]
  case
    post.else.else =>
    have hne : acc.toNat ≠ 1844674407370955161 := fun h => h_else_2 (UInt64.toNat_inj.mp h)
    symm
    exact decide_eq_true (by omega)

/-- Loop invariant for `parseDecTail`, linking accumulated state to `parseDecDigitsAux`. -/
private def ParseDecTailInv (init : Nat) (bs : List UInt8) (k : Nat) (acc : UInt64) (valid : Bool) :
    Prop :=
  (valid = true → parseDecDigitsAux init (bs.take k) = some acc) ∧
    (valid = false → parseDecDigitsAux init (bs.take k) = none)

private theorem parseDecDigitsAux_none_append {acc : Nat} {bs : List UInt8} (b : UInt8)
    (hacc : acc < 2 ^ 64) (h : parseDecDigitsAux acc bs = none) :
    parseDecDigitsAux acc (bs ++ [b]) = none := by
  rw [parseDecDigitsAux_append_singleton acc bs b hacc, h]

-- Parse the remaining decimal digits of a `UInt64` starting from initial accumulator `init`.
private mp def parseDecTail (tail : &[UInt8]) (init : UInt64) ensures
  (∀ v, result = ok v → parseDecDigitsAux init tail.toList = some v) ∧
    (result = err () → parseDecDigitsAux init tail.toList = none) :
  Result Unit UInt64 := do
  let mut acc : UInt64 := init
  let mut valid : Bool := true
  for b in tail
      invariant pref _ => ParseDecTailInv init.toNat tail.toList pref.length acc' valid' do
    if valid then
      if !checkDecDigit b then
        valid := false
      else
        let d : UInt64 := (b - '0').toUInt64
        if !canAppendDecDigit acc d then
          valid := false
        else
          acc := acc * decBase + d
  if valid then
    return ok acc
  else
    return err ()

private theorem dec_digit_facts {b : UInt8} (hdt : isAsciiDigit b = true) :
    (asciiZero.toNat ≤ b.toNat ∧ b.toNat ≤ asciiNine.toNat) ∧
      (b - asciiZero).toNat = b.toNat - asciiZero.toNat ∧
      parseDecDigitSpec b = some (b.toNat - asciiZero.toNat) := by
  have hdig : asciiZero.toNat ≤ b.toNat ∧ b.toNat ≤ asciiNine.toNat := by
    simpa [isAsciiDigit, UInt8.le_iff_toNat_le] using hdt
  refine ⟨hdig, u8_sub_toNat hdig.1, ?_⟩
  simp [parseDecDigitSpec, hdt, asciiZero_toNat]

private theorem parseDecTail_step_mul_add {acc : UInt64} {b : UInt8}
    (hsub : (b - asciiZero).toNat = b.toNat - asciiZero.toNat)
    (hfit : acc.toNat * 10 + (b.toNat - asciiZero.toNat) < 2 ^ 64) :
    UInt64.ofNat (acc.toNat * 10 + (b.toNat - asciiZero.toNat)) =
      acc * 10 + (b - asciiZero).toUInt64 := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_ofNat_of_lt' hfit, UInt64.toNat_add, UInt64.toNat_mul, UInt8.toNat_toUInt64]
  simp only [hsub, UInt64.reduceToNat]
  rw [Nat.mod_eq_of_lt (by omega : acc.toNat * 10 < 2 ^ 64), Nat.mod_eq_of_lt hfit]

private theorem parseDecTail_step_none {init acc : UInt64} {bs : List UInt8} {k : Nat}
    (hk : k < bs.length) (hprev : parseDecDigitsAux init.toNat (bs.take k) = some acc)
    (hbad :
      parseDecDigitSpec (bs[k]'hk) = none ∨
        ∃ d, parseDecDigitSpec (bs[k]'hk) = some d ∧ ¬(acc.toNat * 10 + d < 2 ^ 64)) :
    ParseDecTailInv init.toNat bs (k + 1) acc false := by
  refine ⟨(fun h => by cases h), fun _ => ?_⟩
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some,
    parseDecDigitsAux_append_singleton init.toNat _ _ init.toNat_lt, hprev]
  rcases hbad with hnd | ⟨d, hd, hov⟩
  · simp [hnd]
  · simp [hd, hov]

private theorem parseDecTail_step_some {init acc : UInt64} {bs : List UInt8} {k : Nat}
    (hk : k < bs.length) (hprev : parseDecDigitsAux init.toNat (bs.take k) = some acc)
    (hdig :
      isAsciiDigit (bs[k]'hk) = true ∧
        acc.toNat * 10 + ((bs[k]'hk).toNat - asciiZero.toNat) < 2 ^ 64) :
    ParseDecTailInv init.toNat bs (k + 1) (acc * 10 + (bs[k]'hk - asciiZero).toUInt64) true := by
  obtain ⟨_, hsub, hpd⟩ := dec_digit_facts hdig.1
  refine ⟨fun _ => ?_, fun h => by cases h⟩
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some,
    parseDecDigitsAux_append_singleton init.toNat _ _ init.toNat_lt, hprev, hpd]
  simp only [hdig.2, ↓reduceIte, Option.some.injEq]
  exact parseDecTail_step_mul_add hsub hdig.2

private theorem checkDecDigit_false {b : UInt8} {r : Bool} (hp : checkDecDigit.Post b r)
    (hb : (!r) = true) : isAsciiDigit b = false := by
  simp only [checkDecDigit.Post, UInt8.ofNat_toNat] at hp
  rw [← hp]
  exact Codec.eq_false_of_bang hb

private theorem checkDecDigit_true {b : UInt8} {r : Bool} (hp : checkDecDigit.Post b r)
    (hb : ¬(!r) = true) : isAsciiDigit b = true := by
  simp only [checkDecDigit.Post, UInt8.ofNat_toNat] at hp
  rw [← hp]
  exact Codec.eq_true_of_not_bang hb

private theorem slice_len_pos {s : Slice UInt8} (h : ¬(s.len == 0) = true) :
    0 < s.toList.length := by
  have : s.toList.length ≠ 0 := by simpa [Slice.len, beq_iff_eq] using h
  omega

private theorem slice_vec0 {s : Slice UInt8} (h : 0 < s.toList.length) :
    s.toVector[0]'h = s.toList[0]'h := by simp [Slice.toVector]

private theorem canAppend_of_post {acc : UInt64} {b : UInt8} {r : Bool}
    (hdt : isAsciiDigit b = true) (hp : canAppendDecDigit.Post acc (b - asciiZero).toUInt64 r) :
    r = decide (acc.toNat * 10 + (b.toNat - asciiZero.toNat) < 2 ^ 64) := by
  obtain ⟨_, hsub, _⟩ := dec_digit_facts hdt
  simpa only [canAppendDecDigit.Post, UInt8.toNat_toUInt64, hsub] using hp

private theorem parseDecTail_mul_toNat {acc : UInt64} {b : UInt8}
    (hfit : acc.toNat * 10 + (b.toNat - asciiZero.toNat) < 2 ^ 64) :
    (acc * 10).toNat = acc.toNat * 10 := by
  rw [UInt64.toNat_mul]
  simp only [UInt64.reduceToNat]
  exact Nat.mod_eq_of_lt (by omega)

private theorem decide_eq_false_of_bang {p : Prop} [Decidable p] {r : Bool} (hr : r = decide p)
    (hb : (!r) = true) : ¬p :=
  of_decide_eq_false (hr.symm.trans (Codec.eq_false_of_bang hb))

private theorem decide_eq_true_of_not_bang {p : Prop} [Decidable p] {r : Bool} (hr : r = decide p)
    (hb : ¬(!r) = true) : p :=
  of_decide_eq_true (hr.symm.trans (Codec.eq_true_of_not_bang hb))

private theorem parseDecTail_step_false {init acc : UInt64} {bs : List UInt8} {k : Nat}
    (hk : k < bs.length) (hprev : ParseDecTailInv init.toNat bs k acc false) :
    ParseDecTailInv init.toNat bs (k + 1) acc false := by
  refine ⟨(fun h => by cases h), fun _ => ?_⟩
  simp only [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some]
  exact parseDecDigitsAux_none_append _ init.toNat_lt (hprev.2 rfl)

/-- Evidence for a single digit-append check in `parseDecTail`. This is proof-only evidence. -/
private structure ParseDecTailCall (init acc : UInt64) (bs : List UInt8) (k : Nat) (r : Bool) :
    Prop where
  /-- The step index lies within `bs`. -/
  inRange : k < bs.length
  /-- The prefix before `k` parsed to `acc`. -/
  prevOk : parseDecDigitsAux init.toNat (bs.take k) = some acc
  /-- The byte at `k` is an ASCII decimal digit. -/
  isDigit : isAsciiDigit (bs[k]'inRange) = true
  /-- `canAppendDecDigit` returned `r` for this byte. -/
  canAppend : canAppendDecDigit.Post acc (bs[k]'inRange - asciiZero).toUInt64 r

private theorem parseDecTail_step_overflow {init acc : UInt64} {bs : List UInt8} {k : Nat}
    {r : Bool} (hc : ParseDecTailCall init acc bs k r) (hb : (!r) = true) :
    ParseDecTailInv init.toNat bs (k + 1) acc false := by
  obtain ⟨_, _, hpd⟩ := dec_digit_facts hc.isDigit
  exact
    parseDecTail_step_none hc.inRange hc.prevOk
      (Or.inr ⟨_, hpd, decide_eq_false_of_bang (canAppend_of_post hc.isDigit hc.canAppend) hb⟩)

private theorem parseDecTail_step_ok {init acc : UInt64} {bs : List UInt8} {k : Nat} {r : Bool}
    (hc : ParseDecTailCall init acc bs k r) (hb : ¬(!r) = true) :
    ParseDecTailInv init.toNat bs (k + 1) (acc * 10 + (bs[k]'hc.inRange - asciiZero).toUInt64)
      true :=
  parseDecTail_step_some hc.inRange hc.prevOk
    ⟨hc.isDigit, decide_eq_true_of_not_bang (canAppend_of_post hc.isDigit hc.canAppend) hb⟩

private theorem parseDecTail_step_non_digit {init acc : UInt64} {bs : List UInt8} {k : Nat}
    (hk : k < bs.length) (hprev : parseDecDigitsAux init.toNat (bs.take k) = some acc)
    (hnf : isAsciiDigit (bs[k]'hk) = false) : ParseDecTailInv init.toNat bs (k + 1) acc false :=
  parseDecTail_step_none hk hprev (Or.inl (by simp [parseDecDigitSpec, hnf]))

private theorem parseDecTail_digit_pre {acc : UInt64} {b : UInt8} (hdt : isAsciiDigit b = true) :
    Scalar.toNat asciiZero ≤ Scalar.toNat b ∧
      canAppendDecDigit.Pre acc (b - asciiZero).toUInt64 := by
  obtain ⟨hbd, hsub, _⟩ := dec_digit_facts hdt
  have h0 := asciiZero_toNat
  have h9 := asciiNine_toNat
  refine ⟨by simpa [Scalar.toNat] using hbd.1, ?_⟩
  simp only [canAppendDecDigit.Pre, UInt8.toNat_toUInt64, hsub]
  omega

private theorem parseDecTail_mul_add_fit {acc : UInt64} {b : UInt8} {r : Bool}
    (hdt : isAsciiDigit b = true) (hp : canAppendDecDigit.Post acc (b - asciiZero).toUInt64 r)
    (hb : ¬(!r) = true) :
    Scalar.toNat acc * Scalar.toNat (10 : UInt64) < 2 ^ 64 ∧
      Scalar.toNat (acc * 10) + Scalar.toNat (b - asciiZero).toUInt64 < 2 ^ 64 := by
  obtain ⟨_, hsub, _⟩ := dec_digit_facts hdt
  have hfit := decide_eq_true_of_not_bang (canAppend_of_post hdt hp) hb
  have hmul := parseDecTail_mul_toNat hfit
  simp only [Scalar.toNat, UInt64.reduceToNat, hmul, UInt8.toNat_toUInt64, hsub]
  omega

private theorem parseDecTail_exit_ok {tail : Slice UInt8} {init acc : UInt64} {valid : Bool}
    (hinv :
      ParseDecTailInv init.toNat tail.toList
        ({ lo := 0, hi := tail.toList.length } : Range usize).toList.length acc valid)
    (ht : valid = true) : parseDecTail.Post tail init (ok acc) := by
  unfold parseDecTail.Post
  rw [range_usize_length] at hinv
  exact Codec.reader_ok_branch (by simpa only [List.take_length] using hinv.1 ht)

private theorem parseDecTail_exit_err {tail : Slice UInt8} {init acc : UInt64} {valid : Bool}
    (hinv :
      ParseDecTailInv init.toNat tail.toList
        ({ lo := 0, hi := tail.toList.length } : Range usize).toList.length acc valid)
    (hf : ¬valid = true) : parseDecTail.Post tail init (err ()) := by
  unfold parseDecTail.Post
  rw [range_usize_length] at hinv
  exact
    Codec.reader_err_branch
      (by simpa only [List.take_length] using hinv.2 (Bool.eq_false_iff.mpr hf))

mp prove parseDecTail by
  mp_vcgen
  all_goals try exact trivial
  all_goals
    try
      obtain ⟨hbEq, hlen⟩ := Range.split_usize hsplit
      have hlt : pref.length < tail.toList.length := by omega
  all_goals
    try
      have hbi : tail.toVector[b]'(by omega) = tail.toList[pref.length]'hlt := by
        simp [Slice.toVector, hbEq]
  case loop_entry.b =>
    exact ⟨fun _ => by simp [parseDecDigitsAux, UInt64.ofNat_toNat], fun h => by cases h⟩
  case
    loop_step.b.then.then =>
    have hnf := checkDecDigit_false (by simpa [Nat.zero_add, hbi] using h_checkDecDigit) h_then_2
    simp only [List.length_append, List.length_singleton]
    exact parseDecTail_step_non_digit hlt (hinv.1 h_then) hnf
  case
    loop_step.b.then.else.then =>
    have hdt := checkDecDigit_true (by simpa [Nat.zero_add, hbi] using h_checkDecDigit) h_else
    simp only [List.length_append, List.length_singleton]
    exact
      parseDecTail_step_overflow
        ⟨hlt, hinv.1 h_then, hdt, by simpa only [Nat.zero_add, hbi] using h_canAppendDecDigit⟩
        h_then_2
  case
    loop_step.b.then.else.else =>
    have hdt := checkDecDigit_true (by simpa [Nat.zero_add, hbi] using h_checkDecDigit) h_else
    rw [h_then]
    simp only [List.length_append, List.length_singleton, Nat.zero_add, hbi]
    exact
      parseDecTail_step_ok
        ⟨hlt, hinv.1 h_then, hdt, by simpa only [Nat.zero_add, hbi] using h_canAppendDecDigit⟩
        h_else_2
  case loop_step.b.else =>
    rw [Bool.eq_false_iff.mpr h_else] at hinv ⊢
    simp only [List.length_append, List.length_singleton]
    exact parseDecTail_step_false hlt hinv
  case loop_exit.b.then => exact parseDecTail_exit_ok hinv h_then
  case loop_exit.b.else => exact parseDecTail_exit_err hinv h_else
  all_goals try mp_arith [Span.start]
  all_goals
    try simp only [Span.start]
    have hdt := checkDecDigit_true h_checkDecDigit h_else
    have hpre := parseDecTail_digit_pre (acc := acc') hdt
    dsimp only [asciiZero] at hpre
  all_goals
    try
      obtain ⟨_h1, _h2⟩ := hpre
      mp_arith [canAppendDecDigit.Pre, UInt8.reduceToNat]
  all_goals
    have hfit := parseDecTail_mul_add_fit hdt h_canAppendDecDigit h_else_2
    dsimp only [asciiZero] at hfit
    obtain ⟨_h1, _h2⟩ := hfit
    mp_arith [UInt64.reduceToNat]

private theorem parseDecU64Spec_of_bad_head {bs : List UInt8} (hpos : 0 < bs.length)
    (hnf : isAsciiDigit (bs[0]'hpos) = false) : parseDecU64Spec bs = none := by
  have hnd : parseDecDigitSpec (bs[0]'hpos) = none := by simp [parseDecDigitSpec, hnf]
  cases bs with
  | nil => simp at hpos
  | cons b rest =>
    simp only [List.getElem_cons_zero] at hnd
    cases rest <;> simp [parseDecU64Spec, hnd]

private theorem parseDecU64Spec_of_zero_head {bs : List UInt8} (hpos : 0 < bs.length)
    (hb0 : bs[0]'hpos = asciiZero) :
    parseDecU64Spec bs = if bs.length = 1 then some 0 else none := by
  cases bs with
  | nil => simp at hpos
  | cons b rest =>
    simp only [List.getElem_cons_zero] at hb0
    subst hb0
    cases rest with
    | nil => decide
    | cons _ _ => simp [parseDecU64Spec, parseDecDigitSpec, isAsciiDigit, asciiZero, asciiNine]

-- Parse a canonical ASCII unsigned 64-bit decimal slice into a `UInt64`, rejecting empty input,
-- leading zeros, non-digits, and values exceeding `2^64 - 1`.
public mp def parseDecU64 (s : &[UInt8]) ensures
  (∀ v, result = ok v → parseDecU64Spec s.toList = some v) ∧
    (result = err () → parseDecU64Spec s.toList = none) :
  Result Unit UInt64 := do
  if s.len == 0 then
    return err ()
  let b0 := s[0]
  if !checkDecDigit b0 then
    return err ()
  if b0 == '0' then
    if s.len == 1 then
      return ok 0
    else
      return err ()
  let d0 : UInt64 := (b0 - '0').toUInt64
  return parseDecTail (&s[1...<s.len]) d0

private theorem parseDecU64_tail_eq {s x : Slice UInt8} (hpos : 0 < s.toList.length)
    (hdt : isAsciiDigit (s.toList[0]'hpos) = true)
    (hne0 : ¬(s.toVector[0]'hpos == asciiZero) = true) (hx : x.toList = s.toList.drop 1) :
    parseDecU64Spec s.toList =
      parseDecDigitsAux (s.toVector[0]'hpos - asciiZero).toUInt64.toNat x.toList := by
  obtain ⟨_, hsub8, hpd⟩ := dec_digit_facts hdt
  have hnz : (s.toList[0]'hpos).toNat ≠ asciiZero.toNat := fun heq =>
    hne0
      (by
        rw [beq_iff_eq, slice_vec0 hpos]
        exact UInt8.toNat_inj.mp heq)
  rw [slice_vec0 hpos, UInt8.toNat_toUInt64, hsub8, hx]
  exact parseDecU64Spec_eq_tail hpos hpd (by omega)

mp prove parseDecU64 by
  mp_vcgen
  all_goals try exact trivial
  case post.then =>
    unfold parseDecU64.Post
    have hnil : s.toList = [] :=
      List.eq_nil_of_length_eq_zero (by simpa [Slice.len, beq_iff_eq] using h_then)
    exact Codec.reader_err_branch (by simp [hnil, parseDecU64Spec])
  case post.else.then =>
    unfold parseDecU64.Post
    have hpos := slice_len_pos h_else
    have hnf : isAsciiDigit (s.toList[0]'hpos) = false := by
      rw [← slice_vec0 hpos]
      exact checkDecDigit_false (by simpa [Nat.zero_add] using h_checkDecDigit) h_then
    exact Codec.reader_err_branch (parseDecU64Spec_of_bad_head hpos hnf)
  case post.else.else.then.then =>
    unfold parseDecU64.Post
    have hlen1 : s.toList.length = 1 := by simpa [Slice.len, beq_iff_eq] using h_then_2
    have hb0 : s.toList[0]'(by omega) = asciiZero := by
      simpa [Slice.toVector, beq_iff_eq] using h_then
    exact Codec.reader_ok_branch (by rw [parseDecU64Spec_of_zero_head (by omega) hb0, if_pos hlen1])
  case post.else.else.then.else =>
    unfold parseDecU64.Post
    have hpos := slice_len_pos h_else
    have hne1 : s.toList.length ≠ 1 := by simpa [Slice.len, beq_iff_eq] using h_else_3
    have hb0 : s.toList[0]'hpos = asciiZero := by simpa [Slice.toVector, beq_iff_eq] using h_then
    exact Codec.reader_err_branch (by rw [parseDecU64Spec_of_zero_head hpos hb0, if_neg hne1])
  case post.else.else.else =>
    have hpos := slice_len_pos h_else
    exact ⟨by omega, s.bounded⟩
  case post.else.else.else =>
    unfold parseDecU64.Post
    have hpos := slice_len_pos h_else
    have hdt : isAsciiDigit (s.toList[0]'hpos) = true := by
      rw [← slice_vec0 hpos]
      exact checkDecDigit_true (by simpa [Nat.zero_add] using h_checkDecDigit) h_else_2
    rw [parseDecU64_tail_eq hpos hdt h_else_3 (Codec.slice_tail_reborrow_eq ‹_›)]
    exact h_parseDecTail
  all_goals
    first
    | ( have _hdt := checkDecDigit_true (by simpa [Nat.zero_add] using h_checkDecDigit) h_else_2
        obtain ⟨_, _, _⟩ := dec_digit_facts _hdt
        mp_arith [UInt8.reduceToNat, asciiZero_toNat, asciiNine_toNat])
    | mp_arith [Span.start]

/-! ## Executable signed decimal `mp def`s -/

private theorem formatDecI64_neg_take {dst : Slice UInt8} {v : Vector UInt8 dst.toList.length}
    {m n : Nat} {a : Vector UInt8 m} (h1 : 1 ≤ dst.toList.length)
    (hv :
      if 0 + 1 = 0 ∧ dst.toList.length - 1 = dst.toList.length then v.toList = a.toList
      else
        v.toList =
          dst.toVector.toList.take (0 + 1) ++ a.toList ++
            dst.toVector.toList.drop (0 + 1 + (dst.toList.length - 1))) :
    ((v.set 0 asciiMinus (by omega)).toList.take (n + 1)) = asciiMinus :: a.toList.take n := by
  simp only [Nat.zero_add, show ¬(1 = 0) by omega, false_and, ↓reduceIte,
    Slice.toList_toVector] at hv
  have hdrop : dst.toList.drop (1 + (dst.toList.length - 1)) = [] :=
    List.drop_eq_nil_of_le (by omega)
  have htake1 : (dst.toList.take 1).length = 1 := by
    simp only [List.length_take]
    omega
  rw [hdrop, List.append_nil] at hv
  rw [Vector.toList_set, hv]
  cases ht1 : dst.toList.take 1 with
  | nil => simp [ht1] at htake1
  | cons c cs =>
    cases cs with
    | cons _ _ => simp [ht1] at htake1
    | nil => simp

private theorem formatDecI64_neg_err_unchanged {dst x : Slice UInt8}
    {v : Vector UInt8 dst.toList.length} {a : Vector UInt8 x.toList.length}
    (h1 : 1 ≤ dst.toList.length)
    (hre :
      (if 0 + 1 = 0 ∧ dst.toList.length - 1 = dst.toList.length then x.toList = dst.toVector.toList
        else x.toList = (dst.toVector.toList.drop (0 + 1)).take (dst.toList.length - 1)) ∧
        (if 0 + 1 = 0 ∧ dst.toList.length - 1 = dst.toList.length then v.toList = a.toList
        else
          v.toList =
            dst.toVector.toList.take (0 + 1) ++ a.toList ++
              dst.toVector.toList.drop (0 + 1 + (dst.toList.length - 1))))
    (ha : a.toList = x.toList) : v.toList = dst.toList := by
  have hx' : x.toList = dst.toList.drop 1 := Codec.slice_tail_reborrow_eq hre.1
  have hv := hre.2
  simp only [Nat.zero_add, show ¬(1 = 0) by omega, false_and, ↓reduceIte,
    Slice.toList_toVector] at hv
  have hdrop : dst.toList.drop (1 + (dst.toList.length - 1)) = [] :=
    List.drop_eq_nil_of_le (by omega)
  rw [hv, ha, hx', hdrop, List.append_nil, List.take_append_drop]

-- Format `x` as canonical ASCII signed decimal into `dst`, returning the number of bytes written
-- (`1..20`, handling `INT64_MIN` without overflow), or `err ()` (leaving `dst` unchanged) if `dst`
-- is too small.
public mp def formatDecI64 (x : Int64) (dst : &mut [UInt8]) ensures
  (∀ n,
      result = ok n →
        n = (formatDecI64Spec (Int64.ofInt x)).length ∧
          1 ≤ n ∧
          n ≤ maxDecI64Len ∧ n ≤ dst.len ∧ dst'.toList.take n = formatDecI64Spec (Int64.ofInt x)) ∧
    (result = err () →
      dst.len < (formatDecI64Spec (Int64.ofInt x)).length ∧ dst'.toList = dst.toList) :
  Result Unit usize := do
  if x ≥ 0 then
    return formatDecU64 (bitsToUInt64 x) (&mut dst)
  else
    if dst.len < 1 then
      return err ()
    let mag : UInt64 := 0 -% bitsToUInt64 x
    match formatDecU64 mag (&mut dst[1...<dst.len]) with
    | err _ =>
      return err ()
    | ok n =>
      dst[0] := '-'
      return ok (n + 1)

private theorem i64_lt_zero_of_not_ge {x : Int64} (h : ¬decide (0 ≤ x) = true) : x < 0 := by
  have : ¬(0 ≤ x) := fun hle => h (decide_eq_true hle)
  rw [Int64.le_iff_toInt_le, Int64.toInt_zero] at this
  rw [Int64.lt_iff_toInt_lt, Int64.toInt_zero]
  omega

private theorem formatDecI64Spec_of_neg {x : Int64} (h : x < 0) :
    formatDecI64Spec (Int64.ofInt x.toInt) = asciiMinus :: formatDecU64Spec (0 - x.toUInt64) := by
  rw [Int64.ofInt_toInt]
  simp [formatDecI64Spec, h]

private theorem formatDecI64Spec_of_ge {x : Int64} (h : decide (0 ≤ x) = true) :
    formatDecI64Spec (Int64.ofInt x.toInt) = formatDecU64Spec x.toUInt64 := by
  have hge : 0 ≤ x.toInt := by simpa [Int64.le_iff_toInt_le] using of_decide_eq_true h
  have hnn : ¬(x < 0) := by
    rw [Int64.lt_iff_toInt_lt, Int64.toInt_zero]
    omega
  rw [Int64.ofInt_toInt]
  simp [formatDecI64Spec, hnn]

/-- Evidence bridging a non-negative `formatDecU64` call to `formatDecI64.Post`. This is proof-only
evidence. -/
private structure FormatDecI64Nonneg (x : Int64) (dst : Slice UInt8) (res : Result Unit usize)
    (v : Vector UInt8 dst.toList.length) : Prop where
  /-- The input `x` is non-negative. -/
  isNonneg : decide (0 ≤ x) = true
  /-- A reborrowed slice `xd` and output vector `a` satisfy `formatDecU64.Post` and match `dst`/`v`. -/
  callOk :
    ∃ (xd : Slice UInt8) (a : Vector UInt8 xd.toList.length),
      xd.toList = dst.toList ∧ v.toList = a.toList ∧ formatDecU64.Post x.toUInt64 xd res a

private theorem formatDecI64_nonneg_post {x : Int64} {dst : Slice UInt8} {res : Result Unit usize}
    {v : Vector UInt8 dst.toList.length} (h : FormatDecI64Nonneg x dst res v) :
    formatDecI64.Post x dst res v := by
  unfold formatDecI64.Post
  obtain ⟨xd, a, hrest⟩ := h.callOk
  obtain ⟨hx, hv, hu⟩ := hrest
  rw [formatDecI64Spec_of_ge h.isNonneg]
  refine ⟨fun n hn => ?_, fun herr => ?_⟩
  · obtain ⟨hlen, h1, hrest⟩ := hu.1 n hn
    obtain ⟨h20, hfit, htake⟩ := hrest
    simp only [UInt64.ofNat_toNat, Slice.len, hx] at hlen hfit htake
    exact ⟨hlen, h1, h20, hfit, by simpa [Slice.toList_ofVector, hv] using htake⟩
  · obtain ⟨hlt, heq⟩ := hu.2 herr
    simp only [UInt64.ofNat_toNat, Slice.len, hx] at hlt heq
    exact ⟨hlt, by simpa [Slice.toList_ofVector, hv] using heq⟩

/-- Evidence bridging a negative `formatDecU64` success call to `formatDecI64.Post`. This is
proof-only evidence. -/
private structure FormatDecI64NegOk (x : Int64) (dst : Slice UInt8) (n : usize)
    (v : Vector UInt8 dst.toList.length) : Prop where
  /-- The input `x` is strictly negative. -/
  isNeg : x < 0
  /-- The destination buffer has space for the leading `'-'`. -/
  hasSignRoom : 1 ≤ dst.toList.length
  /-- A tail reborrow `xd` and output `a` formatted `0 - x.toUInt64` and merged into `v`. -/
  tailOk :
    ∃ (xd : Slice UInt8) (a : Vector UInt8 xd.toList.length),
      xd.toList = dst.toList.drop 1 ∧
        ((v.set 0 asciiMinus (by omega)).toList.take (n + 1)) = asciiMinus :: a.toList.take n ∧
        formatDecU64.Post (0 - x.toUInt64) xd (ok n) a

private theorem formatDecI64_neg_ok_post {x : Int64} {dst : Slice UInt8} {n : usize}
    {v : Vector UInt8 dst.toList.length} (h : FormatDecI64NegOk x dst n v) :
    formatDecI64.Post x dst (ok (n + 1))
      (v.set 0 asciiMinus (Nat.lt_of_lt_of_le Nat.zero_lt_one h.hasSignRoom)) := by
  unfold formatDecI64.Post
  have h1 := h.hasSignRoom
  obtain ⟨xd, a, hrest⟩ := h.tailOk
  obtain ⟨hx, htake, hu⟩ := hrest
  obtain ⟨hlen, hge1, hrest2⟩ := hu.1 n rfl
  obtain ⟨_, hfit, htk⟩ := hrest2
  simp only [Slice.len, UInt64.ofNat_toNat, hx, List.length_drop] at hlen hfit htk
  have hle19 := formatDecU64Spec_length_le_19 (i64_toUInt64_neg_bounds h.isNeg).2
  have hspec := formatDecI64Spec_of_neg h.isNeg
  refine Codec.reader_ok_branch ⟨?_, by omega, by omega, ?_, ?_⟩
  · rw [hspec, List.length_cons]
    omega
  · simp only [Slice.len]
    omega
  · rw [hspec, htake, htk]

mp prove formatDecI64 by
  mp_vcgen
  all_goals try exact trivial
  all_goals try exact ⟨by omega, dst.bounded⟩
  case post.then =>
    have hx := ‹if _ then x.toList = _ else _›
    simp only [Nat.zero_add, Nat.sub_zero, and_self, ite_true, Slice.toList_toVector] at hx
    simp only [Slice.toList_ofVector, Vector.length_toList, Slice.len, hx]
    exact ⟨by omega, by omega⟩
  case post.then =>
    have hx := ‹if _ then x.toList = _ else _›
    simp only [Nat.zero_add, Nat.sub_zero, and_self, ite_true, Slice.toList_toVector] at hx
    have hv := ‹if 0 + 0 = 0 ∧ dst.toList.length - 0 = dst.toList.length then a.toList = _ else _›
    simp only [Nat.zero_add, Nat.sub_zero, and_self, ite_true, Slice.toList_ofVector] at hv
    exact formatDecI64_nonneg_post ⟨h_then, _, _, hx, hv, h_formatDecU64⟩
  case post.else.then =>
    unfold formatDecI64.Post
    have h0 : dst.toList.length < 1 := of_decide_eq_true h_then
    have h1 := (formatDecI64Spec_length_bounds (Int64.ofInt x.toInt)).1
    refine Codec.reader_err_branch ⟨?_, Slice.toList_toVector dst⟩
    simp only [Slice.len]
    omega
  case post.else.else =>
    have hx' := Codec.slice_tail_reborrow_eq ‹_›
    simp only [Slice.toList_ofVector, Vector.length_toList, Slice.len, hx', List.length_drop]
    exact ⟨by mp_arith, trivial⟩
  case post.else.else.err =>
    unfold formatDecI64.Post
    have h1 : 1 ≤ dst.toList.length := by mp_arith
    have hx' := Codec.slice_tail_reborrow_eq ‹_›
    obtain ⟨hlt, ha⟩ := h_formatDecU64.2 ‹_›
    simp only [Slice.len, hx', List.length_drop, UInt64.ofNat_toNat] at hlt
    refine Codec.reader_err_branch ⟨?_, formatDecI64_neg_err_unchanged h1 ⟨‹_›, ‹_›⟩ ha⟩
    rw [formatDecI64Spec_of_neg (i64_lt_zero_of_not_ge h_else), List.length_cons]
    simp only [Slice.len]
    omega
  case post.else.else.ok =>
    have h1 : 1 ≤ dst.toList.length := by mp_arith
    exact
      formatDecI64_neg_ok_post
        ⟨i64_lt_zero_of_not_ge h_else, h1, _, _, Codec.slice_tail_reborrow_eq ‹_›,
          formatDecI64_neg_take h1 ‹_›, by simpa only [‹_ = ok _›] using h_formatDecU64⟩
  all_goals
    first
    | ( obtain ⟨_, _, hrest⟩ := h_formatDecU64.1 _ ‹_›
        obtain ⟨_, _hfit, _⟩ := hrest
        have _hx' := Codec.slice_tail_reborrow_eq ‹_›
        mp_arith [Slice.len, _hx', List.length_drop, Span.start])
    | mp_arith [Span.start]

-- Parse a canonical ASCII signed 64-bit decimal slice into an `Int64`, handling `INT64_MIN`
-- without overflow and rejecting `"-0"`, `'+'`, leading zeros, non-digits, and out-of-range values.
public mp def parseDecI64 (s : &[UInt8]) ensures
  (∀ v, result = ok v → parseDecI64Spec s.toList = some v) ∧
    (result = err () → parseDecI64Spec s.toList = none) :
  Result Unit Int64 := do
  if s.len == 0 then
    return err ()
  if s[0] == '-' then
    match parseDecU64 (&s[1...<s.len]) with
    | err _ =>
      return err ()
    | ok mag =>
      if mag == 0 then
        return err ()
      if mag > i64MinMag then
        return err ()
      return ok (bitsToInt64 (0 -% mag))
  else
    match parseDecU64 s with
    | err _ =>
      return err ()
    | ok mag =>
      if mag > i64MaxMag then
        return err ()
      return ok (bitsToInt64 mag)

private theorem parseDecI64Spec_of_head_minus {bs : List UInt8} (hpos : 0 < bs.length)
    (h0 : bs[0]'hpos = asciiMinus) :
    parseDecI64Spec bs =
      match parseDecU64Spec (bs.drop 1) with
      | none => none
      | some mag => if 0 < mag ∧ mag ≤ i64MinMag then some (0 - mag).toInt64 else none := by
  cases bs with
  | nil => simp at hpos
  | cons b rest =>
    simp only [List.getElem_cons_zero] at h0
    subst h0
    simp [parseDecI64Spec]

private theorem parseDecI64Spec_of_head_ne_minus {bs : List UInt8} (hpos : 0 < bs.length)
    (h0 : (bs[0]'hpos == asciiMinus) = false) :
    parseDecI64Spec bs =
      match parseDecU64Spec bs with
      | none => none
      | some mag => if mag ≤ i64MaxMag then some mag.toInt64 else none := by
  cases bs with
  | nil => simp at hpos
  | cons b rest =>
    simp only [List.getElem_cons_zero] at h0
    simp [parseDecI64Spec, h0]

private theorem parseDecI64_minus_spec {s x : Slice UInt8} {res : Option UInt64}
    (hpos : 0 < s.toList.length) (hb : (s.toVector[0]'hpos == asciiMinus) = true)
    (hx :
      if 0 + 1 = 0 ∧ s.toList.length - 1 = s.toList.length then x.toList = s.toVector.toList
      else x.toList = (s.toVector.toList.drop (0 + 1)).take (s.toList.length - 1))
    (hp : parseDecU64Spec x.toList = res) :
    parseDecI64Spec s.toList =
      match res with
      | none => none
      | some mag => if 0 < mag ∧ mag ≤ i64MinMag then some (0 - mag).toInt64 else none := by
  have hb0 : s.toList[0]'hpos = asciiMinus := by simpa [Slice.toVector, beq_iff_eq] using hb
  rw [parseDecI64Spec_of_head_minus hpos hb0, ← Codec.slice_tail_reborrow_eq hx]
  cases res <;> simp [hp]

private theorem parseDecI64_pos_spec {s x : Slice UInt8} {res : Option UInt64}
    (hpos : 0 < s.toList.length) (hb : ¬(s.toVector[0]'hpos == asciiMinus) = true)
    (hx :
      if 0 = 0 ∧ s.toList.length = s.toList.length then x.toList = s.toVector.toList
      else x.toList = (s.toVector.toList.drop 0).take s.toList.length)
    (hp : parseDecU64Spec x.toList = res) :
    parseDecI64Spec s.toList =
      match res with
      | none => none
      | some mag => if mag ≤ i64MaxMag then some mag.toInt64 else none := by
  have hb0 : (s.toList[0]'hpos == asciiMinus) = false := by
    rw [Bool.eq_false_iff]
    simpa [Slice.toVector] using hb
  rw [parseDecI64Spec_of_head_ne_minus hpos hb0, ← Codec.slice_reborrow_eq hx]
  cases res <;> simp [hp]

private theorem parseDecI64_neg_zero {bs : List UInt8} {mag : UInt64}
    (hs : parseDecI64Spec bs = if 0 < mag ∧ mag ≤ i64MinMag then some (0 - mag).toInt64 else none)
    (hz : (mag == 0) = true) : parseDecI64Spec bs = none := by
  rw [hs]
  simp [beq_iff_eq.mp hz]

private theorem parseDecI64_neg_overflow {bs : List UInt8} {mag : UInt64}
    (hs : parseDecI64Spec bs = if 0 < mag ∧ mag ≤ i64MinMag then some (0 - mag).toInt64 else none)
    (hgt : ¬(mag ≤ i64MinMag)) : parseDecI64Spec bs = none := by
  rw [hs]
  simp [hgt]

private theorem parseDecI64_neg_ok {bs : List UInt8} {mag : UInt64}
    (hs : parseDecI64Spec bs = if 0 < mag ∧ mag ≤ i64MinMag then some (0 - mag).toInt64 else none)
    (hne : ¬(mag == 0) = true) (hle : mag ≤ i64MinMag) :
    parseDecI64Spec bs = some (0 - mag).toInt64 := by
  have hpos : 0 < mag := by
    have hnz : mag.toNat ≠ 0 := fun h => hne (beq_iff_eq.mpr (UInt64.toNat_inj.mp h))
    rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_zero]
    omega
  rw [hs]
  simp [hpos, hle]

mp prove parseDecI64 by
  mp_vcgen
  all_goals try exact trivial
  all_goals try exact ⟨by omega, s.bounded⟩
  all_goals
    try
      fail_if_success unfold parseDecI64.Post
      mp_arith [Span.start]
  all_goals unfold parseDecI64.Post
  case
    post.then =>
    have hnil := List.eq_nil_of_length_eq_zero (by simpa [Slice.len, beq_iff_eq] using h_then)
    exact Codec.reader_err_branch (by simp [hnil, parseDecI64Spec])
  case post.else.then.parseDecU64_err =>
    exact
      Codec.reader_err_branch
        (parseDecI64_minus_spec (slice_len_pos h_else) h_then ‹_› (h_parseDecU64.2 ‹_›))
  case
    post.else.then.parseDecU64_ok.then =>
    have hs := parseDecI64_minus_spec (slice_len_pos h_else) h_then ‹_› (h_parseDecU64.1 _ ‹_›)
    exact Codec.reader_err_branch (parseDecI64_neg_zero hs h_then_2)
  case
    post.else.then.parseDecU64_ok.else.then =>
    have hs := parseDecI64_minus_spec (slice_len_pos h_else) h_then ‹_› (h_parseDecU64.1 _ ‹_›)
    exact Codec.reader_err_branch (parseDecI64_neg_overflow hs (by mp_arith [i64MinMag_toNat]))
  case
    post.else.then.parseDecU64_ok.else.else =>
    have hs := parseDecI64_minus_spec (slice_len_pos h_else) h_then ‹_› (h_parseDecU64.1 _ ‹_›)
    exact Codec.reader_ok_branch (parseDecI64_neg_ok hs h_else_2 (by mp_arith [i64MinMag_toNat]))
  case post.else.else.parseDecU64_err =>
    exact
      Codec.reader_err_branch
        (parseDecI64_pos_spec (slice_len_pos h_else) h_else_2 ‹_› (h_parseDecU64.2 ‹_›))
  case
    post.else.else.parseDecU64_ok.then =>
    have hs := parseDecI64_pos_spec (slice_len_pos h_else) h_else_2 ‹_› (h_parseDecU64.1 _ ‹_›)
    have hgt : ¬(‹UInt64› ≤ i64MaxMag) := by mp_arith [i64MaxMag_toNat]
    refine Codec.reader_err_branch ?_
    rw [hs]
    simp [hgt]
  case
    post.else.else.parseDecU64_ok.else =>
    have hs := parseDecI64_pos_spec (slice_len_pos h_else) h_else_2 ‹_› (h_parseDecU64.1 _ ‹_›)
    have hle : ‹UInt64› ≤ i64MaxMag := by mp_arith [i64MaxMag_toNat]
    refine Codec.reader_ok_branch ?_
    rw [hs]
    simp [hle]

/-! ## Executable lowercase hexadecimal `mp def`s -/

-- Encode a 4-bit nibble `0..15` to its lowercase ASCII hex digit.
private mp def hexDigit (n : UInt8) requires n < 16 ensures
  result = (hexNibbleByte (UInt8.ofNat n)).toNat : UInt8 := do
  if n < 10 then
    return n + '0'
  else
    return n - 10 + 'a'

mp prove hexDigit by
  mp_vc [hexDigit.Pre, hexDigit.Post]
  case
    post.then =>
    rw [UInt8.ofNat_toNat, hexNibbleByte_toNat ‹_›, ite_eq_left ‹_›, UInt8.toNat_add]
    have hz := asciiZero_toNat
    change (n.toNat + asciiZero.toNat) % 256 = asciiZero.toNat + n.toNat
    omega
  case
    post.else =>
    have hsub : (n - 10).toNat = n.toNat - 10 :=
      u8_sub_toNat
        (by
          simp only [UInt8.reduceToNat]
          omega)
    rw [UInt8.ofNat_toNat, hexNibbleByte_toNat ‹_›, ite_eq_right (by omega), UInt8.toNat_add, hsub]
    have ha := asciiLowerA_toNat
    change (n.toNat - 10 + asciiLowerA.toNat) % 256 = asciiLowerA.toNat - 10 + n.toNat
    omega
  all_goals
    try
      have _hsub : (n - 10).toNat = n.toNat - 10 :=
        u8_sub_toNat
          (by
            simp only [UInt8.reduceToNat]
            omega)
    mp_arith [UInt8.reduceToNat]

-- Encode `src` as lowercase ASCII hexadecimal into `dst`, returning `2 * src.len` on success,
-- or `err ()` (leaving `dst` unchanged) if `dst.len < 2 * src.len`.
public mp def encodeHex (src : &[UInt8]) (dst : &mut [UInt8]) ensures
  (∀ n,
      result = ok n →
        n = (formatHexBytesSpec src.toList).length ∧
          n ≤ dst.len ∧ dst'.toList.take n = formatHexBytesSpec src.toList) ∧
    (result = err () →
      dst.len < (formatHexBytesSpec src.toList).length ∧ dst'.toList = dst.toList) :
  Result Unit usize := do
  if dst.len / 2 < src.len then
    return err ()
  let mut idx : usize := 0
  for b in src
      invariant pref _ =>
      idx' = pref.length ∧
        dst'.toList.take (2 * pref.length) = formatHexBytesSpec (src.toList.take pref.length) do
    let hi : UInt8 := (b.toUInt64 >>> 4).toUInt8
    let lo : UInt8 := b &&& hexNibbleMask
    dst[2 * idx] := hexDigit hi
    dst[2 * idx + 1] := hexDigit lo
    idx := idx + 1
  return ok (2 * src.len)

mp prove encodeHex by
  mp_vcgen
  all_goals try exact trivial
  all_goals try have hsp := Range.split_usize hsplit
  case post.then =>
    unfold encodeHex.Post
    have := of_decide_eq_true h_then
    refine Codec.reader_err_branch ⟨?_, Slice.toList_toVector dst⟩
    rw [formatHexBytesSpec_length]
    simp only [Slice.len]
    omega
  case loop_entry.b.else => exact ⟨rfl, by simp [formatHexBytesSpec]⟩
  case loop_step.b.else =>
    have hlt : pref.length < src.toList.length := by omega
    have hbi : src.toVector[b]'(by omega) = src.toList[pref.length]'hlt := by
      simp [Slice.toVector, hsp.1]
    rcases hinv with ⟨hidx, htake⟩
    simp only [hexDigit.Post, Nat.zero_add, hbi, u8_hi_nibble_eq,
      UInt8.ofNat_toNat] at h_hexDigit h_hexDigit_2
    refine ⟨by simp [hidx], ?_⟩
    simp only [List.length_append, List.length_singleton, List.take_add_one,
      List.getElem?_eq_getElem hlt, Option.toList_some, formatHexBytesSpec_append, Nat.zero_add,
      UInt8.toNat_inj.mp h_hexDigit, UInt8.toNat_inj.mp h_hexDigit_2]
    rw [show 2 * (pref.length + 1) = (2 * pref.length + 1) + 1 by omega]
    let d1 := hexNibbleByte ((src.toList[pref.length]'hlt) >>> 4)
    let d2 := hexNibbleByte ((src.toList[pref.length]'hlt) &&& hexNibbleMask)
    have hst2 :=
      Proof.take_set_succ (pos := 2 * pref.length + 1) (dst'.set (2 * idx') d1 (by mp_arith)) d2
        (by mp_arith)
    have hst1 := Proof.take_set_succ (pos := 2 * pref.length) dst' d1 (by mp_arith)
    simp only [hidx] at hst2 ⊢
    rw [hst2, hst1, htake, List.append_assoc]
    rfl
  case loop_exit.b.else =>
    unfold encodeHex.Post
    rw [range_usize_length, List.take_length] at hinv
    refine Codec.reader_ok_branch ⟨by rw [formatHexBytesSpec_length], ?_, hinv.2⟩
    simp only [Slice.len]
    mp_arith
  all_goals
    try have _hidx := hinv.1
    try
      have :=
        (src.toVector[b]'(by
              have := hsp.2
              omega)).toNat_lt
    mp_arith [hexDigit.Pre, Span.start, UInt64.toNat_toUInt8, UInt64.toNat_shiftRight,
      UInt8.toNat_toUInt64, UInt64.reduceToNat, Nat.reduceMod, Nat.shiftRight_eq_div_pow,
      Nat.reducePow, u8_and0F_toNat]

-- Decode a validated lowercase ASCII hex digit to its nibble value `0..15`.
private mp def parseHexNibble (b : UInt8) requires isLowerHexDigit (UInt8.ofNat b) = true ensures
  parseHexNibbleSpec (UInt8.ofNat b) = some (UInt8.ofNat result) ∧ result < 16 : UInt8 := do
  if b ≤ '9' then
    return b - '0'
  else
    return b - 'a' + 10

private theorem isLowerHexDigit_bounds {b : UInt8} (h : isLowerHexDigit b = true) :
    (asciiZero.toNat ≤ b.toNat ∧ b.toNat ≤ asciiNine.toNat) ∨
      (asciiLowerA.toNat ≤ b.toNat ∧ b.toNat ≤ asciiLowerF.toNat) := by
  simpa [isLowerHexDigit, UInt8.le_iff_toNat_le] using h

private theorem parseHexNibbleSpec_digit {b : UInt8}
    (h : asciiZero.toNat ≤ b.toNat ∧ b.toNat ≤ asciiNine.toNat) :
    parseHexNibbleSpec b = some (b - asciiZero) := by
  unfold parseHexNibbleSpec
  have h1 : (asciiZero ≤ b && b ≤ asciiNine) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le]
    exact h
  simp [h1]

private theorem parseHexNibbleSpec_lower {b : UInt8}
    (h : asciiLowerA.toNat ≤ b.toNat ∧ b.toNat ≤ asciiLowerF.toNat) :
    parseHexNibbleSpec b = some (b - asciiLowerA + 10) := by
  unfold parseHexNibbleSpec
  have h0 : (asciiZero ≤ b && b ≤ asciiNine) = false := by
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, UInt8.le_iff_toNat_le,
      asciiZero_toNat, asciiNine_toNat, asciiLowerA_toNat, asciiLowerF_toNat] at *
    omega
  have h1 : (asciiLowerA ≤ b && b ≤ asciiLowerF) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le]
    exact h
  simp [h0, h1]

mp prove parseHexNibble by
  mp_vcgen
  all_goals try exact trivial
  all_goals
    have _hbd :=
      isLowerHexDigit_bounds (by simpa [parseHexNibble.Pre, UInt8.ofNat_toNat] using h_pre)
    simp only [asciiZero_toNat, asciiNine_toNat, asciiLowerA_toNat, asciiLowerF_toNat] at _hbd
  case post.then =>
    have hle : b.toNat ≤ asciiNine.toNat := by mp_arith [asciiNine_toNat]
    have hsub : (b - asciiZero).toNat = b.toNat - asciiZero.toNat :=
      u8_sub_toNat (by mp_arith [asciiZero_toNat, asciiNine_toNat])
    mp_step [parseHexNibble.Post, UInt8.ofNat_toNat]
    have hdig : asciiZero.toNat ≤ b.toNat ∧ b.toNat ≤ asciiNine.toNat := by
      simp only [asciiZero_toNat, asciiNine_toNat] at *
      omega
    refine ⟨by simpa [asciiZero] using parseHexNibbleSpec_digit hdig, ?_⟩
    simp only [asciiZero, asciiZero_toNat, asciiNine_toNat] at hsub hdig ⊢
    omega
  case post.else =>
    have hgt : asciiNine.toNat < b.toNat := by mp_arith [asciiNine_toNat]
    have hsub : (b - asciiLowerA).toNat = b.toNat - asciiLowerA.toNat :=
      u8_sub_toNat (by mp_arith [asciiNine_toNat, asciiLowerA_toNat])
    have hadd : (b - asciiLowerA + 10).toNat = b.toNat - asciiLowerA.toNat + 10 := by
      rw [UInt8.toNat_add, hsub]
      simp only [UInt8.reduceToNat, asciiLowerA_toNat, asciiLowerF_toNat] at *
      omega
    mp_step [parseHexNibble.Post, UInt8.ofNat_toNat]
    have hhex : asciiLowerA.toNat ≤ b.toNat ∧ b.toNat ≤ asciiLowerF.toNat := by
      simp only [asciiNine_toNat, asciiLowerA_toNat, asciiLowerF_toNat] at *
      omega
    refine ⟨by simpa [asciiLowerA] using parseHexNibbleSpec_lower hhex, ?_⟩
    simp only [asciiLowerA, asciiLowerA_toNat, asciiLowerF_toNat] at hadd hhex ⊢
    omega
  all_goals
    try
      have _hsub : (b - asciiLowerA).toNat = b.toNat - asciiLowerA.toNat :=
        u8_sub_toNat (by mp_arith [asciiNine_toNat, asciiLowerA_toNat])
      simp only [asciiLowerA, asciiLowerA_toNat] at _hsub
    mp_arith [UInt8.reduceToNat, asciiZero, asciiNine, asciiLowerA, asciiLowerF, asciiZero_toNat,
      asciiNine_toNat, asciiLowerA_toNat, asciiLowerF_toNat]

-- Check whether every byte in `src` is a lowercase ASCII hex digit.
private mp def isAllLowerHex (src : &[UInt8]) ensures result = src.toList.all isLowerHexDigit :
  Bool := do
  let mut ok := true
  for b in src
      invariant pref _ => ok' = (src.toList.take pref.length).all isLowerHexDigit do
    if b < '0' then
      ok := false
    else if b ≤ '9' then
      ok := ok
    else if b < 'a' then
      ok := false
    else if b > 'f' then
      ok := false
  return ok

mp prove isAllLowerHex by
  mp_vc [isAllLowerHex.Post, range_usize_length, Span.start]
  case loop_entry.b => simp
  case loop_exit.b => rwa [List.take_length] at hinv
  all_goals
    first
    | ( have hlt : pref.length < src.toList.length := by omega
        simp only [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some,
          List.all_append, List.all_cons, List.all_nil, Bool.and_true]
        simp only [‹b = pref.length›] at *
        first
        | ( have hf : isLowerHexDigit (src.toList[pref.length]'hlt) = false := by
              simp only [isLowerHexDigit, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
                decide_eq_false_iff_not, UInt8.le_iff_toNat_le, asciiZero_toNat, asciiNine_toNat,
                asciiLowerA_toNat, asciiLowerF_toNat]
              omega
            simp only [hf, Bool.and_false])
        | ( have ht : isLowerHexDigit (src.toList[pref.length]'hlt) = true := by
              simp only [isLowerHexDigit, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
                UInt8.le_iff_toNat_le, asciiZero_toNat, asciiNine_toNat, asciiLowerA_toNat,
                asciiLowerF_toNat]
              omega
            simp only [ht, Bool.and_true]
            exact hinv))
    | mp_arith [Span.start]

private theorem parseHexBytesSpec_append (a b : List UInt8) (ha : a.length % 2 = 0) :
    parseHexBytesSpec (a ++ b) =
      match parseHexBytesSpec a, parseHexBytesSpec b with
      | some pa, some pb => some (pa ++ pb)
      | _, _ => none := by
  match a with
  | [] =>
    simp only [List.nil_append, parseHexBytesSpec]
    cases parseHexBytesSpec b <;> rfl
  | [_] => simp at ha
  |
  hi :: lo :: rest =>
    have hrest : rest.length % 2 = 0 := by
      simp only [List.length_cons] at ha
      omega
    simp only [List.cons_append, parseHexBytesSpec]
    rw [parseHexBytesSpec_append rest b hrest]
    cases parseHexByteSpec hi lo <;> cases parseHexBytesSpec rest <;> cases parseHexBytesSpec b <;>
      rfl

private theorem take_two_step (l : List UInt8) (i : Nat) (hi : 2 * i + 1 < l.length) :
    l.take (2 * (i + 1)) = l.take (2 * i) ++ [l[2 * i]'(by omega), l[2 * i + 1]'hi] := by
  rw [show 2 * (i + 1) = (2 * i + 1) + 1 by omega, List.take_add_one, List.getElem?_eq_getElem hi,
    Option.toList_some, List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some,
    List.append_assoc]
  rfl

private theorem u8_mul16_add_eq {h l : UInt8} (hh : h.toNat < 16) (hl : l.toNat < 16) :
    h * (16 : UInt8) + l = (h <<< 4) ||| l := by
  apply UInt8.toNat_inj.mp
  rw [u8_combine_nibbles hh hl, UInt8.toNat_add, UInt8.toNat_mul]
  simp only [UInt8.reduceToNat]
  rw [Nat.mod_eq_of_lt (by omega : h.toNat * 16 < 256), Nat.mod_eq_of_lt (by omega)]

-- Decode a validated even-length lowercase hex slice `src` into `dst[0..<src.len / 2]`.
private mp def decodeHexUnchecked (src : &[UInt8]) (dst : &mut [UInt8]) requires
  src.len % 2 = 0 ∧ src.len / 2 ≤ dst.len ∧ src.toList.all isLowerHexDigit = true ensures
  parseHexBytesSpec src.toList = some (dst'.toList.take (src.len / 2)) : Unit := do
  let outLen := src.len / 2
  for i in 0...<min outLen sizeMax
      invariant pref _ =>
      parseHexBytesSpec (src.toList.take (2 * min pref.length (src.len / 2))) =
        some (dst'.toList.take (min pref.length (src.len / 2))) do
    let hi := parseHexNibble src[2 * i]
    let lo := parseHexNibble src[2 * i + 1]
    dst[i] := hi * 16 + lo

mp prove decodeHexUnchecked by
  mp_vcgen
  all_goals try exact trivial
  all_goals try have hsp := Range.split_usize hsplit
  case loop_entry.i => simp [parseHexBytesSpec]
  case loop_step.i.then =>
    have hge : src.toList.length / 2 ≤ pref.length := by mp_arith [hsp.1]
    have hbd := src.bounded
    simp only [sizeMax_eq] at hbd
    rw [range_usize_length, Nat.min_eq_right (by omega)]
    rwa [Nat.min_eq_right hge] at hinv
  case loop_step.i.else =>
    have hpre := h_pre
    simp only [decodeHexUnchecked.Pre, Slice.len] at hpre
    have _hi : pref.length < src.toList.length / 2 := by mp_arith [hsp.1]
    have h2i : 2 * pref.length + 1 < src.toList.length := by omega
    have hbi0 : src.toVector[2 * i]'(by omega) = src.toList[2 * pref.length]'(by omega) := by
      simp [Slice.toVector, hsp.1]
    have hbi1 : src.toVector[2 * i + 1]'(by omega) = src.toList[2 * pref.length + 1]'h2i := by
      simp [Slice.toVector, hsp.1]
    rcases h_parseHexNibble with ⟨hp1, hlt1⟩
    rcases h_parseHexNibble_2 with ⟨hp2, hlt2⟩
    simp only [UInt8.ofNat_toNat, Nat.zero_add, hbi0] at hp1
    simp only [UInt8.ofNat_toNat, Nat.zero_add, hbi1] at hp2
    simp only [Nat.min_eq_left (by omega : pref.length ≤ src.toList.length / 2)] at hinv
    simp only [List.length_append, List.length_singleton,
      Nat.min_eq_left (by omega : pref.length + 1 ≤ src.toList.length / 2), Nat.zero_add]
    have hlen2 : (src.toList.take (2 * pref.length)).length % 2 = 0 := by
      simp [Nat.min_eq_left (by omega : 2 * pref.length ≤ src.toList.length)]
    rw [take_two_step src.toList pref.length h2i, parseHexBytesSpec_append _ _ hlen2, hinv]
    simp only [parseHexBytesSpec, parseHexByteSpec, hp1, hp2, ← u8_mul16_add_eq hlt1 hlt2]
    congr 1
    rw [← hsp.1, Proof.take_set_succ]
  case loop_exit.i =>
    unfold decodeHexUnchecked.Post
    rw [range_usize_length] at hinv
    have hpre := h_pre
    have hbd := src.bounded
    simp only [decodeHexUnchecked.Pre, Slice.len, sizeMax_eq] at hpre hbd
    rw [Nat.min_eq_right (by omega), show 2 * (src.toList.length / 2) = src.toList.length by omega,
      List.take_length] at hinv
    exact hinv
  all_goals
    have _hpre := h_pre
    try simp only [decodeHexUnchecked.Pre, Slice.len] at _hpre
    first
    | ( unfold parseHexNibble.Pre
        rw [UInt8.ofNat_toNat]
        exact List.all_eq_true.mp _hpre.2.2 _ (slice_toVector_mem src _ _))
    | ( rcases h_parseHexNibble with ⟨_, _⟩
        rcases h_parseHexNibble_2 with ⟨_, _⟩
        mp_arith [UInt8.toNat_mul, UInt8.reduceToNat])
    | mp_arith [Span.start]

-- Decode lowercase ASCII hexadecimal bytes from `src` into `dst`, returning the number of decoded
-- bytes on success, or `err ()` (leaving `dst` unchanged) if `src` has odd length, contains a
-- non-hex byte, or `dst` is too small.
public mp def decodeHex (src : &[UInt8]) (dst : &mut [UInt8]) ensures
  (∀ n,
      result = ok n →
        ∃ out,
          parseHexBytesSpec src.toList = some out ∧
            n = out.length ∧ n ≤ dst.len ∧ dst'.toList.take n = out) ∧
    (result = err () →
      (parseHexBytesSpec src.toList = none ∨
          ∃ out, parseHexBytesSpec src.toList = some out ∧ dst.len < out.length) ∧
        dst'.toList = dst.toList) :
  Result Unit usize := do
  if src.len % 2 != 0 then
    return err ()
  let outLen := src.len / 2
  if dst.len < outLen then
    return err ()
  if !isAllLowerHex src then
    return err ()
  decodeHexUnchecked src (&mut dst)
  return ok outLen

private theorem parseHexBytesSpec_none_of_bad {bs : List UInt8}
    (h : bs.length % 2 ≠ 0 ∨ bs.all isLowerHexDigit = false) : parseHexBytesSpec bs = none := by
  cases hp : parseHexBytesSpec bs with
  | none => rfl
  | some _ =>
    have hok := (parseHexBytesSpec_isSome_iff bs).mp (by simp [hp])
    rcases h with hodd | hbad
    · omega
    · rw [hbad] at hok
      cases hok.2

private theorem decodeHex_short_err {bs : List UInt8} {dstLen : Nat} (hmod : bs.length % 2 = 0)
    (hlt : dstLen < bs.length / 2) :
    parseHexBytesSpec bs = none ∨ ∃ out, parseHexBytesSpec bs = some out ∧ dstLen < out.length := by
  cases hp : parseHexBytesSpec bs with
  | none => exact Or.inl rfl
  | some
    out =>
    have hlen : out.length = bs.length / 2 := by
      have := formatHexBytesSpec_length out
      rw [formatHexBytesSpec_parseHexBytesSpec hp] at this
      omega
    exact Or.inr ⟨out, rfl, by omega⟩

mp prove decodeHex by
  mp_vcgen
  all_goals try exact trivial
  all_goals try exact ⟨by omega, src.bounded⟩
  all_goals try exact ⟨by omega, dst.bounded⟩
  case
    pre.Millipede.Lib.Fmt.decodeHexUnchecked.else.else.else =>
    have hmod : src.toList.length % 2 = 0 := by mp_arith [Slice.len]
    have hfit : src.toList.length / 2 ≤ dst.toList.length := by mp_arith [Slice.len]
    have hr := Codec.eq_true_of_not_bang h_else_3
    simp only [Nat.zero_add, Nat.sub_zero, and_self, ↓reduceIte, Slice.toList_toVector,
      isAllLowerHex.Post, decodeHexUnchecked.Pre, Slice.len] at *
    have hall : src.toList.all isLowerHexDigit = true := by simp_all
    simp_all
  case post.then =>
    unfold decodeHex.Post
    exact
      Codec.reader_err_branch
        ⟨Or.inl
            (parseHexBytesSpec_none_of_bad
              (Or.inl (by simpa [Slice.len, bne_iff_ne] using h_then))),
          Slice.toList_toVector dst⟩
  case post.else.then =>
    unfold decodeHex.Post
    have hmod : src.toList.length % 2 = 0 := by mp_arith [Slice.len]
    have hlt : dst.toList.length < src.toList.length / 2 := of_decide_eq_true h_then
    exact Codec.reader_err_branch ⟨decodeHex_short_err hmod hlt, Slice.toList_toVector dst⟩
  case post.else.else.then =>
    unfold decodeHex.Post
    have hx := Codec.slice_reborrow_eq ‹_›
    have hbad : src.toList.all isLowerHexDigit = false := by
      have hp : r = src.toList.all isLowerHexDigit := by
        simpa [isAllLowerHex.Post, hx] using h_isAllLowerHex
      rw [← hp]
      exact Codec.eq_false_of_bang h_then
    exact
      Codec.reader_err_branch
        ⟨Or.inl (parseHexBytesSpec_none_of_bad (Or.inr hbad)), Slice.toList_toVector dst⟩
  case
    post.else.else.else =>
    simp only [Nat.zero_add, Nat.sub_zero, and_self, ↓reduceIte, Slice.toList_toVector,
      Slice.toList_ofVector, Vector.length_toList, Slice.len] at *
    have hlen : x.toList.length = dst.toList.length := by simp_all
    exact ⟨by omega, by omega⟩
  case post.else.else.else =>
    unfold decodeHex.Post
    have hfit : src.toList.length / 2 ≤ dst.toList.length := by mp_arith [Slice.len]
    simp only [Nat.zero_add, Nat.sub_zero, and_self, ↓reduceIte, Slice.toList_toVector,
      Slice.toList_ofVector, Slice.len, decodeHexUnchecked.Post] at *
    have hp : parseHexBytesSpec src.toList = some (a.toList.take (src.toList.length / 2)) := by
      simp_all
    exact
      Codec.reader_ok_branch
        ⟨a.toList.take (src.toList.length / 2), hp, by simp [Nat.min_eq_left hfit], by omega, rfl⟩
  all_goals mp_arith [Span.start]

end Millipede.Lib.Fmt

mp unit

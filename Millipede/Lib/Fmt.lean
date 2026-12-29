module

public import Millipede.Lib.Codec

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
public abbrev asciiZero : UInt8 := 0x30
/-- ASCII digit `'9'` (`0x39`). -/
public abbrev asciiNine : UInt8 := 0x39
/-- ASCII minus sign `'-'` (`0x2D`). -/
public abbrev asciiMinus : UInt8 := 0x2D
/-- ASCII lowercase `'a'` (`0x61`). -/
public abbrev asciiLowerA : UInt8 := 0x61
/-- ASCII lowercase `'f'` (`0x66`). -/
public abbrev asciiLowerF : UInt8 := 0x66
/-- ASCII line feed `'\n'` (`0x0A`), default delimiter for line-framed decimal and hex codecs. -/
public abbrev newlineByte : UInt8 := 0x0A

/-- Decimal radix (`10`). -/
public abbrev decBase : UInt64 := 10
/-- Maximum byte length of a canonical unsigned 64-bit decimal (`18446744073709551615`). -/
public abbrev maxDecU64Len : usize := 20
/-- Maximum byte length of a canonical signed 64-bit decimal (`-9223372036854775808`). -/
public abbrev maxDecI64Len : usize := 20
/-- Quotient `(2^64 - 1) / 10`, used for overflow-free decimal accumulation. -/
public abbrev u64MaxDiv10 : UInt64 := 1844674407370955161
/-- Remainder `(2^64 - 1) % 10`, used for overflow-free decimal accumulation. -/
public abbrev u64MaxMod10 : UInt64 := 5
/-- Maximum magnitude of a non-negative `Int64` (`2^63 - 1`). -/
public abbrev i64MaxMag : UInt64 := 9223372036854775807
/-- Magnitude of `INT64_MIN` (`2^63`). -/
public abbrev i64MinMag : UInt64 := 9223372036854775808
/-- Bitmask extracting the low 4-bit nibble of a byte (`0x0F`). -/
public abbrev hexNibbleMask : UInt8 := 0x0F
/-- Fixed byte length of a 64-bit hexadecimal encoding (`16`). -/
public abbrev hexU64Len : Nat := 16

/-! ## Pure decimal specifications -/

/-- True when `b` is an ASCII decimal digit `'0'..'9'`. -/
@[expose] public def isAsciiDigit (b : UInt8) : Bool :=
  asciiZero ≤ b && b ≤ asciiNine

/-- Convert a decimal digit `0..9` to its ASCII byte `'0'..'9'`. -/
@[expose] public def decDigitByte (d : Nat) : UInt8 :=
  UInt8.ofNat (48 + d)

/-- Parse a single ASCII decimal digit `'0'..'9'` into its numeric value `0..9`. -/
@[expose] public def parseDecDigitSpec (b : UInt8) : Option Nat :=
  if isAsciiDigit b then some (b.toNat - 48) else none

/-- Fuel-bounded decimal digit extractor prepending canonical big-endian digits of `n` onto `acc`.
Structurally recursive on `fuel` so kernel reduction and `decide` evaluate it directly. -/
@[expose] public def formatDecNatAux : Nat → Nat → List UInt8 → List UInt8
  | 0, _, acc => acc
  | fuel + 1, n, acc =>
    let acc' := decDigitByte (n % 10) :: acc
    if n < 10 then acc'
    else formatDecNatAux fuel (n / 10) acc'

/-- Format a `UInt64` as its canonical ASCII decimal byte list (no leading zeros except `"0"`). -/
@[expose] public def formatDecU64Spec (x : UInt64) : List UInt8 :=
  formatDecNatAux 20 x.toNat []

/-- Accumulate ASCII decimal digits into `acc`, returning `none` on any non-digit or overflow
beyond `2^64 - 1`. -/
@[expose] public def parseDecDigitsAux (acc : Nat) : List UInt8 → Option UInt64
  | [] => some (UInt64.ofNat acc)
  | b :: rest =>
    match parseDecDigitSpec b with
    | none => none
    | some d =>
      let next := acc * 10 + d
      if next < 2 ^ 64 then parseDecDigitsAux next rest else none

/-- Parse a canonical ASCII unsigned 64-bit decimal byte list into a `UInt64`. Rejects empty input,
leading zeros (`"00"`, `"01"`), non-digits, and values strictly greater than `2^64 - 1`. -/
@[expose] public def parseDecU64Spec : List UInt8 → Option UInt64
  | [] => none
  | [b] =>
    match parseDecDigitSpec b with
    | some d => some (UInt64.ofNat d)
    | none => none
  | b :: rest =>
    match parseDecDigitSpec b with
    | some d =>
      if d == 0 then none
      else parseDecDigitsAux d rest
    | none => none

/-- Format an `Int64` as its canonical ASCII signed decimal byte list (no leading zeros, no `'+'`,
no `"-0"`, handling `INT64_MIN = -9223372036854775808` without overflow). -/
@[expose] public def formatDecI64Spec (x : Int64) : List UInt8 :=
  if x < 0 then
    asciiMinus :: formatDecU64Spec (0 - x.toUInt64)
  else
    formatDecU64Spec x.toUInt64

/-- Parse a canonical ASCII signed 64-bit decimal byte list into an `Int64`. Rejects empty input,
`"-0"`, `'+'` prefixes, leading zeros, non-digits, and values outside `[-2^63, 2^63 - 1]`. -/
@[expose] public def parseDecI64Spec : List UInt8 → Option Int64
  | [] => none
  | b :: rest =>
    if b == asciiMinus then
      match parseDecU64Spec rest with
      | none => none
      | some mag =>
        if 0 < mag && mag ≤ i64MinMag then
          some (0 - mag).toInt64
        else
          none
    else
      match parseDecU64Spec (b :: rest) with
      | none => none
      | some mag =>
        if mag ≤ i64MaxMag then
          some mag.toInt64
        else
          none

/-! ## Pure lowercase hexadecimal specifications -/

/-- Convert a 4-bit nibble `0..15` to its lowercase ASCII hex digit `'0'..'9'` or `'a'..'f'`. -/
@[expose] public def hexNibbleByte (n : UInt8) : UInt8 :=
  if n < 10 then UInt8.ofNat (48 + n.toNat) else UInt8.ofNat (87 + n.toNat)

/-- True when `b` is a lowercase ASCII hexadecimal digit (`'0'..'9'` or `'a'..'f'`). -/
@[expose] public def isLowerHexDigit (b : UInt8) : Bool :=
  (asciiZero ≤ b && b ≤ asciiNine) || (asciiLowerA ≤ b && b ≤ asciiLowerF)

/-- Parse a single lowercase ASCII hexadecimal digit (`'0'..'9'` or `'a'..'f'`) into `0..15`. -/
@[expose] public def parseHexNibbleSpec (b : UInt8) : Option UInt8 :=
  if asciiZero ≤ b && b ≤ asciiNine then
    some (b - asciiZero)
  else if asciiLowerA ≤ b && b ≤ asciiLowerF then
    some (b - asciiLowerA + 10)
  else
    none

/-- Format a single byte as two lowercase ASCII hexadecimal digits (high nibble first). -/
@[expose] public def formatHexByteSpec (b : UInt8) : List UInt8 :=
  [hexNibbleByte (b >>> 4), hexNibbleByte (b &&& hexNibbleMask)]

/-- Parse two lowercase ASCII hexadecimal digits into one byte. -/
@[expose] public def parseHexByteSpec (hi lo : UInt8) : Option UInt8 :=
  match parseHexNibbleSpec hi, parseHexNibbleSpec lo with
  | some h, some l => some ((h <<< 4) ||| l)
  | _, _ => none

/-- Format a byte list as a lowercase ASCII hexadecimal byte list of length `2 * bs.length`. -/
@[expose] public def formatHexBytesSpec : List UInt8 → List UInt8
  | [] => []
  | b :: rest => formatHexByteSpec b ++ formatHexBytesSpec rest

/-- Parse an even-length lowercase ASCII hexadecimal byte list into its decoded bytes. -/
@[expose] public def parseHexBytesSpec : List UInt8 → Option (List UInt8)
  | [] => some []
  | [_] => none
  | hi :: lo :: rest =>
    match parseHexByteSpec hi lo, parseHexBytesSpec rest with
    | some b, some tail => some (b :: tail)
    | _, _ => none

/-- Format a `UInt64` as 16 fixed-width lowercase big-endian ASCII hexadecimal digits. -/
@[expose] public def formatHexU64Spec (x : UInt64) : List UInt8 :=
  formatHexBytesSpec (encodeBE 8 x.toNat)

/-- Parse 16 fixed-width lowercase big-endian ASCII hexadecimal digits into a `UInt64`. -/
@[expose] public def parseHexU64Spec (bs : List UInt8) : Option UInt64 :=
  if bs.length == hexU64Len then
    match parseHexBytesSpec bs with
    | some bytes => some (UInt64.ofNat (decodeBE bytes))
    | none => none
  else
    none

/-! ## Constant reduction helpers -/

@[local simp] private theorem asciiZero_toNat : asciiZero.toNat = 48 := rfl
@[local simp] private theorem asciiNine_toNat : asciiNine.toNat = 57 := rfl
@[local simp] private theorem asciiMinus_toNat : asciiMinus.toNat = 45 := rfl
@[local simp] private theorem asciiLowerA_toNat : asciiLowerA.toNat = 97 := rfl
@[local simp] private theorem asciiLowerF_toNat : asciiLowerF.toNat = 102 := rfl
@[local simp] private theorem decBase_toNat : decBase.toNat = 10 := rfl
@[local simp] private theorem u64MaxDiv10_toNat : u64MaxDiv10.toNat = 1844674407370955161 := rfl
@[local simp] private theorem u64MaxMod10_toNat : u64MaxMod10.toNat = 5 := rfl
@[local simp] private theorem i64MaxMag_toNat : i64MaxMag.toNat = 9223372036854775807 := rfl
@[local simp] private theorem i64MinMag_toNat : i64MinMag.toNat = 9223372036854775808 := rfl
@[local simp] private theorem hexNibbleMask_toNat : hexNibbleMask.toNat = 15 := rfl

/-! ## Pure decimal theorems -/

private theorem decDigitByte_toNat {d : Nat} (hd : d < 10) :
    (decDigitByte d).toNat = 48 + d := by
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
    simp only [Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le,
      asciiZero_toNat, asciiNine_toNat] at hd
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
  have hnot : ¬ (n < 10) := by omega
  simp only [formatDecNatAux, hnot, ↓reduceIte]
  exact formatDecNatAux_acc fuel (n / 10) [decDigitByte (n % 10)]

private theorem formatDecNatAux_fuel_eq (f1 f2 n : Nat)
    (hf1 : 1 ≤ f1 ∧ n < 10 ^ f1) (hf2 : 1 ≤ f2 ∧ n < 10 ^ f2) :
    formatDecNatAux f1 n [] = formatDecNatAux f2 n [] := by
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
          | succ f2' =>
            exact ih (f2' + 1) (n / 10) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩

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
    formatDecNatAux_fuel_eq 20 19 x.toNat ⟨by omega, Nat.lt_trans hnat (by decide)⟩
      ⟨by omega, hnat⟩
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
      simp only [List.singleton_append, parseDecU64Spec, hd0, hd0b, Bool.false_eq_true,
        ↓reduceIte, parseDecDigitsAux,
        parseDecDigitSpec_decDigitByte (Nat.mod_lt n (by omega))]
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
        rw [show b1 :: (rest1 ++ [decDigitByte (n % 10)]) =
              (b1 :: rest1) ++ [decDigitByte (n % 10)] from rfl,
          parseDecDigitsAux_append_singleton d0 (b1 :: rest1) _ (by omega), hrec]
        simp only [parseDecDigitSpec_decDigitByte (Nat.mod_lt n (by omega)),
          UInt64.toNat_ofNat_of_lt' hq64]
        have hrecomb : n / 10 * 10 + n % 10 = n := by omega
        simp [hrecomb, h64]

private theorem parseDecU64Spec_formatDecNatAux (fuel n : Nat) (h1 : 1 ≤ fuel)
    (h10 : n < 10 ^ fuel) (h64 : n < 2 ^ 64) :
    parseDecU64Spec (formatDecNatAux fuel n []) = some (UInt64.ofNat n) := by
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
        obtain ⟨b0, rest0, h0⟩ :=
          formatDecNatAux_head_nonzero (f' + 1) (n / 10) hpos (by omega)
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
    (hacc : 0 < acc ∧ acc < 2 ^ 64)
    (h : parseDecDigitsAux acc bs = some x) :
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

private theorem i64_toInt_eq_toBitVec (x : Int64) : x.toInt = x.toBitVec.toInt := rfl

private theorem i64_toInt_eq (x : Int64) :
    x.toInt = if 2 ^ 63 ≤ x.toUInt64.toNat then (x.toUInt64.toNat : Int) - 2 ^ 64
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

private theorem i64_toUInt64_nonneg_bounds {x : Int64} (hx : ¬ (x < 0)) :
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
    ¬ (mag.toInt64 < 0) := by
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
    exact List.all_eq_true.mpr fun b hb => by
      have hd := List.all_eq_true.mp (formatDecU64Spec_all_digits (0 - x.toUInt64)) b hb
      simp [hd]
  · exact List.all_eq_true.mpr fun b hb => by
      have hd := List.all_eq_true.mp (formatDecU64Spec_all_digits x.toUInt64) b hb
      simp [hd]

/-- Round-trip: parsing the canonical signed decimal encoding of `x` recovers `x`. -/
public theorem parseDecI64Spec_formatDecI64Spec (x : Int64) :
    parseDecI64Spec (formatDecI64Spec x) = some x := by
  unfold formatDecI64Spec
  split
  · rename_i hneg
    have ⟨hpos, hle⟩ := i64_toUInt64_neg_bounds hneg
    simp only [parseDecI64Spec, beq_self_eq_true, ↓reduceIte,
      parseDecU64Spec_formatDecU64Spec, decide_eq_true hpos, decide_eq_true hle, Bool.and_self,
      u64_sub_sub_zero, i64_toUInt64_toInt64]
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
    have hge' : ¬ (n.toNat < 10) := fun h => hge (hcmp.mpr h)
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
      simp only [Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le, ht,
        asciiZero_toNat, asciiNine_toNat]
      omega
    simp only [hc, ↓reduceIte, Option.some.injEq]
    apply UInt8.toNat_inj.mp
    rw [u8_sub_toNat (by simp [ht]), ht, asciiZero_toNat]
    omega
  · simp only [hlt, ↓reduceIte] at ht
    have hc1 : ¬ ((asciiZero ≤ hexNibbleByte n && hexNibbleByte n ≤ asciiNine) = true) := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le, ht,
        asciiZero_toNat, asciiNine_toNat]
      omega
    have hc2 : (asciiLowerA ≤ hexNibbleByte n && hexNibbleByte n ≤ asciiLowerF) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le, ht,
        asciiLowerA_toNat, asciiLowerF_toNat]
      omega
    have hgeA : asciiLowerA.toNat ≤ (hexNibbleByte n).toNat := by
      simp only [ht, asciiLowerA_toNat]
      omega
    simp only [Bool.eq_false_iff.mpr hc1, Bool.false_eq_true, ↓reduceIte, hc2, Option.some.injEq]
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
    simp only [Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le,
      asciiZero_toNat, asciiNine_toNat] at hdig
    have hge0 : asciiZero.toNat ≤ b.toNat := by
      simp only [asciiZero_toNat]
      omega
    have hsub : (b - asciiZero).toNat = b.toNat - 48 := by
      rw [u8_sub_toNat hge0, asciiZero_toNat]
    refine ⟨by omega, UInt8.toNat_inj.mp ?_⟩
    rw [hexNibbleByte_toNat (by omega), ite_eq_left (by omega), hsub]
    omega
  · split at h
    · rename_i hhex
      injection h with h
      subst h
      simp only [Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le,
        asciiLowerA_toNat, asciiLowerF_toNat] at hhex
      have hgeA : asciiLowerA.toNat ≤ b.toNat := by
        simp only [asciiLowerA_toNat]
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
  | cons b rest ih =>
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
@[expose] public def delimWireCodec {T : Type} (delim : UInt8) (fmt : T → List UInt8)
    (parseFull : List UInt8 → Option T)
    (hround : ∀ v, parseFull (fmt v) = some v)
    (hcan : ∀ bs v, parseFull bs = some v → fmt v = bs)
    (hnodelim : ∀ v, (fmt v).all (· != delim) = true) : Codec.WireCodec T where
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
        rw [happ, hcan pref v' hp, List.append_assoc]; rfl
  roundTrip := by
    intro v tail _
    simp only [List.append_assoc, List.singleton_append,
      Parser.splitByte_append delim (fmt v) tail (hnodelim v), hround v]

/-- Delimiter-framed `WireCodec` for canonical unsigned 64-bit decimal, parameterized by any
non-digit delimiter byte `sep`. -/
@[expose] public def decU64DelimCodec (sep : UInt8) (hsep : isAsciiDigit sep = false) :
    Codec.WireCodec UInt64 :=
  delimWireCodec sep formatDecU64Spec parseDecU64Spec
    parseDecU64Spec_formatDecU64Spec
    (fun _ _ h => formatDecU64Spec_parseDecU64Spec h)
    (fun x => List.all_eq_true.mpr fun b hb => by
      have hd := List.all_eq_true.mp (formatDecU64Spec_all_digits x) b hb
      exact bne_iff_ne.mpr fun heq => by rw [heq, hsep] at hd; cases hd)

/-- LF-delimited (`'\n'`) `WireCodec` for canonical unsigned 64-bit decimal. -/
@[expose] public def decU64Codec : Codec.WireCodec UInt64 :=
  decU64DelimCodec newlineByte (by decide)

/-- Delimiter-framed `WireCodec` for canonical signed 64-bit decimal, parameterized by any
delimiter byte `sep` that is neither an ASCII digit nor `'-'`. -/
@[expose] public def decI64DelimCodec (sep : UInt8)
    (hsep : isAsciiDigit sep = false ∧ sep ≠ asciiMinus) : Codec.WireCodec Int64 :=
  delimWireCodec sep formatDecI64Spec parseDecI64Spec
    parseDecI64Spec_formatDecI64Spec
    (fun _ _ h => formatDecI64Spec_parseDecI64Spec h)
    (fun x => List.all_eq_true.mpr fun b hb => by
      have hc := List.all_eq_true.mp (formatDecI64Spec_all_chars x) b hb
      exact bne_iff_ne.mpr fun heq => by
        rw [heq] at hc
        simp only [Bool.or_eq_true, beq_iff_eq, hsep.1] at hc
        rcases hc with h1 | h2
        · exact hsep.2 h1
        · cases h2)

/-- LF-delimited (`'\n'`) `WireCodec` for canonical signed 64-bit decimal. -/
@[expose] public def decI64Codec : Codec.WireCodec Int64 :=
  decI64DelimCodec newlineByte (by decide)

/-- Fixed-width 2-byte lowercase hexadecimal `WireCodec` for `UInt8`. -/
@[expose] public def hexByteCodec : Codec.WireCodec UInt8 where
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
@[expose] public def hexU64Codec : Codec.WireCodec UInt64 where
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
@[expose] public def hexBytesDelimCodec (sep : UInt8) (hsep : isLowerHexDigit sep = false) :
    Codec.WireCodec (List UInt8) :=
  delimWireCodec sep formatHexBytesSpec parseHexBytesSpec
    parseHexBytesSpec_formatHexBytesSpec
    (fun _ _ h => formatHexBytesSpec_parseHexBytesSpec h)
    (fun bs => List.all_eq_true.mpr fun b hb => by
      have hh := List.all_eq_true.mp (formatHexBytesSpec_all_hex bs) b hb
      exact bne_iff_ne.mpr fun heq => by rw [heq, hsep] at hh; cases hh)

/-- LF-delimited (`'\n'`) `WireCodec` for lowercase hexadecimal byte sequences. -/
@[expose] public def hexBytesCodec : Codec.WireCodec (List UInt8) :=
  hexBytesDelimCodec newlineByte (by decide)

/-! ## Pure bridge helpers for executable proofs -/

private theorem span_start_mk (a b : Nat) : ({ start := a, len := b } : Span).start = a := rfl

private theorem slice_toVector_mem {α : Type} (s : Slice α) (k : Nat) (hk : k < s.toList.length) :
    s.toVector[k]'hk ∈ s.toList := by
  simp [Slice.toVector]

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

private theorem slice_toVector_toList {α : Type} (s : Slice α) :
    s.toVector.toList = s.toList := by
  simp [Slice.toVector]

private theorem slice_reborrow_eq {s x : Slice UInt8}
    (hx : if 0 = 0 ∧ s.toList.length = s.toList.length then x.toList = s.toVector.toList
          else x.toList = (s.toVector.toList.drop 0).take s.toList.length) :
    x.toList = s.toList := by
  simpa [slice_toVector_toList] using hx

private theorem slice_tail_reborrow_eq {s x : Slice UInt8} (_hpos : 1 ≤ s.toList.length)
    (hx : if 0 + 1 = 0 ∧ s.toList.length - 1 = s.toList.length then x.toList = s.toVector.toList
          else x.toList = (s.toVector.toList.drop (0 + 1)).take (s.toList.length - 1)) :
    x.toList = s.toList.drop 1 := by
  simp only [Nat.zero_add, show ¬ (1 = 0) by omega, false_and, ↓reduceIte,
    slice_toVector_toList] at hx
  rw [hx, List.take_of_length_le (by simp)]

private theorem take_set_append {n : Nat} (v : Vector UInt8 n) (k : Nat) (b : UInt8) (hk : k < n) :
    (v.set k b hk).toList.take (k + 1) = v.toList.take k ++ [b] := by
  apply List.ext_getElem
  · simp [Nat.min_eq_left (Nat.succ_le_of_lt hk), Nat.min_eq_left (Nat.le_of_lt hk)]
  · intro i hi _
    simp only [List.length_take, Vector.length_toList, Nat.min_eq_left (Nat.succ_le_of_lt hk)] at hi
    by_cases hlt : i < k
    · have hiTake : i < (v.toList.take k).length := by
        simp only [List.length_take, Vector.length_toList]
        omega
      simp only [List.getElem_take, Vector.toList_set, List.getElem_set_ne (show k ≠ i by omega),
        List.getElem_append_left hiTake]
    · have heq : i = k := by omega
      subst heq
      simp only [List.getElem_take, Vector.toList_set, List.getElem_set_self,
        List.getElem_append_right (show (v.toList.take i).length ≤ i by simp [Nat.min_le_left])]
      simp [Nat.min_eq_left (Nat.le_of_lt hk)]

private theorem eq_false_of_bang {b : Bool} (h : (!b) = true) : b = false := by
  cases b <;> simp_all

private theorem eq_true_of_not_bang {b : Bool} (h : ¬ (!b) = true) : b = true := by
  cases b <;> simp_all

/-! ## Executable unsigned decimal `mp def`s -/

/-- Loop invariant for `formatDecRev`, tracking reverse-order digit extraction into a 20-byte
scratch array against `formatDecNatAux`. -/
private def FormatDecRevInv (orig cur len : Nat) (isDone : Bool) (steps : Nat)
    (buf : List UInt8) : Prop :=
  len ≤ steps ∧ steps ≤ 20 ∧
    (isDone = false →
      steps = len ∧ (0 < steps → 1 ≤ cur) ∧ cur < 10 ^ (20 - steps) ∧
        formatDecNatAux 20 orig [] = formatDecNatAux (20 - steps) cur (buf.take len).reverse) ∧
    (isDone = true → 1 ≤ len ∧ formatDecNatAux 20 orig [] = (buf.take len).reverse)

private theorem formatDecRevInv_step_done {orig cur len steps : Nat} {buf : List UInt8}
    (hinv : FormatDecRevInv orig cur len true steps buf) (hlt : steps < 20) :
    FormatDecRevInv orig cur len true (steps + 1) buf := by
  rcases hinv with ⟨hle, _, _, hd⟩
  exact ⟨by omega, by omega, (fun h => by cases h), hd⟩

private theorem formatDecRevInv_step_last {orig cur len steps : Nat} {buf : Vector UInt8 20}
    (hinv : FormatDecRevInv orig cur len false steps buf.toList)
    (hlt : steps < 20) (hc : cur < 10) :
    FormatDecRevInv orig cur (len + 1) true (steps + 1)
      (buf.set len (decDigitByte (cur % 10)) (by have := hinv.1; omega)).toList := by
  rcases hinv with ⟨hle, _, hf, _⟩
  rcases hf rfl with ⟨hseq, _, _, hfmt⟩
  refine ⟨by omega, by omega, (fun h => by cases h), fun _ => ⟨by omega, ?_⟩⟩
  rw [take_set_append buf len _ (by omega), List.reverse_append, List.reverse_singleton,
    List.singleton_append]
  have hfuel : 20 - steps = (20 - (steps + 1)) + 1 := by omega
  rw [hfmt, hfuel, formatDecNatAux, ite_eq_left hc]

private theorem formatDecRevInv_step_cont {orig cur len steps : Nat} {buf : Vector UInt8 20}
    (hinv : FormatDecRevInv orig cur len false steps buf.toList)
    (hlt : steps < 20) (hge : 10 ≤ cur) :
    FormatDecRevInv orig (cur / 10) (len + 1) false (steps + 1)
      (buf.set len (decDigitByte (cur % 10)) (by have := hinv.1; omega)).toList := by
  rcases hinv with ⟨hle, _, hf, _⟩
  rcases hf rfl with ⟨hseq, _, hpow, hfmt⟩
  refine ⟨by omega, by omega, fun _ => ⟨by omega, fun _ => by omega, ?_, ?_⟩, fun h => by cases h⟩
  · have hp : 10 ^ (20 - steps) = 10 ^ (20 - (steps + 1)) * 10 := by
      rw [show 20 - steps = (20 - (steps + 1)) + 1 by omega, Nat.pow_succ]
    omega
  · rw [take_set_append buf len _ (by omega), List.reverse_append, List.reverse_singleton,
      List.singleton_append]
    have hfuel : 20 - steps = (20 - (steps + 1)) + 1 := by omega
    rw [hfmt, hfuel, formatDecNatAux, ite_eq_right (by omega : ¬ (cur < 10))]

-- Extract the canonical decimal digits of `x` in reverse order into `tmp[0..<result]`.
private mp def formatDecRev (x : UInt64) (tmp : &mut Arr UInt8 20)
    ensures
      1 ≤ result ∧ result ≤ maxDecU64Len ∧
        (tmp'.toList.take result).reverse = formatDecU64Spec (UInt64.ofNat x) : usize := do
  let mut v : UInt64 := x
  let mut len : usize := 0
  let mut isDone : Bool := false
  for _ in 0...<maxDecU64Len
      invariant pref _ =>
        FormatDecRevInv x.toNat v'.toNat len' isDone' pref.length tmp'.toList do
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
  mp_vcgen
  all_goals try exact trivial
  all_goals try have hsp := Range.split_usize hsplit
  case loop_entry =>
    have hx10 : x.toNat < 10 ^ 20 := Nat.lt_trans x.toNat_lt (by decide)
    exact ⟨Nat.le_refl 0, by decide, fun _ => ⟨rfl, fun h => by simp at h, hx10, rfl⟩,
      fun h => by cases h⟩
  case loop_step.then.then =>
    have hlt : pref.length < 20 := by have := hsp.2; omega
    have hinvF : FormatDecRevInv x.toNat v'.toNat len' false pref.length tmp'.toList := by
      simpa [eq_false_of_bang h_then] using hinv
    have hc : v'.toNat < 10 := by
      simpa [UInt64.lt_iff_toNat_lt, decBase_toNat] using of_decide_eq_true h_then_2
    have hd : (v' % 10).toUInt8 + 48 = decDigitByte (v'.toNat % 10) := by
      apply UInt8.toNat_inj.mp
      have hm : (v' % 10).toNat = v'.toNat % 10 := by rw [UInt64.toNat_mod]; rfl
      rw [UInt8.toNat_add, UInt64.toNat_toUInt8, hm, decDigitByte_toNat (Nat.mod_lt _ (by omega))]
      change (v'.toNat % 10 % 256 + 48) % 256 = 48 + v'.toNat % 10; omega
    have hstep := formatDecRevInv_step_last hinvF hlt hc
    simp only [List.length_append, List.length_singleton, hd]
    exact hstep
  case loop_step.then.else =>
    have hlt : pref.length < 20 := by have := hsp.2; omega
    have hfd : isDone' = false := eq_false_of_bang h_then
    have hinvF : FormatDecRevInv x.toNat v'.toNat len' false pref.length tmp'.toList := by
      simpa [hfd] using hinv
    have hge : 10 ≤ v'.toNat := by
      have : ¬ (v' < 10) := fun h => h_else (decide_eq_true h)
      rw [UInt64.lt_iff_toNat_lt] at this; simp only [UInt64.reduceToNat] at this; omega
    have hd : (v' % 10).toUInt8 + 48 = decDigitByte (v'.toNat % 10) := by
      apply UInt8.toNat_inj.mp
      have hm : (v' % 10).toNat = v'.toNat % 10 := by rw [UInt64.toNat_mod]; rfl
      rw [UInt8.toNat_add, UInt64.toNat_toUInt8, hm, decDigitByte_toNat (Nat.mod_lt _ (by omega))]
      change (v'.toNat % 10 % 256 + 48) % 256 = 48 + v'.toNat % 10; omega
    have hdiv : (v' / 10).toNat = v'.toNat / 10 := by rw [UInt64.toNat_div]; rfl
    have hstep := formatDecRevInv_step_cont hinvF hlt hge
    simp only [List.length_append, List.length_singleton, hfd, hd, hdiv]
    exact hstep
  case loop_step.else =>
    have hlt : pref.length < 20 := by have := hsp.2; omega
    have htd : isDone' = true := eq_true_of_not_bang h_else
    have hinvT : FormatDecRevInv x.toNat v'.toNat len' true pref.length tmp'.toList := by
      simpa [htd] using hinv
    simp only [List.length_append, List.length_singleton, htd]
    exact formatDecRevInv_step_done hinvT hlt
  case loop_exit =>
    unfold formatDecRev.Post
    rw [range_usize_length] at hinv
    rcases hinv with ⟨hle, _, hf, ht⟩
    cases isDone' with
    | false =>
      rcases hf rfl with ⟨_, hpos, hpow, _⟩
      have h1 := hpos (by omega)
      simp at hpow; omega
    | true =>
      rcases ht rfl with ⟨h1, hfmt⟩
      exact ⟨h1, hle, by simpa [formatDecU64Spec, UInt64.ofNat_toNat] using hfmt.symm⟩
  all_goals
    try have _hlen := hinv.1
    try have _hsteps := hinv.2.1
    try have _hlt : pref.length < 20 := by have := hsp.2; omega
    try simp only [Scalar.toNat, id_eq, Scalar.bound, sizeMax_eq, UInt64.toNat_mod,
      UInt64.toNat_toUInt8, UInt64.reduceToNat, UInt8.reduceToNat] at *
    first | contradiction | (exfalso; omega) | omega

private theorem reverse_take_append {α : Type} (l : List α) (n i : Nat)
    (hn : n ≤ l.length) (hi : i < n) :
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
  have hset := take_set_append dst' i (tmp.toList[n - 1 - plen]'(by omega)) (by omega)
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
public mp def formatDecU64 (x : UInt64) (dst : &mut [UInt8])
    ensures
      (∀ n, result = ok n →
        n = (formatDecU64Spec (UInt64.ofNat x)).length ∧
          1 ≤ n ∧ n ≤ maxDecU64Len ∧ n ≤ dst.len ∧
          dst'.toList.take n = formatDecU64Spec (UInt64.ofNat x)) ∧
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
    simp only [List.length_reverse, List.length_take, Vector.length_toList,
      Nat.min_eq_left hle20] at hlen
    have hlt := of_decide_eq_true h_then
    simp only [UInt64.ofNat_toNat] at hlen
    exact ⟨(fun _ h => by cases h), fun _ => ⟨by simp only [Slice.len, UInt64.ofNat_toNat]; omega,
      slice_toVector_toList dst⟩⟩
  case loop_entry.i.else => simp
  case loop_step.i.else.then =>
    rcases h_formatDecRev with ⟨_, hle20, _⟩
    have hfit : ¬ (dst.toList.length < _) := fun h => h_else (decide_eq_true h)
    have hi := of_decide_eq_true h_then
    simp only [List.length_append, List.length_singleton]
    exact formatDecU64_loop_step ⟨hsp.1, by omega, hle20, by omega⟩ hinv
  case loop_step.i.else.else =>
    have hge : ¬ (i < _) := fun h => h_else_2 (decide_eq_true h)
    simp only [List.length_append, List.length_singleton]
    exact formatDecU64_loop_skip (by omega) hinv
  case loop_exit.i.else =>
    unfold formatDecU64.Post
    rw [range_usize_length] at hinv
    rcases h_formatDecRev with ⟨h1, hle20, hrev⟩
    have hlen := congrArg List.length hrev
    simp only [List.length_reverse, List.length_take, Vector.length_toList,
      Nat.min_eq_left hle20] at hlen
    rw [Nat.min_eq_right hle20, hrev] at hinv
    simp only [decide_eq_true_eq] at h_else
    exact ⟨fun n hn => by
      injection hn with hn; subst hn
      exact ⟨hlen, h1, hle20, by simp only [Slice.len]; omega,
        by rw [hinv, List.take_of_length_le (by omega)]⟩,
      fun h => by cases h⟩
  all_goals
    have _hbd := dst.bounded
    rcases h_formatDecRev with ⟨_, _hle20, _⟩
    simp only [Scalar.toNat, id_eq, sizeMax_eq, decide_eq_true_eq] at *
    first
      | (have _hi := of_decide_eq_true h_then; omega)
      | contradiction
      | (exfalso; omega)
      | omega

-- Check whether `b` is an ASCII decimal digit (`'0'..'9'`).
private mp def checkDecDigit (b : UInt8)
    ensures result = isAsciiDigit (UInt8.ofNat b) : Bool :=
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
private mp def canAppendDecDigit (acc d : UInt64) requires d < 10
    ensures result = decide (acc * 10 + d < 2 ^ 64) : Bool := do
  if acc > u64MaxDiv10 then
    return false
  if acc == u64MaxDiv10 then
    return d ≤ u64MaxMod10
  return true

mp prove canAppendDecDigit by
  mp_vcgen
  all_goals try exact trivial
  case post.then =>
    have _hd : d.toNat < 10 := h_pre
    have hgt : 1844674407370955161 < acc.toNat := by
      simpa [UInt64.lt_iff_toNat_lt, u64MaxDiv10_toNat] using of_decide_eq_true h_then
    unfold canAppendDecDigit.Post
    symm; rw [decide_eq_false_iff_not]; omega
  case post.else.then =>
    have _hd : d.toNat < 10 := h_pre
    have heq : acc.toNat = 1844674407370955161 := by
      have h := congrArg UInt64.toNat (beq_iff_eq.mp h_then)
      simpa [u64MaxDiv10_toNat] using h
    unfold canAppendDecDigit.Post
    by_cases hle : d.toNat ≤ 5
    · have hle' : d ≤ u64MaxMod10 := UInt64.le_iff_toNat_le.mpr (by simpa using hle)
      simp [hle', decide_eq_true (by omega : acc.toNat * 10 + d.toNat < 2 ^ 64)]
    · have hgt' : ¬ (d ≤ u64MaxMod10) := fun h => hle (by simpa [UInt64.le_iff_toNat_le] using h)
      simp [hgt', decide_eq_false (by omega : ¬ (acc.toNat * 10 + d.toNat < 2 ^ 64))]
  case post.else.else =>
    have _hd : d.toNat < 10 := h_pre
    have hle : acc.toNat ≤ 1844674407370955161 := by
      have : ¬ (u64MaxDiv10 < acc) := fun h => h_else (decide_eq_true h)
      rw [UInt64.lt_iff_toNat_lt, u64MaxDiv10_toNat] at this; omega
    have hne : acc.toNat ≠ 1844674407370955161 := fun h =>
      h_else_2 (beq_iff_eq.mpr (UInt64.toNat_inj.mp h))
    unfold canAppendDecDigit.Post
    symm; exact decide_eq_true (by omega)

/-- Loop invariant for `parseDecTail`, linking accumulated state to `parseDecDigitsAux`. -/
private def ParseDecTailInv (init : Nat) (bs : List UInt8) (k : Nat) (acc : UInt64)
    (valid : Bool) : Prop :=
  (valid = true → parseDecDigitsAux init (bs.take k) = some acc) ∧
  (valid = false → parseDecDigitsAux init (bs.take k) = none)

private theorem parseDecDigitsAux_none_append {acc : Nat} {bs : List UInt8} (b : UInt8)
    (hacc : acc < 2 ^ 64) (h : parseDecDigitsAux acc bs = none) :
    parseDecDigitsAux acc (bs ++ [b]) = none := by
  rw [parseDecDigitsAux_append_singleton acc bs b hacc, h]

-- Parse the remaining decimal digits of a `UInt64` starting from initial accumulator `init`.
private mp def parseDecTail (tail : &[UInt8]) (init : UInt64)
    ensures
      (∀ v, result = ok v → parseDecDigitsAux init tail.toList = some v) ∧
      (result = err () → parseDecDigitsAux init tail.toList = none) :
    Result Unit UInt64 := do
  let mut acc : UInt64 := init
  let mut valid : Bool := true
  for b in tail
      invariant pref _ =>
        ParseDecTailInv init.toNat tail.toList pref.length acc' valid' do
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
    (48 ≤ b.toNat ∧ b.toNat ≤ 57) ∧
      (b - 48).toNat = b.toNat - 48 ∧
      parseDecDigitSpec b = some (b.toNat - 48) := by
  have hdig : 48 ≤ b.toNat ∧ b.toNat ≤ 57 := by
    simpa [isAsciiDigit, UInt8.le_iff_toNat_le] using hdt
  have hge48 : (48 : UInt8).toNat ≤ b.toNat := by
    simp only [UInt8.reduceToNat]
    omega
  refine ⟨hdig, u8_sub_toNat hge48, by simp [parseDecDigitSpec, hdt]⟩

private theorem parseDecTail_step_mul_add {acc : UInt64} {b : UInt8}
    (hsub : (b - 48).toNat = b.toNat - 48)
    (hfit : acc.toNat * 10 + (b.toNat - 48) < 2 ^ 64) :
    UInt64.ofNat (acc.toNat * 10 + (b.toNat - 48)) = acc * 10 + (b - 48).toUInt64 := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_ofNat_of_lt' hfit, UInt64.toNat_add, UInt64.toNat_mul, UInt8.toNat_toUInt64]
  simp only [hsub, UInt64.reduceToNat]
  rw [Nat.mod_eq_of_lt (by omega : acc.toNat * 10 < 2 ^ 64), Nat.mod_eq_of_lt hfit]

mp prove parseDecTail by
  mp_vcgen
  all_goals try exact trivial
  all_goals try have hsp := Range.split_usize hsplit
  case loop_entry.b =>
    exact ⟨fun _ => by simp [parseDecDigitsAux, UInt64.ofNat_toNat], fun h => by cases h⟩
  case loop_step.b.then.then =>
    have hlt : pref.length < tail.toList.length := by have := hsp.2; omega
    have hbi : tail.toVector[b]'(by omega) = tail.toList[pref.length]'(by omega) := by
      simp [Slice.toVector, hsp.1]
    have hnf : isAsciiDigit (tail.toList[pref.length]'(by omega)) = false := by
      have hp := h_checkDecDigit
      simp only [checkDecDigit.Post, Nat.zero_add, hbi, UInt8.ofNat_toNat] at hp
      rw [← hp]; exact eq_false_of_bang h_then_2
    have hnd : parseDecDigitSpec (tail.toList[pref.length]'(by omega)) = none := by
      simp [parseDecDigitSpec, hnf]
    refine ⟨(fun h => by cases h), fun _ => ?_⟩
    simp only [List.length_append, List.length_singleton, List.take_add_one,
      List.getElem?_eq_getElem hlt, Option.toList_some]
    rw [parseDecDigitsAux_append_singleton init.toNat _ _ init.toNat_lt, hinv.1 h_then, hnd]
  case loop_step.b.then.else.then =>
    have hlt : pref.length < tail.toList.length := by have := hsp.2; omega
    have hbi : tail.toVector[b]'(by omega) = tail.toList[pref.length]'(by omega) := by
      simp [Slice.toVector, hsp.1]
    have hdt : isAsciiDigit (tail.toList[pref.length]'(by omega)) = true := by
      have hp := h_checkDecDigit
      simp only [checkDecDigit.Post, Nat.zero_add, hbi, UInt8.ofNat_toNat] at hp
      rw [← hp]; exact eq_true_of_not_bang h_else
    obtain ⟨_, hsub, hpd⟩ := dec_digit_facts hdt
    have hov : ¬ (acc'.toNat * 10 +
        ((tail.toList[pref.length]'(by omega)).toNat - 48) < 2 ^ 64) := by
      have hp := h_canAppendDecDigit
      simp only [canAppendDecDigit.Post, Nat.zero_add, hbi, UInt8.toNat_toUInt64, hsub] at hp
      exact of_decide_eq_false (by rw [← hp]; exact eq_false_of_bang h_then_2)
    refine ⟨(fun h => by cases h), fun _ => ?_⟩
    simp only [List.length_append, List.length_singleton, List.take_add_one,
      List.getElem?_eq_getElem hlt, Option.toList_some]
    rw [parseDecDigitsAux_append_singleton init.toNat _ _ init.toNat_lt, hinv.1 h_then, hpd]
    simp [hov]
  case loop_step.b.then.else.else =>
    have hlt : pref.length < tail.toList.length := by have := hsp.2; omega
    have hbi : tail.toVector[b]'(by omega) = tail.toList[pref.length]'(by omega) := by
      simp [Slice.toVector, hsp.1]
    have hdt : isAsciiDigit (tail.toList[pref.length]'(by omega)) = true := by
      have hp := h_checkDecDigit
      simp only [checkDecDigit.Post, Nat.zero_add, hbi, UInt8.ofNat_toNat] at hp
      rw [← hp]; exact eq_true_of_not_bang h_else
    obtain ⟨_, hsub, hpd⟩ := dec_digit_facts hdt
    have hfit : acc'.toNat * 10 +
        ((tail.toList[pref.length]'(by omega)).toNat - 48) < 2 ^ 64 := by
      have hp := h_canAppendDecDigit
      simp only [canAppendDecDigit.Post, Nat.zero_add, hbi, UInt8.toNat_toUInt64, hsub] at hp
      exact of_decide_eq_true (by rw [← hp]; exact eq_true_of_not_bang h_else_2)
    rw [h_then]
    refine ⟨fun _ => ?_, fun h => by cases h⟩
    simp only [List.length_append, List.length_singleton, List.take_add_one,
      List.getElem?_eq_getElem hlt, Option.toList_some]
    rw [parseDecDigitsAux_append_singleton init.toNat _ _ init.toNat_lt, hinv.1 h_then, hpd]
    simp only [hfit, ↓reduceIte, Option.some.injEq, Nat.zero_add, hbi]
    exact parseDecTail_step_mul_add hsub hfit
  case loop_step.b.else =>
    have hlt : pref.length < tail.toList.length := by have := hsp.2; omega
    have hvf : valid' = false := Bool.eq_false_iff.mpr h_else
    refine ⟨(fun h => by rw [hvf] at h; cases h), fun _ => ?_⟩
    simp only [List.length_append, List.length_singleton, List.take_add_one,
      List.getElem?_eq_getElem hlt, Option.toList_some]
    exact parseDecDigitsAux_none_append _ init.toNat_lt (hinv.2 hvf)
  case loop_exit.b.then =>
    unfold parseDecTail.Post
    rw [range_usize_length] at hinv
    have hok := hinv.1 h_then
    rw [List.take_length] at hok
    exact ⟨fun v hv => by injection hv with hv; subst hv; exact hok, fun h => by cases h⟩
  case loop_exit.b.else =>
    unfold parseDecTail.Post
    rw [range_usize_length] at hinv
    have hno := hinv.2 (Bool.eq_false_iff.mpr h_else)
    rw [List.take_length] at hno
    exact ⟨(fun _ h => by cases h), fun _ => hno⟩
  all_goals
    have _hbd := tail.bounded
    try have _hlt : pref.length < tail.toList.length := by have := hsp.2; omega
    first
      | (have _hbi : tail.toVector[b]'(by omega) = tail.toList[pref.length]'(by omega) := by
           simp [Slice.toVector, hsp.1]
         have _hdt : isAsciiDigit (tail.toList[pref.length]'(by omega)) = true := by
           have hp := h_checkDecDigit
           simp only [checkDecDigit.Post, Nat.zero_add, _hbi, UInt8.ofNat_toNat] at hp
           rw [← hp]; exact eq_true_of_not_bang h_else
         obtain ⟨_hdig, _hsub, _⟩ := dec_digit_facts _hdt
         first
           | (have _hfit : acc'.toNat * 10 +
                ((tail.toList[pref.length]'(by omega)).toNat - 48) < 2 ^ 64 := by
                have hp := h_canAppendDecDigit
                simp only [canAppendDecDigit.Post, Nat.zero_add, _hbi,
                  UInt8.toNat_toUInt64, _hsub] at hp
                exact of_decide_eq_true (by rw [← hp]; exact eq_true_of_not_bang h_else_2)
              have _hmul : (acc' * 10).toNat = acc'.toNat * 10 := by
                rw [UInt64.toNat_mul]; simp only [UInt64.reduceToNat]
                exact Nat.mod_eq_of_lt (by omega)
              simp only [Scalar.toNat, Scalar.bound, _hmul, UInt8.toNat_toUInt64,
                UInt64.reduceToNat, UInt8.reduceToNat, Nat.zero_add, _hbi, _hsub, sizeMax_eq] at *
              exfalso; omega)
           | (simp only [canAppendDecDigit.Pre, Scalar.toNat, UInt8.toNat_toUInt64,
                UInt8.reduceToNat, Nat.zero_add, _hbi, _hsub, sizeMax_eq] at *
              first | (exfalso; omega) | omega))
      | (simp only [Scalar.toNat, id_eq, sizeMax_eq] at *
         first | contradiction | (exfalso; omega) | omega)

-- Parse a canonical ASCII unsigned 64-bit decimal slice into a `UInt64`, rejecting empty input,
-- leading zeros, non-digits, and values exceeding `2^64 - 1`.
public mp def parseDecU64 (s : &[UInt8])
    ensures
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

mp prove parseDecU64 by
  mp_vcgen
  all_goals try exact trivial
  case post.then =>
    unfold parseDecU64.Post
    have hnil : s.toList = [] :=
      List.eq_nil_of_length_eq_zero (by simpa [Slice.len, beq_iff_eq] using h_then)
    exact ⟨(fun _ h => by cases h), fun _ => by simp [hnil, parseDecU64Spec]⟩
  case post.else.then =>
    unfold parseDecU64.Post
    have hpos : 0 < s.toList.length := by
      have : s.toList.length ≠ 0 := by simpa [Slice.len, beq_iff_eq] using h_else
      omega
    have h0 : s.toVector[0]'(by omega) = s.toList[0]'hpos := by simp [Slice.toVector]
    have hnf : isAsciiDigit (s.toList[0]'hpos) = false := by
      have hp := h_checkDecDigit
      simp only [checkDecDigit.Post, h0, UInt8.ofNat_toNat] at hp
      rw [← hp]; exact eq_false_of_bang h_then
    have hnd : parseDecDigitSpec (s.toList[0]'hpos) = none := by simp [parseDecDigitSpec, hnf]
    cases hs : s.toList with
    | nil => simp [hs] at hpos
    | cons b rest =>
      simp only [hs, List.getElem_cons_zero] at hnd
      cases rest with
      | nil => exact ⟨(fun _ h => by cases h), fun _ => by simp [parseDecU64Spec, hnd]⟩
      | cons _ _ => exact ⟨(fun _ h => by cases h), fun _ => by simp [parseDecU64Spec, hnd]⟩
  case post.else.else.then.then =>
    unfold parseDecU64.Post
    have hlen1 : s.toList.length = 1 := by simpa [Slice.len, beq_iff_eq] using h_then_2
    have hb0 : s.toList[0]'(by omega) = asciiZero := by
      simpa [Slice.toVector, beq_iff_eq] using h_then
    cases hs : s.toList with
    | nil => simp [hs] at hlen1
    | cons b rest =>
      cases rest with
      | cons _ _ => simp [hs] at hlen1
      | nil =>
        simp only [hs, List.getElem_cons_zero] at hb0
        subst hb0
        exact ⟨fun v hv => by injection hv with hv; subst hv; decide, fun h => by cases h⟩
  case post.else.else.then.else =>
    unfold parseDecU64.Post
    have hpos : 0 < s.toList.length := by
      have : s.toList.length ≠ 0 := by simpa [Slice.len, beq_iff_eq] using h_else
      omega
    have hne1 : s.toList.length ≠ 1 := by simpa [Slice.len, beq_iff_eq] using h_else_3
    have hb0 : s.toList[0]'hpos = asciiZero := by
      simpa [Slice.toVector, beq_iff_eq] using h_then
    cases hs : s.toList with
    | nil => simp [hs] at hpos
    | cons b rest =>
      cases rest with
      | nil => simp [hs] at hne1
      | cons _ _ =>
        simp only [hs, List.getElem_cons_zero] at hb0
        subst hb0
        exact ⟨(fun _ h => by cases h), fun _ => rfl⟩
  case post.else.else.else =>
    have hbd := s.bounded
    have _hpos : 0 < s.toList.length := by
      have : s.toList.length ≠ 0 := by simpa [Slice.len, beq_iff_eq] using h_else
      omega
    exact ⟨by omega, hbd⟩
  case post.else.else.else =>
    unfold parseDecU64.Post
    have hpos : 0 < s.toList.length := by
      have : s.toList.length ≠ 0 := by simpa [Slice.len, beq_iff_eq] using h_else
      omega
    have h0 : s.toVector[0]'(by omega) = s.toList[0]'hpos := by simp [Slice.toVector]
    have hdt : isAsciiDigit (s.toList[0]'hpos) = true := by
      have hp := h_checkDecDigit
      simp only [checkDecDigit.Post, h0, UInt8.ofNat_toNat] at hp
      rw [← hp]; exact eq_true_of_not_bang h_else_2
    have hdig : 48 ≤ (s.toList[0]'hpos).toNat ∧ (s.toList[0]'hpos).toNat ≤ 57 := by
      simpa [isAsciiDigit, UInt8.le_iff_toNat_le] using hdt
    have hne0 : (s.toList[0]'hpos).toNat ≠ 48 := by
      intro heq
      apply h_else_3
      rw [beq_iff_eq, h0]; exact UInt8.toNat_inj.mp heq
    have hsub : (s.toList[0]'hpos - 48).toUInt64.toNat = (s.toList[0]'hpos).toNat - 48 := by
      rw [UInt8.toNat_toUInt64]; exact u8_sub_toNat (by simp; omega)
    have hx : x.toList = s.toList.drop 1 := slice_tail_reborrow_eq hpos (by assumption)
    have hpd : parseDecDigitSpec (s.toList[0]'hpos) = some ((s.toList[0]'hpos).toNat - 48) := by
      simp [parseDecDigitSpec, hdt]
    have hspec : parseDecU64Spec s.toList =
        parseDecDigitsAux (s.toVector[0]'(by omega) - 48).toUInt64.toNat x.toList := by
      rw [h0, hsub, hx]
      exact parseDecU64Spec_eq_tail hpos hpd (by omega)
    rw [hspec]
    exact h_parseDecTail
  all_goals
    have _hbd := s.bounded
    try dsimp only at *
    first
      | (have _hpos : 0 < s.toList.length := by
           have : s.toList.length ≠ 0 := by simpa [Slice.len, beq_iff_eq] using h_else
           omega
         have _h0 : s.toVector[0]'(by omega) = s.toList[0]'_hpos := by simp [Slice.toVector]
         have _hdt : isAsciiDigit (s.toList[0]'_hpos) = true := by
           have hp := h_checkDecDigit
           simp only [checkDecDigit.Post, _h0, UInt8.ofNat_toNat] at hp
           rw [← hp]; exact eq_true_of_not_bang h_else_2
         have _hdig : 48 ≤ (s.toList[0]'_hpos).toNat ∧ (s.toList[0]'_hpos).toNat ≤ 57 := by
           simpa [isAsciiDigit, UInt8.le_iff_toNat_le] using _hdt
         simp only [Scalar.toNat, UInt8.reduceToNat, Nat.zero_add, _h0] at *
         exfalso; omega)
      | (simp only [sizeMax_eq, beq_iff_eq] at *
         first | contradiction | (exfalso; omega) | omega |
           (focus (repeat' apply And.intro); all_goals omega))

/-! ## Executable signed decimal `mp def`s -/

private theorem formatDecI64_neg_take {dst : Slice UInt8}
    {v : Vector UInt8 dst.toList.length} {m n : Nat} {a : Vector UInt8 m}
    (h1 : 1 ≤ dst.toList.length)
    (hv : if 0 + 1 = 0 ∧ dst.toList.length - 1 = dst.toList.length then v.toList = a.toList
          else v.toList = dst.toVector.toList.take (0 + 1) ++ a.toList ++
            dst.toVector.toList.drop (0 + 1 + (dst.toList.length - 1))) :
    ((v.set 0 asciiMinus (by omega)).toList.take (n + 1)) = asciiMinus :: a.toList.take n := by
  simp only [Nat.zero_add, show ¬ (1 = 0) by omega, false_and, ↓reduceIte,
    slice_toVector_toList] at hv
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
    (hre : (if 0 + 1 = 0 ∧ dst.toList.length - 1 = dst.toList.length then
        x.toList = dst.toVector.toList
          else x.toList = (dst.toVector.toList.drop (0 + 1)).take (dst.toList.length - 1)) ∧
        (if 0 + 1 = 0 ∧ dst.toList.length - 1 = dst.toList.length then v.toList = a.toList
          else v.toList = dst.toVector.toList.take (0 + 1) ++ a.toList ++
            dst.toVector.toList.drop (0 + 1 + (dst.toList.length - 1))))
    (ha : a.toList = x.toList) :
    v.toList = dst.toList := by
  have hx' : x.toList = dst.toList.drop 1 := slice_tail_reborrow_eq h1 hre.1
  have hv := hre.2
  simp only [Nat.zero_add, show ¬ (1 = 0) by omega, false_and, ↓reduceIte,
    slice_toVector_toList] at hv
  have hdrop : dst.toList.drop (1 + (dst.toList.length - 1)) = [] :=
    List.drop_eq_nil_of_le (by omega)
  rw [hv, ha, hx', hdrop, List.append_nil, List.take_append_drop]

-- Format `x` as canonical ASCII signed decimal into `dst`, returning the number of bytes written
-- (`1..20`, handling `INT64_MIN` without overflow), or `err ()` (leaving `dst` unchanged) if `dst`
-- is too small.
public mp def formatDecI64 (x : Int64) (dst : &mut [UInt8])
    ensures
      (∀ n, result = ok n →
        n = (formatDecI64Spec (Int64.ofInt x)).length ∧
          1 ≤ n ∧ n ≤ maxDecI64Len ∧ n ≤ dst.len ∧
          dst'.toList.take n = formatDecI64Spec (Int64.ofInt x)) ∧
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
    | err _ => return err ()
    | ok n =>
      dst[0] := '-'
      return ok (n + 1)

mp prove formatDecI64 by
  mp_vcgen
  all_goals try exact trivial
  all_goals try exact ⟨by omega, dst.bounded⟩
  case post.then =>
    have hx : x.toList = dst.toList := by
      have h := ‹if _ then x.toList = _ else _›
      simp only [Nat.zero_add, Nat.sub_zero, and_self, ↓reduceIte, slice_toVector_toList] at h
      exact h
    simp only [Slice.toList_ofVector, Vector.length_toList, Slice.len, hx]
    exact ⟨by omega, by omega⟩
  case post.then =>
    unfold formatDecI64.Post
    have hnn : ¬ (‹Int64› < 0) := by
      have hge : 0 ≤ (‹Int64›).toInt := by
        simpa [Int64.le_iff_toInt_le] using of_decide_eq_true h_then
      rw [Int64.lt_iff_toInt_lt, Int64.toInt_zero]; omega
    have hspec : formatDecI64Spec (Int64.ofInt (‹Int64›).toInt) =
        formatDecU64Spec (‹Int64›).toUInt64 := by
      rw [Int64.ofInt_toInt]; simp [formatDecI64Spec, hnn]
    have hx : x.toList = dst.toList := by
      have h := ‹if _ then x.toList = _ else _›
      simp only [Nat.zero_add, Nat.sub_zero, and_self, ↓reduceIte, slice_toVector_toList] at h
      exact h
    have hv := ‹if _ then a.toList = _ else _›
    simp only [Nat.zero_add, Nat.sub_zero, and_self, ↓reduceIte, Slice.toList_ofVector] at hv
    rw [hspec]
    constructor
    · intro n hn
      obtain ⟨hlen, h1, h20, hfit, htake⟩ := h_formatDecU64.1 n hn
      simp only [UInt64.ofNat_toNat, Slice.len, hx] at hlen hfit htake
      exact ⟨hlen, h1, h20, hfit, by rw [hv]; exact htake⟩
    · intro herr
      obtain ⟨hlt, heq⟩ := h_formatDecU64.2 herr
      simp only [UInt64.ofNat_toNat, Slice.len, hx] at hlt heq
      exact ⟨hlt, by rw [hv]; exact heq⟩
  case post.else.then =>
    unfold formatDecI64.Post
    have h0 : dst.toList.length < 1 := of_decide_eq_true h_then
    have h1 := (formatDecI64Spec_length_bounds (Int64.ofInt x.toInt)).1
    exact ⟨(fun _ h => by cases h), fun _ => ⟨by simp only [Slice.len]; omega,
      slice_toVector_toList dst⟩⟩
  case post.else.else =>
    have h1 : 1 ≤ dst.toList.length := by
      have : ¬ (dst.toList.length < 1) := fun h => h_else_2 (decide_eq_true h); omega
    have hx' : x.toList = dst.toList.drop 1 := slice_tail_reborrow_eq h1 (by assumption)
    simp only [Slice.toList_ofVector, Vector.length_toList]
    simp only [Slice.len, hx', List.length_drop]
    exact ⟨by omega, trivial⟩
  case post.else.else.err =>
    unfold formatDecI64.Post
    have hneg : ‹Int64› < 0 := by
      have : ¬ (0 ≤ ‹Int64›) := fun h => h_else (decide_eq_true h)
      rw [Int64.le_iff_toInt_le, Int64.toInt_zero] at this
      rw [Int64.lt_iff_toInt_lt, Int64.toInt_zero]; omega
    have h1 : 1 ≤ dst.toList.length := by
      have : ¬ (dst.toList.length < 1) := fun h => h_else_2 (decide_eq_true h); omega
    have hx' : x.toList = dst.toList.drop 1 := slice_tail_reborrow_eq h1 (by assumption)
    obtain ⟨hlt, ha⟩ := h_formatDecU64.2 (by assumption)
    have hspec : formatDecI64Spec (Int64.ofInt (‹Int64›).toInt) =
        asciiMinus :: formatDecU64Spec (0 - (‹Int64›).toUInt64) := by
      rw [Int64.ofInt_toInt]; simp [formatDecI64Spec, hneg]
    simp only [Slice.len, hx', List.length_drop, UInt64.ofNat_toNat] at hlt
    exact ⟨(fun _ h => by cases h), fun _ =>
      ⟨by rw [hspec, List.length_cons]; simp only [Slice.len]; omega,
        formatDecI64_neg_err_unchanged h1 ⟨by assumption, by assumption⟩ ha⟩⟩
  case post.else.else.ok =>
    unfold formatDecI64.Post
    have hneg : ‹Int64› < 0 := by
      have : ¬ (0 ≤ ‹Int64›) := fun h => h_else (decide_eq_true h)
      rw [Int64.le_iff_toInt_le, Int64.toInt_zero] at this
      rw [Int64.lt_iff_toInt_lt, Int64.toInt_zero]; omega
    have h1 : 1 ≤ dst.toList.length := by
      have : ¬ (dst.toList.length < 1) := fun h => h_else_2 (decide_eq_true h); omega
    have hx' : x.toList = dst.toList.drop 1 := slice_tail_reborrow_eq h1 (by assumption)
    obtain ⟨hlen, hge1, _, hfit, htake⟩ := h_formatDecU64.1 _ (by assumption)
    have hspec : formatDecI64Spec (Int64.ofInt (‹Int64›).toInt) =
        asciiMinus :: formatDecU64Spec (0 - (‹Int64›).toUInt64) := by
      rw [Int64.ofInt_toInt]; simp [formatDecI64Spec, hneg]
    simp only [Slice.len, UInt64.ofNat_toNat] at hlen hfit htake
    have hle19 := formatDecU64Spec_length_le_19 (i64_toUInt64_neg_bounds hneg).2
    constructor
    · intro n hn
      injection hn with hn; subst hn
      rw [hspec, List.length_cons]
      have hxlen : x.toList.length = dst.toList.length - 1 := by simp [hx']
      exact ⟨by omega, by omega, by omega, by simp only [Slice.len]; omega,
        by rw [formatDecI64_neg_take h1 (by assumption), htake]⟩
    · intro h; cases h
  all_goals
    have _hbd := dst.bounded
    try (
      have _h1 : 1 ≤ dst.toList.length := by
        have : ¬ (dst.toList.length < 1) := fun h => h_else_2 (decide_eq_true h); omega)
    first
      | (obtain ⟨_, _, _, _hfit, _⟩ := h_formatDecU64.1 _ (by assumption)
         have _hx' := slice_tail_reborrow_eq _h1 (by assumption)
         try simp only [Slice.len, _hx', List.length_drop, Scalar.toNat, id_eq, Scalar.bound,
           sizeMax_eq] at *
         first | (exfalso; omega) | omega)
      | (try simp only [sizeMax_eq] at *
         first | contradiction | (exfalso; omega) | (simp_all; done) | omega |
           (focus (repeat' apply And.intro); all_goals omega))

-- Parse a canonical ASCII signed 64-bit decimal slice into an `Int64`, handling `INT64_MIN`
-- without overflow and rejecting `"-0"`, `'+'`, leading zeros, non-digits, and out-of-range values.
public mp def parseDecI64 (s : &[UInt8])
    ensures
      (∀ v, result = ok v → parseDecI64Spec s.toList = some v) ∧
      (result = err () → parseDecI64Spec s.toList = none) :
    Result Unit Int64 := do
  if s.len == 0 then
    return err ()
  if s[0] == '-' then
    match parseDecU64 (&s[1...<s.len]) with
    | err _ => return err ()
    | ok mag =>
      if mag == 0 then
        return err ()
      if mag > i64MinMag then
        return err ()
      return ok (bitsToInt64 (0 -% mag))
  else
    match parseDecU64 s with
    | err _ => return err ()
    | ok mag =>
      if mag > i64MaxMag then
        return err ()
      return ok (bitsToInt64 mag)

private theorem parseDecI64Spec_of_head_minus {bs : List UInt8} (hpos : 0 < bs.length)
    (h0 : bs[0]'hpos = asciiMinus) :
    parseDecI64Spec bs =
      match parseDecU64Spec (bs.drop 1) with
      | none => none
      | some mag =>
        if 0 < mag ∧ mag ≤ i64MinMag then some (0 - mag).toInt64 else none := by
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

mp prove parseDecI64 by
  mp_vcgen
  all_goals try exact trivial
  all_goals try exact ⟨by omega, s.bounded⟩
  case post.then =>
    unfold parseDecI64.Post
    have hnil : s.toList = [] :=
      List.eq_nil_of_length_eq_zero (by simpa [Slice.len, beq_iff_eq] using h_then)
    exact ⟨(fun _ h => by cases h), fun _ => by simp [hnil, parseDecI64Spec]⟩
  case post.else.then.parseDecU64_err =>
    unfold parseDecI64.Post
    have hpos : 0 < s.toList.length := by
      have : s.toList.length ≠ 0 := by simpa [Slice.len, beq_iff_eq] using h_else
      omega
    have hx := slice_tail_reborrow_eq hpos (by assumption)
    have hnone := h_parseDecU64.2 (by assumption); rw [hx] at hnone
    have hb0 : s.toList[0]'hpos = asciiMinus := by simpa [Slice.toVector, beq_iff_eq] using h_then
    exact ⟨(fun _ h => by cases h), fun _ => by
      rw [parseDecI64Spec_of_head_minus hpos hb0, hnone]⟩
  case post.else.then.parseDecU64_ok.then =>
    unfold parseDecI64.Post
    have hpos : 0 < s.toList.length := by
      have : s.toList.length ≠ 0 := by simpa [Slice.len, beq_iff_eq] using h_else
      omega
    have hx := slice_tail_reborrow_eq hpos (by assumption)
    have hok := h_parseDecU64.1 _ (by assumption); rw [hx] at hok
    have hb0 : s.toList[0]'hpos = asciiMinus := by simpa [Slice.toVector, beq_iff_eq] using h_then
    have hmag0 : ‹UInt64› = 0 := beq_iff_eq.mp h_then_2
    exact ⟨(fun _ h => by cases h), fun _ => by
      rw [parseDecI64Spec_of_head_minus hpos hb0, hok]; simp [hmag0]⟩
  case post.else.then.parseDecU64_ok.else.then =>
    unfold parseDecI64.Post
    have hpos : 0 < s.toList.length := by
      have : s.toList.length ≠ 0 := by simpa [Slice.len, beq_iff_eq] using h_else
      omega
    have hx := slice_tail_reborrow_eq hpos (by assumption)
    have hok := h_parseDecU64.1 _ (by assumption); rw [hx] at hok
    have hb0 : s.toList[0]'hpos = asciiMinus := by simpa [Slice.toVector, beq_iff_eq] using h_then
    have hgt : ¬ (‹UInt64› ≤ i64MinMag) := by
      have h := of_decide_eq_true h_then_2
      rw [UInt64.lt_iff_toNat_lt] at h; rw [UInt64.le_iff_toNat_le]
      simp only [i64MinMag_toNat] at h ⊢; omega
    exact ⟨(fun _ h => by cases h), fun _ => by
      rw [parseDecI64Spec_of_head_minus hpos hb0, hok]; simp [hgt]⟩
  case post.else.then.parseDecU64_ok.else.else =>
    unfold parseDecI64.Post
    have hpos : 0 < s.toList.length := by
      have : s.toList.length ≠ 0 := by simpa [Slice.len, beq_iff_eq] using h_else
      omega
    have hx := slice_tail_reborrow_eq hpos (by assumption)
    have hok := h_parseDecU64.1 _ (by assumption); rw [hx] at hok
    have hb0 : s.toList[0]'hpos = asciiMinus := by simpa [Slice.toVector, beq_iff_eq] using h_then
    have hposM : 0 < ‹UInt64› := by
      have hne : (‹UInt64›).toNat ≠ 0 :=
        fun h => h_else_2 (beq_iff_eq.mpr (UInt64.toNat_inj.mp h))
      rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_zero]; omega
    have hleM : ‹UInt64› ≤ i64MinMag := by
      have : ¬ (i64MinMag < ‹UInt64›) := fun h => h_else_3 (decide_eq_true h)
      rw [UInt64.lt_iff_toNat_lt] at this; rw [UInt64.le_iff_toNat_le]; omega
    exact ⟨fun v hv => by
      injection hv with hv; subst hv
      rw [parseDecI64Spec_of_head_minus hpos hb0, hok]; simp [hposM, hleM],
      fun h => by cases h⟩
  case post.else.else.parseDecU64_err =>
    unfold parseDecI64.Post
    have hpos : 0 < s.toList.length := by
      have : s.toList.length ≠ 0 := by simpa [Slice.len, beq_iff_eq] using h_else
      omega
    have hx := slice_reborrow_eq (by assumption)
    have hnone := h_parseDecU64.2 (by assumption); rw [hx] at hnone
    have hb0 : (s.toList[0]'hpos == asciiMinus) = false := by
      rw [Bool.eq_false_iff]; simpa [Slice.toVector] using h_else_2
    exact ⟨(fun _ h => by cases h), fun _ => by
      rw [parseDecI64Spec_of_head_ne_minus hpos hb0, hnone]⟩
  case post.else.else.parseDecU64_ok.then =>
    unfold parseDecI64.Post
    have hpos : 0 < s.toList.length := by
      have : s.toList.length ≠ 0 := by simpa [Slice.len, beq_iff_eq] using h_else
      omega
    have hx := slice_reborrow_eq (by assumption)
    have hok := h_parseDecU64.1 _ (by assumption); rw [hx] at hok
    have hb0 : (s.toList[0]'hpos == asciiMinus) = false := by
      rw [Bool.eq_false_iff]; simpa [Slice.toVector] using h_else_2
    have hgt : ¬ (‹UInt64› ≤ i64MaxMag) := by
      have h := of_decide_eq_true h_then
      rw [UInt64.lt_iff_toNat_lt] at h; rw [UInt64.le_iff_toNat_le]
      simp only [i64MaxMag_toNat] at h ⊢; omega
    exact ⟨(fun _ h => by cases h), fun _ => by
      rw [parseDecI64Spec_of_head_ne_minus hpos hb0, hok]; simp [hgt]⟩
  case post.else.else.parseDecU64_ok.else =>
    unfold parseDecI64.Post
    have hpos : 0 < s.toList.length := by
      have : s.toList.length ≠ 0 := by simpa [Slice.len, beq_iff_eq] using h_else
      omega
    have hx := slice_reborrow_eq (by assumption)
    have hok := h_parseDecU64.1 _ (by assumption); rw [hx] at hok
    have hb0 : (s.toList[0]'hpos == asciiMinus) = false := by
      rw [Bool.eq_false_iff]; simpa [Slice.toVector] using h_else_2
    have hle : ‹UInt64› ≤ i64MaxMag := by
      have h : ¬ (i64MaxMag < ‹UInt64›) := fun h => h_else_3 (decide_eq_true h)
      rw [UInt64.lt_iff_toNat_lt] at h; rw [UInt64.le_iff_toNat_le]; omega
    exact ⟨fun v hv => by
      injection hv with hv; subst hv
      rw [parseDecI64Spec_of_head_ne_minus hpos hb0, hok]; simp [hle],
      fun h => by cases h⟩
  all_goals
    have _hbd := s.bounded
    simp only [sizeMax_eq, beq_iff_eq] at *
    first | contradiction | (exfalso; omega) | omega |
      (focus (repeat' apply And.intro); all_goals omega)

/-! ## Executable lowercase hexadecimal `mp def`s -/

-- Encode a 4-bit nibble `0..15` to its lowercase ASCII hex digit.
private mp def hexDigit (n : UInt8) requires n < 16
    ensures result = (hexNibbleByte (UInt8.ofNat n)).toNat : UInt8 := do
  if n < 10 then
    return n + '0'
  else
    return n - 10 + 'a'

mp prove hexDigit by
  mp_vcgen
  all_goals try exact trivial
  case post.then =>
    have hpre : n.toNat < 16 := h_pre
    have hlt : n.toNat < 10 := by simpa [UInt8.lt_iff_toNat_lt] using of_decide_eq_true h_then
    unfold hexDigit.Post
    rw [UInt8.ofNat_toNat, hexNibbleByte_toNat hpre, ite_eq_left hlt, UInt8.toNat_add]
    change (n.toNat + 48) % 256 = 48 + n.toNat; omega
  case post.else =>
    have hpre : n.toNat < 16 := h_pre
    have hge : ¬ (n.toNat < 10) := by
      have : ¬ (n < 10) := fun h => h_else (decide_eq_true h)
      simpa [UInt8.lt_iff_toNat_lt] using this
    unfold hexDigit.Post
    rw [UInt8.ofNat_toNat, hexNibbleByte_toNat hpre, ite_eq_right hge, UInt8.toNat_add,
      u8_sub_toNat (by simp; omega)]
    change (n.toNat - 10 + 97) % 256 = 87 + n.toNat; omega
  all_goals
    have _hpre : n.toNat < 16 := h_pre
    try (
      have _hge : 10 ≤ n.toNat := by
        have : ¬ (n < 10) := fun h => h_else (decide_eq_true h)
        rw [UInt8.lt_iff_toNat_lt] at this; simp at this; omega)
    simp only [Scalar.toNat, Scalar.bound, UInt8.reduceToNat, decide_eq_true_eq,
      UInt8.lt_iff_toNat_lt] at *
    first
      | (have _hsub : (n - 10).toNat = n.toNat - 10 := u8_sub_toNat (by simp; omega)
         exfalso; omega)
      | (exfalso; omega)

-- Encode `src` as lowercase ASCII hexadecimal into `dst`, returning `2 * src.len` on success,
-- or `err ()` (leaving `dst` unchanged) if `dst.len < 2 * src.len`.
public mp def encodeHex (src : &[UInt8]) (dst : &mut [UInt8])
    ensures
      (∀ n, result = ok n →
        n = (formatHexBytesSpec src.toList).length ∧ n ≤ dst.len ∧
          dst'.toList.take n = formatHexBytesSpec src.toList) ∧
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
    have hlt : dst.toList.length / 2 < src.toList.length := of_decide_eq_true h_then
    exact ⟨(fun _ h => by cases h), fun _ =>
      ⟨by rw [formatHexBytesSpec_length]; simp only [Slice.len]; omega,
        slice_toVector_toList dst⟩⟩
  case loop_entry.b.else => exact ⟨rfl, by simp [formatHexBytesSpec]⟩
  case loop_step.b.else =>
    have _hge : 2 * src.toList.length ≤ dst.toList.length := by
      have : ¬ (dst.toList.length / 2 < src.toList.length) := fun h => h_else (decide_eq_true h)
      omega
    have hlt : pref.length < src.toList.length := by have := hsp.2; omega
    have hbi : src.toVector[b]'(by omega) = src.toList[pref.length]'(by omega) := by
      simp [Slice.toVector, hsp.1]
    rcases hinv with ⟨hidx, htake⟩
    have hhi_eq : ((src.toList[pref.length]'(by omega)).toUInt64 >>> 4).toUInt8 =
        (src.toList[pref.length]'(by omega)) >>> 4 := by
      apply UInt8.toNat_inj.mp
      rw [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, UInt8.toNat_toUInt64, u8_shr4_toNat]
      simp only [UInt64.reduceToNat, Nat.reduceMod, Nat.shiftRight_eq_div_pow, Nat.reducePow]
      have := (src.toList[pref.length]'(by omega)).toNat_lt
      exact Nat.mod_eq_of_lt (by omega)
    simp only [hexDigit.Post, Nat.zero_add, hbi, hhi_eq, UInt8.ofNat_toNat] at h_hexDigit
    simp only [hexDigit.Post, Nat.zero_add, hbi, UInt8.ofNat_toNat] at h_hexDigit_2
    have hd1 : _ = hexNibbleByte ((src.toList[pref.length]'(by omega)) >>> 4) :=
      UInt8.toNat_inj.mp h_hexDigit
    have hd2 : _ = hexNibbleByte ((src.toList[pref.length]'(by omega)) &&& hexNibbleMask) :=
      UInt8.toNat_inj.mp h_hexDigit_2
    refine ⟨by simp [hidx], ?_⟩
    simp only [List.length_append, List.length_singleton, List.take_add_one,
      List.getElem?_eq_getElem hlt, Option.toList_some, formatHexBytesSpec_append, Nat.zero_add,
      hd1, hd2]
    rw [show 2 * (pref.length + 1) = (2 * pref.length + 1) + 1 by omega]
    let d1 := hexNibbleByte ((src.toList[pref.length]'(by omega)) >>> 4)
    let d2 := hexNibbleByte ((src.toList[pref.length]'(by omega)) &&& hexNibbleMask)
    have hst2 := take_set_append (dst'.set (2 * idx') d1 (by omega))
      (2 * pref.length + 1) d2 (by omega)
    have hst1 := take_set_append dst' (2 * pref.length) d1 (by omega)
    simp only [hidx] at hst2 ⊢
    rw [hst2, hst1, htake, List.append_assoc]
    rfl
  case loop_exit.b.else =>
    unfold encodeHex.Post
    rw [range_usize_length, List.take_length] at hinv
    have hge : 2 * src.toList.length ≤ dst.toList.length := by
      have : ¬ (dst.toList.length / 2 < src.toList.length) := fun h => h_else (decide_eq_true h)
      omega
    exact ⟨fun n hn => by
      injection hn with hn; subst hn
      exact ⟨by rw [formatHexBytesSpec_length], by simp only [Slice.len]; omega, hinv.2⟩,
      fun h => by cases h⟩
  all_goals
    have _hs := src.bounded
    have _hd := dst.bounded
    try have _hidx := hinv.1
    try have _hlt : pref.length < src.toList.length := by have := hsp.2; omega
    try (
      have _hge : 2 * src.toList.length ≤ dst.toList.length := by
        have : ¬ (dst.toList.length / 2 < src.toList.length) := fun h => h_else (decide_eq_true h)
        omega)
    try simp only [hexDigit.Pre, Scalar.toNat, id_eq, Scalar.bound, sizeMax_eq,
      UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, UInt8.toNat_toUInt64,
      UInt64.reduceToNat, Nat.reduceMod, Nat.shiftRight_eq_div_pow, Nat.reducePow,
      u8_and0F_toNat, Nat.zero_add] at *
    first
      | (have := (src.toVector[b]'(by omega)).toNat_lt; omega)
      | (have := (src.toVector[b]'(by omega)).toNat_lt; exfalso; omega)
      | contradiction
      | (exfalso; omega)
      | omega

-- Decode a validated lowercase ASCII hex digit to its nibble value `0..15`.
private mp def parseHexNibble (b : UInt8) requires isLowerHexDigit (UInt8.ofNat b) = true
    ensures parseHexNibbleSpec (UInt8.ofNat b) = some (UInt8.ofNat result) ∧ result < 16 :
    UInt8 := do
  if b ≤ '9' then
    return b - '0'
  else
    return b - 'a' + 10

mp prove parseHexNibble by
  mp_vcgen
  all_goals try exact trivial
  case post.then =>
    have hpre : isLowerHexDigit b = true := by
      simpa [parseHexNibble.Pre, UInt8.ofNat_toNat] using h_pre
    simp only [isLowerHexDigit, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      UInt8.le_iff_toNat_le, asciiZero_toNat, asciiNine_toNat, asciiLowerA_toNat,
      asciiLowerF_toNat] at hpre
    have hle : b.toNat ≤ 57 := by simpa [UInt8.le_iff_toNat_le] using of_decide_eq_true h_then
    have h09 : (asciiZero ≤ b && b ≤ asciiNine) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le,
        asciiZero_toNat, asciiNine_toNat]; omega
    have hsub : (b - 48).toNat = b.toNat - 48 := u8_sub_toNat (by simp; omega)
    unfold parseHexNibble.Post parseHexNibbleSpec
    simp only [UInt8.ofNat_toNat, h09, ↓reduceIte]
    exact ⟨trivial, by omega⟩
  case post.else =>
    have hpre : isLowerHexDigit b = true := by
      simpa [parseHexNibble.Pre, UInt8.ofNat_toNat] using h_pre
    simp only [isLowerHexDigit, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      UInt8.le_iff_toNat_le, asciiZero_toNat, asciiNine_toNat, asciiLowerA_toNat,
      asciiLowerF_toNat] at hpre
    have hgt : 57 < b.toNat := by
      have : ¬ (b ≤ 57) := fun h => h_else (decide_eq_true h)
      rw [UInt8.le_iff_toNat_le] at this; simp only [UInt8.reduceToNat] at this; omega
    have hn09 : (asciiZero ≤ b && b ≤ asciiNine) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, UInt8.le_iff_toNat_le,
        asciiZero_toNat, asciiNine_toNat]; omega
    have haf : (asciiLowerA ≤ b && b ≤ asciiLowerF) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le,
        asciiLowerA_toNat, asciiLowerF_toNat]; omega
    have hsub : (b - 97).toNat = b.toNat - 97 := u8_sub_toNat (by simp; omega)
    have hadd : (b - 97 + 10).toNat = b.toNat - 97 + 10 := by
      rw [UInt8.toNat_add, hsub]; simp only [UInt8.reduceToNat]; omega
    unfold parseHexNibble.Post parseHexNibbleSpec
    simp only [UInt8.ofNat_toNat, hn09, Bool.false_eq_true, ↓reduceIte, haf]
    exact ⟨trivial, by omega⟩
  all_goals
    have _hpre : isLowerHexDigit b = true := by
      simpa [parseHexNibble.Pre, UInt8.ofNat_toNat] using h_pre
    simp only [isLowerHexDigit, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      UInt8.le_iff_toNat_le, asciiZero_toNat, asciiNine_toNat, asciiLowerA_toNat,
      asciiLowerF_toNat] at _hpre
    try (
      have _hgt : ¬ (b.toNat ≤ 57) := by
        have : ¬ (b ≤ 57) := fun h => h_else (decide_eq_true h)
        simpa [UInt8.le_iff_toNat_le] using this)
    simp only [Scalar.toNat, Scalar.bound, UInt8.le_iff_toNat_le, UInt8.reduceToNat,
      decide_eq_true_eq] at *
    first
      | (have _hsub : (b - 97).toNat = b.toNat - 97 := u8_sub_toNat (by simp; omega)
         exfalso; omega)
      | (exfalso; omega)

-- Check whether every byte in `src` is a lowercase ASCII hex digit.
private mp def isAllLowerHex (src : &[UInt8])
    ensures result = src.toList.all isLowerHexDigit : Bool := do
  let mut ok := true
  for b in src invariant pref _ => ok' = (src.toList.take pref.length).all isLowerHexDigit do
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
  mp_vcgen
  all_goals try exact trivial
  all_goals try have hsp := Range.split_usize hsplit
  case loop_entry.b => simp
  case loop_exit.b =>
    unfold isAllLowerHex.Post
    rw [range_usize_length, List.take_length] at hinv
    exact hinv
  all_goals
    have _hbd := src.bounded
    first
      | (have hlt : pref.length < src.toList.length := by have := hsp.2; omega
         have hbi : src.toVector[b]'(by omega) = src.toList[pref.length]'(by omega) := by
           simp [Slice.toVector, hsp.1]
         simp only [List.length_append, List.length_singleton, List.take_add_one,
           List.getElem?_eq_getElem hlt, Option.toList_some, List.all_append, List.all_cons,
           List.all_nil, Bool.and_true]
         simp only [Nat.zero_add, hbi, UInt8.lt_iff_toNat_lt, UInt8.le_iff_toNat_le,
           UInt8.reduceToNat, decide_eq_true_eq] at *
         first
           | (have hf : isLowerHexDigit (src.toList[pref.length]'(by omega)) = false := by
                unfold isLowerHexDigit
                simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not,
                  UInt8.le_iff_toNat_le, asciiZero_toNat, asciiNine_toNat, asciiLowerA_toNat,
                  asciiLowerF_toNat]
                omega
              simp only [hf, Bool.and_false])
           | (have ht : isLowerHexDigit (src.toList[pref.length]'(by omega)) = true := by
                unfold isLowerHexDigit
                simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
                  UInt8.le_iff_toNat_le, asciiZero_toNat, asciiNine_toNat, asciiLowerA_toNat,
                  asciiLowerF_toNat]
                omega
              simp only [ht, Bool.and_true]
              exact hinv))
      | (simp only [Scalar.toNat, id_eq, sizeMax_eq] at *; omega)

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
  | hi :: lo :: rest =>
    have hrest : rest.length % 2 = 0 := by
      simp only [List.length_cons] at ha
      omega
    simp only [List.cons_append, parseHexBytesSpec]
    rw [parseHexBytesSpec_append rest b hrest]
    cases parseHexByteSpec hi lo <;> cases parseHexBytesSpec rest <;>
      cases parseHexBytesSpec b <;> rfl

private theorem take_two_step (l : List UInt8) (i : Nat) (hi : 2 * i + 1 < l.length) :
    l.take (2 * (i + 1)) = l.take (2 * i) ++ [l[2 * i]'(by omega), l[2 * i + 1]'hi] := by
  rw [show 2 * (i + 1) = (2 * i + 1) + 1 by omega, List.take_add_one,
    List.getElem?_eq_getElem hi, Option.toList_some, List.take_add_one,
    List.getElem?_eq_getElem (by omega), Option.toList_some, List.append_assoc]
  rfl

private theorem u8_mul16_add_eq {h l : UInt8} (hh : h.toNat < 16) (hl : l.toNat < 16) :
    h * (16 : UInt8) + l = (h <<< 4) ||| l := by
  apply UInt8.toNat_inj.mp
  rw [u8_combine_nibbles hh hl, UInt8.toNat_add, UInt8.toNat_mul]
  simp only [UInt8.reduceToNat]
  rw [Nat.mod_eq_of_lt (by omega : h.toNat * 16 < 256), Nat.mod_eq_of_lt (by omega)]

-- Decode a validated even-length lowercase hex slice `src` into `dst[0..<src.len / 2]`.
private mp def decodeHexUnchecked (src : &[UInt8]) (dst : &mut [UInt8])
    requires src.len % 2 = 0 ∧ src.len / 2 ≤ dst.len ∧ src.toList.all isLowerHexDigit = true
    ensures parseHexBytesSpec src.toList = some (dst'.toList.take (src.len / 2)) : Unit := do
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
    have hge : src.toList.length / 2 ≤ pref.length := by
      have h := of_decide_eq_true h_then; rw [hsp.1] at h; exact h
    have hbd := src.bounded
    simp only [sizeMax_eq] at hbd
    have hmin1 : min pref.length (src.toList.length / 2) = src.toList.length / 2 :=
      Nat.min_eq_right hge
    have hmin2 : min 4294967295 (src.toList.length / 2) = src.toList.length / 2 :=
      Nat.min_eq_right (by omega)
    rw [range_usize_length, hmin2]
    rw [hmin1] at hinv
    exact hinv
  case loop_step.i.else =>
    have hpre := h_pre
    simp only [decodeHexUnchecked.Pre, Slice.len] at hpre
    have _hi : pref.length < src.toList.length / 2 := by
      have : ¬ (src.toList.length / 2 ≤ i) := fun h => h_else (decide_eq_true h)
      rw [hsp.1] at this; omega
    have h2i : 2 * pref.length + 1 < src.toList.length := by omega
    have hbi0 : src.toVector[2 * i]'(by omega) = src.toList[2 * pref.length]'(by omega) := by
      simp [Slice.toVector, hsp.1]
    have hbi1 : src.toVector[2 * i + 1]'(by omega) = src.toList[2 * pref.length + 1]'h2i := by
      simp [Slice.toVector, hsp.1]
    rcases h_parseHexNibble with ⟨hp1, hlt1⟩
    rcases h_parseHexNibble_2 with ⟨hp2, hlt2⟩
    simp only [UInt8.ofNat_toNat, Nat.zero_add, hbi0] at hp1
    simp only [UInt8.ofNat_toNat, Nat.zero_add, hbi1] at hp2
    have hcomb := u8_mul16_add_eq hlt1 hlt2
    have hmin1 : min pref.length (src.toList.length / 2) = pref.length := Nat.min_eq_left (by omega)
    have hmin2 : min (pref.length + 1) (src.toList.length / 2) = pref.length + 1 :=
      Nat.min_eq_left (by omega)
    simp only [hmin1] at hinv
    simp only [List.length_append, List.length_singleton, hmin2, Nat.zero_add]
    have hlen2 : (src.toList.take (2 * pref.length)).length % 2 = 0 := by
      simp [Nat.min_eq_left (by omega : 2 * pref.length ≤ src.toList.length)]
    rw [take_two_step src.toList pref.length h2i,
      parseHexBytesSpec_append _ _ hlen2, hinv]
    simp only [parseHexBytesSpec, parseHexByteSpec, hp1, hp2, ← hcomb]
    congr 1
    rw [← hsp.1, take_set_append]
  case loop_exit.i =>
    unfold decodeHexUnchecked.Post
    rw [range_usize_length] at hinv
    have hpre := h_pre
    have hbd := src.bounded
    simp only [decodeHexUnchecked.Pre, Slice.len, sizeMax_eq] at hpre hbd
    have hmin : min 4294967295 (src.toList.length / 2) = src.toList.length / 2 :=
      Nat.min_eq_right (by omega)
    rw [hmin] at hinv
    have hlen : 2 * (src.toList.length / 2) = src.toList.length := by omega
    rw [hlen, List.take_length] at hinv
    exact hinv
  all_goals
    have _hs := src.bounded
    have _hd := dst.bounded
    have _hpre := h_pre
    try simp only [decodeHexUnchecked.Pre, Slice.len] at _hpre
    try (
      have _hi : i < src.toList.length / 2 := by
        have : ¬ (src.toList.length / 2 ≤ i) := fun h => h_else (decide_eq_true h)
        omega)
    first
      | (unfold parseHexNibble.Pre
         rw [UInt8.ofNat_toNat]
         exact List.all_eq_true.mp _hpre.2.2 _ (slice_toVector_mem src _ _))
      | (rcases h_parseHexNibble with ⟨_, _⟩; rcases h_parseHexNibble_2 with ⟨_, _⟩
         simp only [Scalar.toNat, Scalar.bound, UInt8.toNat_mul, UInt8.reduceToNat] at *
         exfalso; omega)
      | (simp only [Scalar.toNat, id_eq, Scalar.bound, sizeMax_eq] at *
         first | contradiction | (exfalso; omega) | omega)

-- Decode lowercase ASCII hexadecimal bytes from `src` into `dst`, returning the number of decoded
-- bytes on success, or `err ()` (leaving `dst` unchanged) if `src` has odd length, contains a
-- non-hex byte, or `dst` is too small.
public mp def decodeHex (src : &[UInt8]) (dst : &mut [UInt8])
    ensures
      (∀ n, result = ok n →
        ∃ out, parseHexBytesSpec src.toList = some out ∧ n = out.length ∧ n ≤ dst.len ∧
          dst'.toList.take n = out) ∧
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

mp prove decodeHex by
  mp_vcgen
  all_goals try exact trivial
  all_goals try exact ⟨by omega, src.bounded⟩
  all_goals try exact ⟨by omega, dst.bounded⟩
  case pre.Millipede.Lib.Fmt.decodeHexUnchecked.else.else.else =>
    have hmod : src.toList.length % 2 = 0 := by
      have : ¬ (src.toList.length % 2 ≠ 0) := by simpa [Slice.len, bne_iff_ne] using h_else
      omega
    have hfit : src.toList.length / 2 ≤ dst.toList.length := by
      have : ¬ (dst.toList.length < src.toList.length / 2) := fun h => h_else_2 (decide_eq_true h)
      omega
    have hr := eq_true_of_not_bang h_else_3
    simp only [Nat.zero_add, Nat.sub_zero, and_self, ↓reduceIte, slice_toVector_toList,
      isAllLowerHex.Post, decodeHexUnchecked.Pre, Slice.len] at *
    have hall : src.toList.all isLowerHexDigit = true := by simp_all
    simp_all
  case post.then =>
    unfold decodeHex.Post
    have hodd : src.toList.length % 2 ≠ 0 := by simpa [Slice.len, bne_iff_ne] using h_then
    have hnone : parseHexBytesSpec src.toList = none := by
      cases hp : parseHexBytesSpec src.toList with
      | none => rfl
      | some _ =>
        have h := (parseHexBytesSpec_isSome_iff src.toList).mp (by simp [hp])
        omega
    exact ⟨(fun _ h => by cases h), fun _ => ⟨Or.inl hnone, slice_toVector_toList dst⟩⟩
  case post.else.then =>
    unfold decodeHex.Post
    have hmod : src.toList.length % 2 = 0 := by
      have : ¬ (src.toList.length % 2 ≠ 0) := by simpa [Slice.len, bne_iff_ne] using h_else
      omega
    have hlt : dst.toList.length < src.toList.length / 2 := of_decide_eq_true h_then
    refine ⟨(fun _ h => by cases h), fun _ => ⟨?_, slice_toVector_toList dst⟩⟩
    cases hp : parseHexBytesSpec src.toList with
    | none => exact Or.inl rfl
    | some out =>
      have hfmt := formatHexBytesSpec_parseHexBytesSpec hp
      have hlen : out.length = src.toList.length / 2 := by
        have := formatHexBytesSpec_length out; rw [hfmt] at this; omega
      exact Or.inr ⟨out, rfl, by simp only [Slice.len]; omega⟩
  case post.else.else.then =>
    unfold decodeHex.Post
    have hx := slice_reborrow_eq (by assumption)
    have hbad : src.toList.all isLowerHexDigit = false := by
      have hp : r = src.toList.all isLowerHexDigit := by
        simpa [isAllLowerHex.Post, hx] using h_isAllLowerHex
      rw [← hp]; exact eq_false_of_bang h_then
    have hnone : parseHexBytesSpec src.toList = none := by
      cases hp : parseHexBytesSpec src.toList with
      | none => rfl
      | some _ =>
        have h := (parseHexBytesSpec_isSome_iff src.toList).mp (by simp [hp])
        rw [hbad] at h; cases h.2
    exact ⟨(fun _ h => by cases h), fun _ => ⟨Or.inl hnone, slice_toVector_toList dst⟩⟩
  case post.else.else.else =>
    simp only [Nat.zero_add, Nat.sub_zero, and_self, ↓reduceIte, slice_toVector_toList,
      Slice.toList_ofVector, Vector.length_toList, Slice.len] at *
    have hlen : x.toList.length = dst.toList.length := by simp_all
    exact ⟨by omega, by omega⟩
  case post.else.else.else =>
    unfold decodeHex.Post
    have hfit : src.toList.length / 2 ≤ dst.toList.length := by
      have : ¬ (dst.toList.length < src.toList.length / 2) := fun h => h_else_2 (decide_eq_true h)
      omega
    simp only [Nat.zero_add, Nat.sub_zero, and_self, ↓reduceIte, slice_toVector_toList,
      Slice.toList_ofVector, Slice.len, decodeHexUnchecked.Post] at *
    have hp : parseHexBytesSpec src.toList = some (a.toList.take (src.toList.length / 2)) := by
      simp_all
    exact ⟨fun n hn => by
      injection hn with hn; subst hn
      refine ⟨a.toList.take (src.toList.length / 2), hp, ?_, by omega, rfl⟩
      simp [Nat.min_eq_left hfit],
      fun h => by cases h⟩
  all_goals
    have _hs := src.bounded
    have _hd := dst.bounded
    try simp only [sizeMax_eq] at *
    first | contradiction | (exfalso; omega) | (simp_all; done) | omega |
      (focus (repeat' apply And.intro); all_goals omega)

end Millipede.Lib.Fmt

mp unit

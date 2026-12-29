module

public import Millipede.Lib.Fmt

/-!
# Tests of ASCII decimal and lowercase hexadecimal formatting and parsing

Kernel-checked specification vectors (`decide +kernel`) and compiled Millipede test callers
exercising `Millipede.Lib.Fmt` across unsigned 64-bit decimal boundaries, signed 64-bit decimal
boundaries including `INT64_MIN`, canonicality and overflow rejections, lowercase hexadecimal
encoding/decoding, `WireCodec` framing, and all six public `mp def` slice implementations.
-/

set_option experimental.vcgen true

namespace Millipede.Tests.Programs.LibFmt

open Millipede
open Millipede.Lib
open Millipede.Lib.Fmt

/-- Convert an ASCII string literal to a list of bytes for readable test vectors. -/
private abbrev asciiBytes (s : String) : List UInt8 :=
  s.toList.map (fun c => UInt8.ofNat c.toNat)

/-! ## Unsigned 64-bit decimal: valid and boundary vectors -/

example : formatDecU64Spec 0 = asciiBytes "0" := by decide +kernel
example : parseDecU64Spec (asciiBytes "0") = some 0 := by decide +kernel

example : formatDecU64Spec 1 = asciiBytes "1" := by decide +kernel
example : parseDecU64Spec (asciiBytes "1") = some 1 := by decide +kernel

example : formatDecU64Spec 9 = asciiBytes "9" := by decide +kernel
example : parseDecU64Spec (asciiBytes "9") = some 9 := by decide +kernel

example : formatDecU64Spec 10 = asciiBytes "10" := by decide +kernel
example : parseDecU64Spec (asciiBytes "10") = some 10 := by decide +kernel

example : formatDecU64Spec 42 = asciiBytes "42" := by decide +kernel
example : parseDecU64Spec (asciiBytes "42") = some 42 := by decide +kernel

example : formatDecU64Spec 4294967295 = asciiBytes "4294967295" := by decide +kernel
example : parseDecU64Spec (asciiBytes "4294967295") = some 4294967295 := by decide +kernel

example : formatDecU64Spec 4294967296 = asciiBytes "4294967296" := by decide +kernel
example : parseDecU64Spec (asciiBytes "4294967296") = some 4294967296 := by decide +kernel

example : formatDecU64Spec 9223372036854775807 = asciiBytes "9223372036854775807" := by
  decide +kernel
example : parseDecU64Spec (asciiBytes "9223372036854775807") = some 9223372036854775807 := by
  decide +kernel

example : formatDecU64Spec 9223372036854775808 = asciiBytes "9223372036854775808" := by
  decide +kernel
example : parseDecU64Spec (asciiBytes "9223372036854775808") = some 9223372036854775808 := by
  decide +kernel

example : formatDecU64Spec 18446744073709551615 = asciiBytes "18446744073709551615" := by
  decide +kernel
example : parseDecU64Spec (asciiBytes "18446744073709551615") = some 18446744073709551615 := by
  decide +kernel

/-! ## Unsigned 64-bit decimal: overflow, leading-zero, and non-digit rejections -/

example : parseDecU64Spec [] = none := by decide +kernel
example : parseDecU64Spec (asciiBytes "00") = none := by decide +kernel
example : parseDecU64Spec (asciiBytes "01") = none := by decide +kernel
example : parseDecU64Spec (asciiBytes "000") = none := by decide +kernel
example : parseDecU64Spec (asciiBytes "018446744073709551615") = none := by decide +kernel
example : parseDecU64Spec (asciiBytes "18446744073709551616") = none := by decide +kernel
example : parseDecU64Spec (asciiBytes "18446744073709551620") = none := by decide +kernel
example : parseDecU64Spec (asciiBytes "99999999999999999999") = none := by decide +kernel
example : parseDecU64Spec (asciiBytes "184467440737095516150") = none := by decide +kernel
example : parseDecU64Spec (asciiBytes "+0") = none := by decide +kernel
example : parseDecU64Spec (asciiBytes "+1") = none := by decide +kernel
example : parseDecU64Spec (asciiBytes "-1") = none := by decide +kernel
example : parseDecU64Spec (asciiBytes "12a") = none := by decide +kernel
example : parseDecU64Spec (asciiBytes " 1") = none := by decide +kernel
example : parseDecU64Spec (asciiBytes "1 ") = none := by decide +kernel
example : parseDecU64Spec (asciiBytes "/") = none := by decide +kernel
example : parseDecU64Spec (asciiBytes ":") = none := by decide +kernel

/-! ## Signed 64-bit decimal: valid and boundary vectors -/

private abbrev i64Max : Int64 := Int64.ofInt 9223372036854775807
private abbrev i64Min : Int64 := Int64.ofInt (-9223372036854775808)
private abbrev i64MinPlus1 : Int64 := Int64.ofInt (-9223372036854775807)

example : formatDecI64Spec 0 = asciiBytes "0" := by decide +kernel
example : parseDecI64Spec (asciiBytes "0") = some 0 := by decide +kernel

example : formatDecI64Spec 1 = asciiBytes "1" := by decide +kernel
example : parseDecI64Spec (asciiBytes "1") = some 1 := by decide +kernel

example : formatDecI64Spec (-1) = asciiBytes "-1" := by decide +kernel
example : parseDecI64Spec (asciiBytes "-1") = some (-1) := by decide +kernel

example : formatDecI64Spec 9 = asciiBytes "9" := by decide +kernel
example : formatDecI64Spec (-9) = asciiBytes "-9" := by decide +kernel
example : formatDecI64Spec 10 = asciiBytes "10" := by decide +kernel
example : formatDecI64Spec (-10) = asciiBytes "-10" := by decide +kernel
example : parseDecI64Spec (asciiBytes "-10") = some (-10) := by decide +kernel

example : formatDecI64Spec i64Max = asciiBytes "9223372036854775807" := by decide +kernel
example : parseDecI64Spec (asciiBytes "9223372036854775807") = some i64Max := by decide +kernel

example : formatDecI64Spec i64MinPlus1 = asciiBytes "-9223372036854775807" := by decide +kernel
example : parseDecI64Spec (asciiBytes "-9223372036854775807") = some i64MinPlus1 := by
  decide +kernel

example : formatDecI64Spec i64Min = asciiBytes "-9223372036854775808" := by decide +kernel
example : parseDecI64Spec (asciiBytes "-9223372036854775808") = some i64Min := by decide +kernel

/-! ## Signed 64-bit decimal: overflow, `"-0"`, and malformed input rejections -/

example : parseDecI64Spec [] = none := by decide +kernel
example : parseDecI64Spec (asciiBytes "-") = none := by decide +kernel
example : parseDecI64Spec (asciiBytes "-0") = none := by decide +kernel
example : parseDecI64Spec (asciiBytes "+0") = none := by decide +kernel
example : parseDecI64Spec (asciiBytes "+1") = none := by decide +kernel
example : parseDecI64Spec (asciiBytes "--1") = none := by decide +kernel
example : parseDecI64Spec (asciiBytes "00") = none := by decide +kernel
example : parseDecI64Spec (asciiBytes "01") = none := by decide +kernel
example : parseDecI64Spec (asciiBytes "-00") = none := by decide +kernel
example : parseDecI64Spec (asciiBytes "-01") = none := by decide +kernel
example : parseDecI64Spec (asciiBytes "9223372036854775808") = none := by decide +kernel
example : parseDecI64Spec (asciiBytes "-9223372036854775809") = none := by decide +kernel
example : parseDecI64Spec (asciiBytes "18446744073709551615") = none := by decide +kernel
example : parseDecI64Spec (asciiBytes "-18446744073709551615") = none := by decide +kernel
example : parseDecI64Spec (asciiBytes "-1a") = none := by decide +kernel

/-! ## Lowercase hexadecimal: valid vectors and rejections -/

example : formatHexBytesSpec [] = [] := by decide +kernel
example : parseHexBytesSpec [] = some [] := by decide +kernel

example : formatHexBytesSpec [0x00, 0x0f, 0xde, 0xad, 0xbe, 0xef] =
    asciiBytes "000fdeadbeef" := by decide +kernel
example : parseHexBytesSpec (asciiBytes "000fdeadbeef") =
    some [0x00, 0x0f, 0xde, 0xad, 0xbe, 0xef] := by decide +kernel

example : formatHexBytesSpec [0x12, 0x34, 0x56, 0x78, 0x9a, 0xbc, 0xde, 0xf0] =
    asciiBytes "123456789abcdef0" := by decide +kernel
example : parseHexBytesSpec (asciiBytes "123456789abcdef0") =
    some [0x12, 0x34, 0x56, 0x78, 0x9a, 0xbc, 0xde, 0xf0] := by decide +kernel

example : formatHexU64Spec 0 = asciiBytes "0000000000000000" := by decide +kernel
example : parseHexU64Spec (asciiBytes "0000000000000000") = some 0 := by decide +kernel

example : formatHexU64Spec 0x0123456789abcdef = asciiBytes "0123456789abcdef" := by decide +kernel
example : parseHexU64Spec (asciiBytes "0123456789abcdef") = some 0x0123456789abcdef := by
  decide +kernel

example : formatHexU64Spec 0xffffffffffffffff = asciiBytes "ffffffffffffffff" := by decide +kernel
example : parseHexU64Spec (asciiBytes "ffffffffffffffff") = some 0xffffffffffffffff := by
  decide +kernel

-- Rejected hex inputs: odd lengths, uppercase letters, boundary non-hex bytes
example : parseHexBytesSpec (asciiBytes "a") = none := by decide +kernel
example : parseHexBytesSpec (asciiBytes "abc") = none := by decide +kernel
example : parseHexBytesSpec (asciiBytes "0g") = none := by decide +kernel
example : parseHexBytesSpec (asciiBytes "g0") = none := by decide +kernel
example : parseHexBytesSpec (asciiBytes "//") = none := by decide +kernel
example : parseHexBytesSpec (asciiBytes "::") = none := by decide +kernel
example : parseHexBytesSpec (asciiBytes "``") = none := by decide +kernel
example : parseHexBytesSpec (asciiBytes "DE") = none := by decide +kernel
example : parseHexBytesSpec (asciiBytes "Ad") = none := by decide +kernel
example : parseHexU64Spec (asciiBytes "0123456789abcdef00") = none := by decide +kernel
example : parseHexU64Spec (asciiBytes "0123456789abcde") = none := by decide +kernel
example : parseHexU64Spec (asciiBytes "0123456789ABCDEF") = none := by decide +kernel

/-! ## `WireCodec` framing and round-trip checks -/

example : decU64Codec.parse (decU64Codec.encode 18446744073709551615 ++ asciiBytes "tail") =
    some (18446744073709551615, asciiBytes "tail") := by decide +kernel
example : decI64Codec.parse (decI64Codec.encode i64Min ++ asciiBytes "next") =
    some (i64Min, asciiBytes "next") := by decide +kernel
example : hexByteCodec.parse (hexByteCodec.encode 0xa5 ++ asciiBytes "zz") =
    some (0xa5, asciiBytes "zz") := by decide +kernel
example : hexU64Codec.parse (hexU64Codec.encode 0xdeadbeefcafebabe ++ asciiBytes "!") =
    some (0xdeadbeefcafebabe, asciiBytes "!") := by decide +kernel
example : hexBytesCodec.parse (hexBytesCodec.encode [0xde, 0xad] ++ asciiBytes "rest") =
    some ([0xde, 0xad], asciiBytes "rest") := by decide +kernel

/-! ## Compiled Millipede callers exercising all six public `Fmt` functions -/

private theorem slice_toVector_toList {α : Type} (s : Slice α) :
    s.toVector.toList = s.toList := by
  simp [Slice.toVector]

private theorem reborrow_take_eq {α : Type} {n m : Nat} {a : Vector α n} {b : Vector α m}
    {s : Slice α} {k : Nat} {out : List α}
    (hab : a.toList = b.toList)
    (hite : if True ∧ k = n then s.toList = a.toList else s.toList = a.toList.take k)
    (htake : b.toList.take k = out) : s.toList = out := by
  simp only [true_and] at hite
  split at hite
  · rename_i heq
    have hlen : b.toList.length = n := by rw [← hab]; simp
    rw [hite, hab, ← htake, heq, List.take_of_length_le (by omega)]
  · rw [hite, hab, htake]

-- Round-trip an unsigned 64-bit integer through `formatDecU64` and `parseDecU64`.
set_option mp.autoProve false in
mp def roundTripDecU64 (x : UInt64) (buf : &mut Arr UInt8 20)
    ensures result = ok (UInt64.ofNat x) : Result Unit UInt64 := do
  match formatDecU64 x (&mut buf[0...<20]) with
  | err _ => return err ()
  | ok n => return parseDecU64 (&buf[0...<n])

mp prove roundTripDecU64 by
  mp_vcgen
  all_goals try exact trivial
  case post.err =>
    unfold roundTripDecU64.Post
    have hlt := (h_formatDecU64.2 (by assumption)).1
    have hle := (formatDecU64Spec_length_bounds (‹UInt64›)).2
    simp only [Slice.len, Nat.sub_zero, and_self, ↓reduceIte, UInt64.ofNat_toNat] at *
    have hxl : x.toList.length = 20 := by simp_all
    omega
  case post.ok =>
    obtain ⟨_, _, _h20, _, _⟩ := h_formatDecU64.1 _ (by assumption)
    simp only [sizeMax_eq] at *
    exact ⟨by omega, by omega⟩
  case post.ok =>
    unfold roundTripDecU64.Post
    obtain ⟨hlen, _, _h20, _, htake⟩ := h_formatDecU64.1 _ (by assumption)
    simp only [Slice.len, Slice.toList_ofVector, Nat.sub_zero, List.drop_zero,
      and_self, ↓reduceIte, UInt64.ofNat_toNat] at *
    have hrt := parseDecU64Spec_formatDecU64Spec (‹UInt64›)
    have hsub : x.toList = formatDecU64Spec (‹UInt64›) :=
      reborrow_take_eq (by assumption) (by assumption) htake
    cases hr : r with
    | err u =>
      cases u
      have hnone := h_parseDecU64.2 hr
      rw [hsub, hrt] at hnone
      cases hnone
    | ok v =>
      have hsome := h_parseDecU64.1 v hr
      rw [hsub, hrt] at hsome
      injection hsome with hveq
      subst hveq
      rfl
  all_goals
    first
      | (obtain ⟨_, _, h20, _, _⟩ := h_formatDecU64.1 _ (by assumption)
         simp only [Slice.len, Slice.toList_ofVector, Vector.length_toList, Nat.zero_add,
           Nat.sub_zero, and_self, ↓reduceIte] at *
         first | (exfalso; omega) | omega | (focus (repeat' apply And.intro); all_goals omega))
      | (try simp only [Slice.toList_ofVector, Vector.length_toList, Slice.len, Nat.zero_add,
           Nat.sub_zero, sizeMax_eq, and_self, ↓reduceIte] at *
         first | (simp_all; done) | (exfalso; omega) | omega |
           (focus (repeat' apply And.intro); all_goals omega))

-- Round-trip a signed 64-bit integer (including `INT64_MIN`) through `formatDecI64` and
-- `parseDecI64`.
set_option mp.autoProve false in
mp def roundTripDecI64 (x : Int64) (buf : &mut Arr UInt8 20)
    ensures result = ok (Int64.ofInt x) : Result Unit Int64 := do
  match formatDecI64 x (&mut buf[0...<20]) with
  | err _ => return err ()
  | ok n => return parseDecI64 (&buf[0...<n])

mp prove roundTripDecI64 by
  mp_vcgen
  all_goals try exact trivial
  case post.err =>
    unfold roundTripDecI64.Post
    have hlt := (h_formatDecI64.2 (by assumption)).1
    have hle := (formatDecI64Spec_length_bounds (‹Int64›)).2
    simp only [Slice.len, Nat.sub_zero, and_self, ↓reduceIte, Int64.ofInt_toInt] at *
    have hxl : x.toList.length = 20 := by simp_all
    omega
  case post.ok =>
    obtain ⟨_, _, _h20, _, _⟩ := h_formatDecI64.1 _ (by assumption)
    simp only [sizeMax_eq] at *
    exact ⟨by omega, by omega⟩
  case post.ok =>
    unfold roundTripDecI64.Post
    obtain ⟨hlen, _, _h20, _, htake⟩ := h_formatDecI64.1 _ (by assumption)
    simp only [Slice.len, Slice.toList_ofVector, Nat.sub_zero, List.drop_zero,
      and_self, ↓reduceIte, Int64.ofInt_toInt] at *
    have hrt := parseDecI64Spec_formatDecI64Spec (‹Int64›)
    have hsub : x.toList = formatDecI64Spec (‹Int64›) :=
      reborrow_take_eq (by assumption) (by assumption) htake
    cases hr : r with
    | err u =>
      cases u
      have hnone := h_parseDecI64.2 hr
      rw [hsub, hrt] at hnone
      cases hnone
    | ok v =>
      have hsome := h_parseDecI64.1 v hr
      rw [hsub, hrt] at hsome
      injection hsome with hveq
      subst hveq
      rfl
  all_goals
    first
      | (obtain ⟨_, _, h20, _, _⟩ := h_formatDecI64.1 _ (by assumption)
         simp only [Slice.len, Slice.toList_ofVector, Vector.length_toList, Nat.zero_add,
           Nat.sub_zero, and_self, ↓reduceIte] at *
         first | (exfalso; omega) | omega | (focus (repeat' apply And.intro); all_goals omega))
      | (try simp only [Slice.toList_ofVector, Vector.length_toList, Slice.len, Nat.zero_add,
           Nat.sub_zero, sizeMax_eq, and_self, ↓reduceIte] at *
         first | (simp_all; done) | (exfalso; omega) | omega |
           (focus (repeat' apply And.intro); all_goals omega))

-- Round-trip an arbitrary byte slice through `encodeHex` and `decodeHex`.
set_option mp.autoProve false in
mp def roundTripHex (src : &[UInt8]) (hexBuf : &mut [UInt8]) (outBuf : &mut [UInt8])
    ensures
      (∀ n, result = ok n → n = src.len ∧ n ≤ outBuf.len ∧ outBuf'.toList.take n = src.toList) :
    Result Unit usize := do
  match encodeHex src (&mut hexBuf) with
  | err _ => return err ()
  | ok hn => return decodeHex (&hexBuf[0...<hn]) (&mut outBuf)

mp prove roundTripHex by
  mp_vcgen
  all_goals try exact trivial
  all_goals try exact ⟨by omega, src.bounded⟩
  all_goals try exact ⟨by omega, hexBuf.bounded⟩
  all_goals try exact ⟨by omega, outBuf.bounded⟩
  case post =>
    simp only [Nat.zero_add, Nat.sub_zero, and_self, ↓reduceIte, Slice.toList_ofVector,
      Vector.length_toList, Slice.len, slice_toVector_toList] at *
    have hlen : x.toList.length = hexBuf.toList.length := by simp_all
    exact ⟨by omega, by omega⟩
  case post.err =>
    unfold roundTripHex.Post
    intro _ h; cases h
  case post.ok =>
    simp only [Nat.zero_add, Nat.sub_zero, and_self, ↓reduceIte, Slice.toList_ofVector,
      Vector.length_toList, Slice.len, slice_toVector_toList] at *
    have hlen : x.toList.length = outBuf.toList.length := by simp_all
    exact ⟨by omega, by omega⟩
  case post.ok =>
    unfold roundTripHex.Post
    intro n hn
    obtain ⟨_, _, htake⟩ := h_encodeHex.1 _ (by assumption)
    obtain ⟨out, hdec, hnout, hnofit, houtTake⟩ := h_decodeHex.1 n hn
    simp only [Nat.zero_add, Nat.sub_zero, List.drop_zero, and_self, ↓reduceIte,
      Slice.toList_ofVector, Slice.len, slice_toVector_toList] at *
    have hrt := parseHexBytesSpec_formatHexBytesSpec src.toList
    have hsub := reborrow_take_eq (by assumption) (by assumption) htake
    have hhex : parseHexBytesSpec (formatHexBytesSpec src.toList) = some out := by
      simp_all
    rw [hrt] at hhex
    injection hhex with hout
    subst hout
    have houtLen : x.toList.length = outBuf.toList.length := by simp_all
    exact ⟨hnout, by omega, by simp_all⟩
  all_goals
    have _hs := src.bounded
    have _hh := hexBuf.bounded
    have _ho := outBuf.bounded
    first
      | (obtain ⟨_, hfit, _⟩ := h_encodeHex.1 _ (by assumption)
         simp only [Nat.zero_add, Nat.sub_zero, and_self, ↓reduceIte, Slice.len, sizeMax_eq,
           slice_toVector_toList] at *
         have _hxl : x.toList.length = hexBuf.toList.length := by simp_all
         first | (exfalso; omega) | omega | (focus (repeat' apply And.intro); all_goals omega))
      | (try simp only [sizeMax_eq] at *
         first | (simp_all; done) | (exfalso; omega) | omega |
           (focus (repeat' apply And.intro); all_goals omega))

end Millipede.Tests.Programs.LibFmt

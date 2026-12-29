module

public import Millipede.Lib.Utf8
public import Millipede.Lib.Path

/-!
# Tests of RFC 3629 UTF-8 and safe relative POSIX paths

Kernel-checked specification vectors (`decide +kernel`) and compiled Millipede test callers
exercising `Millipede.Lib.Utf8` and `Millipede.Lib.Path` on valid inputs, boundary Unicode scalar
values, and security attack vectors (overlong UTF-8, UTF-16 surrogates, out-of-range scalars,
truncated sequences, stray continuation bytes, path traversal, absolute paths, empty segments, and
embedded NUL bytes).
-/

set_option experimental.vcgen true

namespace Millipede.Tests.Programs.LibUtf8Path

open Millipede
open Millipede.Lib
open Millipede.Lib.Utf8
open Millipede.Lib.Path

/-- Convert an ASCII string literal to a list of bytes for readable test vectors. -/
private abbrev asciiBytes (s : String) : List UInt8 :=
  s.toList.map (fun c => UInt8.ofNat c.toNat)

/-! ## UTF-8 kernel-checked valid and boundary vectors -/

-- Empty input and ASCII
example : isValidUtf8Spec [] = true := by decide +kernel
example : decodeAllSpec [] = some [] := by decide +kernel
example : isAsciiSpec (asciiBytes "Hello, Millipede!") = true := by decide +kernel
example : isValidUtf8Spec (asciiBytes "Hello, Millipede!") = true := by decide +kernel
example : decodeAllSpec (asciiBytes "ABC") = some [0x41, 0x42, 0x43] := by decide +kernel

-- Boundary U+0000 and U+007F (1-byte ASCII)
example : encodeScalarSpec 0x0000 = some [0x00] := by decide +kernel
example : decodeScalarSpec [0x00] = some (0x0000, []) := by decide +kernel
example : encodeScalarSpec 0x007F = some [0x7F] := by decide +kernel
example : decodeScalarSpec [0x7F] = some (0x007F, []) := by decide +kernel

-- Boundary U+0080 and U+07FF (2-byte UTF-8)
example : encodeScalarSpec 0x0080 = some [0xC2, 0x80] := by decide +kernel
example : decodeScalarSpec [0xC2, 0x80] = some (0x0080, []) := by decide +kernel
example : encodeScalarSpec 0x07FF = some [0xDF, 0xBF] := by decide +kernel
example : decodeScalarSpec [0xDF, 0xBF] = some (0x07FF, []) := by decide +kernel

-- Boundary U+0800, U+D7FF, U+E000, U+FFFF (3-byte UTF-8 around the surrogate gap)
example : encodeScalarSpec 0x0800 = some [0xE0, 0xA0, 0x80] := by decide +kernel
example : decodeScalarSpec [0xE0, 0xA0, 0x80] = some (0x0800, []) := by decide +kernel
example : encodeScalarSpec 0xD7FF = some [0xED, 0x9F, 0xBF] := by decide +kernel
example : decodeScalarSpec [0xED, 0x9F, 0xBF] = some (0xD7FF, []) := by decide +kernel
example : encodeScalarSpec 0xE000 = some [0xEE, 0x80, 0x80] := by decide +kernel
example : decodeScalarSpec [0xEE, 0x80, 0x80] = some (0xE000, []) := by decide +kernel
example : encodeScalarSpec 0xFFFF = some [0xEF, 0xBF, 0xBF] := by decide +kernel
example : decodeScalarSpec [0xEF, 0xBF, 0xBF] = some (0xFFFF, []) := by decide +kernel

-- Boundary U+10000 and U+10FFFF (4-byte UTF-8)
example : encodeScalarSpec 0x10000 = some [0xF0, 0x90, 0x80, 0x80] := by decide +kernel
example : decodeScalarSpec [0xF0, 0x90, 0x80, 0x80] = some (0x10000, []) := by decide +kernel
example : encodeScalarSpec 0x10FFFF = some [0xF4, 0x8F, 0xBF, 0xBF] := by decide +kernel
example : decodeScalarSpec [0xF4, 0x8F, 0xBF, 0xBF] = some (0x10FFFF, []) := by decide +kernel

-- Mixed 1/2/3/4-byte UTF-8 stream: "A" (U+0041), "¢" (U+00A2), "€" (U+20AC), "😀" (U+1F600)
private def mixedUtf8 : List UInt8 :=
  [0x41, 0xC2, 0xA2, 0xE2, 0x82, 0xAC, 0xF0, 0x9F, 0x98, 0x80]

example : isValidUtf8Spec mixedUtf8 = true := by decide +kernel
example : isAsciiSpec mixedUtf8 = false := by decide +kernel
example : decodeAllSpec mixedUtf8 = some [0x41, 0xA2, 0x20AC, 0x1F600] := by decide +kernel
example : encodeAllSpec [0x41, 0xA2, 0x20AC, 0x1F600] = some mixedUtf8 := by decide +kernel

/-! ## UTF-8 kernel-checked rejected attack vectors -/

-- Overlong encodings (2-byte NUL, 2-byte slash, 2-byte 0x7F, 3-byte, 4-byte)
example : isValidUtf8Spec [0xC0, 0x80] = false := by decide +kernel
example : decodeScalarSpec [0xC0, 0x80] = none := by decide +kernel
example : isValidUtf8Spec [0xC0, 0xAF] = false := by decide +kernel
example : isValidUtf8Spec [0xC1, 0xBF] = false := by decide +kernel
example : isValidUtf8Spec [0xE0, 0x80, 0x80] = false := by decide +kernel
example : isValidUtf8Spec [0xE0, 0x9F, 0xBF] = false := by decide +kernel
example : isValidUtf8Spec [0xF0, 0x80, 0x80, 0x80] = false := by decide +kernel
example : isValidUtf8Spec [0xF0, 0x8F, 0xBF, 0xBF] = false := by decide +kernel

-- UTF-16 surrogates (U+D800..U+DFFF)
example : isValidUtf8Spec [0xED, 0xA0, 0x80] = false := by decide +kernel
example : isValidUtf8Spec [0xED, 0xBF, 0xBF] = false := by decide +kernel
example : encodeScalarSpec 0xD800 = none := by decide +kernel
example : encodeScalarSpec 0xDFFF = none := by decide +kernel

-- Scalars above U+10FFFF
example : isValidUtf8Spec [0xF4, 0x90, 0x80, 0x80] = false := by decide +kernel
example : isValidUtf8Spec [0xF5, 0x80, 0x80, 0x80] = false := by decide +kernel
example : isValidUtf8Spec [0xFE] = false := by decide +kernel
example : isValidUtf8Spec [0xFF] = false := by decide +kernel
example : encodeScalarSpec 0x110000 = none := by decide +kernel

-- Truncated sequences and stray or non-continuation bytes
example : isValidUtf8Spec [0xC2] = false := by decide +kernel
example : isValidUtf8Spec [0xE2, 0x82] = false := by decide +kernel
example : isValidUtf8Spec [0xF0, 0x9F, 0x98] = false := by decide +kernel
example : isValidUtf8Spec [0x80] = false := by decide +kernel
example : isValidUtf8Spec [0xBF] = false := by decide +kernel
example : isValidUtf8Spec [0xC2, 0x7F] = false := by decide +kernel
example : isValidUtf8Spec [0xC2, 0xC0] = false := by decide +kernel

/-! ## Safe relative path kernel-checked valid and attack vectors -/

-- Valid safe relative paths (including dotfiles and triple-dot names)
example : isSafeRelPathSpec [] = true := by decide +kernel
example : isSafeRelPathSpec (asciiBytes "a") = true := by decide +kernel
example : isSafeRelPathSpec (asciiBytes "a/b/c") = true := by decide +kernel
example : isSafeRelPathSpec (asciiBytes "dir/file.tar.gz") = true := by decide +kernel
example : isSafeRelPathSpec (asciiBytes ".gitignore") = true := by decide +kernel
example : isSafeRelPathSpec (asciiBytes "..hidden") = true := by decide +kernel
example : isSafeRelPathSpec (asciiBytes "...") = true := by decide +kernel
example : parseRelPathSpec (asciiBytes "a/b/c") =
    some [asciiBytes "a", asciiBytes "b", asciiBytes "c"] := by decide +kernel

-- Rejected traversal, absolute, empty-segment, trailing-slash, and NUL attacks
example : isSafeRelPathSpec (asciiBytes "../etc/passwd") = false := by decide +kernel
example : isSafeRelPathSpec (asciiBytes "a/../b") = false := by decide +kernel
example : isSafeRelPathSpec (asciiBytes "/etc/passwd") = false := by decide +kernel
example : isSafeRelPathSpec (asciiBytes "/") = false := by decide +kernel
example : isSafeRelPathSpec (asciiBytes "a/") = false := by decide +kernel
example : isSafeRelPathSpec (asciiBytes "a//b") = false := by decide +kernel
example : isSafeRelPathSpec [0x61, 0x00, 0x62] = false := by decide +kernel
example : isSafeRelPathSpec [0x00] = false := by decide +kernel
example : isSafeRelPathSpec (asciiBytes ".") = false := by decide +kernel
example : isSafeRelPathSpec (asciiBytes "..") = false := by decide +kernel
example : isSafeRelPathSpec (asciiBytes "a/./b") = false := by decide +kernel
example : isSafeRelPathSpec (asciiBytes "a/..") = false := by decide +kernel

-- Segment validation
example : isSafeSegmentSpec (asciiBytes "file.txt") = true := by decide +kernel
example : isSafeSegmentSpec (asciiBytes ".env") = true := by decide +kernel
example : isSafeSegmentSpec [] = false := by decide +kernel
example : isSafeSegmentSpec (asciiBytes ".") = false := by decide +kernel
example : isSafeSegmentSpec (asciiBytes "..") = false := by decide +kernel
example : isSafeSegmentSpec (asciiBytes "a/b") = false := by decide +kernel
example : isSafeSegmentSpec [0x61, 0x00] = false := by decide +kernel

-- Path algebra: join, parent, basename, extension
example : joinRelPathSpec (asciiBytes "dir") (asciiBytes "sub/file.rs") =
    some (asciiBytes "dir/sub/file.rs") := by decide +kernel
example : joinRelPathSpec [] (asciiBytes "file.rs") = some (asciiBytes "file.rs") := by
  decide +kernel
example : joinRelPathSpec (asciiBytes "dir") [] = some (asciiBytes "dir") := by decide +kernel
example : joinRelPathSpec (asciiBytes "dir") (asciiBytes "../secret") = none := by decide +kernel
example : joinRelPathSpec (asciiBytes "/etc") (asciiBytes "passwd") = none := by decide +kernel

example : parentRelPathSpec (asciiBytes "a/b/c") = some (asciiBytes "a/b") := by decide +kernel
example : parentRelPathSpec (asciiBytes "file.txt") = some [] := by decide +kernel
example : parentRelPathSpec [] = none := by decide +kernel
example : parentRelPathSpec (asciiBytes "../a") = none := by decide +kernel

example : basenameSpec (asciiBytes "a/b/file.txt") = some (asciiBytes "file.txt") := by
  decide +kernel
example : basenameSpec (asciiBytes "file.txt") = some (asciiBytes "file.txt") := by decide +kernel
example : basenameSpec [] = none := by decide +kernel
example : basenameSpec (asciiBytes "a//b") = none := by decide +kernel

example : hasExtensionSpec (asciiBytes "dir/file.tar.gz") (asciiBytes "gz") = true := by
  decide +kernel
example : hasExtensionSpec (asciiBytes "a.txt") (asciiBytes "txt") = true := by decide +kernel
example : hasExtensionSpec (asciiBytes ".txt") (asciiBytes "txt") = false := by decide +kernel
example : hasExtensionSpec (asciiBytes "dir.txt/file") (asciiBytes "txt") = false := by
  decide +kernel
example : hasExtensionSpec (asciiBytes "a/../b.txt") (asciiBytes "txt") = false := by decide +kernel
example : hasExtensionSpec (asciiBytes "a.txt") [] = false := by decide +kernel
example : hasExtensionSpec (asciiBytes "a.b.c") (asciiBytes "b.c") = false := by decide +kernel

/-! ## Compiled Millipede callers exercising all public stdlib functions -/

-- Caller verifying ASCII implies UTF-8 validity through the stdlib contracts.
mp def checkAsciiAndUtf8 (s : &[UInt8])
    ensures result = (isAsciiSpec s.toList && isValidUtf8Spec s.toList) : Bool := do
  let a := isAscii s
  let u := validateUtf8 s
  if a then
    return u
  else
    return false

-- Caller decoding the first scalar from a slice and counting all scalars when valid.
mp def firstScalarAndCount (s : &[UInt8])
    ensures
      (∀ n, result = ok n → ∃ cps, decodeAllSpec s.toList = some cps ∧ n = cps.length) ∧
      (result = err () → decodeAllSpec s.toList = none ∨ decodeScalarSpec s.toList = none) :
    Result Unit usize := do
  let mut r := s.reader
  match nextScalar (&mut r) with
  | err _ => return err ()
  | ok _ => return countScalars s

-- Caller encoding a scalar and validating the written UTF-8 prefix.
set_option mp.autoProve false in
mp def encodeAndValidate (cp : UInt32) (buf : &mut Arr UInt8 4)
    ensures
      (result = true → isUnicodeScalar (UInt32.ofNat cp) = true) ∧
      (result = false → isUnicodeScalar (UInt32.ofNat cp) = false) : Bool := do
  match encodeScalar cp (&mut buf[0...<4]) with
  | err _ => return false
  | ok n => return validateUtf8 (&buf[0...<n])

mp prove encodeAndValidate by
  mp_vcgen
  all_goals try exact trivial
  all_goals
    try (
      fail_if_success unfold encodeAndValidate.Post
      try (
        obtain ⟨w, henc, hlen, _, _⟩ := h_encodeScalar.1 _ (by assumption)
        have hle := (encodeScalarSpec_length_bounds henc).2
        simp only [Slice.len, Slice.toList_ofVector, Vector.length_toList, Nat.zero_add,
          Nat.sub_zero, sizeMax_eq, and_self, ↓reduceIte] at *
        first | omega | (exfalso; omega) | (focus (repeat' apply And.intro); all_goals omega))
      try (
        simp only [Slice.toList_ofVector, Vector.length_toList, Nat.zero_add, Nat.sub_zero,
          sizeMax_eq, and_self, ↓reduceIte] at *
        first | (simp_all; done) | omega | (exfalso; omega) | (focus (repeat' apply And.intro); all_goals omega)))
  case post.ok =>
    unfold encodeAndValidate.Post
    obtain ⟨w, henc, hlen, _, htake⟩ := h_encodeScalar.1 _ (by assumption)
    have hsc : isUnicodeScalar (UInt32.ofNat cp.toNat) = true :=
      (encodeScalarSpec_isSome_iff _).mp (by simp [UInt32.ofNat_toNat] at henc; simp [henc])
    have hwne : w ≠ [] := by
      have h1 := (encodeScalarSpec_length_bounds henc).1
      intro h; simp [h] at h1
    have hvalid : isValidUtf8Spec w = true := by
      rw [isValidUtf8Spec_iff_decodeAllSpec, decodeAllSpec_step hwne]
      have hdec := decodeScalarSpec_encodeScalarSpec henc []
      simp only [List.append_nil] at hdec
      simp [hdec, decodeAllSpec, decodeAllAux]
    have hx : x.toList = w := by
      simp only [Nat.sub_zero, Slice.toList_ofVector, List.drop_zero,
        and_self, ↓reduceIte] at *
      by_cases h4 : w.length = 4
      · have hbl : a.toList.length = 4 := by simp
        have hta : List.take 4 a.toList = a.toList := List.take_of_length_le (by omega)
        simp_all
      · simp_all
    have hv : r = true := by
      simp only [validateUtf8.Post, hx, hvalid] at h_validateUtf8
      exact h_validateUtf8
    exact ⟨fun _ => hsc, fun hf => by rw [hv] at hf; cases hf⟩
  case post.err =>
    unfold encodeAndValidate.Post
    have herr := (h_encodeScalar.2 (by assumption)).1
    have hnone : encodeScalarSpec (UInt32.ofNat cp.toNat) = none := by
      rcases herr with h | ⟨w, hw, hlt⟩
      · exact h
      · have hle := (encodeScalarSpec_length_bounds hw).2
        simp only [Slice.len, and_self, ↓reduceIte] at *
        have hxlen : x.toList.length = 4 := by simp_all
        omega
    have hsc : isUnicodeScalar (UInt32.ofNat cp.toNat) = false := by
      cases h : isUnicodeScalar (UInt32.ofNat cp.toNat)
      · rfl
      · have hsome := (encodeScalarSpec_isSome_iff _).mpr h
        simp [UInt32.ofNat_toNat] at hnone
        simp [hnone] at hsome
    exact ⟨(fun ht => by cases ht), fun _ => hsc⟩
  all_goals
    first
      | (simp only [Slice.toList_ofVector, Vector.length_toList, Nat.zero_add, Nat.sub_zero,
          and_self, ↓reduceIte] at *
         have hxl : x.toList.length = 4 := by simpa using congrArg List.length ‹x.toList = buf.toList›
         exact ⟨by omega, hxl⟩)
      | (exfalso; simp_all)

-- Caller exercising `isSafeSegment`, `isSafeRelPath`, `basenameSpan`, `parentSpan`,
-- `joinRelPath`, and `hasExtension`.
mp def checkSafePathOps (a b ext : &[UInt8]) (dst : &mut [UInt8])
    ensures
      (result = true →
        isSafeRelPathSpec a.toList = true ∧ isSafeRelPathSpec b.toList = true) : Bool := do
  if !isSafeRelPath a then
    return false
  if !isSafeRelPath b then
    return false
  match joinRelPath a b (&mut dst) with
  | err _ => return false
  | ok n =>
    match basenameSpan (&dst[0...<n]) with
    | err _ => return false
    | ok sp =>
      match parentSpan (&dst[0...<n]) with
      | err _ => return false
      | ok _ =>
        let segOk := isSafeSegment (&dst[sp.start...<sp.start + sp.len])
        let _ := hasExtension (&dst[0...<n]) ext
        return segOk

end Millipede.Tests.Programs.LibUtf8Path

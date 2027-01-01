module

public import Millipede.Lib.Parser
public import Millipede.Lib.Codec
public import Millipede.Lib.Io

/-!
# Tests of `Parser` and `Codec`

Checks pure combinator round-trip laws and concrete evaluations in `Millipede.Lib.Parser`, every
public reader, writer, sticky writer, and constant-time comparison combinator in
`Millipede.Lib.Codec`, secrecy-polymorphic `Writer (Secret UInt8)` usage with a `#guard_msgs`
negative constant-time check, an end-to-end nested-frame banner and length-prefixed packet demo
using `takeReader` and `mp_norm`, and `#print axioms` checks confirming only standard Lean axioms.
-/

set_option experimental.vcgen true

namespace Millipede.Tests.LibCodec

open Millipede Millipede.Lib Millipede.Lib.Parser Millipede.Lib.Codec

/-! ## Pure `Parser` combinator and round-trip tests -/

example : pureP (7 : Nat) [1, 2] = some (7, [1, 2]) :=
  rfl

example : (failP : Parser Nat) [1, 2] = none :=
  rfl

example : bindP (pureP 3) (fun n => pureP (n + 1)) [9] = some (4, [9]) :=
  rfl

example : mapP (· + 1) u8 [0x0a, 0x0b] = some (0x0b, [0x0b]) :=
  rfl

example : seqRightP (tag [0x4d, 0x50]) u8 [0x4d, 0x50, 0x7f] = some (0x7f, []) :=
  rfl

example : guardP true [1] = some ((), [1]) :=
  rfl

example : guardP false [1] = none :=
  rfl

example : eofP [] = some ((), []) :=
  rfl

example : eofP [0] = none :=
  rfl

example : orElseP (tag [0x41]) (tag [0x42]) [0x42, 0x43] = some ((), [0x43]) :=
  rfl

example : optionalP (tag [0x41]) [0x42] = some (none, [0x42]) :=
  rfl

example : rest [1, 2, 3] = some ([1, 2, 3], []) :=
  rfl

example : u8 [0x2a, 0x2b] = some (0x2a, [0x2b]) :=
  rfl

example : u8 [] = none :=
  rfl

example : take 2 [1, 2, 3] = some ([1, 2], [3]) :=
  rfl

example : take 4 [1, 2, 3] = none :=
  rfl

example : fmtU8 0x55 = [0x55] :=
  rfl

example : be2 (fmtBE 2 0x1234 ++ [0xaa]) = some (0x1234, [0xaa]) :=
  be2_encode 0x1234 (by decide) [0xaa]

example : be4 (fmtBE 4 0x12345678 ++ [0xbb]) = some (0x12345678, [0xbb]) :=
  be4_encode 0x12345678 (by decide) [0xbb]

example : be8 (fmtBE 8 0x0102030405060708 ++ [0xcc]) = some (0x0102030405060708, [0xcc]) :=
  be8_encode 0x0102030405060708 (by decide) [0xcc]

example : le2 (fmtLE 2 0x1234 ++ [0xaa]) = some (0x1234, [0xaa]) :=
  le2_encode 0x1234 (by decide) [0xaa]

example : le4 (fmtLE 4 0x12345678 ++ [0xbb]) = some (0x12345678, [0xbb]) :=
  le4_encode 0x12345678 (by decide) [0xbb]

example : le8 (fmtLE 8 0x0102030405060708 ++ [0xcc]) = some (0x0102030405060708, [0xcc]) :=
  le8_encode 0x0102030405060708 (by decide) [0xcc]

example : u32BE (fmtBE 4 (0xdeadbeef : UInt32).toNat ++ [1]) = some (0xdeadbeef, [1]) :=
  u32BE_encode 0xdeadbeef [1]

example :
    u64BE (fmtBE 8 (0x0102030405060708 : UInt64).toNat ++ [2]) = some (0x0102030405060708, [2]) :=
  u64BE_encode 0x0102030405060708 [2]

example : tag [0x53, 0x53, 0x48] ([0x53, 0x53, 0x48, 0x2d] ++ [0x32]) = some ((), [0x2d, 0x32]) :=
  tag_append [0x53, 0x53, 0x48] [0x2d, 0x32]

example : within [0x12, 0x34] be2 = some 0x1234 := by decide

example : within [0x12, 0x34, 0x56] be2 = none := by decide

example :
    lengthPrefixed 16 (fmtLengthPrefixed [0x61, 0x62, 0x63] ++ [0x7a]) =
      some ([0x61, 0x62, 0x63], [0x7a]) :=
  lengthPrefixed_fmt 16 [0x61, 0x62, 0x63] [0x7a] (by decide) (by decide)

example : lengthPrefixed 2 (fmtLengthPrefixed [0x61, 0x62, 0x63]) = none := by decide

example : lengthPrefixed 16 [0, 0, 0, 5, 1, 2] = none := by decide

private def isLowerAscii (b : UInt8) : Bool :=
  decide (0x61 ≤ b ∧ b ≤ 0x7a)

example : takeWhile isLowerAscii [0x61, 0x62, 0x20, 0x63] = some ([0x61, 0x62], [0x20, 0x63]) :=
  takeWhile_append isLowerAscii [0x61, 0x62] [0x20, 0x63] (by decide)
    (by
      intro b hb
      cases hb
      decide)

example : splitByte 0x20 [0x61, 0x62, 0x20, 0x63] = some ([0x61, 0x62], [0x63]) :=
  splitByte_append 0x20 [0x61, 0x62] [0x63] (by decide)

example : splitByte 0x20 [0x61, 0x62] = none := by decide

example : takeLine 16 ([0x68, 0x69] ++ [0x0d, 0x0a]) = some ([0x68, 0x69], []) :=
  takeLine_crlf 16 [0x68, 0x69] (by decide)

example : takeLine 16 ([0x68, 0x69] ++ [0x0a]) = some ([0x68, 0x69], []) :=
  takeLine_lf 16 [0x68, 0x69] (by decide) (by decide)

example : takeLine 2 [0x68, 0x69, 0x0a] = none := by decide

example : takeLine 16 [0x68, 0x69] = none := by decide

example : allSat isLowerAscii [0x61, 0x7a] = some ([0x61, 0x7a], []) := by decide

example : allSat isLowerAscii [0x61, 0x20] = none := by decide

example :
    sepBy 0x2c u8 [0x61, 0x2c, 0x62, 0x2c, 0x63, 0x21] = some ([0x61, 0x62, 0x63], [0x21]) := by
  decide

/-! ## `Monad Parser` and `Alternative Parser` `do`-notation tests -/

private def pairU8Do : Parser (UInt8 × UInt8) := do
  let a ← u8
  let b ← u8
  pure (a, b)

example : pairU8Do [0x10, 0x20, 0x30] = some ((0x10, 0x20), [0x30]) :=
  rfl

example : pairU8Do [0x10] = none :=
  rfl

private def taggedChoiceDo : Parser UInt8 :=
  (do
      tag [0x41];
      u8) <|>
    (do
      tag [0x42];
      u8)

example : taggedChoiceDo [0x41, 0x05] = some (0x05, []) :=
  rfl

example : taggedChoiceDo [0x42, 0x09, 0x00] = some (0x09, [0x00]) :=
  rfl

example : taggedChoiceDo [0x43, 0x09] = none :=
  rfl

example :
    (do
          guardP false;
          u8)
        [0x01] =
      none :=
  rfl

example : ((failure : Parser UInt8) <|> pure 42) [0x01] = some (42, [0x01]) :=
  rfl

example : (Nat.toUInt8 <$> (be2 : Parser Nat)) [0x00, 0x2a, 0x99] = some (0x2a, [0x99]) :=
  rfl

example (bs : List UInt8) (v : Nat) (tail : List UInt8) (h : be4 bs = some (v, tail)) :
    v < 2 ^ 32 :=
  be4_lt h

/-! ## Codec combinator smoke wrappers -/

section SmokeWrappers

set_option mp.autoProve false

private theorem slice_len_le {α : Type} {a b : Slice α} {n : Nat} (h : a.toList = b.toList)
    (hle : b.toList.length ≤ n) : a.toList.length ≤ n := by
  rw [h]
  exact hle

private theorem add4_le_of_slice_eq {α : Type} {a b : Slice α} {lo hi : Nat}
    (h : a.toList = b.toList) (hle : lo + 4 + b.toList.length ≤ hi) :
    lo + 4 + a.toList.length ≤ hi := by
  rw [h]
  exact hle

private theorem be4_of_take_eq_some {bs tail : List UInt8} {k v : Nat}
    (h : be4 (bs.take k) = some (v, tail)) : be4 bs = some (v, bs.drop 4) := by
  have ⟨h4, hd, _⟩ := (be4_eq_some _ _ _).mp h
  rw [List.length_take] at h4
  rw [List.take_take, Nat.min_eq_left (by omega)] at hd
  exact (be4_eq_some _ _ _).mpr ⟨by omega, hd, rfl⟩

-- Exercise tag, line-end, scan, and predicate `Reader` combinators.
mp def readTagAndScan (r : &mut Reader UInt8) (tagLit : &[UInt8]) : Result Unit usize := do
  try? stripLineEnd (&mut r) 256
  try? expectTag (&mut r) tagLit
  let sp := findByte (&mut r) ' '
  let _ := allInRange (&mut r) 0x21 0x7e
  let _ := readerEq (&mut r) tagLit
  return ok sp

-- Exercise big-endian `Reader` combinators.
mp def readAllBE (r : &mut Reader UInt8) : Result Unit UInt64 := do
  let b := try? readU8 (&mut r)
  let a2 := try? readBE2 (&mut r)
  let a4 := try? readBE4 (&mut r)
  let a8 := try? readBE8 (&mut r)
  return ok (b.toUInt64 +% a2 +% a4 +% a8)

-- Exercise little-endian, length-prefixed, and copy `Reader` combinators.
mp def readAllLEAndPrefixed (r : &mut Reader UInt8) (dst : &mut [UInt8]) : Result Unit UInt64 := do
  let l2 := try? readLE2 (&mut r)
  let l4 := try? readLE4 (&mut r)
  let l8 := try? readLE8 (&mut r)
  try? readLengthPrefixed (&mut r) 64 (&mut dst)
  try? copyToSlice (&mut r) (&mut dst)
  return ok (l2 +% l4 +% l8)

mp prove readTagAndScan by
  mp_vcgen
  all_goals
    simp only [readTagAndScan.Pre, stripLineEnd.Pre, expectTag.Pre, findByte.Pre, allInRange.Pre,
      readerEq.Pre, Window.start_lo, Window.start_hi, Slice.toList_toVector, Nat.zero_add, and_self,
      ↓reduceIte, sizeMax_eq] at *
  all_goals
    first
    | exact trivial
    | exact slice_le_max _
    | exact slice_bounds_self _
    | exact slice_bounds_zero_self _
    | exact window_bounds_of_slice_eq _ (by assumption)
    | exact window_sub_bounds_of_slice_eq _ _ (by assumption)
    | exact window_start_bounds_of_slice_eq _ (by assumption)
    | exact window_start_sub_bounds_of_slice_eq _ _ (by assumption)
    | exact window_sub_bounds _ _
    | exact window_sub_eq_bounds _ _ (by assumption) _
    | exact window_nested_sub_eq_bounds _ _ (by assumption) _
    | exact slice_len_eq_pair (by assumption)
    | exact slice_len_eq_vec _ (by assumption)
    | exact slice_ofVector_bounds _ (by assumption)
    | exact fun _ h => Result.noConfusion h
    | omega

mp prove readAllBE by
  mp_vcgen
  all_goals
    simp only [readAllBE.Pre, readU8.Pre, readBE2.Pre, readBE4.Pre, readBE8.Pre, Window.start_lo,
      Window.start_hi, Slice.toList_toVector, Nat.zero_add, and_self, ↓reduceIte, sizeMax_eq] at *
  all_goals
    first
    | exact trivial
    | exact slice_le_max _
    | exact slice_bounds_self _
    | exact slice_bounds_zero_self _
    | exact window_bounds_of_slice_eq _ (by assumption)
    | exact window_sub_bounds_of_slice_eq _ _ (by assumption)
    | exact window_start_bounds_of_slice_eq _ (by assumption)
    | exact window_start_sub_bounds_of_slice_eq _ _ (by assumption)
    | exact window_sub_bounds _ _
    | exact window_sub_eq_bounds _ _ (by assumption) _
    | exact window_nested_sub_eq_bounds _ _ (by assumption) _
    | exact slice_len_eq_pair (by assumption)
    | exact slice_len_eq_vec _ (by assumption)
    | exact slice_ofVector_bounds _ (by assumption)
    | exact fun _ h => Result.noConfusion h
    | omega

mp prove readAllLEAndPrefixed by
  mp_vcgen
  all_goals
    simp only [readAllLEAndPrefixed.Pre, readLE2.Pre, readLE4.Pre, readLE8.Pre,
      readLengthPrefixed.Pre, copyToSlice.Pre, Window.start_lo, Window.start_hi, Slice.len,
      Slice.toList_toVector, Slice.toList_ofVector, Vector.length_toList, Nat.zero_add,
      Nat.sub_zero, and_self, ↓reduceIte, sizeMax_eq] at *
  all_goals
    first
    | exact trivial
    | exact slice_le_max _
    | exact slice_bounds_self _
    | exact slice_bounds_zero_self _
    | exact window_bounds_of_slice_eq _ (by assumption)
    | exact window_sub_bounds_of_slice_eq _ _ (by assumption)
    | exact window_start_bounds_of_slice_eq _ (by assumption)
    | exact window_start_sub_bounds_of_slice_eq _ _ (by assumption)
    | exact window_sub_bounds _ _
    | exact window_sub_eq_bounds _ _ (by assumption) _
    | exact window_nested_sub_eq_bounds _ _ (by assumption) _
    | exact slice_len_eq_pair (by assumption)
    | exact slice_len_eq_vec _ (by assumption)
    | exact slice_ofVector_bounds _ (by assumption)
    | exact fun _ h => Result.noConfusion h
    | omega

-- Exercise every public `StickyWriter` combinator through its contract.
mp def writeAllSticky (w : &mut StickyWriter UInt8) (r : &mut Reader UInt8)
  (src : &[UInt8]) requires r.len ≤ 64 : Unit := do
  stickyBE2 (&mut w) 0x1234
  stickyLE2 (&mut w) 0x5678
  stickyBE4 (&mut w) 0x01020304
  stickyLE4 (&mut w) 0x05060708
  stickyBE8 (&mut w) 0x0102030405060708
  stickyLE8 (&mut w) 0x0807060504030201
  stickyBytes (&mut w) src
  stickyLengthPrefixed (&mut w) src
  stickyReader (&mut w) (&mut r) 64

mp prove writeAllSticky by
  mp_vcgen
  all_goals
    simp only [writeAllSticky.Pre, stickyBE2.Pre, stickyLE2.Pre, stickyBE4.Pre, stickyLE4.Pre,
      stickyBE8.Pre, stickyLE8.Pre, stickyBytes.Pre, stickyLengthPrefixed.Pre, stickyReader.Pre,
      stickyBE2.Post, stickyLE2.Post, stickyBE4.Post, stickyLE4.Post, stickyBE8.Post,
      stickyLE8.Post, stickyBytes.Post, stickyLengthPrefixed.Post, stickyReader.Post, Window.pos,
      Window.end, Window.len, Window.start_lo, Window.start_hi, Slice.len, Slice.toList_toVector,
      Slice.toList_ofVector, Vector.length_toList, Nat.zero_add, Nat.add_zero, Nat.sub_zero,
      and_self, ↓reduceIte, sizeMax_eq] at *
  all_goals
    first
    | exact trivial
    | exact Nat.le_refl _
    | exact slice_le_max _
    | exact slice_bounds_self _
    | exact slice_bounds_zero_self _
    | exact window_bounds_of_slice_eq _ (by assumption)
    | exact window_bounds_of_vec_eq _ _ (by assumption)
    | exact window_sub_bounds_of_slice_eq _ _ (by assumption)
    | exact window_sub_bounds_of_vec_eq _ _ _ (by assumption)
    | exact window_start_bounds_of_slice_eq _ (by assumption)
    | exact window_start_sub_bounds_of_slice_eq _ _ (by assumption)
    | exact window_sub_bounds _ _
    | exact window_sub_eq_bounds _ _ (by assumption) _
    | exact window_nested_sub_eq_bounds _ _ (by assumption) _
    | exact slice_len_eq_pair (by assumption)
    | exact slice_len_eq_vec _ (by assumption)
    | exact slice_ofVector_bounds _ (by assumption)
    | refine ⟨by decide, by omega⟩
    | decide
    | omega

-- Exercise public `Writer UInt8` combinators and `ctEq`.
mp def writeAllPublic (w : &mut Writer UInt8) (src other : &[UInt8]) requires
  w.pos + 33 + src.len + other.len ≤ w.end ∧ src.len ≤ 64 ∧ other.len ≤ 64 : Bool := do
  writeU8 (&mut w) 0xaa
  writeBE2 (&mut w) 0x1234
  writeLE2 (&mut w) 0x5678
  writeBE4 (&mut w) 0x01020304
  writeLE4 (&mut w) 0x05060708
  writeBE8 (&mut w) 0x0102030405060708
  writeLE8 (&mut w) 0x0807060504030201
  writeBytes (&mut w) src
  writeLengthPrefixed (&mut w) other
  return ctEq src other 64

mp prove writeAllPublic by
  mp_vcgen
  all_goals
    simp only [writeAllPublic.Pre, writeAllPublic.Post, writeU8.Pre, writeU8.Post, writeBE2.Pre,
      writeBE2.Post, writeLE2.Pre, writeLE2.Post, writeBE4.Pre, writeBE4.Post, writeLE4.Pre,
      writeLE4.Post, writeBE8.Pre, writeBE8.Post, writeLE8.Pre, writeLE8.Post, writeBytes.Pre,
      writeBytes.Post, writeLengthPrefixed.Pre, writeLengthPrefixed.Post, ctEq.Pre, Window.pos,
      Window.end, Window.start_lo, Window.start_hi, Slice.len, Slice.toList_toVector,
      Slice.toList_ofVector, Vector.length_toList, Nat.zero_add, Nat.add_zero, Nat.sub_zero,
      and_self, ↓reduceIte, sizeMax_eq] at *
  all_goals
    first
    | exact trivial
    | exact Nat.le_refl _
    | exact slice_le_max _
    | exact slice_bounds_self _
    | exact slice_bounds_zero_self _
    | exact window_bounds_of_slice_eq _ (by assumption)
    | exact window_bounds_of_vec_eq _ _ (by assumption)
    | exact window_sub_bounds_of_slice_eq _ _ (by assumption)
    | exact window_sub_bounds_of_vec_eq _ _ _ (by assumption)
    | exact window_start_bounds_of_slice_eq _ (by assumption)
    | exact window_start_sub_bounds_of_slice_eq _ _ (by assumption)
    | exact window_sub_bounds _ _
    | exact window_sub_eq_bounds _ _ (by assumption) _
    | exact window_nested_sub_eq_bounds _ _ (by assumption) _
    | exact slice_len_eq_pair (by assumption)
    | exact slice_len_eq_vec _ (by assumption)
    | exact slice_ofVector_bounds _ (by assumption)
    |
      exact
        ⟨slice_len_le (by assumption) (by omega), slice_len_le (by assumption) (by omega), by
          decide⟩
    | ( refine ⟨by decide, ?_⟩
        omega)
    | exact add_le_of_slice_eq (by assumption : _ = src.toList) (by omega)
    | ( have h1 := congrArg List.length (by assumption : _ = src.toList)
        exact add4_le_of_slice_eq (by assumption : _ = other.toList) (by omega))
    | omega

end SmokeWrappers

/-! ## Secrecy-polymorphic writers and constant-time checks -/

section SecretCodec

set_option mp.constantTime true
set_option mp.autoProve false

-- Exercise `Writer (Secret UInt8)` combinators and `ctEqMask` on secret slices.
public mp def writeSecretFrame (w : &mut Writer (Secret UInt8)) (tag key : &[Secret UInt8]) requires
  w.pos + 33 + key.len + tag.len ≤ w.end ∧ tag.len ≤ 64 ∧ key.len ≤ 64 : Secret UInt64 := do
  let hdr : Secret UInt64 := 0x0102030405060708
  let b : Secret UInt8 := 0x42
  writeU8 (&mut w) b
  writeBE2 (&mut w) 0x1122
  writeLE2 (&mut w) 0x3344
  writeBE4 (&mut w) 0x11223344
  writeLE4 (&mut w) 0x55667788
  writeBE8 (&mut w) hdr
  writeLE8 (&mut w) hdr
  writeBytes (&mut w) key
  writeLengthPrefixed (&mut w) tag
  return ctEqMask tag key 64

mp prove writeSecretFrame by
  mp_vcgen
  all_goals
    simp only [writeSecretFrame.Pre, writeSecretFrame.Post, writeU8.Pre, writeU8.Post, writeBE2.Pre,
      writeBE2.Post, writeLE2.Pre, writeLE2.Post, writeBE4.Pre, writeBE4.Post, writeLE4.Pre,
      writeLE4.Post, writeBE8.Pre, writeBE8.Post, writeLE8.Pre, writeLE8.Post, writeBytes.Pre,
      writeBytes.Post, writeLengthPrefixed.Pre, writeLengthPrefixed.Post, ctEqMask.Pre, Window.pos,
      Window.end, Window.start_lo, Window.start_hi, Slice.len, Slice.toList_toVector,
      Slice.toList_ofVector, Vector.length_toList, Nat.zero_add, Nat.add_zero, Nat.sub_zero,
      and_self, ↓reduceIte, sizeMax_eq] at *
  all_goals
    first
    | exact trivial
    | exact Nat.le_refl _
    | exact slice_le_max _
    | exact slice_bounds_self _
    | exact slice_bounds_zero_self _
    | exact window_bounds_of_slice_eq _ (by assumption)
    | exact window_bounds_of_vec_eq _ _ (by assumption)
    | exact window_sub_bounds_of_slice_eq _ _ (by assumption)
    | exact window_sub_bounds_of_vec_eq _ _ _ (by assumption)
    | exact window_start_bounds_of_slice_eq _ (by assumption)
    | exact window_start_sub_bounds_of_slice_eq _ _ (by assumption)
    | exact window_sub_bounds _ _
    | exact window_sub_eq_bounds _ _ (by assumption) _
    | exact window_nested_sub_eq_bounds _ _ (by assumption) _
    | exact slice_len_eq_pair (by assumption)
    | exact slice_len_eq_vec _ (by assumption)
    | exact slice_ofVector_bounds _ (by assumption)
    |
      exact
        ⟨slice_len_le (by assumption) (by omega), slice_len_le (by assumption) (by omega), by
          decide⟩
    | ( refine ⟨by decide, ?_⟩
        omega)
    | exact add_le_of_slice_eq (by assumption : _ = key.toList) (by omega)
    | ( have h1 := congrArg List.length (by assumption : _ = key.toList)
        exact add4_le_of_slice_eq (by assumption : _ = tag.toList) (by omega))
    | omega

-- Negative CT check: branching on `ctEqMask` of secret slices is rejected.
/--
error: `Millipede.Tests.LibCodec.ctBranchOnMask` is checked in constant-time mode, but the condition
of an `if` has the label `Secrecy.secret`, so its time would depend on a secret
-/
#guard_msgs (whitespace := lax) in
public mp def ctBranchOnMask (tag key : &[Secret UInt8]) requires tag.len ≤ 64 ∧ key.len ≤ 64 :
  Secret UInt64 := do
  let m := ctEqMask tag key 64
  if m == 1 then
    return 1
  return 0

-- Negative CT check: returning `ctEqMask` of secret slices as public is rejected.
/--
error: in `Millipede.Tests.LibCodec.ctLeakMask`, the value of the body has the label
`Secrecy.secret`, which does not flow to `Secrecy.public`
-/
#guard_msgs (whitespace := lax) in
public mp def ctLeakMask (tag key : &[Secret UInt8]) requires tag.len ≤ 64 ∧ key.len ≤ 64 :
  UInt64 := ctEqMask tag key 64

-- Positive CT check: `Reader (Secret UInt8)` and `StickyWriter (Secret UInt8)` combinators.
public mp def secretReaderSticky (r : &mut Reader (Secret UInt8))
  (w : &mut StickyWriter (Secret UInt8)) (src : &[Secret UInt8]) (out : &mut [Secret UInt8])
  (v : Secret UInt64) requires v < 2 ^ 16 : Result Unit usize := do
  stickyBE2 (&mut w) v
  stickyBytes (&mut w) src
  try? copyToSlice (&mut r) (&mut out)
  return w.finish

-- Negative CT check: branching on a byte read from `Reader (Secret UInt8)` is rejected.
/--
error: `Millipede.Tests.LibCodec.ctBranchSecretReadU8` is checked in constant-time mode, but the
value a `match` takes apart has the label `Secrecy.secret`, so its time would depend on a secret
-/
#guard_msgs (whitespace := lax) in
public mp def ctBranchSecretReadU8 (r : &mut Reader (Secret UInt8)) : Secret UInt8 := do
  match readU8 (&mut r) with
  | err _ =>
    0
  | ok b =>
    if b == 0 then
      1
    else
      2

-- Negative CT check: indexing with a byte read from `Reader (Secret UInt8)` is rejected.
/--
error: `Millipede.Tests.LibCodec.ctIndexSecretReadU8` is checked in constant-time mode, but the
value a `match` takes apart has the label `Secrecy.secret`, so its time would depend on a secret
-/
#guard_msgs (whitespace := lax) in
public mp def ctIndexSecretReadU8 (r : &mut Reader (Secret UInt8)) (tbl : &Arr UInt8 256) :
  Secret UInt8 := do
  match readU8 (&mut r) with
  | err _ =>
    0
  | ok b =>
    tbl[b.toUsize]

end SecretCodec

/-! ## End-to-end nested-frame banner and length-prefixed packet demo -/

section Demo

set_option mp.autoProve false

/-- Maximum length of the line-terminated banner in the demo protocol. -/
private abbrev demoBannerMax : usize :=
  255

-- Parse a `"MP-1.0-<name>[ <comment>](\r\n|\n)"` banner using `stripLineEnd`, `expectTag`,
-- `findByte`, `takeReader`, and `allInRange`. Returns the byte length of `<name>`.
public mp def parseDemoBanner (r : &mut Reader UInt8) (prefixLit : &[UInt8]) requires
  prefixLit.len = 7 ensures ∀ n, result = ok n → 1 ≤ n ∧ n ≤ r.bytes.length : Result Unit usize :=
  do
  try? stripLineEnd (&mut r) demoBannerMax
  try? expectTag (&mut r) prefixLit
  if r.len == 0 then
    return err ()
  let sp := findByte (&mut r) ' '
  if sp == 0 then
    return err ()
  let mut name := r.takeReader sp
  if !allInRange (&mut name) 0x21 0x7e then
    return err ()
  if r.len > 0 then
    r.advance 1
    if !allInRange (&mut r) 0x20 0x7e then
      return err ()
  return ok sp

mp prove parseDemoBanner by
  mp_vcgen
  all_goals
    simp only [parseDemoBanner.Pre, parseDemoBanner.Post, stripLineEnd.Pre, stripLineEnd.Post,
      expectTag.Pre, expectTag.Post, findByte.Pre, findByte.Post, allInRange.Pre, allInRange.Post,
      Window.len, Window.start_lo, Window.start_hi, Slice.len, Slice.toList_toVector,
      Window.rest_length_of_slice, Nat.zero_add, Scalar.toNat, Scalar.bound, id_eq, and_self,
      ↓reduceIte, sizeMax_eq, decide_eq_true_eq, beq_iff_eq] at *
  all_goals
    try
      first
      | exact trivial
      | exact slice_le_max _
      | exact slice_bounds_self _
      | exact slice_bounds_zero_self _
      | exact window_bounds_of_slice_eq _ (by assumption)
      | exact window_sub_bounds_of_slice_eq _ _ (by assumption)
      | exact window_start_bounds_of_slice_eq _ (by assumption)
      | exact window_start_sub_bounds_of_slice_eq _ _ (by assumption)
      | exact window_sub_bounds _ _
      | exact window_sub_eq_bounds _ _ (by assumption) _
      | exact window_nested_sub_eq_bounds _ _ (by assumption) _
      | exact slice_len_eq_pair (by assumption)
      | exact slice_ofVector_bounds _ (by assumption)
      | exact fun _ h => Result.noConfusion h
      | ( intro n hn
          cases hn)
      | ( (try simp only [h_findByte.2.2, Window.start_lo, Window.start_hi] at *)
          mp_norm
          omega)
      | ( mp_norm
          omega)
  case
    post.ok.ok.else.else =>
    try simp only [h_findByte.2.2, Window.start_lo, Window.start_hi] at *
    mp_norm
    refine take_reader_bounds r w ⟨⟨?_, by assumption⟩, by assumption, by assumption⟩
    omega
  case post.ok.ok.else.else.else.then.else.refl =>
    mp_norm
    omega
  case post.ok.ok.else.else.else.else.refl =>
    mp_norm
    omega

-- Encode a nested packet: 4-byte BE outer frame length, 4-byte BE version, and payload bytes.
public mp def encodeDemoPacket (w : &mut Writer UInt8) (version : UInt64)
  (payload : &[UInt8]) requires version < 2 ^ 32 ∧ w.pos + 8 + payload.len ≤ w.end ensures
  w'.bytes = w.bytes ++ fmtBE 4 (4 + payload.len) ++ fmtBE 4 version ++ payload.toList ∧
    w'.pos = w.pos + 8 + payload.len ∧ w'.end = w.end :
  Unit := do
  writeBE4 (&mut w) (4 + payload.len).toUInt64
  writeBE4 (&mut w) version
  writeBytes (&mut w) payload

mp prove encodeDemoPacket by
  mp_vcgen
  all_goals
    simp only [encodeDemoPacket.Pre, encodeDemoPacket.Post, writeBE4.Pre, writeBE4.Post,
      writeBytes.Pre, writeBytes.Post, Window.pos, Window.end, Window.start_lo, Window.start_hi,
      Slice.len, Slice.toList_toVector, Slice.toList_ofVector, Vector.length_toList,
      UInt64.toNat_ofNat', List.append_assoc, Nat.zero_add, Nat.add_zero, Nat.sub_zero,
      Scalar.toNat, Scalar.bound, and_self, ↓reduceIte, sizeMax_eq] at *
  all_goals
    try
      first
      | exact trivial
      | exact Nat.le_refl _
      | exact slice_le_max _
      | exact slice_bounds_self _
      | exact slice_bounds_zero_self _
      | exact window_bounds_of_slice_eq _ (by assumption)
      | exact window_bounds_of_vec_eq _ _ (by assumption)
      | exact window_sub_bounds_of_slice_eq _ _ (by assumption)
      | exact window_sub_bounds_of_vec_eq _ _ _ (by assumption)
      | exact window_start_bounds_of_slice_eq _ (by assumption)
      | exact window_start_sub_bounds_of_slice_eq _ _ (by assumption)
      | exact window_sub_bounds _ _
      | exact window_sub_eq_bounds _ _ (by assumption) _
      | exact window_nested_sub_eq_bounds _ _ (by assumption) _
      | exact slice_len_eq_pair (by assumption)
      | exact slice_len_eq_vec _ (by assumption)
      | exact slice_ofVector_bounds _ (by assumption)
      | exact add_le_of_slice_eq (by assumption : _ = payload.toList) (by omega)
      | ( exfalso
          mp_norm
          omega)
      | ( have := payload.bounded
          have hlt : 4 + payload.toList.length < 2 ^ 64 := by omega
          simp only [Nat.mod_eq_of_lt hlt] at *
          first
          | omega
          | ( have hl := congrArg List.length (by assumption : _ = payload.toList)
              refine ⟨⟨?_, by omega, by omega⟩, by omega⟩
              simp_all only []
              rw [← h_writeBytes.1.2.1, h_writeBytes.1.1, ← h_writeBE4_2.1.2.1, h_writeBE4_2.1.1, ←
                h_writeBE4.1.2.1, h_writeBE4.1.1, List.append_assoc, List.append_assoc]))
      | omega

-- Decode a nested packet from `r` using `readBE4`, `takeReader`, and `copyToSlice`.
public mp def decodeDemoPacket (r : &mut Reader UInt8) (maxPayload : usize)
  (out : &mut [UInt8]) requires maxPayload + 4 ≤ sizeMax ensures
  ∀ ver,
    result = ok ver →
      ver < 2 ^ 32 ∧
        ∃ n,
          4 + n ≤ r.bytes.length ∧
            n ≤ maxPayload ∧
            n ≤ out.len ∧
            be4 r.bytes = some (4 + n, r.bytes.drop 4) ∧
            be4 (r.bytes.drop 4) = some (ver.toNat, r.bytes.drop 8) ∧
            out'.toList.take n = (r.bytes.drop 8).take n ∧ r'.bytes = r.bytes.drop (8 + n) :
  Result Unit UInt64 := do
  let frameLen64 := try? readBE4 (&mut r)
  let frameLen := frameLen64.toUsize
  if frameLen < 4 then
    return err ()
  if frameLen - 4 > maxPayload then
    return err ()
  if r.len < frameLen then
    return err ()
  let mut frame := r.takeReader frameLen
  let ver := try? readBE4 (&mut frame)
  try? copyToSlice (&mut frame) (&mut out)
  return ok ver

/-- Decoded demo packet postcondition for payload length `n`. -/
private abbrev DecodeDemoOk {r_data out : Slice UInt8} (r : Window 0 r_data.toList.length)
    (rem : Window r.lo r.hi) (a_vec : Vector UInt8 out.toList.length)
    (maxPayload : Nat) (ver : UInt64) (n : Nat) : Prop :=
  4 + n ≤ r.hi - r.lo ∧
    n ≤ maxPayload ∧
    n ≤ out.toList.length ∧
    be4 (Window.rest r_data r) = some (4 + n, (Window.rest r_data r).drop 4) ∧
    be4 ((Window.rest r_data r).drop 4) = some (ver.toNat, (Window.rest r_data r).drop 8) ∧
    a_vec.toList.take n = ((Window.rest r_data r).drop 8).take n ∧
    Window.rest r_data rem = (Window.rest r_data r).drop (8 + n)

/-- Bundled slices, windows, and step hypotheses for `decode_demo_post`. This is a mix of data
and proof-only evidence. -/
private structure DecodeDemoHyp where
  /-- input backing slice -/
  r_data : Slice UInt8
  /-- output backing slice -/
  out : Slice UInt8
  /-- slice passed to the outer length `readBE4` -/
  x4 : Slice UInt8
  /-- child slice from `takeReader` for version `readBE4` -/
  x1 : Slice UInt8
  /-- child slice from `takeReader` for `copyToSlice` -/
  x2 : Slice UInt8
  /-- reborrowed output slice passed to `copyToSlice` -/
  x_out : Slice UInt8
  /-- initial reader window -/
  r : Window 0 r_data.toList.length
  /-- window passed to the outer `readBE4` -/
  w4 : Window 0 x4.toList.length
  /-- window returned by the outer `readBE4` -/
  b2 : Window w4.lo w4.hi
  /-- reader window after the outer `readBE4` -/
  w3 : Window r.lo r.hi
  /-- child window from `takeReader` -/
  x3 : Window 0 r_data.toList.length
  /-- remainder window after `takeReader` -/
  rem : Window r.lo r.hi
  /-- window passed to the inner `readBE4` -/
  w2 : Window 0 x1.toList.length
  /-- window returned by the inner `readBE4` -/
  b1 : Window w2.lo w2.hi
  /-- child window after the inner `readBE4` -/
  w1 : Window 0 r_data.toList.length
  /-- window passed to `copyToSlice` -/
  w_cp : Window 0 x2.toList.length
  /-- output vector written by `copyToSlice` -/
  b_vec : Vector UInt8 x_out.toList.length
  /-- final output vector -/
  a_vec : Vector UInt8 out.toList.length
  /-- maximum allowed payload length -/
  maxPayload : Nat
  /-- decoded frame length -/
  fl : UInt64
  /-- decoded version -/
  ver : UInt64
  /-- byte count copied to output -/
  p : Nat
  /-- outer `readBE4` slice matches `r_data` -/
  hx4 : x4.toList = r_data.toList
  /-- `w4` endpoints match `r` -/
  hw4 : w4.lo = r.lo ∧ w4.hi = r.hi
  /-- `w3` endpoints match `b2` -/
  hw3 : w3.lo = b2.lo ∧ w3.hi = b2.hi
  /-- `x3` spans `[0, fl)` -/
  hx3 : x3.lo = 0 ∧ x3.hi = w3.lo + fl.toNat - w3.lo
  /-- `rem` advances `w3` by `fl` -/
  hrem : rem.lo = w3.lo + fl.toNat ∧ rem.hi = w3.hi
  /-- `w2` endpoints match `x3` -/
  hw2 : w2.lo = x3.lo ∧ w2.hi = x3.hi
  /-- `w1` endpoints match `b1` -/
  hw1 : w1.lo = b1.lo ∧ w1.hi = b1.hi
  /-- `w_cp` endpoints match `w1` -/
  hw_cp : w_cp.lo = w1.lo ∧ w_cp.hi = w1.hi
  /-- frame length is at least 4 -/
  hge4 : ¬fl.toNat < 4
  /-- payload fits within `maxPayload` -/
  hmax : ¬maxPayload < fl.toNat - 4
  /-- frame fits inside `w3` -/
  hlen : ¬w3.hi - w3.lo < fl.toNat
  /-- `x1` is the `fl`-byte subslice from `w3` -/
  ht1 :
    if w3.lo = 0 ∧ w3.lo + fl.toNat - w3.lo = r_data.toList.length then x1.toList = r_data.toList
    else x1.toList = (r_data.toList.drop w3.lo).take (w3.lo + fl.toNat - w3.lo)
  /-- `x2` is the `fl`-byte subslice from `w3` -/
  ht2 :
    if w3.lo = 0 ∧ w3.lo + fl.toNat - w3.lo = r_data.toList.length then x2.toList = r_data.toList
    else x2.toList = (r_data.toList.drop w3.lo).take (w3.lo + fl.toNat - w3.lo)
  /-- reborrowed output slice matches `out` -/
  hout : x_out.toList = out.toList
  /-- final output vector matches `b_vec` -/
  ha : a_vec.toList = b_vec.toList
  /-- outer `readBE4` postcondition -/
  hb1 : be4 (Window.rest x4 w4) = some (fl.toNat, Window.rest x4 b2) ∧ fl < 2 ^ 32
  /-- inner `readBE4` postcondition -/
  hb2 : be4 (Window.rest x1 w2) = some (ver.toNat, Window.rest x1 b1) ∧ ver < 2 ^ 32
  /-- copied byte count equals the source window length -/
  hcpLen : p = w_cp.hi - w_cp.lo
  /-- copied byte count fits within the destination slice -/
  hcpFits : p ≤ x_out.toList.length
  /-- destination prefix matches the source window bytes -/
  hcpPrefix : b_vec.toList.take p = Window.rest x2 w_cp

private theorem take_slice_eq_list {s x : Slice UInt8} {lo hi n : Nat}
    (w : Window lo hi) (ht : TakeSlice s x w n) : x.toList = (s.toList.drop w.lo).take n := by
  have hw := w.inside
  have hn := ht.lenLe
  have hse := ht.sliceEq
  by_cases hc : w.lo = 0 ∧ w.lo + n - w.lo = s.toList.length
  · rw [ite_eq_left hc] at hse
    simp [hse, hc.1, show n = s.toList.length by omega]
  · rw [ite_eq_right hc] at hse
    simpa using hse

private theorem decode_demo_post (h : DecodeDemoHyp) :
    h.ver < 2 ^ 32 ∧ ∃ n, DecodeDemoOk h.r h.rem h.a_vec h.maxPayload h.ver n := by
  have hr := h.r.inside
  have hw3i := h.w3.inside
  have hge4 := h.hge4
  have hmax := h.hmax
  have hlen := h.hlen
  have hrest_r : Window.rest h.x4 h.w4 = Window.rest h.r_data h.r :=
    window_rest_eq_of_eq h.w4 h.r ⟨h.hx4, h.hw4⟩
  have hrest_b2 : Window.rest h.x4 h.b2 = Window.rest h.r_data h.w3 :=
    window_rest_eq_of_eq h.b2 h.w3 ⟨h.hx4, ⟨h.hw3.1.symm, h.hw3.2.symm⟩⟩
  have hbe1 : be4 (Window.rest h.r_data h.r) = some (h.fl.toNat, Window.rest h.r_data h.w3) := by
    rw [← hrest_r, ← hrest_b2]
    exact h.hb1.1
  have ⟨h4_r, _, hdrop1⟩ := (be4_eq_some _ _ _).mp hbe1
  have hlen_r : (Window.rest h.r_data h.r).length = h.r.hi - h.r.lo :=
    window_rest_len h.r (Nat.le_refl _)
  have hlen_w3 : (Window.rest h.r_data h.w3).length = h.w3.hi - h.w3.lo :=
    window_rest_len h.w3 (by omega)
  have ⟨htk, hrem_eq⟩ := take_reader_rest h.r h.x3 h.w3 h.rem ⟨⟨by omega, h.ht1⟩, h.hx3, h.hrem⟩
  have hrest_w2 : Window.rest h.x1 h.w2 = Window.rest h.x1 h.x3 :=
    window_rest_eq_of_eq h.w2 h.x3 ⟨rfl, h.hw2⟩
  have hbe2_tk :
    be4 ((Window.rest h.r_data h.w3).take h.fl.toNat) = some (h.ver.toNat, Window.rest h.x1 h.b1) := by
    rw [← htk, ← hrest_w2]
    exact h.hb2.1
  have hbe2_w3 := be4_of_take_eq_some hbe2_tk
  have ⟨_, _, hdrop2⟩ := (be4_eq_some _ _ _).mp hbe2_tk
  have hx1_eq := take_slice_eq_list h.w3 ⟨by omega, h.ht1⟩
  have hx2_eq := take_slice_eq_list h.w3 ⟨by omega, h.ht2⟩
  have hw1 := h.hw1
  have hw_cp := h.hw_cp
  have hcpLen := h.hcpLen
  have hcpFits := h.hcpFits
  have hrest_cp : Window.rest h.x2 h.w_cp = Window.rest h.x1 h.b1 :=
    window_rest_eq_of_eq h.w_cp h.b1 ⟨hx2_eq.trans hx1_eq.symm, ⟨by omega, by omega⟩⟩
  have hn_eq_p : h.p = h.fl.toNat - 4 := by
    have hx1_len : h.x1.toList.length = h.fl.toNat := by
      rw [hx1_eq, List.length_take, List.length_drop]
      omega
    have hlen_b1 : (Window.rest h.x1 h.b1).length = h.b1.hi - h.b1.lo :=
      window_rest_len h.b1
        (by
          have := h.w2.inside
          omega)
    have hlen_d2 : (Window.rest h.x1 h.b1).length = h.fl.toNat - 4 := by
      rw [hdrop2, List.length_drop, List.length_take, hlen_w3, Nat.min_eq_left (by omega)]
    omega
  refine ⟨h.hb2.2, h.fl.toNat - 4, ?_, by omega, ?_, ?_, ?_, ?_, ?_⟩
  · have : (Window.rest h.r_data h.w3).length = h.r.hi - h.r.lo - 4 := by
      rw [hdrop1, List.length_drop, hlen_r]
    omega
  · rw [← h.hout]
    omega
  · rw [← hdrop1, Nat.add_sub_cancel' (show 4 ≤ h.fl.toNat by omega)]
    exact hbe1
  · rwa [hdrop1, List.drop_drop, show 4 + 4 = 8 by decide] at hbe2_w3
  · rw [h.ha, ← hn_eq_p, h.hcpPrefix, hrest_cp, hdrop2, List.drop_take, hdrop1, List.drop_drop,
      hn_eq_p]
  · rw [hrem_eq, hdrop1, List.drop_drop, show 4 + h.fl.toNat = 8 + (h.fl.toNat - 4) by omega]

mp prove decodeDemoPacket by
  mp_vcgen
  all_goals
    simp only [decodeDemoPacket.Pre, decodeDemoPacket.Post, readBE4.Pre, readBE4.Post,
      copyToSlice.Pre, copyToSlice.Post, Window.start_lo, Window.start_hi, Slice.len,
      Slice.toList_toVector, Slice.toList_ofVector, Vector.length_toList,
      Window.rest_length_of_slice, Nat.zero_add, Nat.add_zero, Nat.sub_zero, Scalar.toNat,
      Scalar.bound, id_eq, and_self, ↓reduceIte, sizeMax_eq, decide_eq_true_eq] at *
  all_goals
    try
      first
      | exact trivial
      | exact slice_le_max _
      | exact slice_bounds_self _
      | exact slice_bounds_zero_self _
      | exact window_bounds_of_slice_eq _ (by assumption)
      | exact window_sub_bounds_of_slice_eq _ _ (by assumption)
      | exact window_start_bounds_of_slice_eq _ (by assumption)
      | exact window_start_sub_bounds_of_slice_eq _ _ (by assumption)
      | exact window_sub_bounds _ _
      | exact window_sub_eq_bounds _ _ (by assumption) _
      | exact window_nested_sub_eq_bounds _ _ (by assumption) _
      | exact slice_len_eq_pair (by assumption)
      | exact slice_ofVector_bounds _ (by assumption)
      | exact fun _ h => Result.noConfusion h
      | ( intro ver hv
          cases hv)
      | ( mp_norm
          omega)
      | ( mp_norm
          exact take_reader_bounds _ _ ⟨⟨by omega, by assumption⟩, rfl, rfl⟩)
      | ( mp_norm
          exact take_reader_sub_bounds _ _ _ ⟨⟨by omega, by assumption⟩, by omega⟩)
      | omega
  case obligation.ok =>
    have h := h_readBE4.1.1 _ h_ok
    have hlt := h.2
    simp only [UInt64.lt_iff_toNat_lt] at hlt
    have hpow : UInt64.toNat (2 ^ 32) = 4294967296 := by decide
    rw [hpow] at hlt
    omega
  case
    post.ok.else.else.else.ok.ok.refl =>
    have hcpRaw := h_copyToSlice.1.1 _ h_ok_3
    exact
      decode_demo_post
        { r_data := _, out := _, x4 := _, x1 := _, x2 := _, x_out := _,
          r := _, w4 := _, b2 := _, w3 := _, x3 := _, rem := _, w2 := _, b1 := _,
          w1 := _, w_cp := _, b_vec := _, a_vec := _, maxPayload := _,
          fl := _, ver := _, p := _,
          hx4 := by assumption, hw4 := by assumption, hw3 := by assumption,
          hx3 := by assumption, hrem := by assumption, hw2 := by assumption,
          hw1 := by assumption, hw_cp := by assumption, hge4 := by assumption,
          hmax := by assumption, hlen := by assumption, ht1 := by assumption,
          ht2 := by assumption, hout := by assumption, ha := by assumption,
          hb1 := h_readBE4.1.1 _ h_ok, hb2 := h_readBE4_2.1.1 _ h_ok_2,
          hcpLen := hcpRaw.1, hcpFits := hcpRaw.2.1, hcpPrefix := by grind only }

end Demo

/-! ## Axiom audit -/

/--
info: 'Millipede.Lib.Parser.be4_encode' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Millipede.Lib.Parser.be4_encode

/--
info: 'Millipede.Lib.Parser.lengthPrefixed_fmt' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Millipede.Lib.Parser.lengthPrefixed_fmt

/--
info: 'Millipede.Lib.Parser.takeLine_crlf' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Millipede.Lib.Parser.takeLine_crlf

/--
info: 'Millipede.Lib.Codec.readBE4.spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Millipede.Lib.Codec.readBE4.spec

/--
info: 'Millipede.Lib.Codec.writeLengthPrefixed.spec' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Millipede.Lib.Codec.writeLengthPrefixed.spec

/--
info: 'Millipede.Lib.Codec.ctEqMask.spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Millipede.Lib.Codec.ctEqMask.spec

/--
info: 'Millipede.Lib.Codec.stickyLengthPrefixed.spec' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Millipede.Lib.Codec.stickyLengthPrefixed.spec

/--
info: 'Millipede.Tests.LibCodec.parseDemoBanner.spec' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Millipede.Tests.LibCodec.parseDemoBanner.spec

/--
info: 'Millipede.Tests.LibCodec.encodeDemoPacket.spec' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Millipede.Tests.LibCodec.encodeDemoPacket.spec

/--
info: 'Millipede.Tests.LibCodec.decodeDemoPacket.spec' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Millipede.Tests.LibCodec.decodeDemoPacket.spec

/-! ## Canonical parsing and non-malleability tests -/

section CanonicalTests

example : Canonical u8 fmtU8 := canonical_u8
example : Canonical be2 (fmtBE 2) := canonical_be2
example : Canonical be4 (fmtBE 4) := canonical_be4
example : Canonical be8 (fmtBE 8) := canonical_be8
example : Canonical le2 (fmtLE 2) := canonical_le2
example : Canonical le4 (fmtLE 4) := canonical_le4
example : Canonical le8 (fmtLE 8) := canonical_le8
example : Canonical u32BE (fun v => fmtBE 4 v.toNat) := canonical_u32BE
example : Canonical u64BE (fun v => fmtBE 8 v.toNat) := canonical_u64BE
example : Canonical (take 4) id := canonical_take 4
example : Canonical (lengthPrefixed 64) fmtLengthPrefixed := canonical_lengthPrefixed 64
example : Canonical (takeWhile isLowerAscii) id := canonical_takeWhile isLowerAscii
example : Canonical (splitByte 0x20) (fun pref => pref ++ [0x20]) := canonical_splitByte 0x20
example : Canonical (allSat isLowerAscii) id := canonical_allSat isLowerAscii

private def taggedFrameParser : Parser (Nat × List UInt8) :=
  seqRightP (tag [0x4d, 0x50])
    (bindP be2 fun ver => mapP (ver, ·) (lengthPrefixed 64))

private def fmtTaggedFrame : Format (Nat × List UInt8) :=
  fun (ver, payload) => [0x4d, 0x50] ++ fmtBE 2 ver ++ fmtLengthPrefixed payload

private theorem canonical_taggedFrameParser : Canonical taggedFrameParser fmtTaggedFrame := by
  unfold taggedFrameParser fmtTaggedFrame
  exact canonical_seqRightP (canonical_tag [0x4d, 0x50])
    ⟨_, _, canonical_pair canonical_be2 (fun _ => canonical_lengthPrefixed 64)⟩

example {b₁ b₂ : List UInt8} {v : Nat × List UInt8}
    (h₁ : taggedFrameParser b₁ = some (v, []))
    (h₂ : taggedFrameParser b₂ = some (v, [])) : b₁ = b₂ :=
  canonical_unique ⟨_, _, canonical_taggedFrameParser⟩ h₁ h₂

example {b extra : List UInt8} {v : Nat × List UInt8}
    (h₁ : taggedFrameParser b = some (v, []))
    (h₂ : taggedFrameParser (b ++ extra) = some (v, [])) : extra = [] :=
  canonical_no_trailing ⟨_, _, canonical_taggedFrameParser⟩ h₁ h₂

example {f₁ f₂ : List UInt8} {v : Nat}
    (h₁ : within f₁ be4 = some v) (h₂ : within f₂ be4 = some v) : f₁ = f₂ :=
  canonical_within_unique ⟨_, _, canonical_be4⟩ h₁ h₂

example {bs tail : List UInt8} {v : Nat}
    (h : Parser.be4 bs = some (v, tail)) : bs = Parser.fmtBE 4 v ++ tail :=
  Millipede.Lib.Codec.readBE4_canonical h

example {bs line tail : List UInt8}
    (h : takeLine 32 bs = some (line, tail)) :
    tail = [] ∧ (bs = line ++ [0x0d, 0x0a] ∨ bs = line ++ [0x0a]) :=
  takeLine_eq_some_append 32 bs line tail h

/--
info: 'Millipede.Lib.Parser.canonical_unique' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Millipede.Lib.Parser.canonical_unique

/--
info: 'Millipede.Lib.Parser.canonical_lengthPrefixed' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Millipede.Lib.Parser.canonical_lengthPrefixed

/--
info: '_private.Millipede.Tests.LibCodec.0.Millipede.Tests.LibCodec.canonical_taggedFrameParser' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Millipede.Tests.LibCodec.canonical_taggedFrameParser

end CanonicalTests

/-! ## `WireCodec` and `StdioEvent` abstraction boundary tests -/

section WireCodecTests

private structure DemoWireMsg where
  version : UInt8
  payload : List UInt8
  deriving DecidableEq

private def DemoWireMsg.encode (m : DemoWireMsg) : List UInt8 :=
  [0x4d, 0x50] ++ fmtU8 m.version ++ fmtLengthPrefixed m.payload

private def DemoWireMsg.parse : Parser DemoWireMsg :=
  seqRightP (tag [0x4d, 0x50])
    (bindP u8 fun ver => mapP (fun payload => { version := ver, payload := payload })
      (lengthPrefixed 64))

private theorem demoWireMsg_canonical : Canonical DemoWireMsg.parse DemoWireMsg.encode := by
  intro bs m tail h
  unfold DemoWireMsg.parse seqRightP bindP mapP at h
  cases htag : tag [0x4d, 0x50] bs with
  | none => simp [htag] at h
  | some p1 =>
    rcases p1 with ⟨_, r₁⟩
    cases hu8 : u8 r₁ with
    | none => simp [htag, hu8] at h
    | some p2 =>
      rcases p2 with ⟨ver, r₂⟩
      cases hlp : lengthPrefixed 64 r₂ with
      | none => simp [htag, hu8, hlp] at h
      | some p3 =>
        rcases p3 with ⟨payload, r₃⟩
        simp only [htag, hu8, hlp, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have h1 := canonical_tag [0x4d, 0x50] bs () r₁ htag
        have h2 := canonical_u8 r₁ ver r₂ hu8
        have h3 := canonical_lengthPrefixed 64 r₂ payload r₃ hlp
        simp [DemoWireMsg.encode, fmtTag, h1, h2, h3, List.append_assoc]

private theorem demoWireMsg_roundTrip (m : DemoWireMsg) (tail : List UInt8)
    (h : m.payload.length ≤ 64) :
    DemoWireMsg.parse (DemoWireMsg.encode m ++ tail) = some (m, tail) := by
  unfold DemoWireMsg.parse DemoWireMsg.encode seqRightP bindP mapP
  have hlen : m.payload.length < 2 ^ 32 := by omega
  rw [List.append_assoc, List.append_assoc, tag_append]
  simp only [fmtU8, List.cons_append, List.nil_append, u8_cons]
  rw [lengthPrefixed_fmt 64 m.payload tail h hlen]

private def demoWireCodec : WireCodec DemoWireMsg where
  WellFormed m := m.payload.length ≤ 64
  encode := DemoWireMsg.encode
  parse := DemoWireMsg.parse
  canonical := demoWireMsg_canonical
  roundTrip := demoWireMsg_roundTrip

example {b₁ b₂ : List UInt8} {m : DemoWireMsg}
    (h₁ : demoWireCodec.parse b₁ = some (m, []))
    (h₂ : demoWireCodec.parse b₂ = some (m, [])) : b₁ = b₂ :=
  demoWireCodec.unique h₁ h₂

example {b extra : List UInt8} {m : DemoWireMsg}
    (h₁ : demoWireCodec.parse b = some (m, []))
    (h₂ : demoWireCodec.parse (b ++ extra) = some (m, [])) : extra = [] :=
  demoWireCodec.no_trailing h₁ h₂

example :
    demoWireCodec.parse (demoWireCodec.encode { version := 2, payload := [0x61, 0x62] }) =
      some ({ version := 2, payload := [0x61, 0x62] }, []) :=
  demoWireCodec.roundTrip_nil (by simp [demoWireCodec])

example {frame : List UInt8} {m : DemoWireMsg}
    (h : within frame demoWireCodec.parse = some m) : frame = demoWireCodec.encode m :=
  demoWireCodec.within_eq h

example :
    within (demoWireCodec.encode { version := 1, payload := [0x01] }) demoWireCodec.parse =
      some { version := 1, payload := [0x01] } :=
  demoWireCodec.within_roundTrip (by simp [demoWireCodec])

end WireCodecTests

section StdioEventTests

open Millipede.Lib.Io

private def evGetByte64 : Event :=
  ⟨⟨.cfn "mp_getbyte", [0], []⟩, ⟨0x41, []⟩⟩

private def evGetByteEof32 : Event :=
  ⟨⟨.cfn "mp_getbyte", [0, 0], []⟩, ⟨256, []⟩⟩

private def evPutByte64 : Event :=
  ⟨⟨.cfn "mp_putbyte", [1, 0x42], []⟩, ⟨0, []⟩⟩

private def evPutByte32 : Event :=
  ⟨⟨.cfn "mp_putbyte", [1, 0, 0x43, 0], []⟩, ⟨0, []⟩⟩

private def evFlush : Event :=
  ⟨⟨.cfn "mp_flush", [1], []⟩, ⟨0, []⟩⟩

private def evExit : Event :=
  ⟨⟨.syscall 60, [0], []⟩, ⟨0, []⟩⟩

private def evOther : Event :=
  ⟨⟨.syscall 3, [5], []⟩, ⟨0, []⟩⟩

example : StdioEvent.ofEvent evGetByte64 = some (.readByte 0 (some 0x41)) := by decide
example : StdioEvent.ofEvent evGetByteEof32 = some (.readByte 0 none) := by decide
example : StdioEvent.ofEvent evPutByte64 = some (.writeByte 1 0x42) := by decide
example : StdioEvent.ofEvent evPutByte32 = some (.writeByte 1 0x43) := by decide
example : StdioEvent.ofEvent evFlush = some (.flush 1) := by decide
example : StdioEvent.ofEvent evExit = some (.exit 0) := by decide
example : StdioEvent.ofEvent evOther = none := by decide

example :
    StdioEvent.inputBytes [evGetByte64, evPutByte64, evGetByteEof32, evExit] = [0x41] := by
  decide

example :
    StdioEvent.outputBytes [evGetByte64, evPutByte64, evPutByte32, evFlush, evExit] =
      [0x42, 0x43] := by
  decide

example (a b : List Event) :
    StdioEvent.inputBytes (a ++ b) = StdioEvent.inputBytes a ++ StdioEvent.inputBytes b :=
  StdioEvent.inputBytes_append a b

example (a b : List Event) :
    StdioEvent.outputBytes (a ++ b) = StdioEvent.outputBytes a ++ StdioEvent.outputBytes b :=
  StdioEvent.outputBytes_append a b

#check @Millipede.Lib.Io.Reactor.prefixInvariant

end StdioEventTests

end Millipede.Tests.LibCodec

mp unit

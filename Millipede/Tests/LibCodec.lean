module

public import Millipede.Lib.Parser
public import Millipede.Lib.Codec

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

example (bs : List UInt8) (v : Nat) (tail : List UInt8) (h : be4 bs = some (v, tail)) :
    v < 2 ^ 32 :=
  be4_lt h

/-! ## Codec combinator smoke wrappers -/

section SmokeWrappers

set_option mp.autoProve false

private theorem slice_le_max {α : Type} (s : Slice α) :
    s.toList.length ≤ s.toList.length ∧ s.toList.length ≤ 4294967295 := by
  have hb := s.bounded
  simp only [sizeMax_eq] at hb
  exact ⟨Nat.le_refl _, hb⟩

private theorem slice_bounds_self {α : Type} (s : Slice α) :
    0 + s.toList.length ≤ s.toList.length ∧ s.toList.length ≤ 4294967295 := by
  have hb := s.bounded
  simp only [sizeMax_eq] at hb
  exact ⟨by omega, hb⟩

private theorem slice_bounds_zero_self {α : Type} (s : Slice α) :
    0 + 0 + (s.toList.length - 0) ≤ s.toList.length ∧ s.toList.length ≤ 4294967295 := by
  have hb := s.bounded
  simp only [sizeMax_eq] at hb
  exact ⟨by omega, hb⟩

private theorem slice_len_eq_pair {α : Type} {a b : Slice α} (h : a.toList = b.toList) :
    b.toList.length ≤ b.toList.length ∧ a.toList.length = b.toList.length :=
  ⟨Nat.le_refl _, congrArg List.length h⟩

private theorem slice_len_le {α : Type} {a b : Slice α} {n : Nat} (h : a.toList = b.toList)
    (hle : b.toList.length ≤ n) : a.toList.length ≤ n := by
  rw [h]
  exact hle

private theorem window_bounds_of_slice_eq {α : Type} {a b : Slice α}
    (w : Window 0 a.toList.length) (h : b.toList = a.toList) :
    0 ≤ w.lo ∧ w.lo ≤ w.hi ∧ w.hi ≤ b.toList.length ∧
      b.toList.length ≤ 4294967295 := by
  have hw := w.inside
  simp only [sizeMax_eq] at hw
  have hl := congrArg List.length h
  exact ⟨hw.1, hw.2.1, by omega, by omega⟩

private theorem window_sub_bounds_of_slice_eq {α : Type} {a b : Slice α}
    (r : Window 0 a.toList.length) (w : Window r.lo r.hi) (h : b.toList = a.toList) :
    0 ≤ w.lo ∧ w.lo ≤ w.hi ∧ w.hi ≤ b.toList.length ∧
      b.toList.length ≤ 4294967295 := by
  have hr := r.inside
  have hw := w.inside
  simp only [sizeMax_eq] at hr
  have hl := congrArg List.length h
  exact ⟨by omega, hw.2.1, by omega, by omega⟩

private theorem window_sub_bounds {α : Type} {a : Slice α} (r : Window 0 a.toList.length)
    (w : Window r.lo r.hi) :
    r.lo ≤ w.lo ∧ w.lo ≤ w.hi ∧ w.hi ≤ r.hi ∧ r.hi ≤ 4294967295 := by
  have hr := r.inside
  have hw := w.inside
  simp only [sizeMax_eq] at hr
  exact ⟨hw.1, hw.2.1, hw.2.2.1, by omega⟩

private theorem window_sub_eq_bounds {lo hi lo' hi' : Nat} (r : Window lo hi) (w : Window lo' hi')
    (heq : w.lo = r.lo ∧ w.hi = r.hi) (sub : Window w.lo w.hi) :
    r.lo ≤ sub.lo ∧ sub.lo ≤ sub.hi ∧ sub.hi ≤ r.hi ∧ r.hi ≤ 4294967295 := by
  have hr := r.inside
  have hs := sub.inside
  simp only [sizeMax_eq] at hr
  exact ⟨by omega, hs.2.1, by omega, by omega⟩

private theorem window_nested_sub_eq_bounds {lo hi lo' hi' : Nat} (r : Window lo hi)
    (w' : Window r.lo r.hi) (w : Window lo' hi') (heq : w.lo = w'.lo ∧ w.hi = w'.hi)
    (sub : Window w.lo w.hi) :
    r.lo ≤ sub.lo ∧ sub.lo ≤ sub.hi ∧ sub.hi ≤ r.hi ∧ r.hi ≤ 4294967295 := by
  have hr := r.inside
  have hw' := w'.inside
  have hs := sub.inside
  simp only [sizeMax_eq] at hr
  exact ⟨by omega, hs.2.1, by omega, by omega⟩

private theorem window_start_bounds_of_slice_eq {α : Type} {a b : Slice α}
    (w : Window 0 a.toList.length) (h : b.toList = a.toList) :
    0 ≤ w.start.lo ∧ w.start.lo ≤ w.start.hi ∧ w.start.hi ≤ b.toList.length ∧
      b.toList.length ≤ 4294967295 :=
  window_bounds_of_slice_eq w h

private theorem window_start_sub_bounds_of_slice_eq {α : Type} {a b : Slice α}
    (r : Window 0 a.toList.length) (w : Window r.lo r.hi) (h : b.toList = a.toList) :
    0 ≤ w.start.lo ∧ w.start.lo ≤ w.start.hi ∧ w.start.hi ≤ b.toList.length ∧
      b.toList.length ≤ 4294967295 :=
  window_sub_bounds_of_slice_eq r w h

private theorem slice_len_eq_vec {α : Type} {s x : Slice α} (a : Vector α s.toList.length)
    (h : x.toList = a.toList) :
    s.toList.length ≤ s.toList.length ∧ x.toList.length = s.toList.length :=
  ⟨Nat.le_refl _, by rw [h, Vector.length_toList]⟩

private theorem window_sub_bounds_of_vec_eq {α : Type} {s x : Slice α}
    (r : Window 0 s.toList.length) (w : Window r.lo r.hi) (a : Vector α s.toList.length)
    (h : x.toList = a.toList) :
    0 ≤ w.lo ∧ w.lo ≤ w.hi ∧ w.hi ≤ x.toList.length ∧
      x.toList.length ≤ 4294967295 := by
  have hr := r.inside
  have hw := w.inside
  simp only [sizeMax_eq] at hr
  have hl : x.toList.length = s.toList.length := by rw [h, Vector.length_toList]
  exact ⟨by omega, hw.2.1, by omega, by omega⟩

private theorem window_bounds_of_vec_eq {α : Type} {s x : Slice α} (w : Window 0 s.toList.length)
    (a : Vector α s.toList.length) (h : x.toList = a.toList) :
    0 ≤ w.lo ∧ w.lo ≤ w.hi ∧ w.hi ≤ x.toList.length ∧
      x.toList.length ≤ 4294967295 := by
  have hw := w.inside
  simp only [sizeMax_eq] at hw
  have hl : x.toList.length = s.toList.length := by rw [h, Vector.length_toList]
  exact ⟨hw.1, hw.2.1, by omega, by omega⟩

private theorem add_le_of_slice_eq {α : Type} {a b : Slice α} {lo hi : Nat}
    (h : a.toList = b.toList) (hle : lo + b.toList.length ≤ hi) :
    lo + a.toList.length ≤ hi := by
  rw [h]
  exact hle

private theorem add4_le_of_slice_eq {α : Type} {a b : Slice α} {lo hi : Nat}
    (h : a.toList = b.toList) (hle : lo + 4 + b.toList.length ≤ hi) :
    lo + 4 + a.toList.length ≤ hi := by
  rw [h]
  exact hle

private theorem take_reader_bounds {α : Type} {s x : Slice α} {lo hi n : Nat}
    (r : Window 0 s.toList.length) (w : Window r.lo r.hi) (hn : n ≤ w.hi - w.lo)
    (ht :
      if w.lo = 0 ∧ w.lo + n - w.lo = s.toList.length then x.toList = s.toList
      else x.toList = (s.toList.drop w.lo).take (w.lo + n - w.lo))
    (hlo : lo = 0) (hhi : hi = w.lo + n - w.lo) :
    0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ x.toList.length ∧ x.toList.length ≤ 4294967295 := by
  have hr := r.inside
  have hw := w.inside
  simp only [sizeMax_eq] at hr
  by_cases hc : w.lo = 0 ∧ w.lo + n - w.lo = s.toList.length
  · rw [ite_eq_left hc] at ht
    rw [ht]
    exact ⟨by omega, by omega, by omega, by omega⟩
  · rw [ite_eq_right hc] at ht
    rw [ht, List.length_take, List.length_drop]
    exact ⟨by omega, by omega, by omega, by omega⟩

private theorem take_reader_sub_bounds {α : Type} {s x : Slice α} {n : Nat}
    (r : Window 0 s.toList.length) (w : Window r.lo r.hi) (sub : Window 0 s.toList.length)
    (hn : n ≤ w.hi - w.lo) (hsub : sub.hi ≤ w.lo + n - w.lo)
    (ht :
      if w.lo = 0 ∧ w.lo + n - w.lo = s.toList.length then x.toList = s.toList
      else x.toList = (s.toList.drop w.lo).take (w.lo + n - w.lo)) :
    0 ≤ sub.lo ∧ sub.lo ≤ sub.hi ∧ sub.hi ≤ x.toList.length ∧
      x.toList.length ≤ 4294967295 := by
  have hr := r.inside
  have hw := w.inside
  have hs := sub.inside
  simp only [sizeMax_eq] at hr
  by_cases hc : w.lo = 0 ∧ w.lo + n - w.lo = s.toList.length
  · rw [ite_eq_left hc] at ht
    rw [ht]
    exact ⟨by omega, hs.2.1, by omega, by omega⟩
  · rw [ite_eq_right hc] at ht
    rw [ht, List.length_take, List.length_drop]
    exact ⟨by omega, hs.2.1, by omega, by omega⟩

private theorem take_reader_rest {α : Type} {s x : Slice α} {n : Nat}
    (r : Window 0 s.toList.length)
    (w : Window r.lo r.hi) (sub : Window 0 s.toList.length) (rem : Window r.lo r.hi)
    (hn : n ≤ w.hi - w.lo)
    (ht :
      if w.lo = 0 ∧ w.lo + n - w.lo = s.toList.length then x.toList = s.toList
      else x.toList = (s.toList.drop w.lo).take (w.lo + n - w.lo))
    (hsub : sub.lo = 0 ∧ sub.hi = w.lo + n - w.lo) (hrem : rem.lo = w.lo + n ∧ rem.hi = w.hi) :
    Window.rest x sub = (Window.rest s w).take n ∧
      Window.rest s rem = (Window.rest s w).drop n := by
  have hw := w.inside
  have htake : x.toList = (s.toList.drop w.lo).take n := by
    by_cases hc : w.lo = 0 ∧ w.lo + n - w.lo = s.toList.length
    · rw [ite_eq_left hc] at ht
      have hlen : n = s.toList.length := by omega
      simp [ht, hc.1, hlen]
    · rw [ite_eq_right hc] at ht
      simpa using ht
  constructor
  · change
      (x.toList.drop sub.lo).take (sub.hi - sub.lo) =
        ((s.toList.drop w.lo).take (w.hi - w.lo)).take n
    rw [htake, hsub.1, hsub.2, List.drop_zero, List.take_take, Nat.min_eq_left (by omega)]
    rw [List.take_take, Nat.min_eq_left hn]
    simp
  · change
      (s.toList.drop rem.lo).take (rem.hi - rem.lo) =
        ((s.toList.drop w.lo).take (w.hi - w.lo)).drop n
    rw [hrem.1, hrem.2, List.drop_take, List.drop_drop]
    simp [Nat.sub_sub]

private theorem window_rest_len {α : Type} {s : Slice α} {lo hi : Nat} (w : Window lo hi)
    (hhi : hi ≤ s.toList.length) : (Window.rest s w).length = w.hi - w.lo := by
  have hw := w.inside
  change ((s.toList.drop w.lo).take (w.hi - w.lo)).length = w.hi - w.lo
  simp only [List.length_take, List.length_drop]
  omega

private theorem window_rest_eq_of_eq {α : Type} {s1 s2 : Slice α} {lo1 hi1 lo2 hi2 : Nat}
    (w1 : Window lo1 hi1) (w2 : Window lo2 hi2) (hs : s1.toList = s2.toList)
    (hw : w1.lo = w2.lo ∧ w1.hi = w2.hi) : Window.rest s1 w1 = Window.rest s2 w2 := by
  change (s1.toList.drop w1.lo).take (w1.hi - w1.lo) = (s2.toList.drop w2.lo).take (w2.hi - w2.lo)
  rw [hs, hw.1, hw.2]

private theorem be4_of_take_eq_some {bs tail : List UInt8} {k v : Nat}
    (h : be4 (bs.take k) = some (v, tail)) : be4 bs = some (v, bs.drop 4) := by
  have ⟨h4, hd, _⟩ := (be4_eq_some _ _ _).mp h
  rw [List.length_take] at h4
  rw [List.take_take, Nat.min_eq_left (by omega)] at hd
  exact (be4_eq_some _ _ _).mpr ⟨by omega, hd, rfl⟩

private theorem decode_demo_post {r_data out x4 x1 x2 x_out : Slice UInt8}
    {r : Window 0 r_data.toList.length} {w4 : Window 0 x4.toList.length} {b2 : Window w4.lo w4.hi}
    {w3 : Window r.lo r.hi} {x3 : Window 0 r_data.toList.length} {rem : Window r.lo r.hi}
    {w2 : Window 0 x1.toList.length} {b1 : Window w2.lo w2.hi} {w1 : Window 0 r_data.toList.length}
    {w_cp : Window 0 x2.toList.length} {a6 : Window w_cp.lo w_cp.hi}
    {b_vec : Vector UInt8 x_out.toList.length} {a_vec : Vector UInt8 out.toList.length}
    {maxPayload : Nat} {fl ver : UInt64} {p : Nat} (hx4 : x4.toList = r_data.toList)
    (hw4 : w4.lo = r.lo ∧ w4.hi = r.hi) (hw3 : w3.lo = b2.lo ∧ w3.hi = b2.hi)
    (hx3 : x3.lo = 0 ∧ x3.hi = w3.lo + fl.toNat - w3.lo)
    (hrem : rem.lo = w3.lo + fl.toNat ∧ rem.hi = w3.hi) (hw2 : w2.lo = x3.lo ∧ w2.hi = x3.hi)
    (hw1 : w1.lo = b1.lo ∧ w1.hi = b1.hi) (hw_cp : w_cp.lo = w1.lo ∧ w_cp.hi = w1.hi)
    (hge4 : ¬fl.toNat < 4) (hmax : ¬maxPayload < fl.toNat - 4) (hlen : ¬w3.hi - w3.lo < fl.toNat)
    (ht1 :
      if w3.lo = 0 ∧ w3.lo + fl.toNat - w3.lo = r_data.toList.length
      then x1.toList = r_data.toList
      else x1.toList = (r_data.toList.drop w3.lo).take (w3.lo + fl.toNat - w3.lo))
    (ht2 :
      if w3.lo = 0 ∧ w3.lo + fl.toNat - w3.lo = r_data.toList.length
      then x2.toList = r_data.toList
      else x2.toList = (r_data.toList.drop w3.lo).take (w3.lo + fl.toNat - w3.lo))
    (hout : x_out.toList = out.toList) (ha : a_vec.toList = b_vec.toList)
    (hb1 : be4 (Window.rest x4 w4) = some (fl.toNat, Window.rest x4 b2) ∧ fl < 2 ^ 32)
    (hb2 : be4 (Window.rest x1 w2) = some (ver.toNat, Window.rest x1 b1) ∧ ver < 2 ^ 32)
    (hcp :
      p = w_cp.hi - w_cp.lo ∧
        p ≤ x_out.toList.length ∧
        b_vec.toList.take p = Window.rest x2 w_cp ∧ Window.rest x2 a6 = []) :
    ver < 2 ^ 32 ∧
      ∃ n,
        4 + n ≤ r.hi - r.lo ∧
          n ≤ maxPayload ∧
          n ≤ out.toList.length ∧
          be4 (Window.rest r_data r) = some (4 + n, (Window.rest r_data r).drop 4) ∧
          be4 ((Window.rest r_data r).drop 4) = some (ver.toNat, (Window.rest r_data r).drop 8) ∧
          a_vec.toList.take n = ((Window.rest r_data r).drop 8).take n ∧
          Window.rest r_data rem = (Window.rest r_data r).drop (8 + n) := by
  have hr := r.inside
  have hw3i := w3.inside
  have hrest_r : Window.rest x4 w4 = Window.rest r_data r := window_rest_eq_of_eq w4 r hx4 hw4
  have hrest_b2 : Window.rest x4 b2 = Window.rest r_data w3 :=
    window_rest_eq_of_eq b2 w3 hx4 ⟨hw3.1.symm, hw3.2.symm⟩
  have hbe1 : be4 (Window.rest r_data r) = some (fl.toNat, Window.rest r_data w3) := by
    rw [← hrest_r, ← hrest_b2]
    exact hb1.1
  have ⟨h4_r, _, hdrop1⟩ := (be4_eq_some _ _ _).mp hbe1
  have hlen_r : (Window.rest r_data r).length = r.hi - r.lo := window_rest_len r (Nat.le_refl _)
  have hlen_w3 : (Window.rest r_data w3).length = w3.hi - w3.lo := window_rest_len w3 hr.2.2.1
  have ⟨htk, hrem_eq⟩ := take_reader_rest r w3 x3 rem (by omega) ht1 hx3 hrem
  have hrest_w2 : Window.rest x1 w2 = Window.rest x1 x3 := window_rest_eq_of_eq w2 x3 rfl hw2
  have hbe2_tk :
    be4 ((Window.rest r_data w3).take fl.toNat) = some (ver.toNat, Window.rest x1 b1) := by
    rw [← htk, ← hrest_w2]
    exact hb2.1
  have hbe2_w3 : be4 (Window.rest r_data w3) = some (ver.toNat, (Window.rest r_data w3).drop 4) :=
    be4_of_take_eq_some hbe2_tk
  have ⟨_, _, hdrop2⟩ := (be4_eq_some _ _ _).mp hbe2_tk
  have hx12 : x2.toList = x1.toList := by
    by_cases hc : w3.lo = 0 ∧ w3.lo + fl.toNat - w3.lo = r_data.toList.length
    · rw [ite_eq_left hc] at ht1 ht2
      rw [ht1, ht2]
    · rw [ite_eq_right hc] at ht1 ht2
      rw [ht1, ht2]
  have hrest_cp : Window.rest x2 w_cp = Window.rest x1 b1 :=
    window_rest_eq_of_eq w_cp b1 hx12 ⟨by omega, by omega⟩
  have hn_eq_p : p = fl.toNat - 4 := by
    have hlen_b1 : (Window.rest x1 b1).length = b1.hi - b1.lo := by
      have hx1_len : x1.toList.length = fl.toNat := by
        by_cases hc : w3.lo = 0 ∧ w3.lo + fl.toNat - w3.lo = r_data.toList.length
        · rw [ite_eq_left hc] at ht1
          rw [ht1]
          omega
        · rw [ite_eq_right hc] at ht1
          rw [ht1, List.length_take, List.length_drop]
          omega
      exact
        window_rest_len b1
          (by
            have hw2i := w2.inside
            omega)
    have hlen_d2 : (Window.rest x1 b1).length = fl.toNat - 4 := by
      rw [hdrop2, List.length_drop, List.length_take, hlen_w3, Nat.min_eq_left (by omega)]
    omega
  refine ⟨hb2.2, fl.toNat - 4, ?_, by omega, ?_, ?_, ?_, ?_, ?_⟩
  · have : (Window.rest r_data w3).length = r.hi - r.lo - 4 := by
      rw [hdrop1, List.length_drop, hlen_r]
    omega
  · rw [← hout]
    omega
  · rw [← hdrop1, Nat.add_sub_cancel' (show 4 ≤ fl.toNat by omega)]
    exact hbe1
  · rwa [hdrop1, List.drop_drop, show 4 + 4 = 8 by decide] at hbe2_w3
  · rw [ha, ← hn_eq_p, hcp.2.2.1, hrest_cp, hdrop2, List.drop_take, hdrop1,
      List.drop_drop, hn_eq_p]
  · rw [hrem_eq, hdrop1, List.drop_drop, show 4 + fl.toNat = 8 + (fl.toNat - 4) by omega]

private theorem slice_ofVector_bounds {α : Type} {a b : Slice α} (v : Vector α a.toList.length)
    (h : a.toList = b.toList) :
    0 + 0 + (b.toList.length - 0) ≤ b.toList.length ∧
      (Slice.ofVector v).toList.length = b.toList.length - 0 := by
  have hl := congrArg List.length h
  simp only [Slice.toList_ofVector, Vector.length_toList]
  exact ⟨by omega, by omega⟩

-- Exercise tag, line-end, scan, and predicate `Reader` combinators.
mp def readTagAndScan (r : &mut Reader UInt8) (tagLit : &[UInt8]) : Result Unit usize := do
  match stripLineEnd (&mut r) 256 with
  | err _ =>
    return err ()
  | ok _ =>
    match expectTag (&mut r) tagLit with
    | err _ =>
      return err ()
    | ok _ =>
      let sp := findByte (&mut r) ' '
      let _ := allInRange (&mut r) 0x21 0x7e
      let _ := readerEq (&mut r) tagLit
      return ok sp

-- Exercise big-endian `Reader` combinators.
mp def readAllBE (r : &mut Reader UInt8) : Result Unit UInt64 := do
  match readU8 (&mut r) with
  | err _ =>
    return err ()
  | ok b =>
    match readBE2 (&mut r) with
    | err _ =>
      return err ()
    | ok a2 =>
      match readBE4 (&mut r) with
      | err _ =>
        return err ()
      | ok a4 =>
        match readBE8 (&mut r) with
        | err _ =>
          return err ()
        | ok a8 =>
          return ok (b.toUInt64 +% a2 +% a4 +% a8)

-- Exercise little-endian, length-prefixed, and copy `Reader` combinators.
mp def readAllLEAndPrefixed (r : &mut Reader UInt8) (dst : &mut [UInt8]) : Result Unit UInt64 := do
  match readLE2 (&mut r) with
  | err _ =>
    return err ()
  | ok l2 =>
    match readLE4 (&mut r) with
    | err _ =>
      return err ()
    | ok l4 =>
      match readLE8 (&mut r) with
      | err _ =>
        return err ()
      | ok l8 =>
        match readLengthPrefixed (&mut r) 64 (&mut dst) with
        | err _ =>
          return err ()
        | ok _ =>
          match copyToSlice (&mut r) (&mut dst) with
          | err _ =>
            return err ()
          | ok _ =>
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
    | exact window_nested_sub_eq_bounds _ _ _ (by assumption) _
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
    | exact window_nested_sub_eq_bounds _ _ _ (by assumption) _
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
    | exact window_nested_sub_eq_bounds _ _ _ (by assumption) _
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
    | exact window_nested_sub_eq_bounds _ _ _ (by assumption) _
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
    | exact window_nested_sub_eq_bounds _ _ _ (by assumption) _
    | exact slice_len_eq_pair (by assumption)
    | exact slice_len_eq_vec _ (by assumption)
    | exact slice_ofVector_bounds _ (by assumption)
    |
      exact
        ⟨slice_len_le (by assumption) (by omega), slice_len_le (by assumption) (by omega), by
          decide⟩
    | (refine ⟨by decide, ?_⟩; omega)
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
public mp def writeSecretFrame (w : &mut Writer (Secret UInt8)) (tag key : &[Secret UInt8])
    requires w.pos + 33 + key.len + tag.len ≤ w.end ∧ tag.len ≤ 64 ∧ key.len ≤ 64 :
    Secret UInt64 := do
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
    | exact window_nested_sub_eq_bounds _ _ _ (by assumption) _
    | exact slice_len_eq_pair (by assumption)
    | exact slice_len_eq_vec _ (by assumption)
    | exact slice_ofVector_bounds _ (by assumption)
    |
      exact
        ⟨slice_len_le (by assumption) (by omega), slice_len_le (by assumption) (by omega), by
          decide⟩
    | (refine ⟨by decide, ?_⟩; omega)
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
public mp def ctBranchOnMask (tag key : &[Secret UInt8])
    requires tag.len ≤ 64 ∧ key.len ≤ 64 : Secret UInt64 := do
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

end SecretCodec

/-! ## End-to-end nested-frame banner and length-prefixed packet demo -/

section Demo

set_option mp.autoProve false

/-- Maximum length of the line-terminated banner in the demo protocol. -/
private abbrev demoBannerMax : usize :=
  255

-- Parse a `"MP-1.0-<name>[ <comment>](\r\n|\n)"` banner using `stripLineEnd`, `expectTag`,
-- `findByte`, `takeReader`, and `allInRange`. Returns the byte length of `<name>`.
public mp def parseDemoBanner (r : &mut Reader UInt8) (prefixLit : &[UInt8])
    requires prefixLit.len = 7
    ensures ∀ n, result = ok n → 1 ≤ n ∧ n ≤ r.bytes.length : Result Unit usize := do
  match stripLineEnd (&mut r) demoBannerMax with
  | err _ =>
    return err ()
  | ok _ =>
    match expectTag (&mut r) prefixLit with
    | err _ =>
      return err ()
    | ok _ =>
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
      | exact window_nested_sub_eq_bounds _ _ _ (by assumption) _
      | exact slice_len_eq_pair (by assumption)
      | exact slice_ofVector_bounds _ (by assumption)
      | exact fun _ h => Result.noConfusion h
      | (intro n hn; cases hn)
      | ( (try simp only [h_findByte.2.2, Window.start_lo, Window.start_hi] at *)
          mp_norm; omega)
      | (mp_norm; omega)
  case
    post.ok.ok.else.else =>
    try simp only [h_findByte.2.2, Window.start_lo, Window.start_hi] at *
    mp_norm
    apply take_reader_bounds r w
    case ht => assumption
    case hlo => assumption
    case hhi => assumption
    case hn => omega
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
      | exact window_nested_sub_eq_bounds _ _ _ (by assumption) _
      | exact slice_len_eq_pair (by assumption)
      | exact slice_len_eq_vec _ (by assumption)
      | exact slice_ofVector_bounds _ (by assumption)
      | exact add_le_of_slice_eq (by assumption : _ = payload.toList) (by omega)
      | (exfalso; mp_norm; omega)
      | ( have := payload.bounded
          have hlt : 4 + payload.toList.length < 2 ^ 64 := by omega
          simp only [Nat.mod_eq_of_lt hlt] at *
          first
          | omega
          | ( have hl := congrArg List.length (by assumption : _ = payload.toList)
              refine ⟨⟨?_, by omega, by omega⟩, by omega⟩
              simp_all only []
              rw [← h_writeBytes.1.2.1, h_writeBytes.1.1, ← h_writeBE4_2.1.2.1,
                h_writeBE4_2.1.1, ← h_writeBE4.1.2.1, h_writeBE4.1.1, List.append_assoc,
                List.append_assoc]))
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
  match readBE4 (&mut r) with
  | err _ =>
    return err ()
  | ok frameLen64 =>
    let frameLen := frameLen64.toUsize
    if frameLen < 4 then
      return err ()
    if frameLen - 4 > maxPayload then
      return err ()
    if r.len < frameLen then
      return err ()
    let mut frame := r.takeReader frameLen
    match readBE4 (&mut frame) with
    | err _ =>
      return err ()
    | ok ver =>
      match copyToSlice (&mut frame) (&mut out) with
      | err _ =>
        return err ()
      | ok _ =>
        return ok ver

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
      | exact window_nested_sub_eq_bounds _ _ _ (by assumption) _
      | exact slice_len_eq_pair (by assumption)
      | exact slice_ofVector_bounds _ (by assumption)
      | exact fun _ h => Result.noConfusion h
      | (intro ver hv; cases hv)
      | (mp_norm; omega)
      | (mp_norm; exact take_reader_bounds _ _ (by omega) (by assumption) rfl rfl)
      | (mp_norm; exact take_reader_sub_bounds _ _ _ (by omega) (by omega) (by assumption))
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
    apply
      decode_demo_post (by assumption) (by assumption) (by assumption) (by assumption)
        (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
        (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
        (by assumption)
    · exact h_readBE4.1.1 _ h_ok
    · exact h_readBE4_2.1.1 _ h_ok_2
    · exact h_copyToSlice.1.1 _ h_ok_3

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

end Millipede.Tests.LibCodec

mp unit

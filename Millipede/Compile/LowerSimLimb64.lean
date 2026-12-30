module

public import Millipede.Compile.LowerScalar

/-!
# 64-bit to 32-bit limb homomorphism and Core wide-operation bridge

On 32-bit targets, 64-bit unsigned and signed scalars are stored as pairs of 32-bit words
`(lo32 x, hi32 x)` and reassembled by `pair64 lo hi = hi ++ lo`. This module proves the algebraic
homomorphism laws for 64-bit addition, subtraction, negation, bitwise operations, shifts,
comparisons, and 4-limb 128-bit multiplication, together with a single bridge `binApply_w32_wide`
that reuses `Lower.binWord_correct` on `.w64` for every 64-bit Core binary operation.

`lo32_pair64`, `hi32_pair64`, `lo32_ofNat`, `hi32_ofNat`, `limbs_of_pair64`, and
`natBytes8_eq_lo_hi` establish the limb isomorphism and byte-list split. `pair64_add_carry`,
`add_overflow_iff`, `pair64_sub_borrow`, `sub_underflow_iff`, `pair64_neg`, `pair64_and`,
`pair64_or`, `pair64_xor`, `pair64_shl_*`, `pair64_ushr_*`, `pair64_sshr_*`, and `pair64_cmp_*`
establish the operation homomorphisms. `mul128Limbs`, `pair64_mul`, `pair64_mulHi`, and
`mul_overflow_iff` derive from the shared 4-limb `BitVec 128` product identity.
`binApply_w32_wide`, `sdiv64_eq_abs`, and `srem64_eq_abs` map `Core.BinOp.apply .w32` on `u64`
and `i64` directly to 64-bit Flat operator evaluation.
-/

namespace Millipede.Lower.Sim

open Millipede.Core

/-! ## Core limb isomorphism -/

/-- Low 32-bit limb of a 64-bit word. -/
@[expose]
public def lo32 (x : BitVec 64) : BitVec 32 :=
  x.truncate 32

/-- High 32-bit limb of a 64-bit word. -/
@[expose]
public def hi32 (x : BitVec 64) : BitVec 32 :=
  (x >>> 32).truncate 32

/-- Reassembles a 64-bit word from its low and high 32-bit limbs. -/
@[expose]
public def pair64 (lo hi : BitVec 32) : BitVec 64 :=
  hi ++ lo

/-- Carry flag produced by wrapping 32-bit addition `x + y`. -/
@[expose]
public def carry32 (x y : BitVec 32) : BitVec 32 :=
  Flat.BinOp.ult.eval (x + y) x

/-- Borrow flag produced by 32-bit subtraction `x - y`. -/
@[expose]
public def borrow32 (x y : BitVec 32) : BitVec 32 :=
  Flat.BinOp.ult.eval x y

/-- Shifting a natural number left by `k` and ORing a value below `2 ^ k` equals multiplication and
addition. -/
private theorem shiftLeft_or_eq_add {x y k : Nat} (hy : y < 2 ^ k) :
    (x <<< k) ||| y = x * 2 ^ k + y := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hik : i < k
  · have hmul : (x * 2 ^ k + y).testBit i = y.testBit i := by
      rw [Nat.mul_comm x (2 ^ k), Nat.testBit_two_pow_mul_add]
      · simp [hik]
      · exact hy
    simp [show ¬(k ≤ i) by omega, hmul]
  · have hy0 : y.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (by omega) (by omega)))
    have hmul : (x * 2 ^ k + y).testBit i = x.testBit (i - k) := by
      rw [Nat.mul_comm x (2 ^ k), Nat.testBit_two_pow_mul_add]
      · simp [show ¬(i < k) by omega]
      · exact hy
    simp [show k ≤ i by omega, hy0, hmul]

/-- Numeric value of `lo32 x` is `x.toNat % 2 ^ 32`. -/
private theorem lo32_toNat (x : BitVec 64) : (lo32 x).toNat = x.toNat % 2 ^ 32 := by simp [lo32]

/-- Numeric value of `hi32 x` is `x.toNat / 2 ^ 32`. -/
private theorem hi32_toNat (x : BitVec 64) : (hi32 x).toNat = x.toNat / 2 ^ 32 := by
  have hx := x.isLt
  simp [hi32, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (show x.toNat / 2 ^ 32 < 2 ^ 32 by omega)]

/-- Numeric value of `pair64 lo hi` is `hi.toNat * 2 ^ 32 + lo.toNat`. -/
private theorem pair64_toNat (lo hi : BitVec 32) :
    (pair64 lo hi).toNat = hi.toNat * 2 ^ 32 + lo.toNat := by
  rw [pair64, BitVec.toNat_append, shiftLeft_or_eq_add lo.isLt]

/-- Bit `i` of `lo32 x` equals bit `i` of `x` for `i < 32`. -/
private theorem lo32_getLsbD (x : BitVec 64) (i : Nat) :
    (lo32 x).getLsbD i = (decide (i < 32) && x.getLsbD i) := by simp [lo32]

/-- Bit `i` of `hi32 x` equals bit `32 + i` of `x` for `i < 32`. -/
private theorem hi32_getLsbD (x : BitVec 64) (i : Nat) :
    (hi32 x).getLsbD i = (decide (i < 32) && x.getLsbD (32 + i)) := by simp [hi32, Nat.add_comm]

/-- Reassembling the low and high limbs recovers the original 64-bit word. -/
private theorem pair64_lo_hi (x : BitVec 64) : pair64 (lo32 x) (hi32 x) = x := by
  apply BitVec.eq_of_toNat_eq
  rw [pair64_toNat, lo32_toNat, hi32_toNat]
  omega

/-- Taking the low limb of `pair64 lo hi` recovers `lo`. -/
public theorem lo32_pair64 (lo hi : BitVec 32) : lo32 (pair64 lo hi) = lo := by
  apply BitVec.eq_of_toNat_eq
  have hlo := lo.isLt
  rw [lo32_toNat, pair64_toNat]
  omega

/-- Taking the high limb of `pair64 lo hi` recovers `hi`. -/
public theorem hi32_pair64 (lo hi : BitVec 32) : hi32 (pair64 lo hi) = hi := by
  apply BitVec.eq_of_toNat_eq
  have hlo := lo.isLt
  have hhi := hi.isLt
  rw [hi32_toNat, pair64_toNat]
  omega

/-- The low limb of `BitVec.ofNat 64 n` is `BitVec.ofNat 32 (n % 2 ^ 32)`. -/
public theorem lo32_ofNat (n : Nat) : lo32 (BitVec.ofNat 64 n) = BitVec.ofNat 32 (n % 2 ^ 32) := by
  apply BitVec.eq_of_toNat_eq
  rw [lo32_toNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- The high limb of `BitVec.ofNat 64 n` is `BitVec.ofNat 32 (n / 2 ^ 32)` when `n < 2 ^ 64`. -/
public theorem hi32_ofNat {n : Nat} (hn : n < 2 ^ 64) :
    hi32 (BitVec.ofNat 64 n) = BitVec.ofNat 32 (n / 2 ^ 32) := by
  apply BitVec.eq_of_toNat_eq
  rw [hi32_toNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  omega

/-- Extracts both 32-bit limb equalities from a `pair64` identity matching `BitVec.ofNat 64 n`. -/
public theorem limbs_of_pair64 {lo hi : BitVec 32} {x : BitVec 64} {n : Nat}
    (hPair : pair64 lo hi = x) (hVal : BitVec.ofNat 64 n = x) (hn : n < 2 ^ 64) :
    lo = BitVec.ofNat 32 (n % 2 ^ 32) ∧ hi = BitVec.ofNat 32 (n / 2 ^ 32) := by
  have heq : pair64 lo hi = BitVec.ofNat 64 n := hPair.trans hVal.symm
  exact
    ⟨by rw [← lo32_pair64 lo hi, heq, lo32_ofNat], by rw [← hi32_pair64 lo hi, heq, hi32_ofNat hn]⟩

/-- `UInt8.ofNat` depends only on the input modulo `256`. -/
private theorem uint8_ofNat_eq_of_mod {a b : Nat} (h : a % 256 = b % 256) :
    UInt8.ofNat a = UInt8.ofNat b :=
  UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by simpa [UInt8.toBitVec_ofNat] using h))

/-- Splits the 8-byte little-endian encoding of a 64-bit word into its low and high 4-byte halves. -/
public theorem natBytes8_eq_lo_hi (x : BitVec 64) :
    Memory.natBytes x.toNat 8 =
      Memory.natBytes (lo32 x).toNat 4 ++ Memory.natBytes (hi32 x).toNat 4 := by
  have h0 : x.toNat % 256 = x.toNat % 2 ^ 32 % 256 := by omega
  have h1 : x.toNat / 256 % 256 = x.toNat % 2 ^ 32 / 256 % 256 := by omega
  have h2 : x.toNat / 65536 % 256 = x.toNat % 2 ^ 32 / 65536 % 256 := by omega
  have h3 : x.toNat / 16777216 % 256 = x.toNat % 2 ^ 32 / 16777216 % 256 := by omega
  have h5 : x.toNat / 1099511627776 % 256 = x.toNat / 2 ^ 32 / 256 % 256 := by omega
  have h6 : x.toNat / 281474976710656 % 256 = x.toNat / 2 ^ 32 / 65536 % 256 := by omega
  have h7 : x.toNat / 72057594037927936 % 256 = x.toNat / 2 ^ 32 / 16777216 % 256 := by omega
  simp only [Memory.natBytes, List.range_succ_eq_map, List.range_zero, List.map_nil, List.map_cons,
    List.cons_append, List.nil_append, lo32_toNat, hi32_toNat, List.cons.injEq, and_true,
    Nat.pow_zero, Nat.div_one]
  exact
    ⟨uint8_ofNat_eq_of_mod h0, uint8_ofNat_eq_of_mod h1, uint8_ofNat_eq_of_mod h2,
      uint8_ofNat_eq_of_mod h3, trivial, uint8_ofNat_eq_of_mod h5, uint8_ofNat_eq_of_mod h6,
      uint8_ofNat_eq_of_mod h7⟩

/-! ## Addition, subtraction, and negation -/

/-- Value of `carry32 x y` as a natural number is `(x.toNat + y.toNat) / 2 ^ 32`. -/
private theorem carry32_toNat (x y : BitVec 32) :
    (carry32 x y).toNat = (x.toNat + y.toNat) / 2 ^ 32 := by
  have hx := x.isLt
  have hy := y.isLt
  simp only [carry32, Flat.BinOp.eval, BitVec.toNat_add]
  split <;> simp <;> omega

/-- Value of `borrow32 x y` as a natural number is `1` when `x < y` and `0` otherwise. -/
private theorem borrow32_toNat (x y : BitVec 32) :
    (borrow32 x y).toNat = if x.toNat < y.toNat then 1 else 0 := by
  simp only [borrow32, Flat.BinOp.eval]
  split <;> simp

/-- Bitwise OR of two 32-bit words vanishes iff both words are zero. -/
private theorem bv32_or_eq_zero_iff (u v : BitVec 32) : (u ||| v) = 0#32 ↔ u = 0#32 ∧ v = 0#32 := by
  constructor
  · intro h
    have hn := congrArg BitVec.toNat h
    simp only [BitVec.toNat_or, BitVec.toNat_ofNat, Nat.zero_mod, Nat.or_eq_zero_iff] at hn
    exact ⟨BitVec.eq_of_toNat_eq hn.1, BitVec.eq_of_toNat_eq hn.2⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Carry-chain 32-bit addition computes `a + b` on 64-bit words. -/
public theorem pair64_add_carry (a b : BitVec 64) :
    pair64 (lo32 a + lo32 b) (hi32 a + hi32 b + carry32 (lo32 a) (lo32 b)) = a + b := by
  apply BitVec.eq_of_toNat_eq
  have ha := a.isLt
  have hb := b.isLt
  rw [pair64_toNat, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, carry32_toNat, lo32_toNat,
    lo32_toNat, hi32_toNat, hi32_toNat, BitVec.toNat_add]
  omega

/-- Combined high-limb carry vanishes exactly when `a + b` does not overflow 64 bits. -/
public theorem add_overflow_iff (a b : BitVec 64) :
    (carry32 (hi32 a) (hi32 b) ||| carry32 (hi32 a + hi32 b) (carry32 (lo32 a) (lo32 b))) = 0#32 ↔
      a.toNat + b.toNat < 2 ^ 64 := by
  have ha := a.isLt
  have hb := b.isLt
  rw [bv32_or_eq_zero_iff, BitVec.toNat_eq, BitVec.toNat_eq, carry32_toNat, carry32_toNat,
    BitVec.toNat_add, carry32_toNat, lo32_toNat, lo32_toNat, hi32_toNat, hi32_toNat]
  simp only [BitVec.toNat_ofNat, Nat.zero_mod]
  omega

/-- Borrow-chain 32-bit subtraction computes `a - b` on 64-bit words. -/
public theorem pair64_sub_borrow (a b : BitVec 64) :
    pair64 (lo32 a - lo32 b) (hi32 a - hi32 b - borrow32 (lo32 a) (lo32 b)) = a - b := by
  apply BitVec.eq_of_toNat_eq
  have ha := a.isLt
  have hb := b.isLt
  rw [pair64_toNat, BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_sub, borrow32_toNat,
    lo32_toNat, lo32_toNat, hi32_toNat, hi32_toNat, BitVec.toNat_sub]
  split <;> omega

/-- Two's-complement negation on 32-bit limbs computes `-a` on 64-bit words. -/
public theorem pair64_neg (a : BitVec 64) :
    pair64 (0#32 - lo32 a) (0#32 - hi32 a - Flat.BinOp.ne.eval (lo32 a) 0#32) = -a := by
  have hbrw : Flat.BinOp.ne.eval (lo32 a) 0#32 = borrow32 (lo32 0#64) (lo32 a) := by
    simp only [borrow32, Flat.BinOp.eval, lo32_toNat, BitVec.toNat_ofNat, Nat.zero_mod]
    have hlo : (lo32 a = 0#32) ↔ a.toNat % 2 ^ 32 = 0 := by
      rw [BitVec.toNat_eq, lo32_toNat]
      simp
    by_cases hz : a.toNat % 2 ^ 32 = 0
    · simp [hlo.2 hz, hz]
    · simp [mt hlo.1 hz, show 0 < a.toNat % 2 ^ 32 by omega]
  rw [hbrw]
  simpa [lo32, hi32] using pair64_sub_borrow 0#64 a

/-- Two's-complement negation of `BitVec.ofNat 64 n` equals `BitVec.ofNat 64 ((2 ^ 64 - n) % 2 ^ 64)`. -/
public theorem neg_ofNat64 {n : Nat} (hn : n < 2 ^ 64) :
    -BitVec.ofNat 64 n = BitVec.ofNat 64 ((2 ^ 64 - n) % 2 ^ 64) :=
  BitVec.eq_of_toNat_eq (by simp [BitVec.toNat_neg, Nat.mod_eq_of_lt hn])

/-! ## Bitwise homomorphisms -/

/-- Any bit-by-bit binary operator distributes across low and high 32-bit limbs. -/
private theorem pair64_bitwise {f : Bool → Bool → Bool} {op32 : BitVec 32 → BitVec 32 → BitVec 32}
    {op64 : BitVec 64 → BitVec 64 → BitVec 64}
    (h32 : ∀ x y i, (op32 x y).getLsbD i = f (x.getLsbD i) (y.getLsbD i))
    (h64 : ∀ x y i, (op64 x y).getLsbD i = f (x.getLsbD i) (y.getLsbD i)) (a b : BitVec 64) :
    pair64 (op32 (lo32 a) (lo32 b)) (op32 (hi32 a) (hi32 b)) = op64 a b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [pair64, BitVec.getLsbD_append, h64]
  by_cases hlt : i < 32
  · simp only [hlt, ↓reduceIte, h32, lo32_getLsbD, decide_true, Bool.true_and]
  · simp only [hlt, ↓reduceIte, h32, hi32_getLsbD, show i - 32 < 32 by omega, decide_true,
      Bool.true_and, show 32 + (i - 32) = i by omega]

/-- Bitwise AND distributes across low and high 32-bit limbs. -/
public theorem pair64_and (a b : BitVec 64) :
    pair64 (lo32 a &&& lo32 b) (hi32 a &&& hi32 b) = a &&& b :=
  pair64_bitwise (fun _x _y _i => BitVec.getLsbD_and) (fun _x _y _i => BitVec.getLsbD_and) a b

/-- Bitwise OR distributes across low and high 32-bit limbs. -/
public theorem pair64_or (a b : BitVec 64) :
    pair64 (lo32 a ||| lo32 b) (hi32 a ||| hi32 b) = a ||| b :=
  pair64_bitwise (fun _x _y _i => BitVec.getLsbD_or) (fun _x _y _i => BitVec.getLsbD_or) a b

/-- Bitwise XOR distributes across low and high 32-bit limbs. -/
public theorem pair64_xor (a b : BitVec 64) :
    pair64 (lo32 a ^^^ lo32 b) (hi32 a ^^^ hi32 b) = a ^^^ b :=
  pair64_bitwise (fun _x _y _i => BitVec.getLsbD_xor) (fun _x _y _i => BitVec.getLsbD_xor) a b

/-! ## Shift homomorphisms -/

/-- Left shift by `0 < k < 32` across 32-bit limbs matches 64-bit left shift. -/
public theorem pair64_shl_lt32 (a : BitVec 64) {k : Nat} (hk0 : 0 < k) (hk : k < 32) :
    pair64 (lo32 a <<< k) ((hi32 a <<< k) ||| (lo32 a >>> (32 - k))) = a <<< k := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [pair64, BitVec.getLsbD_append, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ushiftRight, lo32_getLsbD, hi32_getLsbD]
  by_cases h32 : i < 32
  · by_cases hik : i < k
    · simp [h32, hi, hik]
    · simp [h32, hi, hik, show i - k < 32 by omega]
  · by_cases hik : i - 32 < k
    · simp [h32, hi, hik, show i - 32 < 32 by omega, show ¬(i < k) by omega,
        show 32 - k + (i - 32) = i - k by omega, show i - k < 32 by omega]
    · simp [h32, hi, hik, show i - 32 < 32 by omega, show ¬(i < k) by omega,
        show i - 32 - k < 32 by omega, show ¬(32 - k + (i - 32) < 32) by omega,
        show 32 + (i - 32 - k) = i - k by omega]

/-- Left shift by `32 ≤ k < 64` across 32-bit limbs matches 64-bit left shift. -/
public theorem pair64_shl_ge32 (a : BitVec 64) {k : Nat} (hk : 32 ≤ k ∧ k < 64) :
    pair64 0#32 (lo32 a <<< (k - 32)) = a <<< k := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [pair64, BitVec.getLsbD_append, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero,
    lo32_getLsbD]
  by_cases h32 : i < 32
  · simp [h32, hi, show i < k by omega]
  · by_cases hik : i < k
    · simp [h32, hi, hik, show i - 32 < k - 32 by omega]
    · simp [h32, hi, hik, show ¬(i - 32 < k - 32) by omega, show i - 32 < 32 by omega,
        show i - k < 32 by omega, show i - 32 - (k - 32) = i - k by omega]

/-- Left shift by 1 and ORing bit `b < 2` into bit 0 across 32-bit limbs matches 64-bit shift-OR. -/
public theorem pair64_shl1_or (a : BitVec 64) {b : Nat} (hb : b < 2) :
    pair64 ((lo32 a <<< 1) ||| BitVec.ofNat 32 b) ((hi32 a <<< 1) ||| (lo32 a >>> 31)) =
      (a <<< 1) ||| BitVec.ofNat 64 b := by
  have hshl := pair64_shl_lt32 a (k := 1) (by omega) (by omega)
  have hbPair : pair64 (BitVec.ofNat 32 b) 0#32 = BitVec.ofNat 64 b := by
    apply BitVec.eq_of_toNat_eq
    rw [pair64_toNat]
    simp [Nat.mod_eq_of_lt (show b < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show b < 2 ^ 64 by omega)]
  rw [← pair64_or (a <<< 1) (BitVec.ofNat 64 b), ← hshl, ← hbPair, lo32_pair64, hi32_pair64,
    lo32_pair64, hi32_pair64, BitVec.or_zero]

/-- Shifting the high 32-bit limb right by 31 extracts bit 63 of a 64-bit word. -/
public theorem hi32_shr31 (a : BitVec 64) : hi32 a >>> 31 = BitVec.ofNat 32 (a.toNat / 2 ^ 63) := by
  apply BitVec.eq_of_toNat_eq
  have ha := a.isLt
  rw [BitVec.toNat_ushiftRight, hi32_toNat, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
  omega

/-- Any bit at index `≥ 64` of a 64-bit word is `false`. -/
private theorem getLsbD_ge64 (a : BitVec 64) {i : Nat} (hi : 64 ≤ i) : a.getLsbD i = false := by
  simp [BitVec.getLsbD,
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le a.isLt (Nat.pow_le_pow_right (by omega) hi))]

/-- Logical right shift by `0 < k < 32` across 32-bit limbs matches 64-bit logical right shift. -/
public theorem pair64_ushr_lt32 (a : BitVec 64) {k : Nat} (hk0 : 0 < k) (hk : k < 32) :
    pair64 ((lo32 a >>> k) ||| (hi32 a <<< (32 - k))) (hi32 a >>> k) = a >>> k := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [pair64, BitVec.getLsbD_append, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ushiftRight, lo32_getLsbD, hi32_getLsbD]
  by_cases h32 : i < 32
  · by_cases hik : i < 32 - k
    · simp [h32, hik, show k + i < 32 by omega]
    · simp [h32, hik, show ¬(k + i < 32) by omega, show i - (32 - k) < 32 by omega,
        show 32 + (i - (32 - k)) = k + i by omega]
  · by_cases hik : k + (i - 32) < 32
    · simp [h32, hik, show 32 + (k + (i - 32)) = k + i by omega]
    · simp [h32, hik, getLsbD_ge64 a (i := k + i) (by omega)]

/-- Logical right shift by `32 ≤ k < 64` across 32-bit limbs matches 64-bit logical right shift. -/
public theorem pair64_ushr_ge32 (a : BitVec 64) {k : Nat} (hk : 32 ≤ k ∧ k < 64) :
    pair64 (hi32 a >>> (k - 32)) 0#32 = a >>> k := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [pair64, BitVec.getLsbD_append, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_zero,
    hi32_getLsbD]
  by_cases h32 : i < 32
  · by_cases hik : k + i < 64
    · simp [h32, show k - 32 + i < 32 by omega, show 32 + (k - 32 + i) = k + i by omega]
    · simp [h32, show ¬(k - 32 + i < 32) by omega, getLsbD_ge64 a (i := k + i) (by omega)]
  · simp [h32, getLsbD_ge64 a (i := k + i) (by omega)]

/-- The sign bit of the high 32-bit limb equals the sign bit of the full 64-bit word. -/
private theorem hi32_msb (a : BitVec 64) : (hi32 a).msb = a.msb := by
  simp only [BitVec.msb, BitVec.getMsbD, hi32_getLsbD]
  rfl

/-- Arithmetic right shift by `0 < k < 32` across 32-bit limbs matches 64-bit arithmetic shift. -/
public theorem pair64_sshr_lt32 (a : BitVec 64) {k : Nat} (hk0 : 0 < k) (hk : k < 32) :
    pair64 ((lo32 a >>> k) ||| (hi32 a <<< (32 - k))) ((hi32 a).sshiftRight k) =
      a.sshiftRight k := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [pair64, BitVec.getLsbD_append, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_sshiftRight, lo32_getLsbD, hi32_getLsbD, hi32_msb]
  by_cases h32 : i < 32
  · by_cases hik : i < 32 - k
    · simp [h32, hik, show k + i < 32 by omega, show k + i < 64 by omega, show ¬(64 ≤ i) by omega]
    · simp [h32, hik, show ¬(k + i < 32) by omega, show k + i < 64 by omega,
        show ¬(64 ≤ i) by omega, show i - (32 - k) < 32 by omega,
        show 32 + (i - (32 - k)) = k + i by omega]
  · by_cases hik : k + (i - 32) < 32
    · simp [h32, hik, show ¬(32 ≤ i - 32) by omega, show ¬(64 ≤ i) by omega,
        show k + i < 64 by omega, show 32 + (k + (i - 32)) = k + i by omega]
    · simp [h32, hik, show ¬(32 ≤ i - 32) by omega, show ¬(64 ≤ i) by omega,
        show ¬(k + i < 64) by omega]

/-- Arithmetic right shift by `32 ≤ k < 64` across 32-bit limbs matches 64-bit arithmetic shift. -/
public theorem pair64_sshr_ge32 (a : BitVec 64) {k : Nat} (hk : 32 ≤ k ∧ k < 64) :
    pair64 ((hi32 a).sshiftRight (k - 32)) ((hi32 a).sshiftRight 31) = a.sshiftRight k := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [pair64, BitVec.getLsbD_append, BitVec.getLsbD_sshiftRight, hi32_getLsbD, hi32_msb]
  by_cases h32 : i < 32
  · by_cases hik : k - 32 + i < 32
    · simp [h32, hik, show ¬(32 ≤ i) by omega, show ¬(64 ≤ i) by omega, show k + i < 64 by omega,
        show 32 + (k - 32 + i) = k + i by omega]
    · simp [h32, hik, show ¬(32 ≤ i) by omega, show ¬(64 ≤ i) by omega, show ¬(k + i < 64) by omega]
  · by_cases hi32 : i = 32
    · subst hi32
      simp only [show ¬(32 < 32) by omega, ↓reduceIte, Nat.sub_self, show 31 + 0 < 32 by omega,
        show ¬(32 ≤ 0) by omega, show ¬(64 ≤ 32) by omega, decide_false, Bool.not_false,
        Bool.true_and, show ¬(k + 32 < 64) by omega]
      simp [BitVec.msb, BitVec.getMsbD]
    · simp [h32, show ¬(32 ≤ i - 32) by omega, show ¬(64 ≤ i) by omega,
        show ¬(31 + (i - 32) < 32) by omega, show ¬(k + i < 64) by omega]

/-! ## Comparison homomorphisms -/

/-- `lo32` of a 64-bit `0`/`1` boolean word equals the corresponding 32-bit `0`/`1` word. -/
private theorem lo32_bool64 (p : Prop) [Decidable p] :
    lo32 (if p then (1 : BitVec 64) else 0) = if p then (1 : BitVec 32) else 0 := by split <;> rfl

/-- Two 64-bit words are equal iff their low and high 32-bit limbs are equal. -/
private theorem eq_iff_limbs (a b : BitVec 64) : a = b ↔ lo32 a = lo32 b ∧ hi32 a = hi32 b :=
  ⟨fun h => by
    subst h
    exact ⟨rfl, rfl⟩, fun ⟨hlo, hhi⟩ => by rw [← pair64_lo_hi a, ← pair64_lo_hi b, hlo, hhi]⟩

/-- Bitwise lexicographic combination of `0`/`1` flags matches the disjunction `p ∨ (q ∧ r)`. -/
private theorem bool32_lex {p q r s : Prop} [Decidable p] [Decidable q] [Decidable r] [Decidable s]
    (h : s ↔ p ∨ (q ∧ r)) :
    ((if p then (1 : BitVec 32) else 0) |||
        ((if q then (1 : BitVec 32) else 0) &&& (if r then (1 : BitVec 32) else 0))) =
      if s then (1 : BitVec 32) else 0 := by
  by_cases hp : p <;> by_cases hq : q <;> by_cases hr : r <;> simp [h, hp, hq, hr]

/-- Equality of 64-bit words decomposes into equality of both 32-bit limbs. -/
public theorem pair64_cmp_eq (a b : BitVec 64) :
    (Flat.BinOp.eq.eval (lo32 a) (lo32 b) &&& Flat.BinOp.eq.eval (hi32 a) (hi32 b)) =
      lo32 (Flat.BinOp.eq.eval a b) := by
  simp only [Flat.BinOp.eval, lo32_bool64, eq_iff_limbs a b]
  by_cases h1 : lo32 a = lo32 b <;> by_cases h2 : hi32 a = hi32 b <;> simp [h1, h2]

/-- Inequality of 64-bit words decomposes into inequality of either 32-bit limb. -/
public theorem pair64_cmp_ne (a b : BitVec 64) :
    (Flat.BinOp.ne.eval (lo32 a) (lo32 b) ||| Flat.BinOp.ne.eval (hi32 a) (hi32 b)) =
      lo32 (Flat.BinOp.ne.eval a b) := by
  simp only [Flat.BinOp.eval, eq_iff_limbs a b]
  by_cases h1 : lo32 a = lo32 b <;> by_cases h2 : hi32 a = hi32 b <;> simp [h1, h2] <;> rfl

/-- Unsigned `<` on 64-bit words decomposes lexicographically into high and low 32-bit limbs. -/
public theorem pair64_cmp_ult (a b : BitVec 64) :
    (Flat.BinOp.ult.eval (hi32 a) (hi32 b) |||
        (Flat.BinOp.eq.eval (hi32 a) (hi32 b) &&& Flat.BinOp.ult.eval (lo32 a) (lo32 b))) =
      lo32 (Flat.BinOp.ult.eval a b) := by
  simp only [Flat.BinOp.eval, lo32_bool64, hi32_toNat, lo32_toNat]
  exact
    bool32_lex
      (by
        rw [BitVec.toNat_eq, hi32_toNat, hi32_toNat]
        omega)

/-- Unsigned `≤` on 64-bit words decomposes lexicographically into high and low 32-bit limbs. -/
public theorem pair64_cmp_ule (a b : BitVec 64) :
    (Flat.BinOp.ult.eval (hi32 a) (hi32 b) |||
        (Flat.BinOp.eq.eval (hi32 a) (hi32 b) &&& Flat.BinOp.ule.eval (lo32 a) (lo32 b))) =
      lo32 (Flat.BinOp.ule.eval a b) := by
  simp only [Flat.BinOp.eval, lo32_bool64, hi32_toNat, lo32_toNat]
  exact
    bool32_lex
      (by
        rw [BitVec.toNat_eq, hi32_toNat, hi32_toNat]
        omega)

/-- Lexicographic underflow flag vanishes exactly when `b.toNat ≤ a.toNat`. -/
public theorem sub_underflow_iff (a b : BitVec 64) :
    (Flat.BinOp.ult.eval (hi32 a) (hi32 b) |||
          (Flat.BinOp.eq.eval (hi32 a) (hi32 b) &&& borrow32 (lo32 a) (lo32 b))) =
        0#32 ↔
      b.toNat ≤ a.toNat := by
  rw [borrow32, pair64_cmp_ult, Flat.BinOp.eval, lo32_bool64]
  split <;> simp <;> omega

/-- Signed integer value of a 64-bit word expressed through its signed high limb and unsigned low
limb. -/
private theorem toInt_eq_hi_lo (a : BitVec 64) :
    a.toInt = (hi32 a).toInt * 2 ^ 32 + (lo32 a).toNat := by
  have ha := a.isLt
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond, hi32_toNat, lo32_toNat]
  split <;> split <;> omega

/-- Signed `<` on 64-bit words decomposes into signed high-limb and unsigned low-limb comparisons. -/
public theorem pair64_cmp_slt (a b : BitVec 64) :
    (Flat.BinOp.slt.eval (hi32 a) (hi32 b) |||
        (Flat.BinOp.eq.eval (hi32 a) (hi32 b) &&& Flat.BinOp.ult.eval (lo32 a) (lo32 b))) =
      lo32 (Flat.BinOp.slt.eval a b) := by
  have ha := toInt_eq_hi_lo a
  have hb := toInt_eq_hi_lo b
  have hloA := (lo32 a).isLt
  have hloB := (lo32 b).isLt
  simp only [Flat.BinOp.eval, lo32_bool64, BitVec.slt_iff_toInt_lt]
  exact
    bool32_lex
      (by
        rw [show (hi32 a = hi32 b) ↔ (hi32 a).toInt = (hi32 b).toInt from
            ⟨congrArg BitVec.toInt, BitVec.eq_of_toInt_eq⟩]
        omega)

/-- Signed `≤` on 64-bit words decomposes into signed high-limb and unsigned low-limb comparisons. -/
public theorem pair64_cmp_sle (a b : BitVec 64) :
    (Flat.BinOp.slt.eval (hi32 a) (hi32 b) |||
        (Flat.BinOp.eq.eval (hi32 a) (hi32 b) &&& Flat.BinOp.ule.eval (lo32 a) (lo32 b))) =
      lo32 (Flat.BinOp.sle.eval a b) := by
  have ha := toInt_eq_hi_lo a
  have hb := toInt_eq_hi_lo b
  have hloA := (lo32 a).isLt
  have hloB := (lo32 b).isLt
  simp only [Flat.BinOp.eval, lo32_bool64, BitVec.slt_iff_toInt_lt, BitVec.sle_iff_toInt_le]
  exact
    bool32_lex
      (by
        rw [show (hi32 a = hi32 b) ↔ (hi32 a).toInt = (hi32 b).toInt from
            ⟨congrArg BitVec.toInt, BitVec.eq_of_toInt_eq⟩]
        omega)

/-! ## Shared 4-limb 128-bit multiplication -/

/-- Exact 4-limb schoolbook decomposition of a 128-bit product into four 32-bit words. This is
data. -/
public structure Mul128Limbs where
  /-- low 32 bits of the 128-bit product -/
  limb0 : BitVec 32
  /-- bits 32..63 of the 128-bit product -/
  limb1 : BitVec 32
  /-- bits 64..95 of the 128-bit product -/
  limb2 : BitVec 32
  /-- bits 96..127 of the 128-bit product -/
  limb3 : BitVec 32

/-- Computes the four 32-bit limbs of `a * b` using the exact 32-bit carry chain emitted by
`binWideCode` and `lowerChecked`. -/
@[expose]
public def mul128Limbs (a b : BitVec 64) : Mul128Limbs :=
  let p00l := lo32 a * lo32 b
  let p00h := Flat.BinOp.mulhu.eval (lo32 a) (lo32 b)
  let p01l := lo32 a * hi32 b
  let p01h := Flat.BinOp.mulhu.eval (lo32 a) (hi32 b)
  let p10l := hi32 a * lo32 b
  let p10h := Flat.BinOp.mulhu.eval (hi32 a) (lo32 b)
  let p11l := hi32 a * hi32 b
  let p11h := Flat.BinOp.mulhu.eval (hi32 a) (hi32 b)
  let s1 := p00h + p01l
  let s2 := s1 + p10l
  let cmid := carry32 p00h p01l + carry32 s1 p10l
  let t1 := p01h + p10h
  let t2 := t1 + p11l
  let rlo := t2 + cmid
  let chi := carry32 p01h p10h + carry32 t1 p11l + carry32 t2 cmid
  ⟨p00l, s2, rlo, p11h + chi⟩

/-- Numeric value of `Flat.BinOp.mulhu.eval x y` on 32-bit words is `x.toNat * y.toNat / 2 ^ 32`. -/
private theorem mulhu32_toNat (x y : BitVec 32) :
    (Flat.BinOp.mulhu.eval x y).toNat = x.toNat * y.toNat / 2 ^ 32 := by
  have hlt : x.toNat * y.toNat / 2 ^ 32 < 2 ^ 32 :=
    Nat.div_lt_of_lt_mul (Nat.mul_lt_mul'' x.isLt y.isLt)
  simp [Flat.BinOp.eval, Nat.mod_eq_of_lt hlt]

/-- Numeric product of two 32-bit words splits into `mulhu` and `mul`. -/
private theorem mul32_split (x y : BitVec 32) :
    x.toNat * y.toNat = 2 ^ 32 * (Flat.BinOp.mulhu.eval x y).toNat + (x * y).toNat := by
  rw [mulhu32_toNat, BitVec.toNat_mul]
  omega

/-- Numeric sum of three 32-bit words decomposes into a 32-bit word plus a carry of at most 2. -/
private theorem add3_bv32_toNat (x y z : BitVec 32) :
    x.toNat + y.toNat + z.toNat =
        2 ^ 32 * (carry32 x y + carry32 (x + y) z).toNat + (x + y + z).toNat ∧
      (carry32 x y + carry32 (x + y) z).toNat ≤ 2 := by
  have hx := x.isLt
  have hy := y.isLt
  have hz := z.isLt
  have hc1 := carry32_toNat x y
  have hc2 := carry32_toNat (x + y) z
  simp only [BitVec.toNat_add] at hc2 ⊢
  omega

/-- Numeric sum of four 32-bit words whose fourth addend is at most 2 decomposes into a 32-bit word
plus a carry of at most 3. -/
private theorem add4_bv32_toNat (x y z w : BitVec 32) (hw : w.toNat ≤ 2) :
    x.toNat + y.toNat + z.toNat + w.toNat =
        2 ^ 32 * (carry32 x y + carry32 (x + y) z + carry32 (x + y + z) w).toNat +
          (x + y + z + w).toNat ∧
      (carry32 x y + carry32 (x + y) z + carry32 (x + y + z) w).toNat ≤ 3 := by
  have h3 := add3_bv32_toNat x y z
  have hxyz := (x + y + z).isLt
  have hc3 := carry32_toNat (x + y + z) w
  simp only [BitVec.toNat_add] at h3 hc3 ⊢
  omega

/-- Expands `a.toNat * b.toNat` into the four 32-bit limb products. -/
private theorem mul_nat_4limb (a b : BitVec 64) :
    a.toNat * b.toNat =
      (lo32 a).toNat * (lo32 b).toNat +
        2 ^ 32 * ((lo32 a).toNat * (hi32 b).toNat + (hi32 a).toNat * (lo32 b).toNat) +
        2 ^ 64 * ((hi32 a).toNat * (hi32 b).toNat) := by
  have haEq : a.toNat = (lo32 a).toNat + 2 ^ 32 * (hi32 a).toNat := by
    rw [lo32_toNat, hi32_toNat]
    omega
  have hbEq : b.toNat = (lo32 b).toNat + 2 ^ 32 * (hi32 b).toNat := by
    rw [lo32_toNat, hi32_toNat]
    omega
  have h64 : 2 ^ 32 * 2 ^ 32 = 2 ^ 64 := by decide
  have h1 :
    (2 ^ 32 * (hi32 a).toNat) * (lo32 b).toNat = 2 ^ 32 * ((hi32 a).toNat * (lo32 b).toNat) :=
    Nat.mul_assoc ..
  have h2 :
    (lo32 a).toNat * (2 ^ 32 * (hi32 b).toNat) = 2 ^ 32 * ((lo32 a).toNat * (hi32 b).toNat) :=
    Nat.mul_left_comm ..
  have h3 :
    (2 ^ 32 * (hi32 a).toNat) * (2 ^ 32 * (hi32 b).toNat) =
      2 ^ 64 * ((hi32 a).toNat * (hi32 b).toNat) := by
    calc
      (2 ^ 32 * (hi32 a).toNat) * (2 ^ 32 * (hi32 b).toNat) =
          (2 ^ 32 * 2 ^ 32) * ((hi32 a).toNat * (hi32 b).toNat) :=
        by ac_rfl
      _ = 2 ^ 64 * ((hi32 a).toNat * (hi32 b).toNat) := by rw [h64]
  rw [haEq, hbEq]
  simp only [Nat.add_mul, Nat.mul_add, h1, h2, h3]
  omega

/-- Numeric value of `hi ++ lo` in 128 bits. -/
private theorem pair128_toNat (lo hi : BitVec 64) :
    (hi ++ lo).toNat = hi.toNat * 2 ^ 64 + lo.toNat := by
  rw [BitVec.toNat_append, shiftLeft_or_eq_add lo.isLt]

/-- Numeric value of `a.zeroExtend 128 * b.zeroExtend 128` equals `a.toNat * b.toNat`. -/
private theorem mul128_toNat (a b : BitVec 64) :
    (a.zeroExtend 128 * b.zeroExtend 128).toNat = a.toNat * b.toNat := by
  have hab128 : a.toNat * b.toNat < 2 ^ 128 :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul'' a.isLt b.isLt) (by decide)
  rw [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (Nat.lt_trans a.isLt (by decide)),
    Nat.mod_eq_of_lt (Nat.lt_trans b.isLt (by decide)), Nat.mod_eq_of_lt hab128]

/-- Unwrapped 4-limb natural sum of `a.toNat * b.toNat` and the non-wrapping bound on the top limb. -/
private theorem mul128_nat_sum (a b : BitVec 64) :
    let m := mul128Limbs a b
    let p00h := Flat.BinOp.mulhu.eval (lo32 a) (lo32 b)
    let p01l := lo32 a * hi32 b
    let p01h := Flat.BinOp.mulhu.eval (lo32 a) (hi32 b)
    let p10l := hi32 a * lo32 b
    let p10h := Flat.BinOp.mulhu.eval (hi32 a) (lo32 b)
    let p11l := hi32 a * hi32 b
    let p11h := Flat.BinOp.mulhu.eval (hi32 a) (hi32 b)
    let cmid := carry32 p00h p01l + carry32 (p00h + p01l) p10l
    let chi := carry32 p01h p10h + carry32 (p01h + p10h) p11l + carry32 (p01h + p10h + p11l) cmid
    a.toNat * b.toNat =
        m.limb0.toNat + 2 ^ 32 * m.limb1.toNat + 2 ^ 64 * m.limb2.toNat +
          2 ^ 96 * (p11h.toNat + chi.toNat) ∧
      p11h.toNat + chi.toNat < 2 ^ 32 := by
  dsimp only [mul128Limbs]
  let p00h := Flat.BinOp.mulhu.eval (lo32 a) (lo32 b)
  let p01l := lo32 a * hi32 b
  let p01h := Flat.BinOp.mulhu.eval (lo32 a) (hi32 b)
  let p10l := hi32 a * lo32 b
  let p10h := Flat.BinOp.mulhu.eval (hi32 a) (lo32 b)
  let p11l := hi32 a * hi32 b
  let p11h := Flat.BinOp.mulhu.eval (hi32 a) (hi32 b)
  have hMid := add3_bv32_toNat p00h p01l p10l
  have hHi := add4_bv32_toNat p01h p10h p11l (carry32 p00h p01l + carry32 (p00h + p01l) p10l) hMid.2
  have hProd :
    a.toNat * b.toNat =
      (lo32 a * lo32 b).toNat + 2 ^ 32 * (p00h + p01l + p10l).toNat +
        2 ^ 64 * (p01h + p10h + p11l + (carry32 p00h p01l + carry32 (p00h + p01l) p10l)).toNat +
        2 ^ 96 *
          (p11h.toNat +
            (carry32 p01h p10h + carry32 (p01h + p10h) p11l +
                carry32 (p01h + p10h + p11l)
                  (carry32 p00h p01l + carry32 (p00h + p01l) p10l)).toNat) := by
    rw [mul_nat_4limb, mul32_split (lo32 a), mul32_split (lo32 a), mul32_split (hi32 a),
      mul32_split (hi32 a)]
    dsimp only [p00h, p01l, p01h, p10l, p10h, p11l, p11h] at hMid hHi ⊢
    omega
  have hab128 : a.toNat * b.toNat < 2 ^ 128 :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul'' a.isLt b.isLt) (by decide)
  exact
    ⟨hProd, by
      dsimp only [p00h, p01l, p01h, p10l, p10h, p11l, p11h] at hProd
      omega⟩

/-- Schoolbook 4-limb multiplication identity in `BitVec 128`. -/
private theorem pair128_mul (a b : BitVec 64) :
    let m := mul128Limbs a b
    pair64 m.limb2 m.limb3 ++ pair64 m.limb0 m.limb1 = a.zeroExtend 128 * b.zeroExtend 128 := by
  have hSum := mul128_nat_sum a b
  dsimp only [mul128Limbs] at hSum ⊢
  apply BitVec.eq_of_toNat_eq
  rw [pair128_toNat, pair64_toNat, pair64_toNat, mul128_toNat, BitVec.toNat_add,
    Nat.mod_eq_of_lt hSum.2, hSum.1]
  omega

/-- Low 64 bits of 4-limb multiplication match `a * b`. -/
public theorem pair64_mul (a b : BitVec 64) :
    pair64 (lo32 a * lo32 b)
        (Flat.BinOp.mulhu.eval (lo32 a) (lo32 b) + lo32 a * hi32 b + hi32 a * lo32 b) =
      a * b := by
  have hToNat := congrArg BitVec.toNat (pair128_mul a b)
  rw [pair128_toNat, mul128_toNat] at hToNat
  dsimp only [mul128Limbs] at hToNat
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, ← hToNat]
  have hLoLt :=
    (pair64 (lo32 a * lo32 b)
        (Flat.BinOp.mulhu.eval (lo32 a) (lo32 b) + lo32 a * hi32 b + hi32 a * lo32 b)).isLt
  omega

/-- High 64 bits of 4-limb multiplication match `Flat.BinOp.mulhu.eval a b`. -/
public theorem pair64_mulHi (a b : BitVec 64) :
    pair64 (mul128Limbs a b).limb2 (mul128Limbs a b).limb3 = Flat.BinOp.mulhu.eval a b := by
  have hToNat := congrArg BitVec.toNat (pair128_mul a b)
  rw [pair128_toNat, mul128_toNat] at hToNat
  have hLoLt := (pair64 (mul128Limbs a b).limb0 (mul128Limbs a b).limb1).isLt
  have hhiLt : a.toNat * b.toNat / 2 ^ 64 < 2 ^ 64 :=
    Nat.div_lt_of_lt_mul (Nat.mul_lt_mul'' a.isLt b.isLt)
  apply BitVec.eq_of_toNat_eq
  rw [Flat.BinOp.eval, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hhiLt]
  omega

/-- Both 32-bit halves of `x * y` vanish iff `x = 0` or `y = 0`. -/
private theorem mul_hi_limbs_zero_iff (x y : BitVec 32) :
    (x = 0#32 ∨ y = 0#32) ↔ (Flat.BinOp.mulhu.eval x y).toNat = 0 ∧ (x * y).toNat = 0 := by
  rw [mulhu32_toNat, BitVec.toNat_mul]
  constructor
  · rintro (rfl | rfl) <;> simp
  · rintro ⟨hdiv, hmod⟩
    rcases Nat.mul_eq_zero.1 (by omega : x.toNat * y.toNat = 0) with h | h
    · exact .inl (BitVec.eq_of_toNat_eq (by simpa using h))
    · exact .inr (BitVec.eq_of_toNat_eq (by simpa using h))

/-- Combined 5-flag multiplication overflow mask vanishes exactly when `a * b < 2 ^ 64`. -/
public theorem mul_overflow_iff (a b : BitVec 64) :
    let p00h := Flat.BinOp.mulhu.eval (lo32 a) (lo32 b)
    let p01l := lo32 a * hi32 b
    let p01h := Flat.BinOp.mulhu.eval (lo32 a) (hi32 b)
    let p10l := hi32 a * lo32 b
    let p10h := Flat.BinOp.mulhu.eval (hi32 a) (lo32 b)
    let bothHi := Flat.BinOp.ne.eval (hi32 a) 0#32 &&& Flat.BinOp.ne.eval (hi32 b) 0#32
    (bothHi ||| Flat.BinOp.ne.eval p01h 0#32 ||| Flat.BinOp.ne.eval p10h 0#32 |||
          carry32 p00h p01l |||
          carry32 (p00h + p01l) p10l) =
        0#32 ↔
      a.toNat * b.toNat < 2 ^ 64 := by
  dsimp only
  have hSum := mul128_nat_sum a b
  have h128 := congrArg BitVec.toNat (pair128_mul a b)
  rw [pair128_toNat, mul128_toNat] at h128
  have hLoLt := (pair64 (mul128Limbs a b).limb0 (mul128Limbs a b).limb1).isLt
  rw [show
      a.toNat * b.toNat < 2 ^ 64 ↔
        (pair64 (mul128Limbs a b).limb2 (mul128Limbs a b).limb3).toNat = 0
      by omega,
    pair64_toNat]
  have hNeZero : ∀ x : BitVec 32, Flat.BinOp.ne.eval x 0#32 = 0#32 ↔ x = 0#32 := fun x => by
    simp only [Flat.BinOp.eval]
    split <;> simp_all
  have hBothZero :
    (Flat.BinOp.ne.eval (hi32 a) 0#32 &&& Flat.BinOp.ne.eval (hi32 b) 0#32) = 0#32 ↔
      hi32 a = 0#32 ∨ hi32 b = 0#32 := by
    simp only [Flat.BinOp.eval]
    by_cases ha1 : hi32 a = 0#32 <;> by_cases hb1 : hi32 b = 0#32 <;> simp [ha1, hb1]
  simp only [bv32_or_eq_zero_iff, hBothZero, hNeZero]
  let p00h := Flat.BinOp.mulhu.eval (lo32 a) (lo32 b)
  let p01l := lo32 a * hi32 b
  let p01h := Flat.BinOp.mulhu.eval (lo32 a) (hi32 b)
  let p10l := hi32 a * lo32 b
  let p10h := Flat.BinOp.mulhu.eval (hi32 a) (lo32 b)
  have hMid := add3_bv32_toNat p00h p01l p10l
  have hHi :=
    add4_bv32_toNat p01h p10h (hi32 a * hi32 b) (carry32 p00h p01l + carry32 (p00h + p01l) p10l)
      hMid.2
  have hc1Le : (carry32 p00h p01l).toNat ≤ 1 := by
    rw [carry32_toNat]
    have := p00h.isLt
    have := p01l.isLt
    omega
  have hc2Le : (carry32 (p00h + p01l) p10l).toNat ≤ 1 := by
    rw [carry32_toNat]
    have := (p00h + p01l).isLt
    have := p10l.isLt
    omega
  dsimp only [mul128Limbs, p00h, p01l, p01h, p10l, p10h] at hSum hMid hHi hc1Le hc2Le ⊢
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt hSum.2, mul_hi_limbs_zero_iff]
  simp only [BitVec.toNat_eq, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.zero_mod] at hHi ⊢
  omega

/-! ## Core-to-`BitVec 64` bridge -/

/-- `Core.BinOp.apply` on 64-bit scalars is independent of whether the target word width is 32 or
64 bits. -/
private theorem binApply_w32_eq_w64 {op : Core.BinOp} {ty : Scalar} {a b : Nat}
    (hty : ty = .u64 ∨ ty = .i64) :
    Core.BinOp.apply .w32 op ty a b = Core.BinOp.apply .w64 op ty a b := by
  rcases hty with rfl | rfl <;> cases op <;>
    simp [Core.BinOp.apply, Core.BinOp.applyNat, Core.BinOp.applySigned, Scalar.signed, Scalar.size,
      Scalar.toInt, Scalar.ofInt, Scalar.fits, Scalar.minInt, Scalar.maxInt, Scalar.hasArith,
      Scalar.hasWrap, Scalar.hasBits, Scalar.shiftBits, Core.BinOp.isSigned] <;>
    rfl

/-- Every successful `Scalar.result` on a `Nat` bound produces a value below `2 ^ 64`. -/
private theorem valNumber_of_result {ty : Scalar} {ok : Bool} {n : Nat} {v : Val}
    (h : ty.result ok n = some v) (hn : ok = true → n < 2 ^ 64) : valNumber v < 2 ^ 64 := by
  unfold Scalar.result at h
  cases ok
  · simp at h
  · simp only [↓reduceIte, Option.some.injEq] at h
    rw [← h]
    exact hn rfl

/-- Every successful unsigned 64-bit `Core.BinOp.apply` on `.w32` yields a value below `2 ^ 64`. -/
private theorem binApply_w32_valLt_u64 {bin : ScalarBinCase} (hty : bin.ty = .u64)
    (bounds : bin.lhs < 2 ^ 64 ∧ bin.rhs < 2 ^ 64)
    (h : bin.op.apply .w32 bin.ty bin.lhs bin.rhs = some bin.result) :
    valNumber bin.result < 2 ^ 64 := by
  rw [hty] at h
  cases hOp : bin.op <;>
    simp only [hOp, Core.BinOp.apply, Core.BinOp.applyNat, Scalar.signed, Core.BinOp.isSigned,
      Scalar.hasArith, Scalar.hasWrap, Scalar.hasBits, Scalar.shiftBits, Scalar.size,
      Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte] at h
  case add | mul => exact valNumber_of_result h fun hc => of_decide_eq_true hc
  case sub => exact valNumber_of_result h fun _ => by omega
  case div => exact valNumber_of_result h fun _ => Nat.lt_of_le_of_lt (Nat.div_le_self _ _) bounds.1
  case mod => exact valNumber_of_result h fun _ => Nat.lt_of_le_of_lt (Nat.mod_le _ _) bounds.1
  case addW | subW | mulW | shl => exact valNumber_of_result h fun _ => Nat.mod_lt _ (by decide)
  case mulHi =>
    exact valNumber_of_result h fun _ => Nat.div_lt_of_lt_mul (Nat.mul_lt_mul'' bounds.1 bounds.2)
  case band => exact valNumber_of_result h fun _ => Nat.and_lt_two_pow _ bounds.2
  case bor => exact valNumber_of_result h fun _ => Nat.or_lt_two_pow bounds.1 bounds.2
  case bxor => exact valNumber_of_result h fun _ => Nat.xor_lt_two_pow bounds.1 bounds.2
  case shr =>
    exact
      valNumber_of_result h fun _ => by
        rw [Nat.shiftRight_eq_div_pow]
        exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) bounds.1
  case eq | ne | lt | le =>
    rw [← Option.some.inj h]
    simp only [valNumber]
    split <;> omega

/-- Every successful signed 64-bit `Core.BinOp.apply` on `.w32` yields a value below `2 ^ 64`. -/
private theorem binApply_w32_valLt_i64 {bin : ScalarBinCase} (hty : bin.ty = .i64)
    (bounds : bin.lhs < 2 ^ 64 ∧ bin.rhs < 2 ^ 64)
    (h : bin.op.apply .w32 bin.ty bin.lhs bin.rhs = some bin.result) :
    valNumber bin.result < 2 ^ 64 := by
  rw [hty] at h
  cases hOp : bin.op <;>
    simp only [hOp, Core.BinOp.apply, Core.BinOp.applyNat, Core.BinOp.applySigned, Scalar.signed,
      Core.BinOp.isSigned, Scalar.hasWrap, Scalar.hasBits, Scalar.shiftBits, Scalar.size,
      Scalar.ofInt, Bool.and_self, Bool.and_false, Bool.true_and, Bool.false_eq_true,
      ↓reduceIte] at h
  case add | sub | mul | div | mod | shr => exact valNumber_of_result h fun _ => by omega
  case addW | subW | mulW | shl => exact valNumber_of_result h fun _ => Nat.mod_lt _ (by decide)
  case mulHi => exact valNumber_of_result h fun hc => by cases hc
  case band => exact valNumber_of_result h fun _ => Nat.and_lt_two_pow _ bounds.2
  case bor => exact valNumber_of_result h fun _ => Nat.or_lt_two_pow bounds.1 bounds.2
  case bxor => exact valNumber_of_result h fun _ => Nat.xor_lt_two_pow bounds.1 bounds.2
  case eq | ne | lt | le =>
    rw [← Option.some.inj h]
    simp only [valNumber]
    split <;> omega

/-- Evaluates `Lower.binWord .w64` for `u64` and `i64` to the underlying 64-bit Flat operator by
comparing `exec_binCode` with direct execution of `binCode` on a witness run. -/
private theorem binWord_w64_wide {op : Core.BinOp} {ty : Scalar} (hty : ty = .u64 ∨ ty = .i64)
    (a b : BitVec 64) : binWord .w64 op ty a b = (binOpOf .w64 op ty).1.eval a b := by
  let run : FlatRun .w64 :=
    { ctx := ⟨fun _sym _world _args _mem => none, fun _w _c => ⟨0, []⟩, ⟨fun _n _a => default⟩⟩
      fuel := 0
      state := ⟨⟨fun _ => 0#64, 0⟩, ⟨fun _ => 0, []⟩, [], 0⟩ }
  have hExec := exec_binCode run ⟨op, ty, 0, .imm a.toNat, .imm b.toNat⟩
  have hNoMask : (binOpOf .w64 op ty).2 = none := by rcases hty with rfl | rfl <;> cases op <;> rfl
  rcases hOp : binOpOf .w64 op ty with ⟨fop, mask⟩
  rw [hOp] at hNoMask
  subst hNoMask
  simp only [binCode, hOp, Flat.exec, Flat.execSimple, Flat.Operand.eval, BitVec.ofNat_toNat,
    Flat.Outcome.normal.injEq, Flat.State.mk.injEq, and_true] at hExec
  have hSlot := congrArg (fun fr => fr.slots 0) hExec
  simp only [Flat.Frame.set, ↓reduceIte] at hSlot
  exact hSlot.symm

/-- Bridges `Core.BinOp.apply .w32` on `u64` and `i64` directly to 64-bit Flat operator evaluation,
reusing `Lower.binWord_correct` on `.w64` so 32-bit wide simulation proofs never re-unfold Core
scalar semantics. -/
public theorem binApply_w32_wide {bin : ScalarBinCase} (hty : bin.ty = .u64 ∨ bin.ty = .i64)
    (bounds : bin.lhs < 2 ^ 64 ∧ bin.rhs < 2 ^ 64)
    (h : bin.op.apply .w32 bin.ty bin.lhs bin.rhs = some bin.result) :
    BitVec.ofNat 64 (valNumber bin.result) =
        (binOpOf .w64 bin.op bin.ty).1.eval (BitVec.ofNat 64 bin.lhs) (BitVec.ofNat 64 bin.rhs) ∧
      valNumber bin.result < 2 ^ 64 := by
  have h64 : bin.op.apply .w64 bin.ty bin.lhs bin.rhs = some bin.result := by
    rw [← binApply_w32_eq_w64 hty]
    exact h
  have hSmall : bin.ty.bytes .w64 ≤ Width.w64.bytes := by
    rcases hty with hTy | hTy <;> rw [hTy] <;> decide
  have hBounds : OperandBounds .w64 bin.ty bin := by
    rcases hty with hTy | hTy <;>
      exact ⟨by simpa [hTy, Scalar.size] using bounds.1, by simpa [hTy, Scalar.size] using bounds.2⟩
  have hWord := binWord_correct (width := .w64) bin hSmall hBounds h64
  have hNeI32 : bin.ty ≠ .i32 := by rcases hty with hTy | hTy <;> rw [hTy] <;> decide
  have hResNeI32 : binResult bin.op bin.ty ≠ .i32 := by
    cases bin.op <;> rcases hty with hTy | hTy <;> simp [hTy, binResult]
  rw [Scalar.word_of_ne .w64 hNeI32, Scalar.word_of_ne .w64 hNeI32,
    Scalar.word_of_ne .w64 hResNeI32] at hWord
  change
    binWord .w64 bin.op bin.ty (BitVec.ofNat 64 bin.lhs) (BitVec.ofNat 64 bin.rhs) =
      BitVec.ofNat 64 (valNumber bin.result) at hWord
  rw [binWord_w64_wide hty] at hWord
  refine ⟨hWord.symm, ?_⟩
  rcases hty with hTy | hTy
  · exact binApply_w32_valLt_u64 hTy bounds h
  · exact binApply_w32_valLt_i64 hTy bounds h

/-- The MSB of a 64-bit word is true iff its unsigned value is at least `2 ^ 63`. -/
private theorem bv64_msb_eq (x : BitVec 64) : x.msb = decide (¬(x.toNat < 2 ^ 63)) := by
  have hx := x.isLt
  rw [BitVec.msb_eq_toInt, BitVec.toInt_eq_toNat_cond]
  split <;> simp <;> omega

/-- Signed 64-bit `sdiv` expressed via unsigned division of two's-complement magnitudes and sign
restoration. -/
public theorem sdiv64_eq_abs (a b : BitVec 64) :
    let ax := if a.toNat < 2 ^ 63 then a else -a
    let bx := if b.toNat < 2 ^ 63 then b else -b
    a.sdiv b = if (a.toNat < 2 ^ 63) != (b.toNat < 2 ^ 63) then -(ax / bx) else ax / bx := by
  dsimp only
  simp only [BitVec.sdiv, bv64_msb_eq]
  by_cases ha : a.toNat < 2 ^ 63 <;> by_cases hb : b.toNat < 2 ^ 63 <;>
    simp [ha, hb, BitVec.udiv_eq]

/-- Signed 64-bit `srem` expressed via unsigned remainder of two's-complement magnitudes and dividend
sign restoration. -/
public theorem srem64_eq_abs (a b : BitVec 64) :
    let ax := if a.toNat < 2 ^ 63 then a else -a
    let bx := if b.toNat < 2 ^ 63 then b else -b
    a.srem b = if !(a.toNat < 2 ^ 63) then -(ax % bx) else ax % bx := by
  dsimp only
  simp only [BitVec.srem, bv64_msb_eq]
  by_cases ha : a.toNat < 2 ^ 63 <;> by_cases hb : b.toNat < 2 ^ 63 <;>
    simp [ha, hb, BitVec.umod_eq]

end Millipede.Lower.Sim

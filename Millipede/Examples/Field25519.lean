module

public import Millipede.Meta
public import Millipede.Examples.CtA
public import Millipede.Examples.Rfc7748

/-!
# The field of Curve25519

This module computes in the field of integers modulo `2^255 - 19`, over which X25519 of
`Examples/X25519.lean` works, in constant-time mode. A field element is ten limbs in 64-bit words,
alternately of 26 and 25 bits, so the limb `i` stands for its number times `2^⌈25.5 i⌉`, which
`feVal` reads. A product past `2^255` comes back times 19, since `2^255` is 19 modulo the prime,
so no product of 128 bits is needed.

A field element is reduced when its limbs are within their widths, except the second, which may
exceed 25 bits by a little, and loose when every limb is below `3 * 2^26`. A product of two loose
elements is reduced, its columns below `2^64`, and a sum or difference of two reduced elements
is loose, which is all the ladder needs. `feMul`, `feMulA24`, `feAdd`, `feSub` and `feCarry`
ensure these bounds and the number of their result modulo the prime. The inversion and the
conversions from and to bytes are tested, against OpenSSL and on RFC 7748's vectors, rather
than proved.
-/

set_option experimental.vcgen true
set_option mp.constantTime true

namespace Millipede.Examples.X25519

open Millipede Millipede.Examples.Ct
open Millipede.Examples.Rfc7748 (prime)

/-- A field element: ten limbs of 26 and 25 bits, each in a word, and secret. -/
public abbrev Fe := Arr (Secret UInt64) 10

/-! ## Numbers in limbs -/

/-- The number that ten limbs stand for, the limb `i` at bit `⌈25.5 i⌉`. -/
@[expose] public def val (l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 : Nat) : Nat :=
  l0 + 2 ^ 26 * l1 + 2 ^ 51 * l2 + 2 ^ 77 * l3 + 2 ^ 102 * l4 + 2 ^ 128 * l5 + 2 ^ 153 * l6 +
    2 ^ 179 * l7 + 2 ^ 204 * l8 + 2 ^ 230 * l9

/-- The number a field element stands for, which the prime may not yet reduce. -/
@[expose] public def feVal (v : Vector UInt64 10) : Nat :=
  val v[0].toNat v[1].toNat v[2].toNat v[3].toNat v[4].toNat v[5].toNat v[6].toNat v[7].toNat
    v[8].toNat v[9].toNat

/-- A reduced element: every limb within its width, except the second, which a carry may leave
a little above it. -/
@[expose] public def Reduced (v : Vector UInt64 10) : Prop :=
  v[0].toNat < 2 ^ 26 ∧ v[1].toNat < 2 ^ 25 + 2 ^ 17 ∧ v[2].toNat < 2 ^ 26 ∧ v[3].toNat < 2 ^ 25 ∧
    v[4].toNat < 2 ^ 26 ∧ v[5].toNat < 2 ^ 25 ∧ v[6].toNat < 2 ^ 26 ∧ v[7].toNat < 2 ^ 25 ∧
    v[8].toNat < 2 ^ 26 ∧ v[9].toNat < 2 ^ 25

/-- A loose element, a sum or difference of reduced ones: every limb below `3 * 2^26`. -/
@[expose] public def Loose (v : Vector UInt64 10) : Prop :=
  v[0].toNat < 3 * 2 ^ 26 ∧ v[1].toNat < 3 * 2 ^ 26 ∧ v[2].toNat < 3 * 2 ^ 26 ∧
    v[3].toNat < 3 * 2 ^ 26 ∧ v[4].toNat < 3 * 2 ^ 26 ∧ v[5].toNat < 3 * 2 ^ 26 ∧
    v[6].toNat < 3 * 2 ^ 26 ∧ v[7].toNat < 3 * 2 ^ 26 ∧ v[8].toNat < 3 * 2 ^ 26 ∧
    v[9].toNat < 3 * 2 ^ 26

/-- The limbs a carry takes: every one below `3 * 2^62`, so that no carry into it overflows. -/
@[expose] public def CarryIn (v : Vector UInt64 10) : Prop :=
  v[0].toNat < 3 * 2 ^ 62 ∧ v[1].toNat < 3 * 2 ^ 62 ∧ v[2].toNat < 3 * 2 ^ 62 ∧
    v[3].toNat < 3 * 2 ^ 62 ∧ v[4].toNat < 3 * 2 ^ 62 ∧ v[5].toNat < 3 * 2 ^ 62 ∧
    v[6].toNat < 3 * 2 ^ 62 ∧ v[7].toNat < 3 * 2 ^ 62 ∧ v[8].toNat < 3 * 2 ^ 62 ∧
    v[9].toNat < 3 * 2 ^ 62

/-- A reduced element is loose. -/
public theorem Reduced.loose {v : Vector UInt64 10} (h : Reduced v) : Loose v := by
  unfold Reduced Loose at *; omega

/-! ## Words -/

/-- A word masked to its low `k` bits, for the widths of the limbs, is its number modulo `2^k`. -/
public theorem toNat_mask26 (x : UInt64) : (x &&& 0x3ffffff).toNat = x.toNat % 2 ^ 26 := by
  rw [UInt64.toNat_and, show UInt64.toNat 0x3ffffff = 2 ^ 26 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

public theorem toNat_mask25 (x : UInt64) : (x &&& 0x1ffffff).toNat = x.toNat % 2 ^ 25 := by
  rw [UInt64.toNat_and, show UInt64.toNat 0x1ffffff = 2 ^ 25 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

/-- A word shifted right by `k` bits is its number divided by `2^k`. -/
public theorem toNat_shr26 (x : UInt64) : (x >>> 26).toNat = x.toNat / 2 ^ 26 := by
  simp [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]

public theorem toNat_shr25 (x : UInt64) : (x >>> 25).toNat = x.toNat / 2 ^ 25 := by
  simp [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]

/-- A product of bounded numbers is below the product of the bounds. -/
public theorem mul_lt_of {a b A B : Nat} (ha : a < A) (hb : b < B) : a * b < A * B :=
  Nat.mul_lt_mul_of_lt_of_le ha (Nat.le_of_lt hb) (by omega)

/-- A sum of ten products of words, whose number fits in a word, is computed exactly. -/
public theorem toNat_dot10 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 : UInt64)
    (h : x0.toNat * y0.toNat + x1.toNat * y1.toNat + x2.toNat * y2.toNat + x3.toNat * y3.toNat +
      x4.toNat * y4.toNat + x5.toNat * y5.toNat + x6.toNat * y6.toNat + x7.toNat * y7.toNat +
      x8.toNat * y8.toNat + x9.toNat * y9.toNat < 2 ^ 64) :
    (x0 * y0 + x1 * y1 + x2 * y2 + x3 * y3 + x4 * y4 + x5 * y5 + x6 * y6 + x7 * y7 + x8 * y8 +
      x9 * y9).toNat = x0.toNat * y0.toNat + x1.toNat * y1.toNat + x2.toNat * y2.toNat +
      x3.toNat * y3.toNat + x4.toNat * y4.toNat + x5.toNat * y5.toNat + x6.toNat * y6.toNat +
      x7.toNat * y7.toNat + x8.toNat * y8.toNat + x9.toNat * y9.toNat := by
  simp only [UInt64.toNat_add, UInt64.toNat_mul]; omega

/-! ## The product -/

/-- The product of two numbers in limbs, as `feMul` sums it in ten columns, with `19 g` for the
products past `2^255`, which is 19 modulo the prime, and `2 f` for the products of two odd limbs,
whose offsets sum to one more than their column's. The columns and the products past `2^255`
sum to the product. -/
public theorem limb_product (f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 : Nat) :
    (f0 * g0 + (f1 * 2) * (g9 * 19) + f2 * (g8 * 19) + (f3 * 2) * (g7 * 19) + f4 * (g6 * 19) +
      (f5 * 2) * (g5 * 19) + f6 * (g4 * 19) + (f7 * 2) * (g3 * 19) + f8 * (g2 * 19) +
      (f9 * 2) * (g1 * 19)) + 2 ^ 26 * (f0 * g1 + f1 * g0 + f2 * (g9 * 19) + f3 * (g8 * 19) +
      f4 * (g7 * 19) + f5 * (g6 * 19) + f6 * (g5 * 19) + f7 * (g4 * 19) + f8 * (g3 * 19) +
      f9 * (g2 * 19)) + 2 ^ 51 * (f0 * g2 + (f1 * 2) * g1 + f2 * g0 + (f3 * 2) * (g9 * 19) +
      f4 * (g8 * 19) + (f5 * 2) * (g7 * 19) + f6 * (g6 * 19) + (f7 * 2) * (g5 * 19) +
      f8 * (g4 * 19) + (f9 * 2) * (g3 * 19)) + 2 ^ 77 * (f0 * g3 + f1 * g2 + f2 * g1 + f3 * g0 +
      f4 * (g9 * 19) + f5 * (g8 * 19) + f6 * (g7 * 19) + f7 * (g6 * 19) + f8 * (g5 * 19) +
      f9 * (g4 * 19)) + 2 ^ 102 * (f0 * g4 + (f1 * 2) * g3 + f2 * g2 + (f3 * 2) * g1 + f4 * g0 +
      (f5 * 2) * (g9 * 19) + f6 * (g8 * 19) + (f7 * 2) * (g7 * 19) + f8 * (g6 * 19) +
      (f9 * 2) * (g5 * 19)) + 2 ^ 128 * (f0 * g5 + f1 * g4 + f2 * g3 + f3 * g2 + f4 * g1 +
      f5 * g0 + f6 * (g9 * 19) + f7 * (g8 * 19) + f8 * (g7 * 19) + f9 * (g6 * 19)) +
      2 ^ 153 * (f0 * g6 + (f1 * 2) * g5 + f2 * g4 + (f3 * 2) * g3 + f4 * g2 + (f5 * 2) * g1 +
      f6 * g0 + (f7 * 2) * (g9 * 19) + f8 * (g8 * 19) + (f9 * 2) * (g7 * 19)) +
      2 ^ 179 * (f0 * g7 + f1 * g6 + f2 * g5 + f3 * g4 + f4 * g3 + f5 * g2 + f6 * g1 + f7 * g0 +
      f8 * (g9 * 19) + f9 * (g8 * 19)) + 2 ^ 204 * (f0 * g8 + (f1 * 2) * g7 + f2 * g6 +
      (f3 * 2) * g5 + f4 * g4 + (f5 * 2) * g3 + f6 * g2 + (f7 * 2) * g1 + f8 * g0 +
      (f9 * 2) * (g9 * 19)) + 2 ^ 230 * (f0 * g9 + f1 * g8 + f2 * g7 + f3 * g6 + f4 * g5 +
      f5 * g4 + f6 * g3 + f7 * g2 + f8 * g1 + f9 * g0) +
    prime * ((2 * f1 * g9) + (f2 * g8) + 2 ^ 26 * (f2 * g9) + (2 * f3 * g7) +
      2 ^ 26 * (f3 * g8) + 2 ^ 51 * (2 * f3 * g9) + (f4 * g6) + 2 ^ 26 * (f4 * g7) +
      2 ^ 51 * (f4 * g8) + 2 ^ 77 * (f4 * g9) + (2 * f5 * g5) + 2 ^ 26 * (f5 * g6) +
      2 ^ 51 * (2 * f5 * g7) + 2 ^ 77 * (f5 * g8) + 2 ^ 102 * (2 * f5 * g9) + (f6 * g4) +
      2 ^ 26 * (f6 * g5) + 2 ^ 51 * (f6 * g6) + 2 ^ 77 * (f6 * g7) + 2 ^ 102 * (f6 * g8) +
      2 ^ 128 * (f6 * g9) + (2 * f7 * g3) + 2 ^ 26 * (f7 * g4) + 2 ^ 51 * (2 * f7 * g5) +
      2 ^ 77 * (f7 * g6) + 2 ^ 102 * (2 * f7 * g7) + 2 ^ 128 * (f7 * g8) +
      2 ^ 153 * (2 * f7 * g9) + (f8 * g2) + 2 ^ 26 * (f8 * g3) + 2 ^ 51 * (f8 * g4) +
      2 ^ 77 * (f8 * g5) + 2 ^ 102 * (f8 * g6) + 2 ^ 128 * (f8 * g7) + 2 ^ 153 * (f8 * g8) +
      2 ^ 179 * (f8 * g9) + (2 * f9 * g1) + 2 ^ 26 * (f9 * g2) + 2 ^ 51 * (2 * f9 * g3) +
      2 ^ 77 * (f9 * g4) + 2 ^ 102 * (2 * f9 * g5) + 2 ^ 128 * (f9 * g6) +
      2 ^ 153 * (2 * f9 * g7) + 2 ^ 179 * (f9 * g8) + 2 ^ 204 * (2 * f9 * g9)) =
    val f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 * val g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 := by
  unfold val prime; grind

/-- The ten columns of the product of two loose elements, on words: every product and column
sum fits in a word, so the code's arithmetic is exact, each column is below `3 * 2^62`, and the
columns stand for the product modulo the prime, by `limb_product`. -/
public theorem mulCols (f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 : UInt64)
    (hf : f0.toNat < 3 * 2 ^ 26 ∧ f1.toNat < 3 * 2 ^ 26 ∧ f2.toNat < 3 * 2 ^ 26 ∧
      f3.toNat < 3 * 2 ^ 26 ∧ f4.toNat < 3 * 2 ^ 26 ∧ f5.toNat < 3 * 2 ^ 26 ∧
      f6.toNat < 3 * 2 ^ 26 ∧ f7.toNat < 3 * 2 ^ 26 ∧ f8.toNat < 3 * 2 ^ 26 ∧
      f9.toNat < 3 * 2 ^ 26)
    (hg : g0.toNat < 3 * 2 ^ 26 ∧ g1.toNat < 3 * 2 ^ 26 ∧ g2.toNat < 3 * 2 ^ 26 ∧
      g3.toNat < 3 * 2 ^ 26 ∧ g4.toNat < 3 * 2 ^ 26 ∧ g5.toNat < 3 * 2 ^ 26 ∧
      g6.toNat < 3 * 2 ^ 26 ∧ g7.toNat < 3 * 2 ^ 26 ∧ g8.toNat < 3 * 2 ^ 26 ∧
      g9.toNat < 3 * 2 ^ 26) :
    let f1_2 := f1 * 2
    let f3_2 := f3 * 2
    let f5_2 := f5 * 2
    let f7_2 := f7 * 2
    let f9_2 := f9 * 2
    let g1_19 := g1 * 19
    let g2_19 := g2 * 19
    let g3_19 := g3 * 19
    let g4_19 := g4 * 19
    let g5_19 := g5 * 19
    let g6_19 := g6 * 19
    let g7_19 := g7 * 19
    let g8_19 := g8 * 19
    let g9_19 := g9 * 19
    let c0 := f0 * g0 + f1_2 * g9_19 + f2 * g8_19 + f3_2 * g7_19 + f4 * g6_19 + f5_2 * g5_19 +
      f6 * g4_19 + f7_2 * g3_19 + f8 * g2_19 + f9_2 * g1_19
    let c1 := f0 * g1 + f1 * g0 + f2 * g9_19 + f3 * g8_19 + f4 * g7_19 + f5 * g6_19 +
      f6 * g5_19 + f7 * g4_19 + f8 * g3_19 + f9 * g2_19
    let c2 := f0 * g2 + f1_2 * g1 + f2 * g0 + f3_2 * g9_19 + f4 * g8_19 + f5_2 * g7_19 +
      f6 * g6_19 + f7_2 * g5_19 + f8 * g4_19 + f9_2 * g3_19
    let c3 := f0 * g3 + f1 * g2 + f2 * g1 + f3 * g0 + f4 * g9_19 + f5 * g8_19 + f6 * g7_19 +
      f7 * g6_19 + f8 * g5_19 + f9 * g4_19
    let c4 := f0 * g4 + f1_2 * g3 + f2 * g2 + f3_2 * g1 + f4 * g0 + f5_2 * g9_19 + f6 * g8_19 +
      f7_2 * g7_19 + f8 * g6_19 + f9_2 * g5_19
    let c5 := f0 * g5 + f1 * g4 + f2 * g3 + f3 * g2 + f4 * g1 + f5 * g0 + f6 * g9_19 +
      f7 * g8_19 + f8 * g7_19 + f9 * g6_19
    let c6 := f0 * g6 + f1_2 * g5 + f2 * g4 + f3_2 * g3 + f4 * g2 + f5_2 * g1 + f6 * g0 +
      f7_2 * g9_19 + f8 * g8_19 + f9_2 * g7_19
    let c7 := f0 * g7 + f1 * g6 + f2 * g5 + f3 * g4 + f4 * g3 + f5 * g2 + f6 * g1 + f7 * g0 +
      f8 * g9_19 + f9 * g8_19
    let c8 := f0 * g8 + f1_2 * g7 + f2 * g6 + f3_2 * g5 + f4 * g4 + f5_2 * g3 + f6 * g2 +
      f7_2 * g1 + f8 * g0 + f9_2 * g9_19
    let c9 := f0 * g9 + f1 * g8 + f2 * g7 + f3 * g6 + f4 * g5 + f5 * g4 + f6 * g3 + f7 * g2 +
      f8 * g1 + f9 * g0
    (c0.toNat < 3 * 2 ^ 62 ∧ c1.toNat < 3 * 2 ^ 62 ∧ c2.toNat < 3 * 2 ^ 62 ∧
      c3.toNat < 3 * 2 ^ 62 ∧ c4.toNat < 3 * 2 ^ 62 ∧ c5.toNat < 3 * 2 ^ 62 ∧
      c6.toNat < 3 * 2 ^ 62 ∧ c7.toNat < 3 * 2 ^ 62 ∧ c8.toNat < 3 * 2 ^ 62 ∧
      c9.toNat < 3 * 2 ^ 62) ∧
    val c0.toNat c1.toNat c2.toNat c3.toNat c4.toNat
      c5.toNat c6.toNat c7.toNat c8.toNat c9.toNat % prime =
      val f0.toNat f1.toNat f2.toNat f3.toNat f4.toNat
        f5.toNat f6.toNat f7.toNat f8.toNat f9.toNat *
      val g0.toNat g1.toNat g2.toNat g3.toNat g4.toNat
        g5.toNat g6.toNat g7.toNat g8.toNat g9.toNat % prime := by
  intro f1_2 f3_2 f5_2 f7_2 f9_2 g1_19 g2_19 g3_19 g4_19 g5_19 g6_19 g7_19 g8_19 g9_19 c0 c1 c2 c3
    c4 c5 c6 c7 c8 c9
  obtain ⟨hf0, hf1, hf2, hf3, hf4, hf5, hf6, hf7, hf8, hf9⟩ := hf
  obtain ⟨hg0, hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8, hg9⟩ := hg
  -- the doubled and the multiplied limbs fit, and so does every product of two
  have e1_2 : f1_2.toNat = f1.toNat * 2 := by
    simp only [f1_2, UInt64.toNat_mul]; simp; omega
  have e3_2 : f3_2.toNat = f3.toNat * 2 := by
    simp only [f3_2, UInt64.toNat_mul]; simp; omega
  have e5_2 : f5_2.toNat = f5.toNat * 2 := by
    simp only [f5_2, UInt64.toNat_mul]; simp; omega
  have e7_2 : f7_2.toNat = f7.toNat * 2 := by
    simp only [f7_2, UInt64.toNat_mul]; simp; omega
  have e9_2 : f9_2.toNat = f9.toNat * 2 := by
    simp only [f9_2, UInt64.toNat_mul]; simp; omega
  have e1_19 : g1_19.toNat = g1.toNat * 19 := by
    simp only [g1_19, UInt64.toNat_mul]; simp; omega
  have e2_19 : g2_19.toNat = g2.toNat * 19 := by
    simp only [g2_19, UInt64.toNat_mul]; simp; omega
  have e3_19 : g3_19.toNat = g3.toNat * 19 := by
    simp only [g3_19, UInt64.toNat_mul]; simp; omega
  have e4_19 : g4_19.toNat = g4.toNat * 19 := by
    simp only [g4_19, UInt64.toNat_mul]; simp; omega
  have e5_19 : g5_19.toNat = g5.toNat * 19 := by
    simp only [g5_19, UInt64.toNat_mul]; simp; omega
  have e6_19 : g6_19.toNat = g6.toNat * 19 := by
    simp only [g6_19, UInt64.toNat_mul]; simp; omega
  have e7_19 : g7_19.toNat = g7.toNat * 19 := by
    simp only [g7_19, UInt64.toNat_mul]; simp; omega
  have e8_19 : g8_19.toNat = g8.toNat * 19 := by
    simp only [g8_19, UInt64.toNat_mul]; simp; omega
  have e9_19 : g9_19.toNat = g9.toNat * 19 := by
    simp only [g9_19, UInt64.toNat_mul]; simp; omega
  have b1_2 : f1.toNat * 2 < 6 * 2 ^ 26 := by omega
  have b3_2 : f3.toNat * 2 < 6 * 2 ^ 26 := by omega
  have b5_2 : f5.toNat * 2 < 6 * 2 ^ 26 := by omega
  have b7_2 : f7.toNat * 2 < 6 * 2 ^ 26 := by omega
  have b9_2 : f9.toNat * 2 < 6 * 2 ^ 26 := by omega
  have b1_19 : g1.toNat * 19 < 57 * 2 ^ 26 := by omega
  have b2_19 : g2.toNat * 19 < 57 * 2 ^ 26 := by omega
  have b3_19 : g3.toNat * 19 < 57 * 2 ^ 26 := by omega
  have b4_19 : g4.toNat * 19 < 57 * 2 ^ 26 := by omega
  have b5_19 : g5.toNat * 19 < 57 * 2 ^ 26 := by omega
  have b6_19 : g6.toNat * 19 < 57 * 2 ^ 26 := by omega
  have b7_19 : g7.toNat * 19 < 57 * 2 ^ 26 := by omega
  have b8_19 : g8.toNat * 19 < 57 * 2 ^ 26 := by omega
  have b9_19 : g9.toNat * 19 < 57 * 2 ^ 26 := by omega
  have := mul_lt_of hf0 hg0
  have := mul_lt_of b1_2 b9_19
  have := mul_lt_of hf2 b8_19
  have := mul_lt_of b3_2 b7_19
  have := mul_lt_of hf4 b6_19
  have := mul_lt_of b5_2 b5_19
  have := mul_lt_of hf6 b4_19
  have := mul_lt_of b7_2 b3_19
  have := mul_lt_of hf8 b2_19
  have := mul_lt_of b9_2 b1_19
  have := mul_lt_of hf0 hg1
  have := mul_lt_of hf1 hg0
  have := mul_lt_of hf2 b9_19
  have := mul_lt_of hf3 b8_19
  have := mul_lt_of hf4 b7_19
  have := mul_lt_of hf5 b6_19
  have := mul_lt_of hf6 b5_19
  have := mul_lt_of hf7 b4_19
  have := mul_lt_of hf8 b3_19
  have := mul_lt_of hf9 b2_19
  have := mul_lt_of hf0 hg2
  have := mul_lt_of b1_2 hg1
  have := mul_lt_of hf2 hg0
  have := mul_lt_of b3_2 b9_19
  have := mul_lt_of hf4 b8_19
  have := mul_lt_of b5_2 b7_19
  have := mul_lt_of hf6 b6_19
  have := mul_lt_of b7_2 b5_19
  have := mul_lt_of hf8 b4_19
  have := mul_lt_of b9_2 b3_19
  have := mul_lt_of hf0 hg3
  have := mul_lt_of hf1 hg2
  have := mul_lt_of hf2 hg1
  have := mul_lt_of hf3 hg0
  have := mul_lt_of hf4 b9_19
  have := mul_lt_of hf5 b8_19
  have := mul_lt_of hf6 b7_19
  have := mul_lt_of hf7 b6_19
  have := mul_lt_of hf8 b5_19
  have := mul_lt_of hf9 b4_19
  have := mul_lt_of hf0 hg4
  have := mul_lt_of b1_2 hg3
  have := mul_lt_of hf2 hg2
  have := mul_lt_of b3_2 hg1
  have := mul_lt_of hf4 hg0
  have := mul_lt_of b5_2 b9_19
  have := mul_lt_of hf6 b8_19
  have := mul_lt_of b7_2 b7_19
  have := mul_lt_of hf8 b6_19
  have := mul_lt_of b9_2 b5_19
  have := mul_lt_of hf0 hg5
  have := mul_lt_of hf1 hg4
  have := mul_lt_of hf2 hg3
  have := mul_lt_of hf3 hg2
  have := mul_lt_of hf4 hg1
  have := mul_lt_of hf5 hg0
  have := mul_lt_of hf6 b9_19
  have := mul_lt_of hf7 b8_19
  have := mul_lt_of hf8 b7_19
  have := mul_lt_of hf9 b6_19
  have := mul_lt_of hf0 hg6
  have := mul_lt_of b1_2 hg5
  have := mul_lt_of hf2 hg4
  have := mul_lt_of b3_2 hg3
  have := mul_lt_of hf4 hg2
  have := mul_lt_of b5_2 hg1
  have := mul_lt_of hf6 hg0
  have := mul_lt_of b7_2 b9_19
  have := mul_lt_of hf8 b8_19
  have := mul_lt_of b9_2 b7_19
  have := mul_lt_of hf0 hg7
  have := mul_lt_of hf1 hg6
  have := mul_lt_of hf2 hg5
  have := mul_lt_of hf3 hg4
  have := mul_lt_of hf4 hg3
  have := mul_lt_of hf5 hg2
  have := mul_lt_of hf6 hg1
  have := mul_lt_of hf7 hg0
  have := mul_lt_of hf8 b9_19
  have := mul_lt_of hf9 b8_19
  have := mul_lt_of hf0 hg8
  have := mul_lt_of b1_2 hg7
  have := mul_lt_of hf2 hg6
  have := mul_lt_of b3_2 hg5
  have := mul_lt_of hf4 hg4
  have := mul_lt_of b5_2 hg3
  have := mul_lt_of hf6 hg2
  have := mul_lt_of b7_2 hg1
  have := mul_lt_of hf8 hg0
  have := mul_lt_of b9_2 b9_19
  have := mul_lt_of hf0 hg9
  have := mul_lt_of hf1 hg8
  have := mul_lt_of hf2 hg7
  have := mul_lt_of hf3 hg6
  have := mul_lt_of hf4 hg5
  have := mul_lt_of hf5 hg4
  have := mul_lt_of hf6 hg3
  have := mul_lt_of hf7 hg2
  have := mul_lt_of hf8 hg1
  have := mul_lt_of hf9 hg0
  -- each column fits in a word
  have hc0 : c0.toNat = _ := toNat_dot10 f0 f1_2 f2 f3_2 f4 f5_2 f6 f7_2 f8 f9_2
    g0 g9_19 g8_19 g7_19 g6_19 g5_19 g4_19 g3_19 g2_19 g1_19
      (by simp only [e1_2, e3_2, e5_2, e7_2, e9_2, e1_19, e2_19, e3_19, e4_19, e5_19, e6_19,
        e7_19, e8_19, e9_19]; omega)
  have hc1 : c1.toNat = _ := toNat_dot10 f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
    g1 g0 g9_19 g8_19 g7_19 g6_19 g5_19 g4_19 g3_19 g2_19
      (by simp only [e2_19, e3_19, e4_19, e5_19, e6_19, e7_19, e8_19, e9_19]; omega)
  have hc2 : c2.toNat = _ := toNat_dot10 f0 f1_2 f2 f3_2 f4 f5_2 f6 f7_2 f8 f9_2
    g2 g1 g0 g9_19 g8_19 g7_19 g6_19 g5_19 g4_19 g3_19
      (by simp only [e1_2, e3_2, e5_2, e7_2, e9_2, e3_19, e4_19, e5_19, e6_19, e7_19, e8_19,
        e9_19]; omega)
  have hc3 : c3.toNat = _ := toNat_dot10 f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
    g3 g2 g1 g0 g9_19 g8_19 g7_19 g6_19 g5_19 g4_19
      (by simp only [e4_19, e5_19, e6_19, e7_19, e8_19, e9_19]; omega)
  have hc4 : c4.toNat = _ := toNat_dot10 f0 f1_2 f2 f3_2 f4 f5_2 f6 f7_2 f8 f9_2
    g4 g3 g2 g1 g0 g9_19 g8_19 g7_19 g6_19 g5_19
      (by simp only [e1_2, e3_2, e5_2, e7_2, e9_2, e5_19, e6_19, e7_19, e8_19, e9_19]; omega)
  have hc5 : c5.toNat = _ := toNat_dot10 f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
    g5 g4 g3 g2 g1 g0 g9_19 g8_19 g7_19 g6_19
      (by simp only [e6_19, e7_19, e8_19, e9_19]; omega)
  have hc6 : c6.toNat = _ := toNat_dot10 f0 f1_2 f2 f3_2 f4 f5_2 f6 f7_2 f8 f9_2
    g6 g5 g4 g3 g2 g1 g0 g9_19 g8_19 g7_19
      (by simp only [e1_2, e3_2, e5_2, e7_2, e9_2, e7_19, e8_19, e9_19]; omega)
  have hc7 : c7.toNat = _ := toNat_dot10 f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
    g7 g6 g5 g4 g3 g2 g1 g0 g9_19 g8_19
      (by simp only [e8_19, e9_19]; omega)
  have hc8 : c8.toNat = _ := toNat_dot10 f0 f1_2 f2 f3_2 f4 f5_2 f6 f7_2 f8 f9_2
    g8 g7 g6 g5 g4 g3 g2 g1 g0 g9_19
      (by simp only [e1_2, e3_2, e5_2, e7_2, e9_2, e9_19]; omega)
  have hc9 : c9.toNat = _ := toNat_dot10 f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
    g9 g8 g7 g6 g5 g4 g3 g2 g1 g0 (by omega)
  simp only [e1_2, e3_2, e5_2, e7_2, e9_2, e1_19, e2_19, e3_19, e4_19, e5_19, e6_19, e7_19, e8_19,
    e9_19] at *
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega⟩, ?_⟩
  rw [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, ← limb_product,
    Nat.add_mul_mod_self_left]
  rfl

/-- The carry of `feCarry`, on words: each limb carried into the next, the carry out of the top
limb back into the bottom one times 19, and the bottom one carried once more. The limbs that
result are reduced, and their number is the one carried modulo the prime, since `2^255` is 19
modulo the prime. -/
public theorem carry (h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 : UInt64)
    (hh : h0.toNat < 3 * 2 ^ 62 ∧ h1.toNat < 3 * 2 ^ 62 ∧ h2.toNat < 3 * 2 ^ 62 ∧
      h3.toNat < 3 * 2 ^ 62 ∧ h4.toNat < 3 * 2 ^ 62 ∧ h5.toNat < 3 * 2 ^ 62 ∧
      h6.toNat < 3 * 2 ^ 62 ∧ h7.toNat < 3 * 2 ^ 62 ∧ h8.toNat < 3 * 2 ^ 62 ∧
      h9.toNat < 3 * 2 ^ 62) :
    let a1 := h1 + (h0 >>> 26)
    let b0 := h0 &&& 0x3ffffff
    let a2 := h2 + (a1 >>> 25)
    let b1 := a1 &&& 0x1ffffff
    let a3 := h3 + (a2 >>> 26)
    let b2 := a2 &&& 0x3ffffff
    let a4 := h4 + (a3 >>> 25)
    let b3 := a3 &&& 0x1ffffff
    let a5 := h5 + (a4 >>> 26)
    let b4 := a4 &&& 0x3ffffff
    let a6 := h6 + (a5 >>> 25)
    let b5 := a5 &&& 0x1ffffff
    let a7 := h7 + (a6 >>> 26)
    let b6 := a6 &&& 0x3ffffff
    let a8 := h8 + (a7 >>> 25)
    let b7 := a7 &&& 0x1ffffff
    let a9 := h9 + (a8 >>> 26)
    let b8 := a8 &&& 0x3ffffff
    let e0 := b0 + (a9 >>> 25) * 19
    let b9 := a9 &&& 0x1ffffff
    let c1 := b1 + (e0 >>> 26)
    let c0 := e0 &&& 0x3ffffff
    (c0.toNat < 2 ^ 26 ∧ c1.toNat < 2 ^ 25 + 2 ^ 17 ∧ b2.toNat < 2 ^ 26 ∧ b3.toNat < 2 ^ 25 ∧
      b4.toNat < 2 ^ 26 ∧ b5.toNat < 2 ^ 25 ∧ b6.toNat < 2 ^ 26 ∧ b7.toNat < 2 ^ 25 ∧
      b8.toNat < 2 ^ 26 ∧ b9.toNat < 2 ^ 25) ∧
    val c0.toNat c1.toNat b2.toNat b3.toNat b4.toNat
      b5.toNat b6.toNat b7.toNat b8.toNat b9.toNat % prime =
    val h0.toNat h1.toNat h2.toNat h3.toNat h4.toNat
      h5.toNat h6.toNat h7.toNat h8.toNat h9.toNat % prime := by
  intro a1 b0 a2 b1 a3 b2 a4 b3 a5 b4 a6 b5 a7 b6 a8 b7 a9 b8 e0 b9 c1 c0
  obtain ⟨hh0, hh1, hh2, hh3, hh4, hh5, hh6, hh7, hh8, hh9⟩ := hh
  -- each carry fits, since no limb comes near `2^64`
  have ha1 : a1.toNat = h1.toNat + h0.toNat / 2 ^ 26 := by
    simp only [a1, UInt64.toNat_add, toNat_shr26]; omega
  have hb0 : b0.toNat = h0.toNat % 2 ^ 26 := toNat_mask26 _
  have ha2 : a2.toNat = h2.toNat + a1.toNat / 2 ^ 25 := by
    simp only [a2, UInt64.toNat_add, toNat_shr25]; omega
  have hb1 : b1.toNat = a1.toNat % 2 ^ 25 := toNat_mask25 _
  have ha3 : a3.toNat = h3.toNat + a2.toNat / 2 ^ 26 := by
    simp only [a3, UInt64.toNat_add, toNat_shr26]; omega
  have hb2 : b2.toNat = a2.toNat % 2 ^ 26 := toNat_mask26 _
  have ha4 : a4.toNat = h4.toNat + a3.toNat / 2 ^ 25 := by
    simp only [a4, UInt64.toNat_add, toNat_shr25]; omega
  have hb3 : b3.toNat = a3.toNat % 2 ^ 25 := toNat_mask25 _
  have ha5 : a5.toNat = h5.toNat + a4.toNat / 2 ^ 26 := by
    simp only [a5, UInt64.toNat_add, toNat_shr26]; omega
  have hb4 : b4.toNat = a4.toNat % 2 ^ 26 := toNat_mask26 _
  have ha6 : a6.toNat = h6.toNat + a5.toNat / 2 ^ 25 := by
    simp only [a6, UInt64.toNat_add, toNat_shr25]; omega
  have hb5 : b5.toNat = a5.toNat % 2 ^ 25 := toNat_mask25 _
  have ha7 : a7.toNat = h7.toNat + a6.toNat / 2 ^ 26 := by
    simp only [a7, UInt64.toNat_add, toNat_shr26]; omega
  have hb6 : b6.toNat = a6.toNat % 2 ^ 26 := toNat_mask26 _
  have ha8 : a8.toNat = h8.toNat + a7.toNat / 2 ^ 25 := by
    simp only [a8, UInt64.toNat_add, toNat_shr25]; omega
  have hb7 : b7.toNat = a7.toNat % 2 ^ 25 := toNat_mask25 _
  have ha9 : a9.toNat = h9.toNat + a8.toNat / 2 ^ 26 := by
    simp only [a9, UInt64.toNat_add, toNat_shr26]; omega
  have hb8 : b8.toNat = a8.toNat % 2 ^ 26 := toNat_mask26 _
  have he0 : e0.toNat = b0.toNat + a9.toNat / 2 ^ 25 * 19 := by
    simp only [e0, UInt64.toNat_add, UInt64.toNat_mul, toNat_shr25, UInt64.reduceToNat]; omega
  have hb9 : b9.toNat = a9.toNat % 2 ^ 25 := toNat_mask25 _
  have hc1 : c1.toNat = b1.toNat + e0.toNat / 2 ^ 26 := by
    simp only [c1, UInt64.toNat_add, toNat_shr26]; omega
  have hc0 : c0.toNat = e0.toNat % 2 ^ 26 := toNat_mask26 _
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega⟩, ?_⟩
  -- the carries keep the number but for the top one, which comes back times 19
  have key : val c0.toNat c1.toNat b2.toNat b3.toNat b4.toNat
      b5.toNat b6.toNat b7.toNat b8.toNat b9.toNat + prime * (a9.toNat / 2 ^ 25) =
      val h0.toNat h1.toNat h2.toNat h3.toNat h4.toNat
        h5.toNat h6.toNat h7.toNat h8.toNat h9.toNat := by
    simp only [val, prime]; omega
  rw [← key, Nat.add_mul_mod_self_left]

-- The sum of `f` and `g`, limb by limb, without a carry.
set_option mp.autoProve false in
mp def feAdd (h : &mut Fe) (f g : &Fe)
    ensures Reduced f → Reduced g → Loose h' ∧ feVal h' = feVal f + feVal g : Unit := do
  h[0] := f[0] +% g[0]
  h[1] := f[1] +% g[1]
  h[2] := f[2] +% g[2]
  h[3] := f[3] +% g[3]
  h[4] := f[4] +% g[4]
  h[5] := f[5] +% g[5]
  h[6] := f[6] +% g[6]
  h[7] := f[7] +% g[7]
  h[8] := f[8] +% g[8]
  h[9] := f[9] +% g[9]

mp prove feAdd by
  intro h f g
  vcgen [feAdd]
  all_goals try simp only [feAdd.Post, Reduced, Loose, feVal, val, Vector.getElem_set,
    Nat.reduceEqDiff, ↓reduceIte, UInt64.toNat_add]
  -- no limb's sum overflows, so the sum of the numbers is the number of the sums
  all_goals first
    | (intro hf hg; omega)
    | (exfalso; simp_all; done)

-- The difference of `f` and `g`, limb by limb, with twice the prime added so that no limb goes
-- below zero when `g` is reduced.
set_option mp.autoProve false in
mp def feSub (h : &mut Fe) (f g : &Fe)
    ensures Reduced f → Reduced g → Loose h' ∧ feVal h' = feVal f + 2 * prime - feVal g :
    Unit := do
  h[0] := f[0] +% 0x7ffffda -% g[0]
  h[1] := f[1] +% 0x3fffffe -% g[1]
  h[2] := f[2] +% 0x7fffffe -% g[2]
  h[3] := f[3] +% 0x3fffffe -% g[3]
  h[4] := f[4] +% 0x7fffffe -% g[4]
  h[5] := f[5] +% 0x3fffffe -% g[5]
  h[6] := f[6] +% 0x7fffffe -% g[6]
  h[7] := f[7] +% 0x3fffffe -% g[7]
  h[8] := f[8] +% 0x7fffffe -% g[8]
  h[9] := f[9] +% 0x3fffffe -% g[9]

mp prove feSub by
  intro h f g
  vcgen [feSub]
  all_goals try simp only [feSub.Post, Reduced, Loose, feVal, val, prime, Vector.getElem_set,
    Nat.reduceEqDiff, ↓reduceIte, UInt64.toNat_add, UInt64.toNat_sub, UInt64.reduceToNat]
  -- each limb of twice the prime is at least the limb of a reduced element, so none goes below
  -- zero, and the limbs of twice the prime stand for it
  all_goals first
    | (intro hf hg; omega)
    | (exfalso; simp_all; done)

-- The limbs of `h` carried into their widths, the carry out of the top limb back into the bottom
-- one times 19, and the bottom one carried once more, so that only the second limb may exceed its
-- width.
set_option mp.autoProve false in
mp def feCarry (h : &mut Fe)
    ensures CarryIn h → Reduced h' ∧ feVal h' % prime = feVal h % prime : Unit := do
  let mut h0 := h[0]
  let mut h1 := h[1]
  let mut h2 := h[2]
  let mut h3 := h[3]
  let mut h4 := h[4]
  let mut h5 := h[5]
  let mut h6 := h[6]
  let mut h7 := h[7]
  let mut h8 := h[8]
  let mut h9 := h[9]
  h1 := h1 +% (h0 >>> 26)
  h0 := h0 &&& 0x3ffffff
  h2 := h2 +% (h1 >>> 25)
  h1 := h1 &&& 0x1ffffff
  h3 := h3 +% (h2 >>> 26)
  h2 := h2 &&& 0x3ffffff
  h4 := h4 +% (h3 >>> 25)
  h3 := h3 &&& 0x1ffffff
  h5 := h5 +% (h4 >>> 26)
  h4 := h4 &&& 0x3ffffff
  h6 := h6 +% (h5 >>> 25)
  h5 := h5 &&& 0x1ffffff
  h7 := h7 +% (h6 >>> 26)
  h6 := h6 &&& 0x3ffffff
  h8 := h8 +% (h7 >>> 25)
  h7 := h7 &&& 0x1ffffff
  h9 := h9 +% (h8 >>> 26)
  h8 := h8 &&& 0x3ffffff
  h0 := h0 +% (h9 >>> 25) *% 19
  h9 := h9 &&& 0x1ffffff
  h1 := h1 +% (h0 >>> 26)
  h0 := h0 &&& 0x3ffffff
  h[0] := h0
  h[1] := h1
  h[2] := h2
  h[3] := h3
  h[4] := h4
  h[5] := h5
  h[6] := h6
  h[7] := h7
  h[8] := h8
  h[9] := h9

mp prove feCarry by
  intro h
  vcgen [feCarry]
  all_goals try simp only [feCarry.Post, CarryIn, Reduced, feVal, Vector.getElem_set,
    Nat.reduceEqDiff, ↓reduceIte]
  -- the limbs written are those of `carry`
  all_goals first
    | (intro hc; exact carry _ _ _ _ _ _ _ _ _ _ hc)
    | (exfalso; simp_all)

-- The product of `f` and `g`, reduced: the ten columns of the schoolbook product, each product
-- past `2^255` times 19 and each product of two odd limbs doubled, then carried.
set_option mp.autoProve false in
mp def feMul (h : &mut Fe) (f g : &Fe)
    ensures Loose f → Loose g → Reduced h' ∧ feVal h' % prime = feVal f * feVal g % prime :
    Unit := do
  let f0 := f[0]
  let f1 := f[1]
  let f2 := f[2]
  let f3 := f[3]
  let f4 := f[4]
  let f5 := f[5]
  let f6 := f[6]
  let f7 := f[7]
  let f8 := f[8]
  let f9 := f[9]
  let g0 := g[0]
  let g1 := g[1]
  let g2 := g[2]
  let g3 := g[3]
  let g4 := g[4]
  let g5 := g[5]
  let g6 := g[6]
  let g7 := g[7]
  let g8 := g[8]
  let g9 := g[9]
  let f1_2 := f1 *% 2
  let f3_2 := f3 *% 2
  let f5_2 := f5 *% 2
  let f7_2 := f7 *% 2
  let f9_2 := f9 *% 2
  let g1_19 := g1 *% 19
  let g2_19 := g2 *% 19
  let g3_19 := g3 *% 19
  let g4_19 := g4 *% 19
  let g5_19 := g5 *% 19
  let g6_19 := g6 *% 19
  let g7_19 := g7 *% 19
  let g8_19 := g8 *% 19
  let g9_19 := g9 *% 19
  h[0] := f0 *% g0 +% f1_2 *% g9_19 +% f2 *% g8_19 +% f3_2 *% g7_19 +% f4 *% g6_19 +%
    f5_2 *% g5_19 +% f6 *% g4_19 +% f7_2 *% g3_19 +% f8 *% g2_19 +% f9_2 *% g1_19
  h[1] := f0 *% g1 +% f1 *% g0 +% f2 *% g9_19 +% f3 *% g8_19 +% f4 *% g7_19 +% f5 *% g6_19 +%
    f6 *% g5_19 +% f7 *% g4_19 +% f8 *% g3_19 +% f9 *% g2_19
  h[2] := f0 *% g2 +% f1_2 *% g1 +% f2 *% g0 +% f3_2 *% g9_19 +% f4 *% g8_19 +% f5_2 *% g7_19 +%
    f6 *% g6_19 +% f7_2 *% g5_19 +% f8 *% g4_19 +% f9_2 *% g3_19
  h[3] := f0 *% g3 +% f1 *% g2 +% f2 *% g1 +% f3 *% g0 +% f4 *% g9_19 +% f5 *% g8_19 +%
    f6 *% g7_19 +% f7 *% g6_19 +% f8 *% g5_19 +% f9 *% g4_19
  h[4] := f0 *% g4 +% f1_2 *% g3 +% f2 *% g2 +% f3_2 *% g1 +% f4 *% g0 +% f5_2 *% g9_19 +%
    f6 *% g8_19 +% f7_2 *% g7_19 +% f8 *% g6_19 +% f9_2 *% g5_19
  h[5] := f0 *% g5 +% f1 *% g4 +% f2 *% g3 +% f3 *% g2 +% f4 *% g1 +% f5 *% g0 +% f6 *% g9_19 +%
    f7 *% g8_19 +% f8 *% g7_19 +% f9 *% g6_19
  h[6] := f0 *% g6 +% f1_2 *% g5 +% f2 *% g4 +% f3_2 *% g3 +% f4 *% g2 +% f5_2 *% g1 +% f6 *% g0 +%
    f7_2 *% g9_19 +% f8 *% g8_19 +% f9_2 *% g7_19
  h[7] := f0 *% g7 +% f1 *% g6 +% f2 *% g5 +% f3 *% g4 +% f4 *% g3 +% f5 *% g2 +% f6 *% g1 +%
    f7 *% g0 +% f8 *% g9_19 +% f9 *% g8_19
  h[8] := f0 *% g8 +% f1_2 *% g7 +% f2 *% g6 +% f3_2 *% g5 +% f4 *% g4 +% f5_2 *% g3 +% f6 *% g2 +%
    f7_2 *% g1 +% f8 *% g0 +% f9_2 *% g9_19
  h[9] := f0 *% g9 +% f1 *% g8 +% f2 *% g7 +% f3 *% g6 +% f4 *% g5 +% f5 *% g4 +% f6 *% g3 +%
    f7 *% g2 +% f8 *% g1 +% f9 *% g0
  feCarry (&mut h)

mp prove feMul by
  intro h f g
  vcgen [feMul]
  all_goals try simp only [feMul.Post, feCarry.Post, Loose, Reduced, CarryIn, feVal,
    Vector.getElem_set, Nat.reduceEqDiff, ↓reduceIte] at *
  -- the columns are those of `mulCols`, and the carry keeps their number modulo the prime
  all_goals first
    | (intro hf hg
       obtain ⟨hb, hv⟩ := mulCols _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hf hg
       obtain ⟨hr, hv'⟩ := ‹_ → _ ∧ _› hb
       exact ⟨hr, hv'.trans hv⟩)
    | trivial
    | (exfalso; simp_all; done)

-- The product of `f` and the constant 121665 of the ladder, reduced.
set_option mp.autoProve false in
mp def feMulA24 (h : &mut Fe) (f : &Fe)
    ensures Loose f → Reduced h' ∧ feVal h' % prime = feVal f * 121665 % prime : Unit := do
  h[0] := f[0] *% 121665
  h[1] := f[1] *% 121665
  h[2] := f[2] *% 121665
  h[3] := f[3] *% 121665
  h[4] := f[4] *% 121665
  h[5] := f[5] *% 121665
  h[6] := f[6] *% 121665
  h[7] := f[7] *% 121665
  h[8] := f[8] *% 121665
  h[9] := f[9] *% 121665
  feCarry (&mut h)

/-- A loose limb times the constant of the ladder fits in a word. -/
public theorem toNat_mul_a24 (x : UInt64) (hx : x.toNat < 3 * 2 ^ 26) :
    (x * 121665).toNat = x.toNat * 121665 := by
  simp only [UInt64.toNat_mul]; simp; omega

/-- The limbs of a loose element times the constant of the ladder, on words: each product is
exact and below the bound of a carry, and they stand for the element's number times the
constant. -/
public theorem mulA24Limbs (f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 : UInt64)
    (hf : f0.toNat < 3 * 2 ^ 26 ∧ f1.toNat < 3 * 2 ^ 26 ∧ f2.toNat < 3 * 2 ^ 26 ∧
      f3.toNat < 3 * 2 ^ 26 ∧ f4.toNat < 3 * 2 ^ 26 ∧ f5.toNat < 3 * 2 ^ 26 ∧
      f6.toNat < 3 * 2 ^ 26 ∧ f7.toNat < 3 * 2 ^ 26 ∧ f8.toNat < 3 * 2 ^ 26 ∧
      f9.toNat < 3 * 2 ^ 26) :
    ((f0 * 121665).toNat < 3 * 2 ^ 62 ∧ (f1 * 121665).toNat < 3 * 2 ^ 62 ∧
      (f2 * 121665).toNat < 3 * 2 ^ 62 ∧ (f3 * 121665).toNat < 3 * 2 ^ 62 ∧
      (f4 * 121665).toNat < 3 * 2 ^ 62 ∧ (f5 * 121665).toNat < 3 * 2 ^ 62 ∧
      (f6 * 121665).toNat < 3 * 2 ^ 62 ∧ (f7 * 121665).toNat < 3 * 2 ^ 62 ∧
      (f8 * 121665).toNat < 3 * 2 ^ 62 ∧ (f9 * 121665).toNat < 3 * 2 ^ 62) ∧
    val (f0 * 121665).toNat (f1 * 121665).toNat (f2 * 121665).toNat (f3 * 121665).toNat
      (f4 * 121665).toNat (f5 * 121665).toNat (f6 * 121665).toNat (f7 * 121665).toNat
      (f8 * 121665).toNat (f9 * 121665).toNat % prime =
    val f0.toNat f1.toNat f2.toNat f3.toNat f4.toNat f5.toNat f6.toNat f7.toNat f8.toNat
      f9.toNat * 121665 % prime := by
  obtain ⟨hf0, hf1, hf2, hf3, hf4, hf5, hf6, hf7, hf8, hf9⟩ := hf
  rw [toNat_mul_a24 _ hf0, toNat_mul_a24 _ hf1, toNat_mul_a24 _ hf2, toNat_mul_a24 _ hf3,
    toNat_mul_a24 _ hf4, toNat_mul_a24 _ hf5, toNat_mul_a24 _ hf6, toNat_mul_a24 _ hf7,
    toNat_mul_a24 _ hf8, toNat_mul_a24 _ hf9]
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega⟩, ?_⟩
  exact congrArg (· % prime) (by simp only [val]; omega)

mp prove feMulA24 by
  intro h f
  vcgen [feMulA24]
  all_goals try simp only [feMulA24.Post, feCarry.Post, Loose, Reduced, CarryIn, feVal,
    Vector.getElem_set, Nat.reduceEqDiff, ↓reduceIte] at *
  -- the products are those of `mulA24Limbs`, and the carry keeps their number modulo the prime
  all_goals first
    | (intro hf
       obtain ⟨hb, hv⟩ := mulA24Limbs _ _ _ _ _ _ _ _ _ _ hf
       obtain ⟨hr, hv'⟩ := ‹_ → _ ∧ _› hb
       exact ⟨hr, hv'.trans hv⟩)
    | trivial
    | (exfalso; simp_all; done)

-- `a` and `b` exchanged when `swap` is 1 and left when it is 0, by masks.
mp def feCswap (a b : &mut Fe) (swap : Secret UInt64) : Unit := do
  let mask := 0 -% swap
  for i in 0...<10 do
    let t := mask &&& (a[i] ^^^ b[i])
    a[i] := a[i] ^^^ t
    b[i] := b[i] ^^^ t

-- `h` squared `n` times.
mp def feSqN (h : &mut Fe) (n : usize) requires n ≤ 100 : Unit := do
  let mut t : Fe := #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  for _ in 0...<min n 100 do
    feMul (&mut t) (&h) (&h)
    h := t

-- The inverse of `z`, `z^(p-2)` by the chain of squarings and products that computes the
-- exponent `2^255 - 21` from `z^11` and `z^(2^5 - 1)`.
mp def feInvert (out : &mut Fe) (z : &Fe) : Unit := do
  let mut t0 : Fe := #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  let mut t1 : Fe := #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  let mut t2 : Fe := #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  let mut t3 : Fe := #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  let mut t4 : Fe := #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  feMul (&mut t0) (&z) (&z)
  feMul (&mut t1) (&t0) (&t0)
  feSqN (&mut t1) 1
  feMul (&mut t2) (&z) (&t1)
  feMul (&mut t1) (&t0) (&t2)
  feMul (&mut t0) (&t1) (&t1)
  feMul (&mut t3) (&t2) (&t0)
  t0 := t3
  feSqN (&mut t0) 5
  feMul (&mut t2) (&t0) (&t3)
  t0 := t2
  feSqN (&mut t0) 10
  feMul (&mut t3) (&t0) (&t2)
  t0 := t3
  feSqN (&mut t0) 20
  feMul (&mut t4) (&t0) (&t3)
  t0 := t4
  feSqN (&mut t0) 10
  feMul (&mut t3) (&t0) (&t2)
  t0 := t3
  feSqN (&mut t0) 50
  feMul (&mut t4) (&t0) (&t3)
  t0 := t4
  feSqN (&mut t0) 100
  feMul (&mut t2) (&t0) (&t4)
  t0 := t2
  feSqN (&mut t0) 50
  feMul (&mut t4) (&t0) (&t3)
  t0 := t4
  feSqN (&mut t0) 5
  feMul (&mut out) (&t0) (&t1)

-- The little-endian word of the four bytes of `s` from `b`.
mp def load4 (s : &Arr UInt8 32) (b : usize) requires b ≤ 28 : UInt64 :=
  s[b].toUInt64 ||| (s[b + 1].toUInt64 <<< 8) ||| (s[b + 2].toUInt64 <<< 16) |||
    (s[b + 3].toUInt64 <<< 24)

-- The field element of the u-coordinate `s`, its top bit masked: each limb cut from the four
-- bytes that hold it.
mp def feDecode (h : &mut Fe) (s : &Arr UInt8 32) : Unit := do
  h[0] := load4 (&s) 0 &&& 0x3ffffff
  h[1] := (load4 (&s) 3 >>> 2) &&& 0x1ffffff
  h[2] := (load4 (&s) 6 >>> 3) &&& 0x3ffffff
  h[3] := (load4 (&s) 9 >>> 5) &&& 0x1ffffff
  h[4] := (load4 (&s) 12 >>> 6) &&& 0x3ffffff
  h[5] := load4 (&s) 16 &&& 0x1ffffff
  h[6] := (load4 (&s) 19 >>> 1) &&& 0x3ffffff
  h[7] := (load4 (&s) 22 >>> 3) &&& 0x1ffffff
  h[8] := (load4 (&s) 25 >>> 4) &&& 0x3ffffff
  h[9] := (load4 (&s) 28 >>> 6) &&& 0x1ffffff

-- The 32 bytes of the reduced element `f` modulo the prime. The carries of `f + 19` give `q`,
-- which is 1 exactly when `f` is at least the prime, and `f + 19 q` carried with its top carry
-- dropped is `f - q p`. The limbs are then packed into four words.
set_option mp.autoProve false in
mp def feEncode (out : &mut Arr (Secret UInt8) 32) (f : &Fe) : Unit := do
  let mut h0 := f[0]
  let mut h1 := f[1]
  let mut h2 := f[2]
  let mut h3 := f[3]
  let mut h4 := f[4]
  let mut h5 := f[5]
  let mut h6 := f[6]
  let mut h7 := f[7]
  let mut h8 := f[8]
  let mut h9 := f[9]
  let mut q := (h0 +% 19) >>> 26
  q := (h1 +% q) >>> 25
  q := (h2 +% q) >>> 26
  q := (h3 +% q) >>> 25
  q := (h4 +% q) >>> 26
  q := (h5 +% q) >>> 25
  q := (h6 +% q) >>> 26
  q := (h7 +% q) >>> 25
  q := (h8 +% q) >>> 26
  q := (h9 +% q) >>> 25
  h0 := h0 +% 19 *% q
  h1 := h1 +% (h0 >>> 26)
  h0 := h0 &&& 0x3ffffff
  h2 := h2 +% (h1 >>> 25)
  h1 := h1 &&& 0x1ffffff
  h3 := h3 +% (h2 >>> 26)
  h2 := h2 &&& 0x3ffffff
  h4 := h4 +% (h3 >>> 25)
  h3 := h3 &&& 0x1ffffff
  h5 := h5 +% (h4 >>> 26)
  h4 := h4 &&& 0x3ffffff
  h6 := h6 +% (h5 >>> 25)
  h5 := h5 &&& 0x1ffffff
  h7 := h7 +% (h6 >>> 26)
  h6 := h6 &&& 0x3ffffff
  h8 := h8 +% (h7 >>> 25)
  h7 := h7 &&& 0x1ffffff
  h9 := h9 +% (h8 >>> 26)
  h8 := h8 &&& 0x3ffffff
  h9 := h9 &&& 0x1ffffff
  let w0 := h0 ||| (h1 <<< 26) ||| (h2 <<< 51)
  let w1 := (h2 >>> 13) ||| (h3 <<< 13) ||| (h4 <<< 38)
  let w2 := h5 ||| (h6 <<< 25) ||| (h7 <<< 51)
  let w3 := (h7 >>> 13) ||| (h8 <<< 12) ||| (h9 <<< 38)
  for i in 0...<8 invariant _ _ => True do
    let sh := i.toUInt64 * 8
    out[i] := ((w0 >>> sh) &&& 255).toUInt8
    out[i + 8] := ((w1 >>> sh) &&& 255).toUInt8
    out[i + 16] := ((w2 >>> sh) &&& 255).toUInt8
    out[i + 24] := ((w3 >>> sh) &&& 255).toUInt8

mp prove feEncode by
  mp_vcgen
  all_goals try have := Range.split_usize ‹_ = _ ++ _ :: _›
  -- each byte cut from a word is below 256, and each shift below 64
  all_goals simp_all [feEncode.Post, UInt64.toNat_and, Lib.and_255_lt, Range.toList, sizeMax]
  all_goals omega

end Millipede.Examples.X25519

mp unit

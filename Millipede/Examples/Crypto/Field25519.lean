module

public import Millipede.Meta
public import Millipede.Examples.Crypto.CtA
public import Millipede.Examples.Crypto.Rfc7748

/-!
# The field of Curve25519

This module computes in the field of integers modulo `2^255 - 19`, over which X25519 of
`Examples/Crypto/X25519.lean` works, in constant-time mode. A field element is five limbs of 51 bits in
64-bit words, so the limb `i` stands for its number times `2^(51 i)`, which `feVal` reads. A
product past `2^255` comes back times 19, since `2^255` is 19 modulo the prime.

A product of two limbs has up to 111 bits, so `feMul` takes each in two words. With the second
limb shifted left by 11 bits, `mulHi` gives the product's bits from 53 up and the low word shifted
back gives its low 53 bits, which `split` states. A column of five products sums each part in a
word, and the high part moves to the next column times 4, since `2^53` is `4 * 2^51`. `col` bounds
one column and `mulCols` all five, with `limb_product` for the algebra.

A field element is reduced when its limbs are within 51 bits, except the second, which may be
`2^51` itself, and loose when every limb is below `2^53`. A product of two loose elements is
reduced, and a sum or difference of two reduced elements is loose, which is all the ladder needs.
`feMul`, `feMulA24`, `feAdd`, `feSub` and `feCarry` ensure these bounds and the number of their
result modulo the prime. The inversion and the conversions from and to bytes are tested, against
OpenSSL and on RFC 7748's vectors, rather than proved.
-/

set_option experimental.vcgen true
set_option mp.constantTime true

namespace Millipede.Examples.X25519

open Millipede Millipede.Examples.Ct
open Millipede.Examples.Rfc7748 (prime)

/-- A field element: five limbs of 51 bits, each in a word, and secret. -/
public abbrev Fe := Arr (Secret UInt64) 5

/-- The bits of a limb. -/
public abbrev limbBits : UInt64 := 51

/-- The low 51 bits of a word, which a carry keeps in its limb. -/
public abbrev limbMask : UInt64 := 0x7ffffffffffff

/-- The factor of a carry out of the top limb into the bottom one, since `2^255` is 19 modulo the
prime. -/
public abbrev wrapFactor : UInt64 := 19

/-- The left shift of a limb before `mulHi`, so that the high word of a product holds its bits
from 53 up: `64 - 53`. -/
public abbrev splitShift : UInt64 := 11

/-- The factor of a column's high part in the next column, since `2^53` is `4 * 2^51`. -/
public abbrev upFactor : UInt64 := 4

/-- The factor of the top column's high part in the bottom column, `upFactor * wrapFactor`. -/
public abbrev wrapUpFactor : UInt64 := 76

/-- The constant `a24` of the ladder, 121665, shifted left by `splitShift` as `feMul` shifts the
second factor. -/
public abbrev a24Split : UInt64 := 249169920

/-- The bottom limb of twice the prime, `2 * (2^51 - 19)`, which `feSub` adds before it
subtracts. -/
public abbrev twoPrime0 : UInt64 := 0xfffffffffffda

/-- Every other limb of twice the prime, `2 * (2^51 - 1)`. -/
public abbrev twoPrimeN : UInt64 := 0xffffffffffffe

/-! ## Numbers in limbs -/

/-- The number that five limbs stand for, the limb `i` at bit `51 i`. -/
@[expose] public def val (l0 l1 l2 l3 l4 : Nat) : Nat :=
  l0 + 2 ^ 51 * l1 + 2 ^ 102 * l2 + 2 ^ 153 * l3 + 2 ^ 204 * l4

/-- The number a field element stands for, which the prime may not yet reduce. -/
@[expose] public def feVal (v : Vector UInt64 5) : Nat :=
  val v[0].toNat v[1].toNat v[2].toNat v[3].toNat v[4].toNat

/-- A reduced element: every limb within 51 bits, except the second, which a carry may leave at
`2^51`. -/
@[expose] public def Reduced (v : Vector UInt64 5) : Prop :=
  v[0].toNat < 2 ^ 51 ∧ v[1].toNat ≤ 2 ^ 51 ∧ v[2].toNat < 2 ^ 51 ∧ v[3].toNat < 2 ^ 51 ∧
    v[4].toNat < 2 ^ 51

/-- A loose element, a sum or difference of reduced ones: every limb below `2^53`. -/
@[expose] public def Loose (v : Vector UInt64 5) : Prop :=
  v[0].toNat < 2 ^ 53 ∧ v[1].toNat < 2 ^ 53 ∧ v[2].toNat < 2 ^ 53 ∧ v[3].toNat < 2 ^ 53 ∧
    v[4].toNat < 2 ^ 53

/-- The limbs a carry takes: every one below `2^62`, so that no carry into it overflows. -/
@[expose] public def CarryIn (v : Vector UInt64 5) : Prop :=
  v[0].toNat < 2 ^ 62 ∧ v[1].toNat < 2 ^ 62 ∧ v[2].toNat < 2 ^ 62 ∧ v[3].toNat < 2 ^ 62 ∧
    v[4].toNat < 2 ^ 62

/-- A reduced element is loose. -/
public theorem Reduced.loose {v : Vector UInt64 5} (h : Reduced v) : Loose v := by
  unfold Reduced Loose at *; omega

/-- The number of five limbs times `c` is the number of the limbs each times `c`. -/
public theorem val_mul (l0 l1 l2 l3 l4 c : Nat) :
    val l0 l1 l2 l3 l4 * c = val (l0 * c) (l1 * c) (l2 * c) (l3 * c) (l4 * c) := by
  simp only [val, Nat.add_mul, Nat.mul_assoc]

/-- Two numbers that differ by a multiple of `p` are equal modulo `p`. -/
public theorem mod_eq_of_add {a b p c : Nat} (h : b = a + p * c) : a % p = b % p := by
  rw [h, Nat.add_mul_mod_self_left]

/-! ## Words -/

/-- A word masked to its low 51 bits is its number modulo `2^51`. -/
public theorem toNat_mask51 (x : UInt64) : (x &&& 0x7ffffffffffff).toNat = x.toNat % 2 ^ 51 := by
  rw [UInt64.toNat_and, show UInt64.toNat 0x7ffffffffffff = 2 ^ 51 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

/-- A word shifted right by 51 bits is its number divided by `2^51`. -/
public theorem toNat_shr51 (x : UInt64) : (x >>> 51).toNat = x.toNat / 2 ^ 51 := by
  simp [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]

/-- A word below `2^53` shifted left by 11 bits is its number times `2^11`. -/
public theorem toNat_shl11 (x : UInt64) (hx : x.toNat < 2 ^ 53) :
    (x <<< 11).toNat = x.toNat * 2 ^ 11 := by
  simp [UInt64.toNat_shiftLeft, Nat.shiftLeft_eq]; omega

/-- A product of bounded numbers is below the product of the bounds. -/
public theorem mul_lt_of {a b A B : Nat} (ha : a < A) (hb : b < B) : a * b < A * B :=
  Nat.mul_lt_mul_of_lt_of_le ha (Nat.le_of_lt hb) (by omega)

/-- The product of a word `a` and a number `b` below `2^53`, given as the word `c` that holds
`b * 2^11`, is the low word of `a * c` shifted right by 11 bits, which is below `2^53`, plus
`2^53` times `mulHi a c`. The whole product `a * c` is `2^64` times its high word plus its low
word, and dividing it by `2^11` gives the claim. -/
public theorem split (a c : UInt64) (b : Nat) (hc : c.toNat = b * 2 ^ 11) :
    ((a * c) >>> 11).toNat < 2 ^ 53 ∧
    ((a * c) >>> 11).toNat + 2 ^ 53 * (mulHi a c).toNat = a.toNat * b := by
  simp only [UInt64.toNat_shiftRight, UInt64.toNat_mul, toNat_mulHi, hc, ← Nat.mul_assoc,
    Nat.shiftRight_eq_div_pow, UInt64.reduceToNat, Nat.reduceMod]
  omega

/-- A sum of five words, whose number fits in a word, is computed exactly. -/
public theorem toNat_sum5 (x0 x1 x2 x3 x4 : UInt64)
    (h : x0.toNat + x1.toNat + x2.toNat + x3.toNat + x4.toNat < 2 ^ 64) :
    (x0 + x1 + x2 + x3 + x4).toNat = x0.toNat + x1.toNat + x2.toNat + x3.toNat + x4.toNat := by
  simp only [UInt64.toNat_add]; omega

/-- Five sums of a low part and `2^53` times a high part, regrouped. -/
public theorem split_sum (l0 l1 l2 l3 l4 k0 k1 k2 k3 k4 : Nat) :
    l0 + l1 + l2 + l3 + l4 + 2 ^ 53 * (k0 + k1 + k2 + k3 + k4) =
      l0 + 2 ^ 53 * k0 + (l1 + 2 ^ 53 * k1) + (l2 + 2 ^ 53 * k2) + (l3 + 2 ^ 53 * k3) +
        (l4 + 2 ^ 53 * k4) := by
  omega

/-- Five limbs, each a low part and `2^53` times a high part, stand for the limbs that keep the
low parts and take the high parts one limb up, times 4, with the top one times 76 into the
bottom limb, plus `4 * prime` times the top high part, since `2^53` is `4 * 2^51` and
`4 * 2^255` is `4 * prime + 76`. -/
public theorem val_carried (l0 l1 l2 l3 l4 k0 k1 k2 k3 k4 : Nat) :
    val (l0 + 2 ^ 53 * k0) (l1 + 2 ^ 53 * k1) (l2 + 2 ^ 53 * k2) (l3 + 2 ^ 53 * k3)
      (l4 + 2 ^ 53 * k4) =
    val (l0 + k4 * 76) (l1 + k0 * 4) (l2 + k1 * 4) (l3 + k2 * 4) (l4 + k3 * 4) +
      prime * (4 * k4) := by
  unfold val prime; omega

/-! ## The product -/

/-- The product of two numbers in limbs, as `feMul` sums it in five columns, with `19 f` for the
products past `2^255`, which is 19 modulo the prime. The columns and the products past `2^255`
sum to the product. -/
public theorem limb_product (f0 f1 f2 f3 f4 g0 g1 g2 g3 g4 : Nat) :
    val (f0 * g0 + f1 * 19 * g4 + f2 * 19 * g3 + f3 * 19 * g2 + f4 * 19 * g1)
      (f0 * g1 + f1 * g0 + f2 * 19 * g4 + f3 * 19 * g3 + f4 * 19 * g2)
      (f0 * g2 + f1 * g1 + f2 * g0 + f3 * 19 * g4 + f4 * 19 * g3)
      (f0 * g3 + f1 * g2 + f2 * g1 + f3 * g0 + f4 * 19 * g4)
      (f0 * g4 + f1 * g3 + f2 * g2 + f3 * g1 + f4 * g0) +
    prime * (f1 * g4 + f2 * g3 + f3 * g2 + f4 * g1 + 2 ^ 51 * (f2 * g4 + f3 * g3 + f4 * g2) +
      2 ^ 102 * (f3 * g4 + f4 * g3) + 2 ^ 153 * (f4 * g4)) =
    val f0 f1 f2 f3 f4 * val g0 g1 g2 g3 g4 := by
  unfold val prime; grind

/-- One column of `feMul`: five products `a i * b i`, each `a i` below `A i` and each `b i` below
`2^53`, split as `split` does and summed in two words. The low sum is below `5 * 2^53`, the high
sum below the sum of the bounds, and `2^53` times the high sum plus the low sum is the sum of the
products. The bound on each high part follows from `split` and the bound on its product, and
the bounds keep each sum below `2^64`. -/
public theorem col (a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : UInt64) (A0 A1 A2 A3 A4 : Nat)
    (ha : a0.toNat < A0 ∧ a1.toNat < A1 ∧ a2.toNat < A2 ∧ a3.toNat < A3 ∧ a4.toNat < A4)
    (hA : A0 + A1 + A2 + A3 + A4 ≤ 2 ^ 64)
    (hb : b0.toNat < 2 ^ 53 ∧ b1.toNat < 2 ^ 53 ∧ b2.toNat < 2 ^ 53 ∧ b3.toNat < 2 ^ 53 ∧
      b4.toNat < 2 ^ 53) :
    let low := ((a0 * (b0 <<< 11)) >>> 11) + ((a1 * (b1 <<< 11)) >>> 11) +
      ((a2 * (b2 <<< 11)) >>> 11) + ((a3 * (b3 <<< 11)) >>> 11) + ((a4 * (b4 <<< 11)) >>> 11)
    let high := mulHi a0 (b0 <<< 11) + mulHi a1 (b1 <<< 11) + mulHi a2 (b2 <<< 11) +
      mulHi a3 (b3 <<< 11) + mulHi a4 (b4 <<< 11)
    low.toNat < 5 * 2 ^ 53 ∧ high.toNat < A0 + A1 + A2 + A3 + A4 ∧
      low.toNat + 2 ^ 53 * high.toNat = a0.toNat * b0.toNat + a1.toNat * b1.toNat +
        a2.toNat * b2.toNat + a3.toNat * b3.toNat + a4.toNat * b4.toNat := by
  intro low high
  obtain ⟨ha0, ha1, ha2, ha3, ha4⟩ := ha
  obtain ⟨hb0, hb1, hb2, hb3, hb4⟩ := hb
  -- each product splits, and is below its bound times `2^53`
  have s0 := split a0 _ _ (toNat_shl11 b0 hb0)
  have s1 := split a1 _ _ (toNat_shl11 b1 hb1)
  have s2 := split a2 _ _ (toNat_shl11 b2 hb2)
  have s3 := split a3 _ _ (toNat_shl11 b3 hb3)
  have s4 := split a4 _ _ (toNat_shl11 b4 hb4)
  have := mul_lt_of ha0 hb0
  have := mul_lt_of ha1 hb1
  have := mul_lt_of ha2 hb2
  have := mul_lt_of ha3 hb3
  have := mul_lt_of ha4 hb4
  -- so neither sum overflows
  have hl : low.toNat = _ := toNat_sum5 _ _ _ _ _ (by omega)
  have hk : high.toNat = _ := toNat_sum5 _ _ _ _ _ (by omega)
  refine ⟨by omega, by omega, ?_⟩
  rw [hl, hk, ← s0.2, ← s1.2, ← s2.2, ← s3.2, ← s4.2]
  exact split_sum ..

/-- The five columns of the product of two loose elements, on words, as `feMul` computes them:
the low sum of each column plus 4 times the high sum of the one below, and the top column's high
sum times 76 into the bottom one, since `4 * 2^255` is 76 modulo the prime. Each column is below
`2^62`, and the columns stand for the product modulo the prime. `col` gives each column, and
`limb_product` the product. -/
private theorem mul19_toNat (x : UInt64) (hx : x.toNat < 2 ^ 53) :
    (x * 19).toNat = x.toNat * 19 := by
  simp only [UInt64.toNat_mul, UInt64.reduceToNat]; omega

private theorem col_toNat (l k c : UInt64) (n : Nat) (hc : c.toNat = n)
    (hl : l.toNat < 5 * 2 ^ 53) (h : k.toNat * n < 385 * 2 ^ 53) :
    (l + k * c).toNat = l.toNat + k.toNat * n ∧ (l + k * c).toNat < 2 ^ 62 := by
  have hk : (k * c).toNat = k.toNat * n := by simp only [UInt64.toNat_mul, hc]; omega
  simp only [UInt64.toNat_add, hk]; omega

private theorem carry_step_toNat (x y : UInt64) (hx : x.toNat < 2 ^ 62) :
    (x + (y >>> 51)).toNat = x.toNat + y.toNat / 2 ^ 51 := by
  have := UInt64.toNat_lt y
  simp only [UInt64.toNat_add, toNat_shr51]; omega

public theorem mulCols (f0 f1 f2 f3 f4 g0 g1 g2 g3 g4 : UInt64)
    (hf : f0.toNat < 2 ^ 53 ∧ f1.toNat < 2 ^ 53 ∧ f2.toNat < 2 ^ 53 ∧ f3.toNat < 2 ^ 53 ∧
      f4.toNat < 2 ^ 53)
    (hg : g0.toNat < 2 ^ 53 ∧ g1.toNat < 2 ^ 53 ∧ g2.toNat < 2 ^ 53 ∧ g3.toNat < 2 ^ 53 ∧
      g4.toNat < 2 ^ 53) :
    let f1_19 := f1 * 19
    let f2_19 := f2 * 19
    let f3_19 := f3 * 19
    let f4_19 := f4 * 19
    let g0s := g0 <<< 11
    let g1s := g1 <<< 11
    let g2s := g2 <<< 11
    let g3s := g3 <<< 11
    let g4s := g4 <<< 11
    let l0 := ((f0 * g0s) >>> 11) + ((f1_19 * g4s) >>> 11) + ((f2_19 * g3s) >>> 11) +
      ((f3_19 * g2s) >>> 11) + ((f4_19 * g1s) >>> 11)
    let k0 := mulHi f0 g0s + mulHi f1_19 g4s + mulHi f2_19 g3s + mulHi f3_19 g2s + mulHi f4_19 g1s
    let l1 := ((f0 * g1s) >>> 11) + ((f1 * g0s) >>> 11) + ((f2_19 * g4s) >>> 11) +
      ((f3_19 * g3s) >>> 11) + ((f4_19 * g2s) >>> 11)
    let k1 := mulHi f0 g1s + mulHi f1 g0s + mulHi f2_19 g4s + mulHi f3_19 g3s + mulHi f4_19 g2s
    let l2 := ((f0 * g2s) >>> 11) + ((f1 * g1s) >>> 11) + ((f2 * g0s) >>> 11) +
      ((f3_19 * g4s) >>> 11) + ((f4_19 * g3s) >>> 11)
    let k2 := mulHi f0 g2s + mulHi f1 g1s + mulHi f2 g0s + mulHi f3_19 g4s + mulHi f4_19 g3s
    let l3 := ((f0 * g3s) >>> 11) + ((f1 * g2s) >>> 11) + ((f2 * g1s) >>> 11) +
      ((f3 * g0s) >>> 11) + ((f4_19 * g4s) >>> 11)
    let k3 := mulHi f0 g3s + mulHi f1 g2s + mulHi f2 g1s + mulHi f3 g0s + mulHi f4_19 g4s
    let l4 := ((f0 * g4s) >>> 11) + ((f1 * g3s) >>> 11) + ((f2 * g2s) >>> 11) +
      ((f3 * g1s) >>> 11) + ((f4 * g0s) >>> 11)
    let k4 := mulHi f0 g4s + mulHi f1 g3s + mulHi f2 g2s + mulHi f3 g1s + mulHi f4 g0s
    let t0 := l0 + k4 * 76
    let t1 := l1 + k0 * 4
    let t2 := l2 + k1 * 4
    let t3 := l3 + k2 * 4
    let t4 := l4 + k3 * 4
    (t0.toNat < 2 ^ 62 ∧ t1.toNat < 2 ^ 62 ∧ t2.toNat < 2 ^ 62 ∧ t3.toNat < 2 ^ 62 ∧
      t4.toNat < 2 ^ 62) ∧
    val t0.toNat t1.toNat t2.toNat t3.toNat t4.toNat % prime =
      val f0.toNat f1.toNat f2.toNat f3.toNat f4.toNat *
        val g0.toNat g1.toNat g2.toNat g3.toNat g4.toNat % prime := by
  intro f1_19 f2_19 f3_19 f4_19 g0s g1s g2s g3s g4s l0 k0 l1 k1 l2 k2 l3 k3 l4 k4 t0 t1 t2 t3 t4
  obtain ⟨hf0, hf1, hf2, hf3, hf4⟩ := hf
  obtain ⟨hg0, hg1, hg2, hg3, hg4⟩ := hg
  -- the limbs times 19 fit
  have e1 : f1_19.toNat = f1.toNat * 19 := mul19_toNat f1 hf1
  have e2 : f2_19.toNat = f2.toNat * 19 := mul19_toNat f2 hf2
  have e3 : f3_19.toNat = f3.toNat * 19 := mul19_toNat f3 hf3
  have e4 : f4_19.toNat = f4.toNat * 19 := mul19_toNat f4 hf4
  -- each column is a `col`, its products bounded by `2^53`, or `19 * 2^53` past `2^255`
  have c0 : l0.toNat < 5 * 2 ^ 53 ∧ k0.toNat < _ ∧ l0.toNat + 2 ^ 53 * k0.toNat = _ :=
    col f0 f1_19 f2_19 f3_19 f4_19 g0 g4 g3 g2 g1 (2 ^ 53) (19 * 2 ^ 53) (19 * 2 ^ 53)
      (19 * 2 ^ 53) (19 * 2 ^ 53) ⟨hf0, by omega, by omega, by omega, by omega⟩ (by omega)
      ⟨hg0, hg4, hg3, hg2, hg1⟩
  have c1 : l1.toNat < 5 * 2 ^ 53 ∧ k1.toNat < _ ∧ l1.toNat + 2 ^ 53 * k1.toNat = _ :=
    col f0 f1 f2_19 f3_19 f4_19 g1 g0 g4 g3 g2 (2 ^ 53) (2 ^ 53) (19 * 2 ^ 53)
      (19 * 2 ^ 53) (19 * 2 ^ 53) ⟨hf0, hf1, by omega, by omega, by omega⟩ (by omega)
      ⟨hg1, hg0, hg4, hg3, hg2⟩
  have c2 : l2.toNat < 5 * 2 ^ 53 ∧ k2.toNat < _ ∧ l2.toNat + 2 ^ 53 * k2.toNat = _ :=
    col f0 f1 f2 f3_19 f4_19 g2 g1 g0 g4 g3 (2 ^ 53) (2 ^ 53) (2 ^ 53)
      (19 * 2 ^ 53) (19 * 2 ^ 53) ⟨hf0, hf1, hf2, by omega, by omega⟩ (by omega)
      ⟨hg2, hg1, hg0, hg4, hg3⟩
  have c3 : l3.toNat < 5 * 2 ^ 53 ∧ k3.toNat < _ ∧ l3.toNat + 2 ^ 53 * k3.toNat = _ :=
    col f0 f1 f2 f3 f4_19 g3 g2 g1 g0 g4 (2 ^ 53) (2 ^ 53) (2 ^ 53) (2 ^ 53) (19 * 2 ^ 53)
      ⟨hf0, hf1, hf2, hf3, by omega⟩ (by omega) ⟨hg3, hg2, hg1, hg0, hg4⟩
  have c4 : l4.toNat < 5 * 2 ^ 53 ∧ k4.toNat < _ ∧ l4.toNat + 2 ^ 53 * k4.toNat = _ :=
    col f0 f1 f2 f3 f4 g4 g3 g2 g1 g0 (2 ^ 53) (2 ^ 53) (2 ^ 53) (2 ^ 53) (2 ^ 53)
      ⟨hf0, hf1, hf2, hf3, hf4⟩ (by omega) ⟨hg4, hg3, hg2, hg1, hg0⟩
  simp only [e1, e2, e3, e4] at c0 c1 c2 c3 c4
  -- so no column overflows
  have ⟨h0, b0⟩ := col_toNat l0 k4 76 76 rfl c0.1 (by omega)
  have ⟨h1, b1⟩ := col_toNat l1 k0 4 4 rfl c1.1 (by omega)
  have ⟨h2, b2⟩ := col_toNat l2 k1 4 4 rfl c2.1 (by omega)
  have ⟨h3, b3⟩ := col_toNat l3 k2 4 4 rfl c3.1 (by omega)
  have ⟨h4, b4⟩ := col_toNat l4 k3 4 4 rfl c4.1 (by omega)
  refine ⟨⟨b0, b1, b2, b3, b4⟩, ?_⟩
  -- the columns differ from those of `limb_product` by `4 * prime` times the top high sum
  rw [h0, h1, h2, h3, h4, ← limb_product, Nat.add_mul_mod_self_left, ← c0.2.2, ← c1.2.2,
    ← c2.2.2, ← c3.2.2, ← c4.2.2]
  exact mod_eq_of_add (val_carried ..)

private theorem carry_val_eq (h0 h1 h2 h3 h4 a1 a2 a3 a4 b0 b1 b2 b3 b4 e0 c0 c1 : Nat)
    (ha1 : a1 = h1 + h0 / 2 ^ 51) (hb0 : b0 = h0 % 2 ^ 51)
    (ha2 : a2 = h2 + a1 / 2 ^ 51) (hb1 : b1 = a1 % 2 ^ 51)
    (ha3 : a3 = h3 + a2 / 2 ^ 51) (hb2 : b2 = a2 % 2 ^ 51)
    (ha4 : a4 = h4 + a3 / 2 ^ 51) (hb3 : b3 = a3 % 2 ^ 51)
    (he0 : e0 = b0 + a4 / 2 ^ 51 * 19) (hb4 : b4 = a4 % 2 ^ 51)
    (hc1 : c1 = b1 + e0 / 2 ^ 51) (hc0 : c0 = e0 % 2 ^ 51) :
    val h0 h1 h2 h3 h4 = val c0 c1 b2 b3 b4 + prime * (a4 / 2 ^ 51) := by
  simp only [val, prime]; omega

/-- The carry of `feCarry`, on words: each limb carried into the next, the carry out of the top
limb back into the bottom one times 19, and the bottom one carried once more. The limbs that
result are reduced, and their number is the one carried modulo the prime, since `2^255` is 19
modulo the prime. -/
public theorem carry (h0 h1 h2 h3 h4 : UInt64)
    (hh : h0.toNat < 2 ^ 62 ∧ h1.toNat < 2 ^ 62 ∧ h2.toNat < 2 ^ 62 ∧ h3.toNat < 2 ^ 62 ∧
      h4.toNat < 2 ^ 62) :
    let a1 := h1 + (h0 >>> 51)
    let b0 := h0 &&& 0x7ffffffffffff
    let a2 := h2 + (a1 >>> 51)
    let b1 := a1 &&& 0x7ffffffffffff
    let a3 := h3 + (a2 >>> 51)
    let b2 := a2 &&& 0x7ffffffffffff
    let a4 := h4 + (a3 >>> 51)
    let b3 := a3 &&& 0x7ffffffffffff
    let e0 := b0 + (a4 >>> 51) * 19
    let b4 := a4 &&& 0x7ffffffffffff
    let c1 := b1 + (e0 >>> 51)
    let c0 := e0 &&& 0x7ffffffffffff
    (c0.toNat < 2 ^ 51 ∧ c1.toNat ≤ 2 ^ 51 ∧ b2.toNat < 2 ^ 51 ∧ b3.toNat < 2 ^ 51 ∧
      b4.toNat < 2 ^ 51) ∧
    val c0.toNat c1.toNat b2.toNat b3.toNat b4.toNat % prime =
      val h0.toNat h1.toNat h2.toNat h3.toNat h4.toNat % prime := by
  intro a1 b0 a2 b1 a3 b2 a4 b3 e0 b4 c1 c0
  obtain ⟨hh0, hh1, hh2, hh3, hh4⟩ := hh
  -- each carry fits, since no limb comes near `2^64`
  have ha1 : a1.toNat = h1.toNat + h0.toNat / 2 ^ 51 := carry_step_toNat h1 h0 hh1
  have hb0 : b0.toNat = h0.toNat % 2 ^ 51 := toNat_mask51 _
  have ha2 : a2.toNat = h2.toNat + a1.toNat / 2 ^ 51 := carry_step_toNat h2 a1 hh2
  have hb1 : b1.toNat = a1.toNat % 2 ^ 51 := toNat_mask51 _
  have ha3 : a3.toNat = h3.toNat + a2.toNat / 2 ^ 51 := carry_step_toNat h3 a2 hh3
  have hb2 : b2.toNat = a2.toNat % 2 ^ 51 := toNat_mask51 _
  have ha4 : a4.toNat = h4.toNat + a3.toNat / 2 ^ 51 := carry_step_toNat h4 a3 hh4
  have hb3 : b3.toNat = a3.toNat % 2 ^ 51 := toNat_mask51 _
  have he0 : e0.toNat = b0.toNat + a4.toNat / 2 ^ 51 * 19 := by
    have := UInt64.toNat_lt a4
    simp only [e0, UInt64.toNat_add, UInt64.toNat_mul, toNat_shr51, UInt64.reduceToNat]; omega
  have hb4 : b4.toNat = a4.toNat % 2 ^ 51 := toNat_mask51 _
  have hc1 : c1.toNat = b1.toNat + e0.toNat / 2 ^ 51 := by
    have := UInt64.toNat_lt e0
    simp only [c1, UInt64.toNat_add, toNat_shr51]; omega
  have hc0 : c0.toNat = e0.toNat % 2 ^ 51 := toNat_mask51 _
  have := UInt64.toNat_lt h0
  have := UInt64.toNat_lt a1
  have := UInt64.toNat_lt a2
  have := UInt64.toNat_lt a3
  have := UInt64.toNat_lt a4
  have := UInt64.toNat_lt e0
  -- the carries keep the number but for the top one, which comes back times 19
  exact ⟨⟨by omega, by omega, by omega, by omega, by omega⟩,
    mod_eq_of_add (carry_val_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      ha1 hb0 ha2 hb1 ha3 hb2 ha4 hb3 he0 hb4 hc1 hc0)⟩

private theorem add_limbs_spec (f0 f1 f2 f3 f4 g0 g1 g2 g3 g4 : Nat)
    (hf : f0 < 2 ^ 51 ∧ f1 ≤ 2 ^ 51 ∧ f2 < 2 ^ 51 ∧ f3 < 2 ^ 51 ∧ f4 < 2 ^ 51)
    (hg : g0 < 2 ^ 51 ∧ g1 ≤ 2 ^ 51 ∧ g2 < 2 ^ 51 ∧ g3 < 2 ^ 51 ∧ g4 < 2 ^ 51) :
    ((f0 + g0) % 2 ^ 64 < 2 ^ 53 ∧ (f1 + g1) % 2 ^ 64 < 2 ^ 53 ∧
      (f2 + g2) % 2 ^ 64 < 2 ^ 53 ∧ (f3 + g3) % 2 ^ 64 < 2 ^ 53 ∧
      (f4 + g4) % 2 ^ 64 < 2 ^ 53) ∧
    val ((f0 + g0) % 2 ^ 64) ((f1 + g1) % 2 ^ 64) ((f2 + g2) % 2 ^ 64)
        ((f3 + g3) % 2 ^ 64) ((f4 + g4) % 2 ^ 64) =
      val f0 f1 f2 f3 f4 + val g0 g1 g2 g3 g4 := by
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega⟩, ?_⟩
  simp only [val, Nat.mul_add]; ac_rfl

private theorem sub_add_toNat (f t g : UInt64) (hf : f.toNat < 2 ^ 52) (ht : t.toNat < 2 ^ 52)
    (hg : g.toNat ≤ t.toNat) :
    ((f + t) - g).toNat = f.toNat + t.toNat - g.toNat := by
  have hadd : (f + t).toNat = f.toNat + t.toNat := by simp only [UInt64.toNat_add]; omega
  rw [UInt64.toNat_sub_of_le _ _ (by simp only [UInt64.le_iff_toNat_le, hadd]; omega), hadd]

private theorem sub_twoPrime0_toNat (f g : UInt64) (hf : f.toNat < 2 ^ 51) (hg : g.toNat < 2 ^ 51) :
    ((f + twoPrime0) - g).toNat = f.toNat + twoPrime0.toNat - g.toNat :=
  sub_add_toNat f twoPrime0 g (by omega) (by decide)
    (by simp only [twoPrime0, UInt64.reduceToNat]; omega)

private theorem sub_twoPrimeN_toNat (f g : UInt64) (hf : f.toNat ≤ 2 ^ 51) (hg : g.toNat ≤ 2 ^ 51) :
    ((f + twoPrimeN) - g).toNat = f.toNat + twoPrimeN.toNat - g.toNat :=
  sub_add_toNat f twoPrimeN g (by omega) (by decide)
    (by simp only [twoPrimeN, UInt64.reduceToNat]; omega)

private theorem sub_limbs_spec (f0 f1 f2 f3 f4 g0 g1 g2 g3 g4 : Nat)
    (hf : f0 < 2 ^ 51 ∧ f1 ≤ 2 ^ 51 ∧ f2 < 2 ^ 51 ∧ f3 < 2 ^ 51 ∧ f4 < 2 ^ 51)
    (hg : g0 < 2 ^ 51 ∧ g1 ≤ 2 ^ 51 ∧ g2 < 2 ^ 51 ∧ g3 < 2 ^ 51 ∧ g4 < 2 ^ 51) :
    (f0 + twoPrime0.toNat - g0 < 2 ^ 53 ∧ f1 + twoPrimeN.toNat - g1 < 2 ^ 53 ∧
      f2 + twoPrimeN.toNat - g2 < 2 ^ 53 ∧ f3 + twoPrimeN.toNat - g3 < 2 ^ 53 ∧
      f4 + twoPrimeN.toNat - g4 < 2 ^ 53) ∧
    val (f0 + twoPrime0.toNat - g0) (f1 + twoPrimeN.toNat - g1) (f2 + twoPrimeN.toNat - g2)
        (f3 + twoPrimeN.toNat - g3) (f4 + twoPrimeN.toNat - g4) =
      val f0 f1 f2 f3 f4 + 2 * prime - val g0 g1 g2 g3 g4 := by
  simp only [val, prime, twoPrime0, twoPrimeN, UInt64.reduceToNat]; omega

-- The sum of `f` and `g`, limb by limb, without a carry.
set_option mp.autoProve false in
public mp def feAdd (h : &mut Fe) (f g : &Fe)
    ensures Reduced f → Reduced g → Loose h' ∧ feVal h' = feVal f + feVal g : Unit := do
  h[0] := f[0] +% g[0]
  h[1] := f[1] +% g[1]
  h[2] := f[2] +% g[2]
  h[3] := f[3] +% g[3]
  h[4] := f[4] +% g[4]

mp prove feAdd by
  mp_vcgen
  case post =>
    intro hf hg
    simp only [Loose, feVal, Vector.getElem_set, Nat.reduceEqDiff, ↓reduceIte, UInt64.toNat_add]
    exact add_limbs_spec _ _ _ _ _ _ _ _ _ _ hf hg
  all_goals exfalso; omega

-- The difference of `f` and `g`, limb by limb, with twice the prime added so that no limb goes
-- below zero when `g` is reduced.
set_option mp.autoProve false in
public mp def feSub (h : &mut Fe) (f g : &Fe)
    ensures Reduced f → Reduced g → Loose h' ∧ feVal h' = feVal f + 2 * prime - feVal g :
    Unit := do
  h[0] := f[0] +% twoPrime0 -% g[0]
  h[1] := f[1] +% twoPrimeN -% g[1]
  h[2] := f[2] +% twoPrimeN -% g[2]
  h[3] := f[3] +% twoPrimeN -% g[3]
  h[4] := f[4] +% twoPrimeN -% g[4]

mp prove feSub by
  mp_vcgen
  case post =>
    intro hf hg
    simp only [Loose, feVal, Vector.getElem_set, Nat.reduceEqDiff, ↓reduceIte]
    rw [sub_twoPrime0_toNat _ _ hf.1 hg.1, sub_twoPrimeN_toNat _ _ hf.2.1 hg.2.1,
      sub_twoPrimeN_toNat _ _ (Nat.le_of_lt hf.2.2.1) (Nat.le_of_lt hg.2.2.1),
      sub_twoPrimeN_toNat _ _ (Nat.le_of_lt hf.2.2.2.1) (Nat.le_of_lt hg.2.2.2.1),
      sub_twoPrimeN_toNat _ _ (Nat.le_of_lt hf.2.2.2.2) (Nat.le_of_lt hg.2.2.2.2)]
    exact sub_limbs_spec _ _ _ _ _ _ _ _ _ _ hf hg
  all_goals exfalso; omega

-- The limbs of `h` carried into their widths, the carry out of the top limb back into the bottom
-- one times 19, and the bottom one carried once more, so that only the second limb may reach
-- `2^51`.
set_option mp.autoProve false in
mp def feCarry (h : &mut Fe)
    ensures CarryIn h → Reduced h' ∧ feVal h' % prime = feVal h % prime : Unit := do
  let mut h0 := h[0]
  let mut h1 := h[1]
  let mut h2 := h[2]
  let mut h3 := h[3]
  let mut h4 := h[4]
  h1 := h1 +% (h0 >>> limbBits)
  h0 := h0 &&& limbMask
  h2 := h2 +% (h1 >>> limbBits)
  h1 := h1 &&& limbMask
  h3 := h3 +% (h2 >>> limbBits)
  h2 := h2 &&& limbMask
  h4 := h4 +% (h3 >>> limbBits)
  h3 := h3 &&& limbMask
  h0 := h0 +% (h4 >>> limbBits) *% wrapFactor
  h4 := h4 &&& limbMask
  h1 := h1 +% (h0 >>> limbBits)
  h0 := h0 &&& limbMask
  h[0] := h0
  h[1] := h1
  h[2] := h2
  h[3] := h3
  h[4] := h4

mp prove feCarry by
  intro h
  vcgen [feCarry]
  case vc1 =>
    simp only [feCarry.Post, CarryIn, Reduced, feVal, Vector.getElem_set, Nat.reduceEqDiff,
      ↓reduceIte]
    intro hc
    exact carry _ _ _ _ _ hc
  all_goals exfalso; rename_i hneg; (try simp only [Scalar.toNat_u64, UInt64.reduceToNat] at hneg); omega

-- The product of `f` and `g`, reduced: the five columns of the schoolbook product, each product
-- in two words and each past `2^255` times 19, then carried.
set_option mp.autoProve false in
public mp def feMul (h : &mut Fe) (f g : &Fe)
    ensures Loose f → Loose g → Reduced h' ∧ feVal h' % prime = feVal f * feVal g % prime :
    Unit := do
  let f0 := f[0]
  let f1 := f[1]
  let f2 := f[2]
  let f3 := f[3]
  let f4 := f[4]
  let f1_19 := f1 *% wrapFactor
  let f2_19 := f2 *% wrapFactor
  let f3_19 := f3 *% wrapFactor
  let f4_19 := f4 *% wrapFactor
  let g0s := g[0] <<< splitShift
  let g1s := g[1] <<< splitShift
  let g2s := g[2] <<< splitShift
  let g3s := g[3] <<< splitShift
  let g4s := g[4] <<< splitShift
  let l0 := ((f0 *% g0s) >>> splitShift) +% ((f1_19 *% g4s) >>> splitShift) +% ((f2_19 *% g3s) >>> splitShift) +%
    ((f3_19 *% g2s) >>> splitShift) +% ((f4_19 *% g1s) >>> splitShift)
  let k0 := mulHi f0 g0s +% mulHi f1_19 g4s +% mulHi f2_19 g3s +% mulHi f3_19 g2s +%
    mulHi f4_19 g1s
  let l1 := ((f0 *% g1s) >>> splitShift) +% ((f1 *% g0s) >>> splitShift) +% ((f2_19 *% g4s) >>> splitShift) +%
    ((f3_19 *% g3s) >>> splitShift) +% ((f4_19 *% g2s) >>> splitShift)
  let k1 := mulHi f0 g1s +% mulHi f1 g0s +% mulHi f2_19 g4s +% mulHi f3_19 g3s +%
    mulHi f4_19 g2s
  let l2 := ((f0 *% g2s) >>> splitShift) +% ((f1 *% g1s) >>> splitShift) +% ((f2 *% g0s) >>> splitShift) +%
    ((f3_19 *% g4s) >>> splitShift) +% ((f4_19 *% g3s) >>> splitShift)
  let k2 := mulHi f0 g2s +% mulHi f1 g1s +% mulHi f2 g0s +% mulHi f3_19 g4s +% mulHi f4_19 g3s
  let l3 := ((f0 *% g3s) >>> splitShift) +% ((f1 *% g2s) >>> splitShift) +% ((f2 *% g1s) >>> splitShift) +%
    ((f3 *% g0s) >>> splitShift) +% ((f4_19 *% g4s) >>> splitShift)
  let k3 := mulHi f0 g3s +% mulHi f1 g2s +% mulHi f2 g1s +% mulHi f3 g0s +% mulHi f4_19 g4s
  let l4 := ((f0 *% g4s) >>> splitShift) +% ((f1 *% g3s) >>> splitShift) +% ((f2 *% g2s) >>> splitShift) +%
    ((f3 *% g1s) >>> splitShift) +% ((f4 *% g0s) >>> splitShift)
  let k4 := mulHi f0 g4s +% mulHi f1 g3s +% mulHi f2 g2s +% mulHi f3 g1s +% mulHi f4 g0s
  h[0] := l0 +% k4 *% wrapUpFactor
  h[1] := l1 +% k0 *% upFactor
  h[2] := l2 +% k1 *% upFactor
  h[3] := l3 +% k2 *% upFactor
  h[4] := l4 +% k3 *% upFactor
  feCarry (&mut h)

mp prove feMul by
  intro h f g
  vcgen [feMul]
  case vc1 => exact True.intro
  case vc2 =>
    simp only [feMul.Post, feCarry.Post, Reduced, CarryIn, feVal,
      Vector.getElem_set, Nat.reduceEqDiff, ↓reduceIte] at *
    intro hf hg
    obtain ⟨hb, hv⟩ := mulCols _ _ _ _ _ _ _ _ _ _ hf hg
    obtain ⟨hr, hv'⟩ := ‹_ → _ ∧ _› hb
    exact ⟨hr, hv'.trans hv⟩
  all_goals exfalso; rename_i hneg; (try simp only [Scalar.toNat_u64, UInt64.reduceToNat] at hneg); omega

-- The product of `f` and the constant 121665 of the ladder, reduced: each limb's product in two
-- words, as in `feMul`, with `249169920`, the constant shifted left by 11 bits.
set_option mp.autoProve false in
public mp def feMulA24 (h : &mut Fe) (f : &Fe)
    ensures Loose f → Reduced h' ∧ feVal h' % prime = feVal f * 121665 % prime : Unit := do
  let f0 := f[0]
  let f1 := f[1]
  let f2 := f[2]
  let f3 := f[3]
  let f4 := f[4]
  h[0] := ((f0 *% a24Split) >>> splitShift) +% mulHi f4 a24Split *% wrapUpFactor
  h[1] := ((f1 *% a24Split) >>> splitShift) +% mulHi f0 a24Split *% upFactor
  h[2] := ((f2 *% a24Split) >>> splitShift) +% mulHi f1 a24Split *% upFactor
  h[3] := ((f3 *% a24Split) >>> splitShift) +% mulHi f2 a24Split *% upFactor
  h[4] := ((f4 *% a24Split) >>> splitShift) +% mulHi f3 a24Split *% upFactor
  feCarry (&mut h)

/-- The limbs of a loose element times the constant of the ladder, on words, as `feMulA24`
computes them: each below the bound of a carry, and standing for the element's number times the
constant modulo the prime. Each limb's product is `split`, and the high parts move up a limb as in
`mulCols`. -/
public theorem mulA24Limbs (f0 f1 f2 f3 f4 : UInt64)
    (hf : f0.toNat < 2 ^ 53 ∧ f1.toNat < 2 ^ 53 ∧ f2.toNat < 2 ^ 53 ∧ f3.toNat < 2 ^ 53 ∧
      f4.toNat < 2 ^ 53) :
    let t0 := ((f0 * 249169920) >>> 11) + mulHi f4 249169920 * 76
    let t1 := ((f1 * 249169920) >>> 11) + mulHi f0 249169920 * 4
    let t2 := ((f2 * 249169920) >>> 11) + mulHi f1 249169920 * 4
    let t3 := ((f3 * 249169920) >>> 11) + mulHi f2 249169920 * 4
    let t4 := ((f4 * 249169920) >>> 11) + mulHi f3 249169920 * 4
    (t0.toNat < 2 ^ 62 ∧ t1.toNat < 2 ^ 62 ∧ t2.toNat < 2 ^ 62 ∧ t3.toNat < 2 ^ 62 ∧
      t4.toNat < 2 ^ 62) ∧
    val t0.toNat t1.toNat t2.toNat t3.toNat t4.toNat % prime =
      val f0.toNat f1.toNat f2.toNat f3.toNat f4.toNat * 121665 % prime := by
  intro t0 t1 t2 t3 t4
  obtain ⟨hf0, hf1, hf2, hf3, hf4⟩ := hf
  have hc : UInt64.toNat 249169920 = 121665 * 2 ^ 11 := rfl
  have s0 := split f0 _ _ hc
  have s1 := split f1 _ _ hc
  have s2 := split f2 _ _ hc
  have s3 := split f3 _ _ hc
  have s4 := split f4 _ _ hc
  -- each high part is below 121665, so no limb overflows
  have h0 : t0.toNat = ((f0 * 249169920) >>> 11).toNat + (mulHi f4 249169920).toNat * 76 := by
    simp only [t0, UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat]; omega
  have h1 : t1.toNat = ((f1 * 249169920) >>> 11).toNat + (mulHi f0 249169920).toNat * 4 := by
    simp only [t1, UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat]; omega
  have h2 : t2.toNat = ((f2 * 249169920) >>> 11).toNat + (mulHi f1 249169920).toNat * 4 := by
    simp only [t2, UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat]; omega
  have h3 : t3.toNat = ((f3 * 249169920) >>> 11).toNat + (mulHi f2 249169920).toNat * 4 := by
    simp only [t3, UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat]; omega
  have h4 : t4.toNat = ((f4 * 249169920) >>> 11).toNat + (mulHi f3 249169920).toNat * 4 := by
    simp only [t4, UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat]; omega
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega⟩, ?_⟩
  rw [h0, h1, h2, h3, h4, val_mul, ← s0.2, ← s1.2, ← s2.2, ← s3.2, ← s4.2]
  exact mod_eq_of_add (val_carried ..)

mp prove feMulA24 by
  intro h f
  vcgen [feMulA24]
  case vc1 => exact True.intro
  case vc2 =>
    simp only [feMulA24.Post, feCarry.Post, Reduced, CarryIn, feVal,
      Vector.getElem_set, Nat.reduceEqDiff, ↓reduceIte] at *
    intro hf
    obtain ⟨hb, hv⟩ := mulA24Limbs _ _ _ _ _ hf
    obtain ⟨hr, hv'⟩ := ‹_ → _ ∧ _› hb
    exact ⟨hr, hv'.trans hv⟩
  all_goals exfalso; rename_i hneg; (try simp only [Scalar.toNat_u64, UInt64.reduceToNat] at hneg); omega

-- `a` and `b` exchanged when `swap` is 1 and left when it is 0, by masks.
public mp def feCswap (a b : &mut Fe) (swap : Secret UInt64) : Unit := do
  let mask := 0 -% swap
  for i in 0...<5 do
    let t := mask &&& (a[i] ^^^ b[i])
    a[i] := a[i] ^^^ t
    b[i] := b[i] ^^^ t

-- `h` squared `n` times.
mp def feSqN (h : &mut Fe) (n : usize) requires n ≤ 100 : Unit := do
  let mut t : Fe := .replicate _ 0
  for _ in 0...<min n 100 do
    feMul (&mut t) (&h) (&h)
    h := t

-- The inverse of `z`, `z^(p-2)` by the chain of squarings and products that computes the
-- exponent `2^255 - 21` from `z^11` and `z^(2^5 - 1)`.
set_option mp.autoProve false in
public mp def feInvert (out : &mut Fe) (z : &Fe) : Unit := do
  let mut t0 : Fe := .replicate _ 0
  let mut t1 : Fe := .replicate _ 0
  let mut t2 : Fe := .replicate _ 0
  let mut t3 : Fe := .replicate _ 0
  let mut t4 : Fe := .replicate _ 0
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

mp prove feInvert by
  mp_vcgen
  all_goals first
    | exact True.intro
    | (simp only [feSqN.Pre]; decide)
    | (exfalso; (try simp only [Scalar.toNat_usize, Scalar.bound_usize] at *); omega)

-- The little-endian word of the four bytes of `s` from `b`.
set_option mp.autoProve false in
mp def load4 (s : &Arr UInt8 32) (b : usize) requires b ≤ 28 : UInt64 :=
  s[b].toUInt64 ||| (s[b + 1].toUInt64 <<< 8) ||| (s[b + 2].toUInt64 <<< 16) |||
    (s[b + 3].toUInt64 <<< 24)

mp prove load4 by
  mp_vcgen
  all_goals try simp only [load4.Pre, load4.Post, Scalar.toNat_usize, Scalar.bound_usize,
    Scalar.toNat_u64, UInt64.reduceToNat, sizeMax] at *
  all_goals first
    | exact True.intro
    | omega
    | (exfalso; omega)

-- The little-endian word of the eight bytes of `s` from `b`.
set_option mp.autoProve false in
mp def load8 (s : &Arr UInt8 32) (b : usize) requires b ≤ 24 : UInt64 :=
  load4 (&s) b ||| (load4 (&s) (b + 4) <<< 32)

mp prove load8 by
  mp_vcgen
  all_goals try simp only [load8.Pre, load8.Post, load4.Pre, Scalar.toNat_usize,
    Scalar.bound_usize, Scalar.toNat_u64, UInt64.reduceToNat, sizeMax] at *
  all_goals first
    | exact True.intro
    | omega
    | (exfalso; omega)

-- The field element of the u-coordinate `s`, its top bit masked: each limb cut from the eight
-- bytes that hold it. Limb `i` starts at bit `51 i`, which is bit `51 i % 8` of byte `51 i / 8`.
set_option mp.autoProve false in
public mp def feDecode (h : &mut Fe) (s : &Arr UInt8 32) : Unit := do
  h[0] := load8 (&s) 0 &&& limbMask
  h[1] := (load8 (&s) 6 >>> 3) &&& limbMask
  h[2] := (load8 (&s) 12 >>> 6) &&& limbMask
  h[3] := (load8 (&s) 19 >>> 1) &&& limbMask
  h[4] := (load8 (&s) 24 >>> 12) &&& limbMask

mp prove feDecode by
  mp_vcgen
  all_goals try simp only [feDecode.Pre, feDecode.Post, load8.Pre, Scalar.toNat_u64,
    UInt64.reduceToNat] at *
  all_goals first
    | exact True.intro
    | decide
    | (exfalso; omega)

-- The 32 bytes of the reduced element `f` modulo the prime. The carries of `f + 19` give `q`,
-- which is 1 exactly when `f` is at least the prime, and `f + 19 q` carried with its top carry
-- dropped is `f - q p`. The limbs are then packed into four words.
set_option mp.autoProve false in
public mp def feEncode (out : &mut Arr (Secret UInt8) 32) (f : &Fe) : Unit := do
  let mut h0 := f[0]
  let mut h1 := f[1]
  let mut h2 := f[2]
  let mut h3 := f[3]
  let mut h4 := f[4]
  let mut q := (h0 +% wrapFactor) >>> limbBits
  q := (h1 +% q) >>> limbBits
  q := (h2 +% q) >>> limbBits
  q := (h3 +% q) >>> limbBits
  q := (h4 +% q) >>> limbBits
  h0 := h0 +% wrapFactor *% q
  h1 := h1 +% (h0 >>> limbBits)
  h0 := h0 &&& limbMask
  h2 := h2 +% (h1 >>> limbBits)
  h1 := h1 &&& limbMask
  h3 := h3 +% (h2 >>> limbBits)
  h2 := h2 &&& limbMask
  h4 := h4 +% (h3 >>> limbBits)
  h3 := h3 &&& limbMask
  h4 := h4 &&& limbMask
  -- limb `i` goes to bit `51 i`, which is bit `51 i % 64` of word `51 i / 64`
  let w0 := h0 ||| (h1 <<< limbBits)
  let w1 := (h1 >>> 13) ||| (h2 <<< 38)
  let w2 := (h2 >>> 26) ||| (h3 <<< 25)
  let w3 := (h3 >>> 39) ||| (h4 <<< 12)
  for i in 0...<8 invariant _ _ => True do
    let sh := i.toUInt64 * 8
    out[i] := ((w0 >>> sh) &&& 255).toUInt8
    out[i + 8] := ((w1 >>> sh) &&& 255).toUInt8
    out[i + 16] := ((w2 >>> sh) &&& 255).toUInt8
    out[i + 24] := ((w3 >>> sh) &&& 255).toUInt8

private theorem u64_and_255_lt (x : UInt64) : (x &&& 255).toNat < 256 := by
  rw [UInt64.toNat_and]; exact Lib.and_255_lt _

mp prove feEncode by
  mp_vcgen
  -- each byte cut from a word is below 256, and each shift below 64
  all_goals first
    | exact True.intro
    | (exfalso; simp only [Scalar.toNat_u64, u64_and_255_lt, not_true_eq_false] at *; done)
    | (exfalso
       (try simp only [Scalar.toNat_u64, u64_and_255_lt] at *)
       (try have := Range.split_usize ‹_ = _ ++ _ :: _›)
       (try simp only [Range.toList, Scalar.toNat_usize, Scalar.bound,
         sizeMax, UInt64.toNat_mul, UInt64.toNat_ofNat', UInt64.reduceToNat] at *)
       omega)

end Millipede.Examples.X25519

mp unit

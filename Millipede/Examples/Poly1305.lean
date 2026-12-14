module

public import Millipede.Examples.CtA
public import Millipede.Lib.Bytes
public import Millipede.Examples.Rfc8439
public import Millipede.Examples.AeadFacts

/-!
# Poly1305 in limbs of 26 bits

Poly1305 computes modulo the prime `2^130 - 5`, and its accumulator and key are numbers of 130
bits, which a machine word does not hold. Small C implementations keep each such number as five
limbs of 26 bits in 64-bit words, and this module does the same: the product of two limbs is below
`2^52`, and a sum of five such products, each times five at most, stays below `2^64`. A reduction
modulo the prime uses `2^130 = 5` modulo the prime, so a carry out of the top limb comes back into
the bottom one times five.

The contract of `polyBlock` states that one block multiplies modulo the prime: the limbs after it
stand for the accumulator plus the block, times `r`, modulo `2^130 - 5`. The lemma `mulStep` proves
it on words, by showing that every product and column sum fits in 64 bits.
-/

set_option experimental.vcgen true
set_option mp.constantTime true

namespace Millipede.Examples.Aead

open Millipede Millipede.Lib Millipede.Examples.Ct Millipede.Examples.Rfc8439

/-- A word masked to its low byte is below 256, the obligation of a byte cut from a word. -/
@[grind .] public theorem toNat_and_255_lt (x : UInt64) : (x &&& 255).toNat < 256 :=
  Nat.lt_of_le_of_lt (UInt64.toNat_and x 255 ▸ Nat.and_le_right) (by decide)

/-- A word masked to its low 32 bits is below `2^32`, the obligation of a field of four bytes. -/
@[grind .] public theorem toNat_and_32_lt (x : UInt64) : (x &&& 4294967295).toNat < 2 ^ 32 :=
  Nat.lt_of_le_of_lt (UInt64.toNat_and x 4294967295 ▸ Nat.and_le_right) (by decide)

/-- The state of a Poly1305 computation: the accumulator and the clamped `r` as five limbs of 26
bits, and `s`, the second half of the one-time key, as four words of 32 bits. This is data, and
every field is secret. -/
public structure Poly where
  /-- the accumulator, five limbs of 26 bits -/
  acc : Arr (Secret UInt64) 5
  /-- the multiplier `r`, clamped, five limbs of 26 bits -/
  r : Arr (Secret UInt64) 5
  /-- the number `s` added at the end, four words of 32 bits -/
  pad : Arr (Secret UInt64) 4
  deriving Data

-- The number a secret little-endian field of four bytes holds. `LE4.get` of the library takes a
-- public field, and a function cannot be generic over a label, so this is its secret copy.
mp def inline le32 (x : Secret LE4) : Secret UInt64 :=
  ((x.bytes[3].toUInt64 <<< 8 ||| x.bytes[2].toUInt64) <<< 8 ||| x.bytes[1].toUInt64) <<< 8 |||
    x.bytes[0].toUInt64

/-! ## Numbers in limbs -/

/-- The number that five limbs of 26 bits stand for. -/
@[expose] public def val (l0 l1 l2 l3 l4 : Nat) : Nat :=
  l0 + 2 ^ 26 * l1 + 2 ^ 52 * l2 + 2 ^ 78 * l3 + 2 ^ 104 * l4

/-- The number an array of five limbs stands for. -/
@[expose] public def limbs (v : Vector UInt64 5) : Nat :=
  val v[0].toNat v[1].toNat v[2].toNat v[3].toNat v[4].toNat

/-- The bounds of the accumulator between blocks: every limb below `2^26`, except the second,
which the last carry may leave below `2^27`. -/
@[expose] public def AccBound (v : Vector UInt64 5) : Prop :=
  v[0].toNat < 2 ^ 26 ∧ v[1].toNat < 2 ^ 27 ∧ v[2].toNat < 2 ^ 26 ∧ v[3].toNat < 2 ^ 26 ∧
    v[4].toNat < 2 ^ 26

/-- The bounds of `r`: every limb below `2^26`. -/
@[expose] public def RBound (v : Vector UInt64 5) : Prop :=
  v[0].toNat < 2 ^ 26 ∧ v[1].toNat < 2 ^ 26 ∧ v[2].toNat < 2 ^ 26 ∧ v[3].toNat < 2 ^ 26 ∧
    v[4].toNat < 2 ^ 26

/-- The product of two numbers in limbs, as the code sums it in five columns, using `5 r` for the
products that pass `2^130`, which is five modulo the prime. The columns and the products past
`2^130` sum to the product. -/
public theorem limb_product (a0 a1 a2 a3 a4 r0 r1 r2 r3 r4 : Nat) :
    (a0*r0 + a1*(r4*5) + a2*(r3*5) + a3*(r2*5) + a4*(r1*5)) +
    2^26 * (a0*r1 + a1*r0 + a2*(r4*5) + a3*(r3*5) + a4*(r2*5)) +
    2^52 * (a0*r2 + a1*r1 + a2*r0 + a3*(r4*5) + a4*(r3*5)) +
    2^78 * (a0*r3 + a1*r2 + a2*r1 + a3*r0 + a4*(r4*5)) +
    2^104 * (a0*r4 + a1*r3 + a2*r2 + a3*r1 + a4*r0) +
    (2^130 - 5) * ((a1*r4 + a2*r3 + a3*r2 + a4*r1) + 2^26 * (a2*r4 + a3*r3 + a4*r2) +
      2^52 * (a3*r4 + a4*r3) + 2^78 * (a4*r4)) =
    val a0 a1 a2 a3 a4 * val r0 r1 r2 r3 r4 := by
  unfold val; grind

/-- A sum of five products of words and a carry, whose numbers fit in a word, is computed
exactly. -/
public theorem toNat_dot5 (x0 x1 x2 x3 x4 y0 y1 y2 y3 y4 c : UInt64)
    (h : x0.toNat * y0.toNat + x1.toNat * y1.toNat + x2.toNat * y2.toNat + x3.toNat * y3.toNat +
      x4.toNat * y4.toNat + c.toNat < 2^64) :
    (x0 * y0 + x1 * y1 + x2 * y2 + x3 * y3 + x4 * y4 + c).toNat = x0.toNat * y0.toNat +
      x1.toNat * y1.toNat + x2.toNat * y2.toNat + x3.toNat * y3.toNat + x4.toNat * y4.toNat +
      c.toNat := by
  simp only [UInt64.toNat_add, UInt64.toNat_mul]; omega

/-- A sum of five products of words, whose number fits in a word, is computed exactly. -/
public theorem toNat_dot5n (x0 x1 x2 x3 x4 y0 y1 y2 y3 y4 : UInt64)
    (h : x0.toNat * y0.toNat + x1.toNat * y1.toNat + x2.toNat * y2.toNat + x3.toNat * y3.toNat +
      x4.toNat * y4.toNat < 2^64) :
    (x0 * y0 + x1 * y1 + x2 * y2 + x3 * y3 + x4 * y4).toNat = x0.toNat * y0.toNat +
      x1.toNat * y1.toNat + x2.toNat * y2.toNat + x3.toNat * y3.toNat + x4.toNat * y4.toNat := by
  simp only [UInt64.toNat_add, UInt64.toNat_mul]; omega

/-- A word masked to 26 bits is its number modulo `2^26`. -/
public theorem toNat_mask26 (x : UInt64) : (x &&& 0x3ffffff).toNat = x.toNat % 2^26 := by
  rw [UInt64.toNat_and, show UInt64.toNat 0x3ffffff = 2^26 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

/-- A word shifted right by 26 bits is its number divided by `2^26`. -/
public theorem toNat_shr26 (x : UInt64) : (x >>> 26).toNat = x.toNat / 2^26 := by
  simp [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]

/-- A limb plus a block's limb times a limb of `r` is below `2^54`. -/
public theorem mul_lt54 {a b : Nat} (ha : a < 2^28) (hb : b < 2^26) : a * b < 2^54 :=
  Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le ha (Nat.le_of_lt hb) (by omega)) (by decide)

/-- A limb plus a block's limb times five times a limb of `r` is below `2^57`. -/
public theorem mul_lt57 {a b : Nat} (ha : a < 2^28) (hb : b < 2^29) : a * b < 2^57 :=
  Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le ha (Nat.le_of_lt hb) (by omega)) (by decide)

/-- The multiplication and reduction of one block, on words: `a` is the accumulator plus the
block, each limb below `2^28`, and `r` the multiplier, each limb below `2^26`. The limbs that
result are below `2^26`, except the second, below `2^27`, and their number is the product of the
numbers of `a` and `r` modulo the prime.

Every product and column sum fits in a word, so the code's arithmetic is exact. The carries keep
the number except the carry out of the top limb, which comes back times five, and the columns
differ from the product by a multiple of the prime, by `limb_product`. -/
public theorem mulStep (a0 a1 a2 a3 a4 r0 r1 r2 r3 r4 : UInt64)
    (ha : a0.toNat < 2^28 ∧ a1.toNat < 2^28 ∧ a2.toNat < 2^28 ∧ a3.toNat < 2^28 ∧ a4.toNat < 2^28)
    (hr : r0.toNat < 2^26 ∧ r1.toNat < 2^26 ∧ r2.toNat < 2^26 ∧ r3.toNat < 2^26 ∧ r4.toNat < 2^26) :
    let s1 := r1 * 5
    let s2 := r2 * 5
    let s3 := r3 * 5
    let s4 := r4 * 5
    let d0 := a0 * r0 + a1 * s4 + a2 * s3 + a3 * s2 + a4 * s1
    let d1 := a0 * r1 + a1 * r0 + a2 * s4 + a3 * s3 + a4 * s2 + (d0 >>> 26)
    let d2 := a0 * r2 + a1 * r1 + a2 * r0 + a3 * s4 + a4 * s3 + (d1 >>> 26)
    let d3 := a0 * r3 + a1 * r2 + a2 * r1 + a3 * r0 + a4 * s4 + (d2 >>> 26)
    let d4 := a0 * r4 + a1 * r3 + a2 * r2 + a3 * r1 + a4 * r0 + (d3 >>> 26)
    let e0 := (d0 &&& (0x3ffffff : UInt64)) + (d4 >>> 26) * 5
    let h0 := e0 &&& (0x3ffffff : UInt64)
    let h1 := (d1 &&& (0x3ffffff : UInt64)) + (e0 >>> 26)
    let h2 := d2 &&& (0x3ffffff : UInt64)
    let h3 := d3 &&& (0x3ffffff : UInt64)
    let h4 := d4 &&& (0x3ffffff : UInt64)
    (h0.toNat < 2^26 ∧ h1.toNat < 2^27 ∧ h2.toNat < 2^26 ∧ h3.toNat < 2^26 ∧ h4.toNat < 2^26) ∧
    val h0.toNat h1.toNat h2.toNat h3.toNat h4.toNat % prime =
      val a0.toNat a1.toNat a2.toNat a3.toNat a4.toNat *
        val r0.toNat r1.toNat r2.toNat r3.toNat r4.toNat % prime := by
  intro s1 s2 s3 s4 d0 d1 d2 d3 d4 e0 h0 h1 h2 h3 h4
  obtain ⟨ha0, ha1, ha2, ha3, ha4⟩ := ha
  obtain ⟨hr0, hr1, hr2, hr3, hr4⟩ := hr
  -- the multiples of `r` by five fit, and so does every product of a limb of each
  have hs1 : s1.toNat = r1.toNat * 5 := by simp only [s1, UInt64.toNat_mul]; simp; omega
  have hs2 : s2.toNat = r2.toNat * 5 := by simp only [s2, UInt64.toNat_mul]; simp; omega
  have hs3 : s3.toNat = r3.toNat * 5 := by simp only [s3, UInt64.toNat_mul]; simp; omega
  have hs4 : s4.toNat = r4.toNat * 5 := by simp only [s4, UInt64.toNat_mul]; simp; omega
  have := mul_lt54 ha0 hr0; have := mul_lt54 ha0 hr1; have := mul_lt54 ha0 hr2
  have := mul_lt54 ha0 hr3; have := mul_lt54 ha0 hr4; have := mul_lt54 ha1 hr0
  have := mul_lt54 ha1 hr1; have := mul_lt54 ha1 hr2; have := mul_lt54 ha1 hr3
  have := mul_lt54 ha2 hr0; have := mul_lt54 ha2 hr1; have := mul_lt54 ha2 hr2
  have := mul_lt54 ha3 hr0; have := mul_lt54 ha3 hr1; have := mul_lt54 ha4 hr0
  have := mul_lt57 ha1 (show s4.toNat < 2^29 by omega)
  have := mul_lt57 ha2 (show s3.toNat < 2^29 by omega)
  have := mul_lt57 ha2 (show s4.toNat < 2^29 by omega)
  have := mul_lt57 ha3 (show s2.toNat < 2^29 by omega)
  have := mul_lt57 ha3 (show s3.toNat < 2^29 by omega)
  have := mul_lt57 ha3 (show s4.toNat < 2^29 by omega)
  have := mul_lt57 ha4 (show s1.toNat < 2^29 by omega)
  have := mul_lt57 ha4 (show s2.toNat < 2^29 by omega)
  have := mul_lt57 ha4 (show s3.toNat < 2^29 by omega)
  have := mul_lt57 ha4 (show s4.toNat < 2^29 by omega)
  -- each column sum and its carry fits in a word
  have hd0 : d0.toNat = _ := toNat_dot5n a0 a1 a2 a3 a4 r0 s4 s3 s2 s1 (by omega)
  have hd1 : d1.toNat = _ :=
    toNat_dot5 a0 a1 a2 a3 a4 r1 r0 s4 s3 s2 (d0 >>> 26) (by simp only [toNat_shr26]; omega)
  simp only [toNat_shr26] at hd1
  have hd2 : d2.toNat = _ :=
    toNat_dot5 a0 a1 a2 a3 a4 r2 r1 r0 s4 s3 (d1 >>> 26) (by simp only [toNat_shr26]; omega)
  simp only [toNat_shr26] at hd2
  have hd3 : d3.toNat = _ :=
    toNat_dot5 a0 a1 a2 a3 a4 r3 r2 r1 r0 s4 (d2 >>> 26) (by simp only [toNat_shr26]; omega)
  simp only [toNat_shr26] at hd3
  have hd4 : d4.toNat = _ :=
    toNat_dot5 a0 a1 a2 a3 a4 r4 r3 r2 r1 r0 (d3 >>> 26) (by simp only [toNat_shr26]; omega)
  simp only [toNat_shr26] at hd4
  simp only [hs1, hs2, hs3, hs4] at *
  -- the carries are exact too, and every limb but the second ends below `2^26`
  have he0 : e0.toNat = d0.toNat % 2^26 + d4.toNat / 2^26 * 5 := by
    simp only [e0, UInt64.toNat_add, UInt64.toNat_mul, toNat_mask26, toNat_shr26,
      UInt64.reduceToNat]
    omega
  have hh0 : h0.toNat = e0.toNat % 2^26 := toNat_mask26 _
  have hh1 : h1.toNat = d1.toNat % 2^26 + e0.toNat / 2^26 := by
    simp only [h1, UInt64.toNat_add, toNat_mask26, toNat_shr26]
    omega
  have hh2 : h2.toNat = d2.toNat % 2^26 := toNat_mask26 _
  have hh3 : h3.toNat = d3.toNat % 2^26 := toNat_mask26 _
  have hh4 : h4.toNat = d4.toNat % 2^26 := toNat_mask26 _
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega⟩, ?_⟩
  -- the limbs after the carries and the product differ by a multiple of the prime
  have hp := limb_product a0.toNat a1.toNat a2.toNat a3.toNat a4.toNat r0.toNat r1.toNat
    r2.toNat r3.toNat r4.toNat
  have key : val h0.toNat h1.toNat h2.toNat h3.toNat h4.toNat + prime * (d4.toNat / 2^26 +
      ((a1.toNat * r4.toNat + a2.toNat * r3.toNat + a3.toNat * r2.toNat + a4.toNat * r1.toNat) +
        2^26 * (a2.toNat * r4.toNat + a3.toNat * r3.toNat + a4.toNat * r2.toNat) +
        2^52 * (a3.toNat * r4.toNat + a4.toNat * r3.toNat) + 2^78 * (a4.toNat * r4.toNat))) =
      val a0.toNat a1.toNat a2.toNat a3.toNat a4.toNat *
        val r0.toNat r1.toNat r2.toNat r3.toNat r4.toNat := by
    rw [← hp]; simp only [val, prime]; omega
  rw [← key, Nat.add_mul_mod_self_left]

/-- Two words cut at bit `a` of the first and joined below bit `b` of the second, which together
make 32, are the high part of the first plus the second shifted up: the bits do not overlap. -/
public theorem toNat_join (x y a b : UInt64) (hab : a.toNat + b.toNat = 32) (hx : x.toNat < 2^32)
    (hy : y.toNat < 2^32) :
    ((x >>> a) ||| (y <<< b)).toNat = x.toNat / 2 ^ a.toNat + y.toNat * 2 ^ b.toNat := by
  have hpow : 2 ^ 32 = 2 ^ a.toNat * 2 ^ b.toNat := by rw [← Nat.pow_add, hab]
  have hlo : x.toNat / 2 ^ a.toNat < 2 ^ b.toNat := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), Nat.mul_comm, ← hpow]; exact hx
  have hhi : y.toNat * 2 ^ b.toNat < 2 ^ 64 :=
    calc y.toNat * 2 ^ b.toNat < 2 ^ 32 * 2 ^ b.toNat :=
          Nat.mul_lt_mul_of_pos_right hy (Nat.two_pow_pos _)
      _ ≤ 2 ^ 32 * 2 ^ 32 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
      _ = 2 ^ 64 := by rw [← Nat.pow_add]
  rw [UInt64.toNat_or, UInt64.toNat_shiftRight, UInt64.toNat_shiftLeft,
    Nat.mod_eq_of_lt (show a.toNat < 64 by omega), Nat.mod_eq_of_lt (show b.toNat < 64 by omega),
    Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hhi, Nat.or_comm,
    ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt hlo, Nat.shiftLeft_eq, Nat.add_comm]

/-- The top limb of a block, its last 24 bits and the bit `2^128` above them. -/
public theorem toNat_top (x : UInt64) (hx : x.toNat < 2^32) :
    ((x >>> 8) ||| 0x1000000).toNat = x.toNat / 2 ^ 8 + 2 ^ 24 := by
  have hlo : x.toNat / 2 ^ 8 < 2 ^ 24 := by omega
  rw [UInt64.toNat_or, UInt64.toNat_shiftRight, show UInt64.toNat 0x1000000 = 1 <<< 24 from rfl,
    show UInt64.toNat 8 % 64 = 8 from rfl, Nat.shiftRight_eq_div_pow, Nat.or_comm,
    ← Nat.shiftLeft_add_eq_or_of_lt hlo]
  simp [Nat.shiftLeft_eq]; omega

/-- The limbs of a block of four words of 32 bits with the bit `2^128` above them: each below
`2^26`, and together the number of the block. -/
public theorem blockLimbs (t0 t1 t2 t3 : UInt64) (h0 : t0.toNat < 2^32) (h1 : t1.toNat < 2^32)
    (h2 : t2.toNat < 2^32) (h3 : t3.toNat < 2^32) :
    let l0 := t0 &&& (0x3ffffff : UInt64)
    let l1 := ((t0 >>> 26) ||| (t1 <<< 6)) &&& (0x3ffffff : UInt64)
    let l2 := ((t1 >>> 20) ||| (t2 <<< 12)) &&& (0x3ffffff : UInt64)
    let l3 := ((t2 >>> 14) ||| (t3 <<< 18)) &&& (0x3ffffff : UInt64)
    let l4 := (t3 >>> 8) ||| (0x1000000 : UInt64)
    l0.toNat < 2^26 ∧ l1.toNat < 2^26 ∧ l2.toNat < 2^26 ∧ l3.toNat < 2^26 ∧ l4.toNat < 2^26 ∧
    val l0.toNat l1.toNat l2.toNat l3.toNat l4.toNat =
      t0.toNat + 2^32 * t1.toNat + 2^64 * t2.toNat + 2^96 * t3.toNat + 2^128 := by
  intro l0 l1 l2 l3 l4
  have j1 := toNat_join t0 t1 26 6 (by decide) h0 h1
  have j2 := toNat_join t1 t2 20 12 (by decide) h1 h2
  have j3 := toNat_join t2 t3 14 18 (by decide) h2 h3
  have j4 := toNat_top t3 h3
  simp only [UInt64.reduceToNat, Nat.reducePow] at j1 j2 j3 j4
  have e0 : l0.toNat = t0.toNat % 2^26 := toNat_mask26 _
  have e1 : l1.toNat = (t0.toNat / 67108864 + t1.toNat * 64) % 2^26 := by
    simp only [l1, toNat_mask26, j1]
  have e2 : l2.toNat = (t1.toNat / 1048576 + t2.toNat * 4096) % 2^26 := by
    simp only [l2, toNat_mask26, j2]
  have e3 : l3.toNat = (t2.toNat / 16384 + t3.toNat * 262144) % 2^26 := by
    simp only [l3, toNat_mask26, j3]
  simp only [val, e0, e1, e2, e3, l4, j4]
  omega

/-- The limbs of `r` from four words of 32 bits: each below `2^26`, and together the number of the
words. -/
public theorem keyLimbs (t0 t1 t2 t3 : UInt64) (h0 : t0.toNat < 2^32) (h1 : t1.toNat < 2^32)
    (h2 : t2.toNat < 2^32) (h3 : t3.toNat < 2^32) :
    let l0 := t0 &&& (0x3ffffff : UInt64)
    let l1 := ((t0 >>> 26) ||| (t1 <<< 6)) &&& (0x3ffffff : UInt64)
    let l2 := ((t1 >>> 20) ||| (t2 <<< 12)) &&& (0x3ffffff : UInt64)
    let l3 := ((t2 >>> 14) ||| (t3 <<< 18)) &&& (0x3ffffff : UInt64)
    let l4 := t3 >>> 8
    l0.toNat < 2^26 ∧ l1.toNat < 2^26 ∧ l2.toNat < 2^26 ∧ l3.toNat < 2^26 ∧ l4.toNat < 2^26 ∧
    val l0.toNat l1.toNat l2.toNat l3.toNat l4.toNat =
      t0.toNat + 2^32 * t1.toNat + 2^64 * t2.toNat + 2^96 * t3.toNat := by
  intro l0 l1 l2 l3 l4
  have j1 := toNat_join t0 t1 26 6 (by decide) h0 h1
  have j2 := toNat_join t1 t2 20 12 (by decide) h1 h2
  have j3 := toNat_join t2 t3 14 18 (by decide) h2 h3
  have j4 : l4.toNat = t3.toNat / 2 ^ 8 := by
    simp [l4, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  simp only [UInt64.reduceToNat, Nat.reducePow] at j1 j2 j3 j4
  have e0 : l0.toNat = t0.toNat % 2^26 := toNat_mask26 _
  have e1 : l1.toNat = (t0.toNat / 67108864 + t1.toNat * 64) % 2^26 := by
    simp only [l1, toNat_mask26, j1]
  have e2 : l2.toNat = (t1.toNat / 1048576 + t2.toNat * 4096) % 2^26 := by
    simp only [l2, toNat_mask26, j2]
  have e3 : l3.toNat = (t2.toNat / 16384 + t3.toNat * 262144) % 2^26 := by
    simp only [l3, toNat_mask26, j3]
  simp only [val, e0, e1, e2, e3, j4]
  omega

-- The state for the one-time key whose eight words are the first eight of `otk`: `r` from the
-- first four, clamped and cut into limbs, and `s` from the next four.
set_option mp.autoProve false in
mp def polyInit (otk : &Arr (Secret UInt64) 16) (st : &mut Poly)
    ensures Words (nats otk) → RBound st'.r ∧ AccBound st'.acc ∧ limbs st'.acc = 0 ∧
      limbs st'.r = clamp (wordsNum ((nats otk).take 4)) ∧
      nats st'.pad = ((nats otk).drop 4).take 4 : Unit := do
  let t0 := otk[0] &&& 0x0fffffff
  let t1 := otk[1] &&& 0x0ffffffc
  let t2 := otk[2] &&& 0x0ffffffc
  let t3 := otk[3] &&& 0x0ffffffc
  st.r[0] := t0 &&& 0x3ffffff
  st.r[1] := ((t0 >>> 26) ||| (t1 <<< 6)) &&& 0x3ffffff
  st.r[2] := ((t1 >>> 20) ||| (t2 <<< 12)) &&& 0x3ffffff
  st.r[3] := ((t2 >>> 14) ||| (t3 <<< 18)) &&& 0x3ffffff
  st.r[4] := t3 >>> 8
  st.pad[0] := otk[4]
  st.pad[1] := otk[5]
  st.pad[2] := otk[6]
  st.pad[3] := otk[7]
  st.acc[0] := 0
  st.acc[1] := 0
  st.acc[2] := 0
  st.acc[3] := 0
  st.acc[4] := 0

mp prove polyInit by
  intro otk st
  vcgen [polyInit]
  all_goals try simp only [polyInit.Post, AccBound, RBound, limbs, Vector.getElem_set,
    Nat.reduceEqDiff, ↓reduceIte]
  case vc1 =>
    intro hw
    have hn : nats otk = [otk[0].toNat, otk[1].toNat, otk[2].toNat, otk[3].toNat, otk[4].toNat,
        otk[5].toNat, otk[6].toNat, otk[7].toNat, otk[8].toNat, otk[9].toNat, otk[10].toNat,
        otk[11].toNat, otk[12].toNat, otk[13].toNat, otk[14].toNat, otk[15].toNat] := by
      simp only [nats, toList_sixteen, List.map_cons, List.map_nil]
    rw [hn] at hw
    have w0 := hw otk[0].toNat (by simp)
    have w1 := hw otk[1].toNat (by simp)
    have w2 := hw otk[2].toNat (by simp)
    have w3 := hw otk[3].toNat (by simp)
    -- each word masked by the clamp is still a word
    have m : ∀ (x : UInt64) (c : Nat), c < 2 ^ 32 → (x.toNat &&& c) < 2 ^ 32 :=
      fun _ _ hc => Nat.and_lt_two_pow _ hc
    obtain ⟨b0, b1, b2, b3, b4, hv⟩ := keyLimbs (otk[0] &&& 268435455) (otk[1] &&& 268435452)
      (otk[2] &&& 268435452) (otk[3] &&& 268435452)
      (by rw [UInt64.toNat_and]; exact m _ _ (by decide))
      (by rw [UInt64.toNat_and]; exact m _ _ (by decide))
      (by rw [UInt64.toNat_and]; exact m _ _ (by decide))
      (by rw [UInt64.toNat_and]; exact m _ _ (by decide))
    refine ⟨⟨b0, b1, b2, b3, b4⟩, by simp, by simp [val], ?_, ?_⟩
    · rw [hv, hn]
      simp only [List.take, clamp_words w0 w1 w2 w3, UInt64.toNat_and, UInt64.reduceToNat]
    · rw [hn]; simp [nats, toList_four]
  all_goals exfalso; simp_all [Scalar.toNat]

-- One block of 16 bytes, given as four words of 32 bits, with the bit above its 128: the block
-- added to the accumulator, and the sum multiplied by `r` modulo the prime, its limbs carried
-- back below 26 bits except the second, which may exceed them by a little.
set_option mp.autoProve false in
mp def polyBlock (st : &mut Poly) (t0 t1 t2 t3 : Secret UInt64)
    ensures AccBound st.acc → RBound st.r → t0 < 2 ^ 32 → t1 < 2 ^ 32 → t2 < 2 ^ 32 →
      t3 < 2 ^ 32 → AccBound st'.acc ∧ st'.r = st.r ∧ st'.pad = st.pad ∧
      limbs st'.acc % prime = (limbs st.acc + t0 + 2 ^ 32 * t1 + 2 ^ 64 * t2 + 2 ^ 96 * t3 +
        2 ^ 128) * limbs st.r % prime : Unit := do
  let h0 := st.acc[0] +% (t0 &&& 0x3ffffff)
  let h1 := st.acc[1] +% (((t0 >>> 26) ||| (t1 <<< 6)) &&& 0x3ffffff)
  let h2 := st.acc[2] +% (((t1 >>> 20) ||| (t2 <<< 12)) &&& 0x3ffffff)
  let h3 := st.acc[3] +% (((t2 >>> 14) ||| (t3 <<< 18)) &&& 0x3ffffff)
  let h4 := st.acc[4] +% ((t3 >>> 8) ||| 0x1000000)
  let r0 := st.r[0]
  let r1 := st.r[1]
  let r2 := st.r[2]
  let r3 := st.r[3]
  let r4 := st.r[4]
  let s1 := r1 *% 5
  let s2 := r2 *% 5
  let s3 := r3 *% 5
  let s4 := r4 *% 5
  let d0 := h0 *% r0 +% h1 *% s4 +% h2 *% s3 +% h3 *% s2 +% h4 *% s1
  let d1 := h0 *% r1 +% h1 *% r0 +% h2 *% s4 +% h3 *% s3 +% h4 *% s2 +% (d0 >>> 26)
  let d2 := h0 *% r2 +% h1 *% r1 +% h2 *% r0 +% h3 *% s4 +% h4 *% s3 +% (d1 >>> 26)
  let d3 := h0 *% r3 +% h1 *% r2 +% h2 *% r1 +% h3 *% r0 +% h4 *% s4 +% (d2 >>> 26)
  let d4 := h0 *% r4 +% h1 *% r3 +% h2 *% r2 +% h3 *% r1 +% h4 *% r0 +% (d3 >>> 26)
  let e0 := (d0 &&& 0x3ffffff) +% (d4 >>> 26) *% 5
  st.acc[0] := e0 &&& 0x3ffffff
  st.acc[1] := (d1 &&& 0x3ffffff) +% (e0 >>> 26)
  st.acc[2] := d2 &&& 0x3ffffff
  st.acc[3] := d3 &&& 0x3ffffff
  st.acc[4] := d4 &&& 0x3ffffff

mp prove polyBlock by
  intro st t0 t1 t2 t3
  vcgen [polyBlock]
  all_goals try simp only [polyBlock.Post, AccBound, RBound, limbs, Vector.getElem_set,
    Nat.reduceEqDiff, ↓reduceIte]
  case vc1 =>
    intro hacc hr ht0 ht1 ht2 ht3
    -- the block's limbs, added to the accumulator's without overflow, are the `a` of `mulStep`
    obtain ⟨b0, b1, b2, b3, b4, hv⟩ := blockLimbs t0 t1 t2 t3 ht0 ht1 ht2 ht3
    obtain ⟨c0, c1, c2, c3, c4⟩ := hacc
    have e0 : (st.acc[0] + (t0 &&& 67108863)).toNat =
        st.acc[0].toNat + (t0 &&& 67108863).toNat := by rw [UInt64.toNat_add]; omega
    have e1 : (st.acc[1] + ((t0 >>> 26 ||| t1 <<< 6) &&& 67108863)).toNat =
        st.acc[1].toNat + ((t0 >>> 26 ||| t1 <<< 6) &&& 67108863).toNat := by
      rw [UInt64.toNat_add]; omega
    have e2 : (st.acc[2] + ((t1 >>> 20 ||| t2 <<< 12) &&& 67108863)).toNat =
        st.acc[2].toNat + ((t1 >>> 20 ||| t2 <<< 12) &&& 67108863).toNat := by
      rw [UInt64.toNat_add]; omega
    have e3 : (st.acc[3] + ((t2 >>> 14 ||| t3 <<< 18) &&& 67108863)).toNat =
        st.acc[3].toNat + ((t2 >>> 14 ||| t3 <<< 18) &&& 67108863).toNat := by
      rw [UInt64.toNat_add]; omega
    have e4 : (st.acc[4] + (t3 >>> 8 ||| 16777216)).toNat =
        st.acc[4].toNat + (t3 >>> 8 ||| 16777216).toNat := by rw [UInt64.toNat_add]; omega
    obtain ⟨mb, mv⟩ := mulStep _ _ _ _ _ _ _ _ _ _
      ⟨by rw [e0]; omega, by rw [e1]; omega, by rw [e2]; omega, by rw [e3]; omega, by rw [e4]; omega⟩
      hr
    refine ⟨mb, trivial, trivial, ?_⟩
    -- the number of `a` is the accumulator's plus the block's
    rw [mv, e0, e1, e2, e3, e4]
    congr 2
    simp only [val] at hv ⊢
    omega
  all_goals exfalso; simp_all [Scalar.toNat]

-- The little-endian word of the four bytes of `data` from `i`, a byte past the end of `data` read
-- as zero, which pads the last block.
set_option mp.autoProve false in
mp def wordAt (data : &[UInt8]) (i : usize) requires i ≤ 65536
    ensures result = padWord (data.toList.map UInt8.toNat) i : UInt64 := do
  let mut b : Arr UInt8 4 := #v[0, 0, 0, 0]
  -- the bytes before `k` are read, and the others are zero
  for k in 0...<4 invariant pref _ => ∀ j, j < 4 → (b'.toList.map UInt8.toNat).getD j 0 =
      if j < pref.length then (data.toList.map UInt8.toNat).getD (i + j) 0 else 0 do
    if i + k < data.len then b[k] := data[i + k]
  LE4.get ⟨b⟩

mp prove wordAt by
  mp_vcgen
  mp_case loop_entry =>
    rename_i j _
    rcases j with _ | _ | _ | _ | j <;> simp
  -- a byte in range is read into its place, and one past the end stays zero
  mp_case loop_step =>
    obtain ⟨rfl, -⟩ := Range.split_usize hsplit
    intro j hj
    have hb := hinv j hj
    simp only [List.length_append, List.length_singleton, Nat.lt_succ_iff_lt_or_eq] at hb ⊢
    by_cases hjk : j = pref.length
    · subst hjk
      first
        | rw [Rfc8439.getD_map_set]
          simp [Slice.toVector, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem ‹i + pref.length < data.toList.length›]
        | simp_all [List.getD_eq_getElem?_getD]
    · first
        | rw [Rfc8439.getD_map_set, if_neg hjk]; simp_all
        | simp_all
  -- the four bytes read are the word's
  mp_case loop_exit =>
    obtain ⟨hr, -⟩ := ‹LE4.get.Post _ _›
    have h0 := hinv 0 (by decide)
    have h1 := hinv 1 (by decide)
    have h2 := hinv 2 (by decide)
    have h3 := hinv 3 (by decide)
    simp only [length_range_usize, toList_four b', List.map_cons, List.map_nil,
      List.getD_cons_zero, List.getD_cons_succ] at h0 h1 h2 h3
    simp only [wordAt.Post, hr, Rfc8439.decodeLE_eq_leNum, toList_four b', List.map_cons,
      List.map_nil, Rfc8439.padWord, h0, h1, h2, h3]
    simp
  all_goals (try have := Range.split_usize ‹_ = _ ++ _ :: _›)
  all_goals simp_all [sizeMax, wordAt.Pre, LE4.get.Pre]
  all_goals omega

-- The blocks of `data`, the last one padded with zero bytes.
set_option mp.autoProve false in
mp def polyPadded (st : &mut Poly) (data : &[UInt8]) requires data.len ≤ 65536
    ensures AccBound st.acc → RBound st.r → AccBound st'.acc ∧ st'.r = st.r ∧ st'.pad = st.pad ∧
      limbs st'.acc % prime = macBlocks (limbs st.r) ((data.len + 15) / 16)
        (data.toList.map UInt8.toNat ++ pad16 (data.toList.map UInt8.toNat)) (limbs st.acc % prime) :
    Unit := do
  -- the blocks before `j` are accumulated, and `r` and `s` are as they were
  for j in 0...<min ((data.len + 15) / 16) 4096 invariant pref _ =>
      AccBound st.acc → RBound st.r → AccBound st'.acc ∧ st'.r = st.r ∧ st'.pad = st.pad ∧
        limbs st'.acc % prime = macBlocks (limbs st.r) (min pref.length ((data.len + 15) / 16))
          (data.toList.map UInt8.toNat ++ pad16 (data.toList.map UInt8.toNat))
          (limbs st.acc % prime) do
    let i := j * 16
    let i4 := i + 4
    let i8 := i + 8
    let i12 := i + 12
    let t0 := wordAt data i
    let t1 := wordAt data i4
    let t2 := wordAt data i8
    let t3 := wordAt data i12
    polyBlock (&mut st) t0 t1 t2 t3

mp prove polyPadded by
  mp_vcgen
  mp_case loop_entry => simp [macBlocks]
  -- each block is the four words `wordAt` reads, which `polyBlock` accumulates
  mp_case loop_step =>
    have hs := Range.split_usize hsplit
    first
      | rw [Rfc8439.min_range_of_le hsplit (by simp_all)]; exact hinv
      | constructor <;> simp_all [Slice.len, polyPadded.Pre, sizeMax] <;> omega
      | rename_i _ e0 _ w0 _ e1 _ w1 _ e2 _ w2 e3 w3 _ _ hb
        intro hA hR
        obtain ⟨hA', hr', hp', hacc⟩ := hinv hA hR
        obtain ⟨rfl, -⟩ := hs
        have hlt : pref.length < (data.toList.length + 15) / 16 := by simp_all
        simp only [Slice.toList_toVector, and_self, ite_true] at e0 e1 e2 e3
        simp only [wordAt.Post, e0, e1, e2, e3] at w0 w1 w2 w3
        simp only [polyBlock.Post] at hb
        have hw := Rfc8439.padWord_lt (data.toList.map UInt8.toNat) (by simp; exact fun a _ => a.toNat_lt)
        obtain ⟨hb1, hb2, hb3, hb4⟩ := hb hA' (hr' ▸ hR) (by rw [w0]; exact hw _)
          (by rw [w1]; exact hw _) (by rw [w2]; exact hw _) (by rw [w3]; exact hw _)
        refine ⟨hb1, hb2.trans hr', hb3.trans hp', ?_⟩
        rw [hr'] at hb4
        simp only [List.length_append, List.length_singleton, Nat.min_eq_left (Nat.le_of_lt hlt),
          Nat.min_eq_left (Nat.succ_le_of_lt hlt)] at hacc ⊢
        exact Rfc8439.padded_step (by simpa using hlt) hacc ⟨w0, w1, w2, w3⟩ hb4
  mp_case loop_exit =>
    simp only [length_range_usize] at hinv
    rwa [Nat.min_eq_right (by simp_all [polyPadded.Pre, Slice.len]; omega)] at hinv
  all_goals (try have := Range.split_usize ‹_ = _ ++ _ :: _›)
  all_goals simp_all [sizeMax, polyPadded.Pre, wordAt.Pre, polyBlock.Pre, Slice.len]
  all_goals omega

-- The tag of the state as four words of 32 bits: the accumulator carried fully, reduced modulo
-- the prime by a selection without a branch, and added to `s` modulo `2^128`.
mp def polyFinish (st : &Poly) (tag : &mut Arr (Secret UInt64) 4) : Unit := do
  -- carry every limb below 26 bits, the carry out of the top limb back into the bottom one
  let mut h0 := st.acc[0]
  let mut h1 := st.acc[1]
  let mut h2 := st.acc[2] +% (h1 >>> 26)
  h1 := h1 &&& 0x3ffffff
  let mut h3 := st.acc[3] +% (h2 >>> 26)
  h2 := h2 &&& 0x3ffffff
  let mut h4 := st.acc[4] +% (h3 >>> 26)
  h3 := h3 &&& 0x3ffffff
  h0 := h0 +% (h4 >>> 26) *% 5
  h4 := h4 &&& 0x3ffffff
  h1 := h1 +% (h0 >>> 26)
  h0 := h0 &&& 0x3ffffff
  -- `g` is the accumulator plus 5 minus `2^130`, whose top bit is set when the accumulator is
  -- below the prime
  let g0 := h0 +% 5
  let g1 := h1 +% (g0 >>> 26)
  let g2 := h2 +% (g1 >>> 26)
  let g3 := h3 +% (g2 >>> 26)
  let g4 := (h4 +% (g3 >>> 26)) -% 0x4000000
  let keep := ctIsZero (g4 >>> 63)
  h0 := ctSelect keep (g0 &&& 0x3ffffff) h0
  h1 := ctSelect keep (g1 &&& 0x3ffffff) h1
  h2 := ctSelect keep (g2 &&& 0x3ffffff) h2
  h3 := ctSelect keep (g3 &&& 0x3ffffff) h3
  h4 := ctSelect keep (g4 &&& 0x3ffffff) h4
  -- the four words of 32 bits of the accumulator, each added to the word of `s` with the carry
  -- of the word below
  let f0 := ((h0 ||| (h1 <<< 26)) &&& 0xffffffff) +% st.pad[0]
  let f1 := (((h1 >>> 6) ||| (h2 <<< 20)) &&& 0xffffffff) +% st.pad[1] +% (f0 >>> 32)
  let f2 := (((h2 >>> 12) ||| (h3 <<< 14)) &&& 0xffffffff) +% st.pad[2] +% (f1 >>> 32)
  let f3 := (((h3 >>> 18) ||| (h4 <<< 8)) &&& 0xffffffff) +% st.pad[3] +% (f2 >>> 32)
  tag[0] := f0 &&& 0xffffffff
  tag[1] := f1 &&& 0xffffffff
  tag[2] := f2 &&& 0xffffffff
  tag[3] := f3 &&& 0xffffffff

#mp_open
end Millipede.Examples.Aead

mp unit

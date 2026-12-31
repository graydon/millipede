module

public import Millipede.Meta

/-!
# Constant-time `GF(2^255 - 19)` Field Arithmetic

This module provides constant-time `GF(2^255 - 19)` arithmetic using five 51-bit limbs in `UInt64`
words with `mulHi` for 128-bit schoolbook products, alongside pure Lean specifications (`val`,
`fadd`, `fsub`, `fmul`, `fneg`, `powBits`, `finv`, `fpow2523`) and `mp prove` functional
correctness contracts. Every operation is generic over a secrecy label `ℓ : Secrecy`.

## Theorem map

- Pure field identities (`fmul_comm`, `fneg_fneg`, `fmul_fneg_left`, `powBits_mod`, `powBits_lt_prime`)
  and bit-packing helpers (`val4_bit`, `leNum_append`, `leBytes_getElem`) feed callers in `X25519`
  and `Ed25519`.
- Private arithmetic and packing lemmas (`feCarry_post_eq`, `feMul_post_eq`, `feCanon_post_eq`,
  `feEncode_words`, `feDecode_post_eq`) discharge the `mp prove` postconditions of the exported
  constant-time operations (`feCarry` through `feDecode255`).
-/

set_option experimental.vcgen true
set_option mp.constantTime true

namespace Millipede.Lib.Crypto.Field25519

open Millipede

/-! ## Constants & Pure Specifications -/

/-- The prime `2^255 - 19` of `GF(2^255 - 19)`. -/
@[expose]
public def prime : Nat :=
  2 ^ 255 - 19

/-- Bit width of each field limb. -/
public abbrev limbBits : UInt64 :=
  51

/-- Low 51-bit limb mask (`2^51 - 1`). -/
public abbrev limbMask : UInt64 :=
  0x7ffffffffffff

/-- Wrap factor `19` from `2^255 ≡ 19 (mod prime)`. -/
public abbrev wrapFactor : UInt64 :=
  19

/-- Shift `64 - 53 = 11` before `mulHi` to extract bits `53..` of a 106-bit product. -/
public abbrev splitShift : UInt64 :=
  11

/-- Carry factor `4 = 2^53 / 2^51` between adjacent multiplication columns. -/
public abbrev upFactor : UInt64 :=
  4

/-- Bottom limb of `2 * prime`, `2 * (2^51 - 19)`. -/
public abbrev twoPrime0 : UInt64 :=
  4503599627370458

/-- Upper limbs `1..4` of `2 * prime`, `2 * (2^51 - 1)`. -/
public abbrev twoPrimeN : UInt64 :=
  4503599627370494

/-- Natural number encoded by little-endian bytes. -/
@[expose]
public def leNum (bs : List UInt8) : Nat :=
  bs.foldr (fun b acc => b.toNat + 256 * acc) 0

/-- Encode natural number `v` into `n` little-endian bytes modulo `256^n`. -/
@[expose]
public def leBytes : Nat → Nat → List UInt8
  | 0, _ => []
  | n + 1, v => UInt8.ofNat (v % 256) :: leBytes n (v / 256)

/-- Natural number represented by five 51-bit limbs. -/
@[expose]
public def val (l0 l1 l2 l3 l4 : Nat) : Nat :=
  l0 + 2 ^ 51 * l1 + 2 ^ 102 * l2 + 2 ^ 153 * l3 + 2 ^ 204 * l4

/-- Natural number represented by four 64-bit words, least significant first. -/
@[expose]
public def val4 (v : Vector UInt64 4) : Nat :=
  v[0].toNat + 2 ^ 64 * v[1].toNat + 2 ^ 128 * v[2].toNat + 2 ^ 192 * v[3].toNat

/-- Addition in `GF(prime)`. -/
@[expose]
public def fadd (a b : Nat) : Nat :=
  (a + b) % prime

/-- Subtraction in `GF(prime)`. -/
@[expose]
public def fsub (a b : Nat) : Nat :=
  (a % prime + prime - b % prime) % prime

/-- Multiplication in `GF(prime)`. -/
@[expose]
public def fmul (a b : Nat) : Nat :=
  (a * b) % prime

/-- Negation in `GF(prime)`. -/
@[expose]
public def fneg (a : Nat) : Nat :=
  fsub 0 a

/-- Modular exponentiation of `b` by the low `n` bits of `e`, starting from `acc`. -/
@[expose]
public def powBits (b e : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc =>
    let sq := fmul acc acc
    powBits b e n (if (e / 2 ^ n) % 2 = 1 then fmul sq b else sq)

/-- Field inverse `z^(p - 2) mod p`, giving `0` for `0`. -/
@[expose]
public def finv (z : Nat) : Nat :=
  powBits (z % prime) (prime - 2) 255 1

/-- Exponent `z^((p - 5) / 8) mod p` used in RFC 8032 point decompression. -/
@[expose]
public def fpow2523 (z : Nat) : Nat :=
  powBits (z % prime) ((prime - 5) / 8) 252 1

/-- Five-limb `GF(2^255 - 19)` representation. This is data. -/
public structure Fe where
  /-- Bits `0..50`. -/
  l0 : UInt64
  /-- Bits `51..101`. -/
  l1 : UInt64
  /-- Bits `102..152`. -/
  l2 : UInt64
  /-- Bits `153..203`. -/
  l3 : UInt64
  /-- Bits `204..254`. -/
  l4 : UInt64
  deriving Data

/-- Mathematical value of a `Fe`. -/
@[expose]
public def feVal (f : Fe) : Nat :=
  val f.l0.toNat f.l1.toNat f.l2.toNat f.l3.toNat f.l4.toNat

/-- Uniform upper bound predicate on every limb of `f`. -/
@[expose]
public def FeBound (b : Nat) (f : Fe) : Prop :=
  f.l0.toNat < b ∧ f.l1.toNat < b ∧ f.l2.toNat < b ∧ f.l3.toNat < b ∧ f.l4.toNat < b

/-- Weakly reduced field element (`limbs < 2^51 + 2^12`), uniform invariant across field ops. -/
@[expose]
public def FeWeak (f : Fe) : Prop :=
  FeBound (2 ^ 51 + 2 ^ 12) f

/-- Loose field element (`limbs < 2^53`), input bound for `feMul`. -/
@[expose]
public def FeLoose (f : Fe) : Prop :=
  FeBound (2 ^ 53) f

/-- Single-carry input bound (`limbs < 2^60`). -/
@[expose]
public def FeCarryIn (f : Fe) : Prop :=
  FeBound (2 ^ 60) f

/-- Strictly reduced field element (`limbs < 2^51`). -/
@[expose]
public def FeReduced (f : Fe) : Prop :=
  FeBound (2 ^ 51) f

/-- Output bound of one `feCarry` pass (`l1 < 2^51 + 2`, all other limbs `< 2^51`). -/
@[expose]
public def FeCarryOut (f : Fe) : Prop :=
  f.l0.toNat < 2 ^ 51 ∧
    f.l1.toNat < 2 ^ 51 + 2 ∧ f.l2.toNat < 2 ^ 51 ∧ f.l3.toNat < 2 ^ 51 ∧ f.l4.toNat < 2 ^ 51

/-- Precondition for 5-term split column accumulation `mulCol`. -/
@[expose]
public def MulColPre (x0 x1 x2 x3 x4 y0 y1 y2 y3 y4 : Nat) : Prop :=
  x0 < 2 ^ 53 ∧
    x1 < 2 ^ 53 ∧
    x2 < 2 ^ 53 ∧
    x3 < 2 ^ 53 ∧ x4 < 2 ^ 53 ∧ y0 < 2 ^ 58 ∧ y1 < 2 ^ 58 ∧ y2 < 2 ^ 58 ∧ y3 < 2 ^ 58 ∧ y4 < 2 ^ 58

/-- Postcondition for `mulCol`. -/
@[expose]
public def MulColPost (x0 x1 x2 x3 x4 y0 y1 y2 y3 y4 lo hi : Nat) : Prop :=
  lo < 5 * 2 ^ 53 ∧
    hi < 5 * 2 ^ 58 ∧ lo + 2 ^ 53 * hi = x0 * y0 + x1 * y1 + x2 * y2 + x3 * y3 + x4 * y4

/-- Postcondition for `feDecode255`: decoded reduced coordinate, sign bit, and canonical flag. -/
public abbrev FeDecode255Post (y : Fe) (signOut ok : Nat) (s : Arr UInt8 32) : Prop :=
  FeReduced y ∧
    (signOut = 0 ∨ signOut = 1) ∧
    (ok = 0 ∨ ok = 1) ∧
    feVal y = leNum s.toList % 2 ^ 255 ∧
    signOut = leNum s.toList / 2 ^ 255 ∧ (ok = 1 ↔ leNum s.toList % 2 ^ 255 < prime)

/-! ## Pure Mathematical & `UInt64` Lemmas -/

/-- A carry-reduced element satisfies the weak limb bound. -/
public theorem feWeak_of_carryOut {f : Fe} (h : FeCarryOut f) : FeWeak f := by
  dsimp only [FeCarryOut, FeWeak, FeBound] at *
  omega

/-- A strictly reduced element satisfies the weak limb bound. -/
public theorem feWeak_of_reduced {f : Fe} (h : FeReduced f) : FeWeak f := by
  dsimp only [FeReduced, FeWeak, FeBound] at *
  omega

/-- A weakly reduced element satisfies the loose multiplication bound. -/
public theorem feLoose_of_weak {f : Fe} (h : FeWeak f) : FeLoose f := by
  dsimp only [FeWeak, FeLoose, FeBound] at *
  omega

/-- A weakly reduced element satisfies the single-carry input bound. -/
public theorem feCarryIn_of_weak {f : Fe} (h : FeWeak f) : FeCarryIn f := by
  dsimp only [FeWeak, FeCarryIn, FeBound] at *
  omega

/-- A loose element satisfies the single-carry input bound. -/
public theorem feCarryIn_of_loose {f : Fe} (h : FeLoose f) : FeCarryIn f := by
  dsimp only [FeLoose, FeCarryIn, FeBound] at *
  omega

/-- Field multiplication is commutative. -/
public theorem fmul_comm (a b : Nat) : fmul a b = fmul b a := by simp [fmul, Nat.mul_comm]

/-- Left factor reduction modulo `prime` does not change a product modulo `prime`. -/
public theorem mod_mul_left (a b : Nat) : (a % prime * b) % prime = (a * b) % prime := by
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

/-- Right factor reduction modulo `prime` does not change a product modulo `prime`. -/
public theorem mod_mul_right (a b : Nat) : (a * (b % prime)) % prime = (a * b) % prime := by
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

private theorem fneg_eq (a : Nat) : fneg a = if a % prime = 0 then 0 else prime - a % prime := by
  have hlt := Nat.mod_lt a (by decide : 0 < prime)
  simp only [fneg, fsub, Nat.zero_mod, Nat.zero_add]
  split
  next h => simp [h]
  next h => exact Nat.mod_eq_of_lt (by omega)

/-- Double negation reduces to `a % prime`. -/
public theorem fneg_fneg (a : Nat) : fneg (fneg a) = a % prime := by
  have hlt := Nat.mod_lt a (by decide : 0 < prime)
  rw [fneg_eq, fneg_eq]
  by_cases ha : a % prime = 0
  · simp [ha]
  · have hpos : prime - a % prime < prime := by omega
    simp [ha, Nat.mod_eq_of_lt hpos, show prime - a % prime ≠ 0 by omega]
    omega

/-- Negation pulls out of the left factor of field multiplication. -/
public theorem fmul_fneg_left (a b : Nat) : fmul (fneg a) b = fneg (fmul a b) := by
  have ha := Nat.mod_lt a (by decide : 0 < prime)
  have hq := Nat.div_add_mod a prime
  have hdiv : (prime - a % prime) * b + a % prime * b = prime * b := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt ha)]
  dsimp only [fmul]
  simp only [fneg_eq, Nat.mod_mod]
  by_cases h : a % prime = 0
  · have hm : (a * b) % prime = 0 := by rw [← mod_mul_left, h, Nat.zero_mul, Nat.zero_mod]
    simp [h, hm]
  · simp only [h, ↓reduceIte]
    have hsum : (((prime - a % prime) * b) % prime + (a * b) % prime) % prime = 0 := by
      rw [← Nat.add_mod]
      have eq1 : (prime - a % prime) * b + a * b = prime * (b + a / prime * b) := by
        rw [show a * b = (prime * (a / prime) + a % prime) * b by rw [hq], Nat.add_mul,
          Nat.mul_assoc, Nat.add_comm (prime * (a / prime * b)) _, ← Nat.add_assoc, hdiv, ←
          Nat.mul_add]
      rw [eq1, Nat.mul_mod_right]
    have hlt1 := Nat.mod_lt ((prime - a % prime) * b) (by decide : 0 < prime)
    have hlt2 := Nat.mod_lt (a * b) (by decide : 0 < prime)
    by_cases hmb : (a * b) % prime = 0
    · simp only [hmb, ↓reduceIte]
      rw [hmb, Nat.add_zero, Nat.mod_eq_of_lt hlt1] at hsum
      exact hsum
    · simp only [hmb, ↓reduceIte]
      by_cases hsum0 : ((prime - a % prime) * b) % prime + (a * b) % prime < prime
      · rw [Nat.mod_eq_of_lt hsum0] at hsum
        omega
      · have heq :
          ((prime - a % prime) * b) % prime + (a * b) % prime =
            (((prime - a % prime) * b) % prime + (a * b) % prime - prime) + prime * 1 := by
          omega
        rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)] at hsum
        omega

/-- Negation pulls out of the right factor of field multiplication. -/
public theorem fmul_fneg_right (a b : Nat) : fmul a (fneg b) = fneg (fmul a b) := by
  rw [fmul_comm, fmul_fneg_left, fmul_comm]

/-- The product of two negated field elements equals the product of the originals. -/
public theorem fneg_mul_fneg (a b : Nat) : fmul (fneg a) (fneg b) = fmul a b := by
  rw [fmul_fneg_left, fmul_fneg_right, fneg_fneg]
  exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide : 0 < prime))

/-- Reducing the accumulator modulo `prime` leaves `powBits` unchanged modulo `prime`. -/
public theorem powBits_mod (b e n a : Nat) :
    powBits b e n (a % prime) % prime = powBits b e n a % prime := by
  induction n generalizing a with
  | zero => exact Nat.mod_mod a prime
  | succ n _ => simp only [powBits, fmul, mod_mul_left, mod_mul_right]

/-- Reducing the base modulo `prime` leaves `powBits` unchanged. -/
public theorem powBits_base_mod (b e n a : Nat) : powBits (b % prime) e n a = powBits b e n a := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    simp only [powBits, fmul, mod_mul_right]
    exact ih _

/-- Any non-zero step count of `powBits` returns a value strictly below `prime`. -/
public theorem powBits_lt_prime (b e n a : Nat) : powBits b e (n + 1) a < prime := by
  induction n generalizing a with
  | zero =>
    simp only [powBits, fmul]
    split <;> exact Nat.mod_lt _ (by decide : 0 < prime)
  | succ n ih =>
    simp only [powBits]
    exact ih _

/-- Addition of `UInt64` values below `2^64` does not wrap. -/
public theorem u64_add_lt {a b : UInt64} (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [UInt64.toNat_add]
  exact Nat.mod_eq_of_lt h

/-- Subtraction of `UInt64` values with `b ≤ a` does not underflow. -/
public theorem u64_sub_le {a b : UInt64} (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat := by
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  rw [UInt64.toNat_sub, show 2 ^ 64 - b.toNat + a.toNat = (a.toNat - b.toNat) + 2 ^ 64 by omega,
    Nat.add_mod_right]
  exact Nat.mod_eq_of_lt (by omega)

/-- Multiplication of `UInt64` values whose product fits in `2^64` does not wrap. -/
public theorem u64_mul_lt {a b : UInt64} (h : a.toNat * b.toNat < 2 ^ 64) :
    (a * b).toNat = a.toNat * b.toNat := by
  rw [UInt64.toNat_mul]
  exact Nat.mod_eq_of_lt h

/-- Double XOR with the same mask cancels. -/
public theorem u64_xor_cancel (x y : UInt64) : x ^^^ (x ^^^ y) = y := by
  rw [← UInt64.xor_assoc, UInt64.xor_self, UInt64.zero_xor]

/-- Constant-time XOR selection chooses `a` when `c = 0` and `b` when `c = 1`. -/
public theorem ct_xor_select (c : UInt64) (hc : c = 0 ∨ c = 1) (a b : UInt64) :
    ((0 - c) &&& (a ^^^ b)) ^^^ a = if c = 0 then a else b := by
  rcases hc with rfl | rfl <;> apply UInt64.eq_of_toBitVec_eq <;>
    simp [BitVec.xor_comm, ← BitVec.xor_assoc]

/-- Bitwise complement on `UInt64` equals `2^64 - 1 - a.toNat`. -/
public theorem u64_toNat_not (a : UInt64) : (~~~a).toNat = 2 ^ 64 - 1 - a.toNat := by
  have hx := a.toNat_lt
  change (~~~a.toBitVec).toNat = 2 ^ 64 - 1 - a.toNat
  rw [BitVec.toNat_not, UInt64.toNat_toBitVec]

/-- Constant-time zero test yields `1` on `0` and `0` on any non-zero word. -/
public theorem ct_isZero64 (d : UInt64) : ((~~~d &&& (d - 1)) >>> 63) = if d = 0 then 1 else 0 := by
  by_cases h0 : d = 0
  · subst h0
    decide
  · have hdpos : 0 < d.toNat := Nat.pos_of_ne_zero fun hz => h0 (UInt64.toNat_inj.mp hz)
    have hlt := d.toNat_lt
    have h1 : (1 : UInt64).toNat = 1 := rfl
    have hbound : (~~~d &&& (d - 1)).toNat < 2 ^ 63 := by
      rw [UInt64.toNat_and]
      by_cases hhi : 2 ^ 63 ≤ d.toNat
      · calc
          (~~~d).toNat &&& (d - 1).toNat ≤ (~~~d).toNat := Nat.and_le_left
          _ = 2 ^ 64 - 1 - d.toNat := u64_toNat_not d
          _ < 2 ^ 63 := by omega
      · calc
          (~~~d).toNat &&& (d - 1).toNat ≤ (d - 1).toNat := Nat.and_le_right
          _ = d.toNat - 1 := by
            have hle : (1 : UInt64).toNat ≤ d.toNat := by omega
            rw [u64_sub_le hle, h1]
          _ < 2 ^ 63 := by omega
    simp only [h0, ↓reduceIte]
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_shiftRight, show (63 : UInt64).toNat % 64 = 63 by decide,
      Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_lt hbound

/-- Bitwise OR of two words is zero if and only if both words are zero. -/
public theorem u64_or_eq_zero (a b : UInt64) : (a ||| b) = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    have hnat : (a ||| b).toNat = 0 := by
      rw [h]
      rfl
    rw [UInt64.toNat_or, Nat.or_eq_zero_iff] at hnat
    exact ⟨UInt64.toNat_inj.mp hnat.1, UInt64.toNat_inj.mp hnat.2⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-! ## Limb-Packing & Bit-Slice Kit -/

private theorem u64_ofNat_toNat {n : Nat} (hn : n < 2 ^ 64) : (UInt64.ofNat n).toNat = n :=
  UInt64.toNat_ofNat_of_lt' (Nat.lt_of_lt_of_eq hn (by decide))

private theorem u64_and_mask51 (x : UInt64) : (x &&& limbMask).toNat = x.toNat % 2 ^ 51 := by
  rw [UInt64.toNat_and, show limbMask.toNat = 2 ^ 51 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]

private theorem u64_and_mask53 (x : UInt64) :
    (x &&& (0x1fffffffffffff : UInt64)).toNat = x.toNat % 2 ^ 53 := by
  rw [UInt64.toNat_and, show (0x1fffffffffffff : UInt64).toNat = 2 ^ 53 - 1 by decide,
    Nat.and_two_pow_sub_one_eq_mod]

private theorem u64_shr_const (x : UInt64) {k : Nat} (hk : k < 64) :
    (x >>> UInt64.ofNat k).toNat = x.toNat / 2 ^ k := by
  rw [UInt64.toNat_shiftRight, u64_ofNat_toNat (by omega), Nat.mod_eq_of_lt hk,
    Nat.shiftRight_eq_div_pow]

private theorem u64_shl_mod (x : UInt64) {k : Nat} (hk : k < 64) :
    (x <<< UInt64.ofNat k).toNat = 2 ^ k * (x.toNat % 2 ^ (64 - k)) := by
  rw [UInt64.toNat_shiftLeft, u64_ofNat_toNat (by omega), Nat.mod_eq_of_lt hk, Nat.shiftLeft_eq]
  have hpow : 2 ^ 64 = 2 ^ (64 - k) * 2 ^ k := by
    rw [← Nat.pow_add, Nat.sub_add_cancel (Nat.le_of_lt hk)]
  have hdm := Nat.div_add_mod x.toNat (2 ^ (64 - k))
  have hsplit :
    x.toNat * 2 ^ k = x.toNat % 2 ^ (64 - k) * 2 ^ k + 2 ^ 64 * (x.toNat / 2 ^ (64 - k)) := by
    calc
      x.toNat * 2 ^ k =
          (2 ^ (64 - k) * (x.toNat / 2 ^ (64 - k)) + x.toNat % 2 ^ (64 - k)) * 2 ^ k :=
        by rw [hdm]
      _ = x.toNat % 2 ^ (64 - k) * 2 ^ k + (2 ^ (64 - k) * 2 ^ k) * (x.toNat / 2 ^ (64 - k)) := by
        rw [Nat.add_mul, Nat.mul_right_comm, Nat.add_comm]
      _ = x.toNat % 2 ^ (64 - k) * 2 ^ k + 2 ^ 64 * (x.toNat / 2 ^ (64 - k)) := by rw [← hpow]
  have hlt : x.toNat % 2 ^ (64 - k) * 2 ^ k < 2 ^ 64 := by
    rw [hpow]
    exact Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.two_pow_pos _)
  rw [hsplit, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt, Nat.mul_comm]

private theorem u64_shr51 (x : UInt64) : (x >>> limbBits).toNat = x.toNat / 2 ^ 51 :=
  u64_shr_const x (k := 51) (by decide)

private theorem u64_shl11 {x : UInt64} (h : x.toNat < 2 ^ 53) :
    (x <<< splitShift).toNat = x.toNat * 2 ^ 11 := by
  rw [UInt64.toNat_shiftLeft, show splitShift.toNat % 64 = 11 by decide, Nat.shiftLeft_eq]
  exact Nat.mod_eq_of_lt (by omega)

/-- Proof-only bit-split parameters for combining two adjacent 64-bit words into a 51-bit limb. -/
private structure Pack51Spec (r l : Nat) : Prop where
  /-- Right shift width on the low word is below 64. -/
  rLt : r < 64
  /-- Left shift width on the high word is below 51. -/
  lLt : l < 51
  /-- Shift widths partition a 64-bit word. -/
  sumEq : r + l = 64

/-- Combine high bits of `lo` above bit `r` with low bits of `hi` shifted left by `l = 64 - r`
into a masked 51-bit limb. -/
private theorem u64_pack51 (lo hi : UInt64) {r l : Nat} (hspec : Pack51Spec r l) :
    (((lo >>> UInt64.ofNat r) + (hi <<< UInt64.ofNat l)) &&& limbMask).toNat =
      (lo.toNat / 2 ^ r + 2 ^ l * (hi.toNat % 2 ^ (51 - l))) % 2 ^ 51 := by
  have hr := hspec.rLt
  have hl := hspec.lLt
  have hrl := hspec.sumEq
  have ha : (lo >>> UInt64.ofNat r).toNat = lo.toNat / 2 ^ r := u64_shr_const lo hr
  have hb : (hi <<< UInt64.ofNat l).toNat = 2 ^ l * (hi.toNat % 2 ^ r) := by
    have h := u64_shl_mod hi (k := l) (by omega)
    simpa only [show 64 - l = r by omega] using h
  have hlo_div : lo.toNat / 2 ^ r < 2 ^ l := by
    have hlo_lt : lo.toNat < 2 ^ l * 2 ^ r := by
      rw [← Nat.pow_add, show l + r = 64 by omega]
      exact lo.toNat_lt
    exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have hhi_lt : 2 ^ l * (hi.toNat % 2 ^ r) + 2 ^ l ≤ 2 ^ 64 := by
    have h1 : hi.toNat % 2 ^ r + 1 ≤ 2 ^ r := Nat.mod_lt _ (Nat.two_pow_pos _)
    calc
      2 ^ l * (hi.toNat % 2 ^ r) + 2 ^ l = 2 ^ l * (hi.toNat % 2 ^ r + 1) := by
        rw [Nat.mul_add, Nat.mul_one]
      _ ≤ 2 ^ l * 2 ^ r := Nat.mul_le_mul_left _ h1
      _ = 2 ^ 64 := by rw [← Nat.pow_add, show l + r = 64 by omega]
  have hsum_lt : (lo >>> UInt64.ofNat r).toNat + (hi <<< UInt64.ofNat l).toNat < 2 ^ 64 := by
    rw [ha, hb]
    omega
  rw [u64_and_mask51, u64_add_lt hsum_lt, ha, hb]
  have hdvd : 2 ^ (51 - l) ∣ 2 ^ r := Nat.pow_dvd_pow 2 (by omega)
  have hmod := Nat.mod_mod_of_dvd hi.toNat hdvd
  have hdm := Nat.div_add_mod (hi.toNat % 2 ^ r) (2 ^ (51 - l))
  have hpow51 : 2 ^ l * 2 ^ (51 - l) = 2 ^ 51 := by
    rw [← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hl)]
  have hsplit :
    lo.toNat / 2 ^ r + 2 ^ l * (hi.toNat % 2 ^ r) =
      (lo.toNat / 2 ^ r + 2 ^ l * (hi.toNat % 2 ^ (51 - l))) +
        2 ^ 51 * ((hi.toNat % 2 ^ r) / 2 ^ (51 - l)) := by
    calc
      lo.toNat / 2 ^ r + 2 ^ l * (hi.toNat % 2 ^ r) =
          lo.toNat / 2 ^ r +
            2 ^ l *
              (2 ^ (51 - l) * ((hi.toNat % 2 ^ r) / 2 ^ (51 - l)) + hi.toNat % 2 ^ (51 - l)) :=
        by rw [← hmod, hdm]
      _ =
          (lo.toNat / 2 ^ r + 2 ^ l * (hi.toNat % 2 ^ (51 - l))) +
            (2 ^ l * 2 ^ (51 - l)) * ((hi.toNat % 2 ^ r) / 2 ^ (51 - l)) :=
        by
        rw [Nat.mul_add, ← Nat.mul_assoc]
        omega
      _ = _ := by rw [hpow51]
  rw [hsplit, Nat.add_mul_mod_self_left]

/-- Extracting the `q`-th 64-bit word from `val4 ws` via division by `2^(64*q)` and mod `2^64`. -/
private theorem val4_div_word (ws : Vector UInt64 4) {q : Nat} (hq : q < 4) :
    (val4 ws / 2 ^ (64 * q)) % 2 ^ 64 = ws[q].toNat := by
  dsimp only [val4]
  have h0 := ws[0].toNat_lt
  have h1 := ws[1].toNat_lt
  have h2 := ws[2].toNat_lt
  have h3 := ws[3].toNat_lt
  rcases q with _ | _ | _ | _ | q
  · have heq :
      ws[0].toNat + 2 ^ 64 * ws[1].toNat + 2 ^ 128 * ws[2].toNat + 2 ^ 192 * ws[3].toNat =
        ws[0].toNat + 2 ^ 64 * (ws[1].toNat + 2 ^ 64 * ws[2].toNat + 2 ^ 128 * ws[3].toNat) := by
      omega
    rw [show 64 * 0 = 0 by rfl, Nat.pow_zero, Nat.div_one, heq, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt h0]
  · have heq :
      (ws[0].toNat + 2 ^ 64 * ws[1].toNat + 2 ^ 128 * ws[2].toNat + 2 ^ 192 * ws[3].toNat) /
          2 ^ 64 =
        ws[1].toNat + 2 ^ 64 * (ws[2].toNat + 2 ^ 64 * ws[3].toNat) := by
      omega
    rw [show 64 * 1 = 64 by rfl, heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1]
  · have heq :
      (ws[0].toNat + 2 ^ 64 * ws[1].toNat + 2 ^ 128 * ws[2].toNat + 2 ^ 192 * ws[3].toNat) /
          2 ^ 128 =
        ws[2].toNat + 2 ^ 64 * ws[3].toNat := by
      omega
    rw [show 64 * 2 = 128 by rfl, heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h2]
  · have heq :
      (ws[0].toNat + 2 ^ 64 * ws[1].toNat + 2 ^ 128 * ws[2].toNat + 2 ^ 192 * ws[3].toNat) /
          2 ^ 192 =
        ws[3].toNat := by
      omega
    rw [show 64 * 3 = 192 by rfl, heq, Nat.mod_eq_of_lt h3]
  · omega

/-- Adding a non-overflowing increment to word `q` of `ws` adds `2^(64*q) * d.toNat` to `val4 ws`. -/
private theorem val4_set_add (ws : Vector UInt64 4) {q : Nat} (hq : q < 4) (d : UInt64)
    (hadd : (ws[q] + d).toNat = ws[q].toNat + d.toNat) :
    val4 (ws.set q (ws[q] + d)) = val4 ws + 2 ^ (64 * q) * d.toNat := by
  dsimp only [val4]
  rw [Vector.getElem_set, Vector.getElem_set, Vector.getElem_set, Vector.getElem_set]
  match q, hq, hadd with
  | 0, _,
    hadd =>
    simp only [↓reduceIte, show ¬(0 = 1) by decide, show ¬(0 = 2) by decide,
      show ¬(0 = 3) by decide, show 2 ^ (64 * 0) = 1 by decide]
    rw [hadd]
    omega
  | 1, _,
    hadd =>
    simp only [↓reduceIte, show ¬(1 = 0) by decide, show ¬(1 = 2) by decide,
      show ¬(1 = 3) by decide, show 2 ^ (64 * 1) = 2 ^ 64 by decide]
    rw [hadd]
    omega
  | 2, _,
    hadd =>
    simp only [↓reduceIte, show ¬(2 = 0) by decide, show ¬(2 = 1) by decide,
      show ¬(2 = 3) by decide, show 2 ^ (64 * 2) = 2 ^ 128 by decide]
    rw [hadd]
    omega
  | 3, _,
    hadd =>
    simp only [↓reduceIte, show ¬(3 = 0) by decide, show ¬(3 = 1) by decide,
      show ¬(3 = 2) by decide, show 2 ^ (64 * 3) = 2 ^ 192 by decide]
    rw [hadd]
    omega

/-- Bit `k` of a 4-word 256-bit integer `val4 e` matches the shifted bit extracted from `e[k / 64]`. -/
public theorem val4_bit (e : Vector UInt64 4) {k : Nat} (hk : k < 256) :
    ((e[k / 64] >>> UInt64.ofNat (k % 64)) &&& 1).toNat = (val4 e / 2 ^ k) % 2 := by
  have hr : k % 64 < 64 := Nat.mod_lt k (by decide)
  have hq : k / 64 < 4 := by omega
  rw [UInt64.toNat_and, show (1 : UInt64).toNat = 2 ^ 1 - 1 by decide,
    Nat.and_two_pow_sub_one_eq_mod, u64_shr_const _ hr, ← val4_div_word e hq]
  have hke : k = 64 * (k / 64) + k % 64 := by omega
  have hpow : 2 ^ 64 = 2 ^ (k % 64) * (2 * 2 ^ (63 - k % 64)) := by
    rw [← Nat.pow_succ', ← Nat.pow_add]
    congr 1
    omega
  conv =>
    rhs
    rw [hke, Nat.pow_add, ← Nat.div_div_eq_div_mul]
  let m := val4 e / 2 ^ (64 * (k / 64))
  have hdm := Nat.div_add_mod m (2 ^ 64)
  change (m % 2 ^ 64 / 2 ^ (k % 64)) % 2 = (m / 2 ^ (k % 64)) % 2
  conv =>
    rhs
    rw [← hdm, Nat.add_comm, hpow, Nat.mul_assoc,
      Nat.add_mul_div_left _ _ (Nat.two_pow_pos (k % 64)), Nat.mul_assoc 2,
      Nat.add_mul_mod_self_left]
  rw [hpow]

/-- Little-endian decoding distributes over list concatenation. -/
public theorem leNum_append (xs ys : List UInt8) :
    leNum (xs ++ ys) = leNum xs + 256 ^ xs.length * leNum ys := by
  induction xs with
  | nil => simp [leNum]
  | cons x xs
    ih =>
    simp only [leNum, List.foldr_cons, List.cons_append, List.length_cons] at ih ⊢
    rw [ih, Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm 256 (256 ^ xs.length), ← Nat.pow_succ,
      Nat.add_assoc]

private theorem list_take_succ {α : Type} (xs : List α) {i : Nat} (hi : i < xs.length) :
    xs.take (i + 1) = xs.take i ++ [xs[i]] := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => simp
    | succ
      i =>
      have hi' : i < xs.length := by
        simp at hi
        omega
      simp only [List.take_succ_cons, List.cons_append, ih hi', List.getElem_cons_succ]

/-- Extending a little-endian prefix by one byte adds `256^i * bs[i].toNat`. -/
public theorem leNum_take_succ (bs : List UInt8) {i : Nat} (hi : i < bs.length) :
    leNum (bs.take (i + 1)) = leNum (bs.take i) + 256 ^ i * bs[i].toNat := by
  rw [list_take_succ bs hi, leNum_append, List.length_take, Nat.min_eq_left (Nat.le_of_lt hi)]
  simp [leNum]

/-- `leBytes n v` always has length `n`. -/
public theorem leBytes_length (n v : Nat) : (leBytes n v).length = n := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => simp [leBytes, ih]

/-- Byte `i` of `leBytes n v` is `(v / 256^i) % 256`. -/
public theorem leBytes_getElem (n v i : Nat) (hi : i < n) :
    (leBytes n v)[i]'(by
          rw [leBytes_length]
          exact hi) =
      UInt8.ofNat ((v / 256 ^ i) % 256) := by
  induction n generalizing v i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [leBytes]
    | succ i =>
      simp only [leBytes, List.getElem_cons_succ, ih (v / 256) i (by omega), Nat.div_div_eq_div_mul,
        ← Nat.pow_succ']

/-- Proof-only postcondition for adding a non-overflowing carry into a 51-bit limb. -/
private structure LimbCarryStep (x c : UInt64) : Prop where
  /-- Exact 64-bit addition without wrap. -/
  addEq : (x + c).toNat = x.toNat + c.toNat
  /-- Low 51-bit remainder after masking. -/
  maskEq : ((x + c) &&& limbMask).toNat = (x.toNat + c.toNat) % 2 ^ 51
  /-- Carry quotient after shifting right by 51 bits. -/
  shrEq : ((x + c) >>> limbBits).toNat = (x.toNat + c.toNat) / 2 ^ 51

private theorem limb_carry_step {x c : UInt64} (h : x.toNat + c.toNat < 2 ^ 64) :
    LimbCarryStep x c := by
  have ha := u64_add_lt h
  exact ⟨ha, by rw [u64_and_mask51, ha], by rw [u64_shr51, ha]⟩

private theorem u64_add_sub_limb {a b c : UInt64} (ha : a.toNat + c.toNat < 2 ^ 64)
    (hb : b.toNat ≤ c.toNat) : (a + c - b).toNat = a.toNat + c.toNat - b.toNat := by
  have hsum := u64_add_lt ha
  rw [u64_sub_le (by omega), hsum]

private theorem u64_mul_wrap_eq {w : UInt64} (hw : w.toNat < 2 ^ 53) :
    (w * wrapFactor).toNat = 19 * w.toNat := by
  have h19n : (wrapFactor : UInt64).toNat = 19 := rfl
  have hlt : w.toNat * (wrapFactor : UInt64).toNat < 2 ^ 64 := by
    rw [h19n]
    omega
  rw [u64_mul_lt hlt, h19n, Nat.mul_comm]

private theorem u64_mul_wrap_lt {w : UInt64} (hw : w.toNat < 2 ^ 53) :
    (w * wrapFactor).toNat < 2 ^ 58 := by
  rw [u64_mul_wrap_eq hw]
  omega

/-- Proof-only split of a 53-by-58-bit product into low 53 bits and high quotient via `mulHi`. -/
private structure Mul53Split (x y : UInt64) : Prop where
  /-- Low 53-bit masked product fits in 53 bits. -/
  loLt : ((x * y) &&& (0x1fffffffffffff : UInt64)).toNat < 2 ^ 53
  /-- High shifted `mulHi` quotient fits in 58 bits. -/
  hiLt : (mulHi (x <<< splitShift) y).toNat < 2 ^ 58
  /-- Exact 111-bit product reconstruction from low and high parts. -/
  splitEq :
    ((x * y) &&& (0x1fffffffffffff : UInt64)).toNat + 2 ^ 53 * (mulHi (x <<< splitShift) y).toNat =
      x.toNat * y.toNat

private theorem mul53_split (x y : UInt64) (hx : x.toNat < 2 ^ 53) (hy : y.toNat < 2 ^ 58) :
    Mul53Split x y := by
  have hlo : ((x * y) &&& (0x1fffffffffffff : UInt64)).toNat = (x.toNat * y.toNat) % 2 ^ 53 := by
    rw [u64_and_mask53, UInt64.toNat_mul]
    exact Nat.mod_mod_of_dvd _ (by decide : 2 ^ 53 ∣ 2 ^ 64)
  have hhi : (mulHi (x <<< splitShift) y).toNat = (x.toNat * y.toNat) / 2 ^ 53 := by
    rw [toNat_mulHi, u64_shl11 hx,
      show x.toNat * 2 ^ 11 * y.toNat = (x.toNat * y.toNat) * 2 ^ 11 by rw [Nat.mul_right_comm],
      show (2 ^ 64 : Nat) = 2 ^ 53 * 2 ^ 11 by decide, Nat.mul_div_mul_right _ _ (by decide)]
  have hmul : x.toNat * y.toNat < 2 ^ 53 * 2 ^ 58 := Nat.mul_lt_mul_of_lt_of_lt hx hy
  refine ⟨?_, ?_, ?_⟩
  · rw [hlo]
    exact Nat.mod_lt _ (by decide)
  · rw [hhi]
    exact Nat.div_lt_of_lt_mul hmul
  · rw [hlo, hhi, Nat.add_comm]
    exact Nat.div_add_mod _ _

/-! ## Field-Operation Proof Helpers -/

private theorem feCarry_math (l0 l1 l2 l3 l4 : Nat) :
    let c0 := l0 / 2 ^ 51
    let r0 := l0 % 2 ^ 51
    let t1 := l1 + c0
    let c1 := t1 / 2 ^ 51
    let r1 := t1 % 2 ^ 51
    let t2 := l2 + c1
    let c2 := t2 / 2 ^ 51
    let r2 := t2 % 2 ^ 51
    let t3 := l3 + c2
    let c3 := t3 / 2 ^ 51
    let r3 := t3 % 2 ^ 51
    let t4 := l4 + c3
    let c4 := t4 / 2 ^ 51
    let r4 := t4 % 2 ^ 51
    let t0' := r0 + 19 * c4
    let c0' := t0' / 2 ^ 51
    let r0' := t0' % 2 ^ 51
    let r1' := r1 + c0'
    val r0' r1' r2 r3 r4 + prime * c4 = val l0 l1 l2 l3 l4 := by
  dsimp only [val, prime]
  have e0 := Nat.div_add_mod l0 (2 ^ 51)
  have e1 := Nat.div_add_mod (l1 + l0 / 2 ^ 51) (2 ^ 51)
  have e2 := Nat.div_add_mod (l2 + (l1 + l0 / 2 ^ 51) / 2 ^ 51) (2 ^ 51)
  have e3 := Nat.div_add_mod (l3 + (l2 + (l1 + l0 / 2 ^ 51) / 2 ^ 51) / 2 ^ 51) (2 ^ 51)
  have e4 :=
    Nat.div_add_mod (l4 + (l3 + (l2 + (l1 + l0 / 2 ^ 51) / 2 ^ 51) / 2 ^ 51) / 2 ^ 51) (2 ^ 51)
  have e5 :=
    Nat.div_add_mod
      (l0 % 2 ^ 51 +
        19 * ((l4 + (l3 + (l2 + (l1 + l0 / 2 ^ 51) / 2 ^ 51) / 2 ^ 51) / 2 ^ 51) / 2 ^ 51))
      (2 ^ 51)
  omega

private theorem feMulCarry_math (lo0 hi0 lo1 hi1 lo2 hi2 lo3 hi3 lo4 hi4 : Nat) :
    let t0 := lo0
    let r0 := t0 % 2 ^ 51
    let c0 := 4 * hi0 + t0 / 2 ^ 51
    let t1 := lo1 + c0
    let r1 := t1 % 2 ^ 51
    let c1 := 4 * hi1 + t1 / 2 ^ 51
    let t2 := lo2 + c1
    let r2 := t2 % 2 ^ 51
    let c2 := 4 * hi2 + t2 / 2 ^ 51
    let t3 := lo3 + c2
    let r3 := t3 % 2 ^ 51
    let c3 := 4 * hi3 + t3 / 2 ^ 51
    let t4 := lo4 + c3
    let r4 := t4 % 2 ^ 51
    let c4 := 4 * hi4 + t4 / 2 ^ 51
    let t0' := r0 + 19 * c4
    let r0' := t0' % 2 ^ 51
    let r1' := r1 + t0' / 2 ^ 51
    val r0' r1' r2 r3 r4 + prime * c4 =
      val (lo0 + 2 ^ 53 * hi0) (lo1 + 2 ^ 53 * hi1) (lo2 + 2 ^ 53 * hi2) (lo3 + 2 ^ 53 * hi3)
        (lo4 + 2 ^ 53 * hi4) := by
  dsimp only [val, prime]
  have e0 := Nat.div_add_mod lo0 (2 ^ 51)
  have e1 := Nat.div_add_mod (lo1 + (4 * hi0 + lo0 / 2 ^ 51)) (2 ^ 51)
  have e2 := Nat.div_add_mod (lo2 + (4 * hi1 + (lo1 + (4 * hi0 + lo0 / 2 ^ 51)) / 2 ^ 51)) (2 ^ 51)
  have e3 :=
    Nat.div_add_mod
      (lo3 + (4 * hi2 + (lo2 + (4 * hi1 + (lo1 + (4 * hi0 + lo0 / 2 ^ 51)) / 2 ^ 51)) / 2 ^ 51))
      (2 ^ 51)
  have e4 :=
    Nat.div_add_mod
      (lo4 +
        (4 * hi3 +
          (lo3 +
              (4 * hi2 + (lo2 + (4 * hi1 + (lo1 + (4 * hi0 + lo0 / 2 ^ 51)) / 2 ^ 51)) / 2 ^ 51)) /
            2 ^ 51))
      (2 ^ 51)
  have e5 :=
    Nat.div_add_mod
      (lo0 % 2 ^ 51 +
        19 *
          (4 * hi4 +
            (lo4 +
                (4 * hi3 +
                  (lo3 +
                      (4 * hi2 +
                        (lo2 + (4 * hi1 + (lo1 + (4 * hi0 + lo0 / 2 ^ 51)) / 2 ^ 51)) / 2 ^ 51)) /
                    2 ^ 51)) /
              2 ^ 51))
      (2 ^ 51)
  omega

private theorem feMulCols_math (a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : Nat) :
    let c0 := a0 * b0 + a1 * (19 * b4) + a2 * (19 * b3) + a3 * (19 * b2) + a4 * (19 * b1)
    let c1 := a0 * b1 + a1 * b0 + a2 * (19 * b4) + a3 * (19 * b3) + a4 * (19 * b2)
    let c2 := a0 * b2 + a1 * b1 + a2 * b0 + a3 * (19 * b4) + a4 * (19 * b3)
    let c3 := a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0 + a4 * (19 * b4)
    let c4 := a0 * b4 + a1 * b3 + a2 * b2 + a3 * b1 + a4 * b0
    let ov :=
      (a1 * b4 + a2 * b3 + a3 * b2 + a4 * b1) + 2 ^ 51 * (a2 * b4 + a3 * b3 + a4 * b2) +
        2 ^ 102 * (a3 * b4 + a4 * b3) +
        2 ^ 153 * (a4 * b4)
    val c0 c1 c2 c3 c4 + prime * ov = val a0 a1 a2 a3 a4 * val b0 b1 b2 b3 b4 := by
  dsimp only [val]
  have hlow :
    ∀
      (p00 p01 p10 p02 p11 p20 p03 p12 p21 p30 p04 p13 p22 p31 p40 p14 p23 p32 p41 p24 p33 p42 p34
        p43 p44 : Nat),
      (p00 + 19 * p14 + 19 * p23 + 19 * p32 + 19 * p41) +
          2 ^ 51 * (p01 + p10 + 19 * p24 + 19 * p33 + 19 * p42) +
          2 ^ 102 * (p02 + p11 + p20 + 19 * p34 + 19 * p43) +
          2 ^ 153 * (p03 + p12 + p21 + p30 + 19 * p44) +
          2 ^ 204 * (p04 + p13 + p22 + p31 + p40) +
          prime *
            ((p14 + p23 + p32 + p41) + 2 ^ 51 * (p24 + p33 + p42) + 2 ^ 102 * (p34 + p43) +
              2 ^ 153 * p44) =
        (p00 + 2 ^ 51 * p01 + 2 ^ 102 * p02 + 2 ^ 153 * p03 + 2 ^ 204 * p04) +
          2 ^ 51 * (p10 + 2 ^ 51 * p11 + 2 ^ 102 * p12 + 2 ^ 153 * p13 + 2 ^ 204 * p14) +
          2 ^ 102 * (p20 + 2 ^ 51 * p21 + 2 ^ 102 * p22 + 2 ^ 153 * p23 + 2 ^ 204 * p24) +
          2 ^ 153 * (p30 + 2 ^ 51 * p31 + 2 ^ 102 * p32 + 2 ^ 153 * p33 + 2 ^ 204 * p34) +
          2 ^ 204 * (p40 + 2 ^ 51 * p41 + 2 ^ 102 * p42 + 2 ^ 153 * p43 + 2 ^ 204 * p44) := by
    intro p00 p01 p10 p02 p11 p20 p03 p12 p21 p30 p04 p13 p22 p31 p40 p14 p23 p32 p41 p24 p33 p42
      p34 p43 p44
    dsimp only [prime] at *
    omega
  have hex :=
    hlow (a0 * b0) (a0 * b1) (a1 * b0) (a0 * b2) (a1 * b1) (a2 * b0) (a0 * b3) (a1 * b2) (a2 * b1)
      (a3 * b0) (a0 * b4) (a1 * b3) (a2 * b2) (a3 * b1) (a4 * b0) (a1 * b4) (a2 * b3) (a3 * b2)
      (a4 * b1) (a2 * b4) (a3 * b3) (a4 * b2) (a3 * b4) (a4 * b3) (a4 * b4)
  simp only [Nat.add_mul, Nat.mul_assoc] at hex ⊢
  simp only [Nat.mul_add] at hex ⊢
  simp only [Nat.mul_left_comm a0, Nat.mul_left_comm a1, Nat.mul_left_comm a2, Nat.mul_left_comm a3,
    Nat.mul_left_comm a4]
  exact hex

/-- Natural-number carry bit produced when adding `19` across the five 51-bit limbs of `c`. -/
private def feCanonCarryNat (c : Fe) : Nat :=
  let q0 := (c.l0.toNat + 19) / 2 ^ 51
  let q1 := (c.l1.toNat + q0) / 2 ^ 51
  let q2 := (c.l2.toNat + q1) / 2 ^ 51
  let q3 := (c.l3.toNat + q2) / 2 ^ 51
  (c.l4.toNat + q3) / 2 ^ 51

private theorem feCanon_q_math (c : Fe) (hc : FeReduced c) :
    (feCanonCarryNat c = 0 ↔ feVal c < prime) ∧
      (feCanonCarryNat c = 0 ∨ feCanonCarryNat c = 1) := by
  have ⟨h0, h1, hrest⟩ := hc
  have ⟨h2, h3, h4⟩ := hrest
  dsimp only [feCanonCarryNat, feVal, val, prime]
  let c0 := c.l0.toNat
  let c1 := c.l1.toNat
  let c2 := c.l2.toNat
  let c3 := c.l3.toNat
  let c4 := c.l4.toNat
  let q0 := (c0 + 19) / 2 ^ 51
  let q1 := (c1 + q0) / 2 ^ 51
  let q2 := (c2 + q1) / 2 ^ 51
  let q3 := (c3 + q2) / 2 ^ 51
  let q := (c4 + q3) / 2 ^ 51
  have e0 := Nat.div_add_mod (c0 + 19) (2 ^ 51)
  have e1 := Nat.div_add_mod (c1 + q0) (2 ^ 51)
  have e2 := Nat.div_add_mod (c2 + q1) (2 ^ 51)
  have e3 := Nat.div_add_mod (c3 + q2) (2 ^ 51)
  have e4 := Nat.div_add_mod (c4 + q3) (2 ^ 51)
  have hqsum :
    c0 + 19 + 2 ^ 51 * c1 + 2 ^ 102 * c2 + 2 ^ 153 * c3 + 2 ^ 204 * c4 =
      (c0 + 19) % 2 ^ 51 + 2 ^ 51 * ((c1 + q0) % 2 ^ 51) + 2 ^ 102 * ((c2 + q1) % 2 ^ 51) +
        2 ^ 153 * ((c3 + q2) % 2 ^ 51) +
        2 ^ 204 * ((c4 + q3) % 2 ^ 51) +
        2 ^ 255 * q := by
    change _ = _ + 2 ^ 255 * ((c4 + q3) / 2 ^ 51)
    omega
  have hremlt :
    (c0 + 19) % 2 ^ 51 + 2 ^ 51 * ((c1 + q0) % 2 ^ 51) + 2 ^ 102 * ((c2 + q1) % 2 ^ 51) +
        2 ^ 153 * ((c3 + q2) % 2 ^ 51) +
        2 ^ 204 * ((c4 + q3) % 2 ^ 51) <
      2 ^ 255 := by
    omega
  have hlt255 : c0 + 2 ^ 51 * c1 + 2 ^ 102 * c2 + 2 ^ 153 * c3 + 2 ^ 204 * c4 < 2 ^ 255 := by omega
  change (q = 0 ↔ _) ∧ (q = 0 ∨ q = 1)
  constructor
  · constructor <;> intro h <;> omega
  · by_cases hp : c0 + 2 ^ 51 * c1 + 2 ^ 102 * c2 + 2 ^ 153 * c3 + 2 ^ 204 * c4 < 2 ^ 255 - 19
    · left
      omega
    · right
      omega

/-- Natural-number value obtained by propagating `19 * q` across the five 51-bit limbs of `c`. -/
private def feCanonValNat (c : Fe) (q : Nat) : Nat :=
  let t0 := c.l0.toNat + 19 * q
  let t1 := c.l1.toNat + t0 / 2 ^ 51
  let t2 := c.l2.toNat + t1 / 2 ^ 51
  let t3 := c.l3.toNat + t2 / 2 ^ 51
  val (t0 % 2 ^ 51) (t1 % 2 ^ 51) (t2 % 2 ^ 51) (t3 % 2 ^ 51) ((c.l4.toNat + t3 / 2 ^ 51) % 2 ^ 51)

private theorem feCanon_val_add (c : Fe) (hc : FeReduced c) (q : Nat) :
    feCanonValNat c q = (feVal c + 19 * q) % 2 ^ 255 := by
  have ⟨h0, h1, hrest⟩ := hc
  have ⟨h2, h3, h4⟩ := hrest
  dsimp only [feCanonValNat, feVal, val]
  let t0 := c.l0.toNat + 19 * q
  let t1 := c.l1.toNat + t0 / 2 ^ 51
  let t2 := c.l2.toNat + t1 / 2 ^ 51
  let t3 := c.l3.toNat + t2 / 2 ^ 51
  let t4 := c.l4.toNat + t3 / 2 ^ 51
  have f0 := Nat.div_add_mod t0 (2 ^ 51)
  have f1 := Nat.div_add_mod t1 (2 ^ 51)
  have f2 := Nat.div_add_mod t2 (2 ^ 51)
  have f3 := Nat.div_add_mod t3 (2 ^ 51)
  have f4 := Nat.div_add_mod t4 (2 ^ 51)
  have hsum :
    c.l0.toNat + 2 ^ 51 * c.l1.toNat + 2 ^ 102 * c.l2.toNat + 2 ^ 153 * c.l3.toNat +
        2 ^ 204 * c.l4.toNat +
        19 * q =
      (t0 % 2 ^ 51 + 2 ^ 51 * (t1 % 2 ^ 51) + 2 ^ 102 * (t2 % 2 ^ 51) + 2 ^ 153 * (t3 % 2 ^ 51) +
          2 ^ 204 * (t4 % 2 ^ 51)) +
        2 ^ 255 * (t4 / 2 ^ 51) := by
    omega
  have hlt :
    t0 % 2 ^ 51 + 2 ^ 51 * (t1 % 2 ^ 51) + 2 ^ 102 * (t2 % 2 ^ 51) + 2 ^ 153 * (t3 % 2 ^ 51) +
        2 ^ 204 * (t4 % 2 ^ 51) <
      2 ^ 255 := by
    omega
  rw [hsum, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

private theorem feCanon_math (c : Fe) (hc : FeReduced c) :
    feCanonValNat c (feCanonCarryNat c) < prime ∧
      feCanonValNat c (feCanonCarryNat c) = feVal c % prime := by
  have hq := feCanon_q_math c hc
  have hlt255 : feVal c < 2 ^ 255 := by
    have ⟨h0, h1, hrest⟩ := hc
    have ⟨h2, h3, h4⟩ := hrest
    dsimp only [feVal, val]
    omega
  by_cases hp : feVal c < prime
  · have hq0 : feCanonCarryNat c = 0 := hq.1.mpr hp
    rw [hq0, feCanon_val_add c hc 0, Nat.mul_zero, Nat.add_zero, Nat.mod_eq_of_lt hlt255,
      Nat.mod_eq_of_lt hp]
    exact ⟨hp, rfl⟩
  · have hq1 : feCanonCarryNat c = 1 := by
      rcases hq.2 with hz | ho
      · exact absurd (hq.1.mp hz) hp
      · exact ho
    have hsubLtP : feVal c - prime < prime := by
      dsimp only [prime] at *
      omega
    have hsubLt255 : feVal c - prime < 2 ^ 255 := by
      dsimp only [prime] at *
      omega
    have hmod : feVal c % prime = feVal c - prime := by
      have hge : prime ≤ feVal c := by omega
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hsubLtP]
    rw [hq1, feCanon_val_add c hc 1, hmod]
    have hsub : (feVal c + 19 * 1) % 2 ^ 255 = feVal c - prime := by
      have hsplit : feVal c + 19 * 1 = (feVal c - prime) + 2 ^ 255 * 1 := by
        dsimp only [prime] at *
        omega
      rw [hsplit, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hsubLt255]
    rw [hsub]
    exact ⟨hsubLtP, rfl⟩

private theorem feCarry_post_eq (a : Fe) (hcin : FeCarryIn a) :
    let r : Fe :=
      {
        l0 :=
          (a.l0 &&& limbMask) +
              wrapFactor *
                (a.l4 +
                    (a.l3 + (a.l2 + (a.l1 + a.l0 >>> limbBits) >>> limbBits) >>> limbBits) >>>
                      limbBits) >>>
                  limbBits &&&
            limbMask,
        l1 :=
          (a.l1 + a.l0 >>> limbBits &&& limbMask) +
            ((a.l0 &&& limbMask) +
                wrapFactor *
                  (a.l4 +
                      (a.l3 + (a.l2 + (a.l1 + a.l0 >>> limbBits) >>> limbBits) >>> limbBits) >>>
                        limbBits) >>>
                    limbBits) >>>
              limbBits,
        l2 := a.l2 + (a.l1 + a.l0 >>> limbBits) >>> limbBits &&& limbMask,
        l3 := a.l3 + (a.l2 + (a.l1 + a.l0 >>> limbBits) >>> limbBits) >>> limbBits &&& limbMask,
        l4 :=
          a.l4 +
              (a.l3 + (a.l2 + (a.l1 + a.l0 >>> limbBits) >>> limbBits) >>> limbBits) >>>
                limbBits &&&
            limbMask }
    FeCarryOut r ∧ FeWeak r ∧ feVal r % prime = feVal a % prime ∧ (FeCarryOut a → FeReduced r) := by
  dsimp only [FeCarryIn, FeBound] at hcin
  rcases hcin with ⟨h0, h1, h2, h3, h4⟩
  have hc0 : (a.l0 >>> limbBits).toNat = a.l0.toNat / 2 ^ 51 := u64_shr51 a.l0
  have hr0 : (a.l0 &&& limbMask).toNat = a.l0.toNat % 2 ^ 51 := u64_and_mask51 a.l0
  have ⟨ht1, hr1, hc1⟩ := limb_carry_step (x := a.l1) (c := a.l0 >>> limbBits) (by omega)
  have ⟨ht2, hr2, hc2⟩ :=
    limb_carry_step (x := a.l2) (c := (a.l1 + a.l0 >>> limbBits) >>> limbBits) (by omega)
  have ⟨ht3, hr3, hc3⟩ :=
    limb_carry_step (x := a.l3) (c := (a.l2 + (a.l1 + a.l0 >>> limbBits) >>> limbBits) >>> limbBits)
      (by omega)
  have ⟨ht4, hr4, hc4⟩ :=
    limb_carry_step (x := a.l4) (c :=
      (a.l3 + (a.l2 + (a.l1 + a.l0 >>> limbBits) >>> limbBits) >>> limbBits) >>> limbBits)
      (by omega)
  let c4 :=
    (a.l4 + (a.l3 + (a.l2 + (a.l1 + a.l0 >>> limbBits) >>> limbBits) >>> limbBits) >>> limbBits) >>>
      limbBits
  have hc4' :
    c4.toNat =
      (a.l4.toNat +
          ((a.l3 + (a.l2 + (a.l1 + a.l0 >>> limbBits) >>> limbBits) >>> limbBits) >>>
              limbBits).toNat) /
        2 ^ 51 :=
    hc4
  have h19 : (wrapFactor : UInt64).toNat = 19 := rfl
  have hw4_lt : (wrapFactor : UInt64).toNat * c4.toNat < 2 ^ 64 := by
    rw [h19]
    omega
  have hw4 : (wrapFactor * c4).toNat = 19 * c4.toNat := by rw [u64_mul_lt hw4_lt, h19]
  have ⟨ht0', hr0', hc0'⟩ :=
    limb_carry_step (x := a.l0 &&& limbMask) (c := wrapFactor * c4) (by omega)
  have hr1' :=
    u64_add_lt (a := a.l1 + a.l0 >>> limbBits &&& limbMask) (b :=
      ((a.l0 &&& limbMask) + wrapFactor * c4) >>> limbBits) (by omega)
  dsimp only [c4] at hw4 ht0' hr0' hc0' hr1'
  dsimp only [FeCarryOut, FeWeak, FeBound]
  refine
    ⟨⟨by omega, by omega, by omega, by omega, by omega⟩,
      ⟨by omega, by omega, by omega, by omega, by omega⟩, ?_, ?_⟩
  · have hm := feCarry_math a.l0.toNat a.l1.toNat a.l2.toNat a.l3.toNat a.l4.toNat
    dsimp only [feVal]
    simp only [hr0', hr1', hr2, hr3, hr4, hc0', hw4, hr0, hr1, hc4, hc3, hc2, hc1, hc0]
    rw [← hm, Nat.add_mul_mod_self_left]
  · intro ⟨ca0, ca1, ca2, ca3, ca4⟩
    dsimp only [FeReduced, FeBound]
    refine ⟨by omega, ?_, by omega, by omega, by omega⟩
    by_cases hc4z : c4.toNat = 0
    · omega
    · omega

private theorem val_add_two_prime_sub (a b : Fe) (hb : FeWeak b) :
    val (a.l0.toNat + 4503599627370458 - b.l0.toNat) (a.l1.toNat + 4503599627370494 - b.l1.toNat)
        (a.l2.toNat + 4503599627370494 - b.l2.toNat) (a.l3.toNat + 4503599627370494 - b.l3.toNat)
        (a.l4.toNat + 4503599627370494 - b.l4.toNat) =
      feVal a + 2 * prime - feVal b := by
  rcases hb with ⟨hb0, hb1, hb2, hb3, hb4⟩
  have h2p :
    val 4503599627370458 4503599627370494 4503599627370494 4503599627370494 4503599627370494 =
      2 * prime := by
    decide
  dsimp only [feVal, val] at *
  omega

private theorem add_two_prime_sub_mod {a b : Nat} (hb : b < 2 * prime) :
    (a + 2 * prime - b) % prime = fsub a b := by
  have ha := Nat.div_add_mod a prime
  have hbp := Nat.mod_lt b (by decide : 0 < prime)
  simp only [fsub]
  by_cases hlt : b < prime
  · rw [Nat.mod_eq_of_lt hlt,
      show a + 2 * prime - b = (a % prime + prime - b) + prime * (a / prime + 1)
        by
        rw [Nat.mul_add]
        omega,
      Nat.add_mul_mod_self_left]
  · have hm : b % prime = b - prime := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hm,
      show a + 2 * prime - b = (a % prime + prime - (b - prime)) + prime * (a / prime) by omega,
      Nat.add_mul_mod_self_left]

private theorem feSub_pre_eq (a b : Fe) (ha : FeWeak a) (hb : FeWeak b) :
    let s : Fe :=
      ⟨a.l0 + twoPrime0 - b.l0, a.l1 + twoPrimeN - b.l1, a.l2 + twoPrimeN - b.l2,
        a.l3 + twoPrimeN - b.l3, a.l4 + twoPrimeN - b.l4⟩
    FeCarryIn s ∧ feVal s % prime = fsub (feVal a) (feVal b) := by
  have hbSave := hb
  dsimp only [FeWeak, FeCarryIn, FeBound] at ha hb ⊢
  rcases ha with ⟨ha0, ha1, ha2, ha3, ha4⟩
  rcases hb with ⟨hb0, hb1, hb2, hb3, hb4⟩
  have h2p0 : (twoPrime0 : UInt64).toNat = 4503599627370458 := rfl
  have h2pn : (twoPrimeN : UInt64).toNat = 4503599627370494 := rfl
  have hs0 := u64_add_sub_limb (a := a.l0) (b := b.l0) (c := twoPrime0) (by omega) (by omega)
  have hs1 := u64_add_sub_limb (a := a.l1) (b := b.l1) (c := twoPrimeN) (by omega) (by omega)
  have hs2 := u64_add_sub_limb (a := a.l2) (b := b.l2) (c := twoPrimeN) (by omega) (by omega)
  have hs3 := u64_add_sub_limb (a := a.l3) (b := b.l3) (c := twoPrimeN) (by omega) (by omega)
  have hs4 := u64_add_sub_limb (a := a.l4) (b := b.l4) (c := twoPrimeN) (by omega) (by omega)
  rw [h2p0] at hs0
  rw [h2pn] at hs1 hs2 hs3 hs4
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega⟩, ?_⟩
  dsimp only [feVal]
  rw [hs0, hs1, hs2, hs3, hs4, val_add_two_prime_sub a b hbSave]
  have hlt : feVal b < 2 * prime := by
    dsimp only [feVal, val, prime]
    omega
  exact add_two_prime_sub_mod hlt

private theorem u64_sum5_lt {v0 v1 v2 v3 v4 : UInt64}
    (h : v0.toNat + v1.toNat + v2.toNat + v3.toNat + v4.toNat < 2 ^ 64) :
    (v0 + v1 + v2 + v3 + v4).toNat = v0.toNat + v1.toNat + v2.toNat + v3.toNat + v4.toNat := by
  have h1 := u64_add_lt (a := v0) (b := v1) (by omega)
  have h2 := u64_add_lt (a := v0 + v1) (b := v2) (by omega)
  have h3 := u64_add_lt (a := v0 + v1 + v2) (b := v3) (by omega)
  have h4 := u64_add_lt (a := v0 + v1 + v2 + v3) (b := v4) (by omega)
  omega

private theorem mulCol_post_eq (x0 x1 x2 x3 x4 y0 y1 y2 y3 y4 : UInt64)
    (hpre :
      MulColPre x0.toNat x1.toNat x2.toNat x3.toNat x4.toNat y0.toNat y1.toNat y2.toNat y3.toNat
        y4.toNat) :
    MulColPost x0.toNat x1.toNat x2.toNat x3.toNat x4.toNat y0.toNat y1.toNat y2.toNat y3.toNat
      y4.toNat
      ((((x0 * y0) &&& 0x1fffffffffffff) + ((x1 * y1) &&& 0x1fffffffffffff) +
          ((x2 * y2) &&& 0x1fffffffffffff) +
          ((x3 * y3) &&& 0x1fffffffffffff) +
          ((x4 * y4) &&& 0x1fffffffffffff)).toNat)
      ((mulHi (x0 <<< splitShift) y0 + mulHi (x1 <<< splitShift) y1 + mulHi (x2 <<< splitShift) y2 +
          mulHi (x3 <<< splitShift) y3 +
          mulHi (x4 <<< splitShift) y4).toNat) := by
  dsimp only [MulColPre, MulColPost] at *
  rcases hpre with ⟨hx0, hx1, hx2, hx3, hx4, hy0, hy1, hy2, hy3, hy4⟩
  have ⟨hl0, hh0, hs0⟩ := mul53_split x0 y0 hx0 hy0
  have ⟨hl1, hh1, hs1⟩ := mul53_split x1 y1 hx1 hy1
  have ⟨hl2, hh2, hs2⟩ := mul53_split x2 y2 hx2 hy2
  have ⟨hl3, hh3, hs3⟩ := mul53_split x3 y3 hx3 hy3
  have ⟨hl4, hh4, hs4⟩ := mul53_split x4 y4 hx4 hy4
  rw [u64_sum5_lt (by omega), u64_sum5_lt (by omega)]
  exact ⟨by omega, by omega, by omega⟩

/-- The five split `(lo, hi)` column accumulators of `feMul`. This is data. -/
private structure MulCols where
  /-- Low 53-bit accumulator for column 0. -/
  lo0 : UInt64
  /-- High accumulator for column 0. -/
  hi0 : UInt64
  /-- Low 53-bit accumulator for column 1. -/
  lo1 : UInt64
  /-- High accumulator for column 1. -/
  hi1 : UInt64
  /-- Low 53-bit accumulator for column 2. -/
  lo2 : UInt64
  /-- High accumulator for column 2. -/
  hi2 : UInt64
  /-- Low 53-bit accumulator for column 3. -/
  lo3 : UInt64
  /-- High accumulator for column 3. -/
  hi3 : UInt64
  /-- Low 53-bit accumulator for column 4. -/
  lo4 : UInt64
  /-- High accumulator for column 4. -/
  hi4 : UInt64

/-- Proof-only evidence that `cols` holds the five `mulCol` postconditions for `a * b`. -/
private structure MulColsValid (a b : Fe) (cols : MulCols) : Prop where
  /-- Input `a` satisfies the loose limb bound. -/
  looseA : FeLoose a
  /-- Input `b` satisfies the loose limb bound. -/
  looseB : FeLoose b
  /-- Column 0 postcondition. -/
  col0 :
    MulColPost a.l0.toNat a.l1.toNat a.l2.toNat a.l3.toNat a.l4.toNat b.l0.toNat
      (b.l4 * wrapFactor).toNat (b.l3 * wrapFactor).toNat (b.l2 * wrapFactor).toNat
      (b.l1 * wrapFactor).toNat cols.lo0.toNat cols.hi0.toNat
  /-- Column 1 postcondition. -/
  col1 :
    MulColPost a.l0.toNat a.l1.toNat a.l2.toNat a.l3.toNat a.l4.toNat b.l1.toNat b.l0.toNat
      (b.l4 * wrapFactor).toNat (b.l3 * wrapFactor).toNat (b.l2 * wrapFactor).toNat cols.lo1.toNat
      cols.hi1.toNat
  /-- Column 2 postcondition. -/
  col2 :
    MulColPost a.l0.toNat a.l1.toNat a.l2.toNat a.l3.toNat a.l4.toNat b.l2.toNat b.l1.toNat
      b.l0.toNat (b.l4 * wrapFactor).toNat (b.l3 * wrapFactor).toNat cols.lo2.toNat cols.hi2.toNat
  /-- Column 3 postcondition. -/
  col3 :
    MulColPost a.l0.toNat a.l1.toNat a.l2.toNat a.l3.toNat a.l4.toNat b.l3.toNat b.l2.toNat
      b.l1.toNat b.l0.toNat (b.l4 * wrapFactor).toNat cols.lo3.toNat cols.hi3.toNat
  /-- Column 4 postcondition. -/
  col4 :
    MulColPost a.l0.toNat a.l1.toNat a.l2.toNat a.l3.toNat a.l4.toNat b.l4.toNat b.l3.toNat
      b.l2.toNat b.l1.toNat b.l0.toNat cols.lo4.toNat cols.hi4.toNat

/-- Proof-only upper bounds on the five high-word accumulators of `MulCols`. -/
private structure MulColHiBounds (cols : MulCols) : Prop where
  /-- Column 0 high accumulator bound. -/
  hi0Lt : cols.hi0.toNat < 77 * 2 ^ 53
  /-- Column 1 high accumulator bound. -/
  hi1Lt : cols.hi1.toNat < 77 * 2 ^ 53
  /-- Column 2 high accumulator bound. -/
  hi2Lt : cols.hi2.toNat < 77 * 2 ^ 53
  /-- Column 3 high accumulator bound. -/
  hi3Lt : cols.hi3.toNat < 77 * 2 ^ 53
  /-- Column 4 high accumulator bound. -/
  hi4Lt : cols.hi4.toNat < 5 * 2 ^ 53

private theorem mulCol_hi_bound (a b : Fe) (cols : MulCols) (hv : MulColsValid a b cols) :
    MulColHiBounds cols := by
  have ⟨ha0, ha1, haRest⟩ := hv.looseA
  have ⟨ha2, ha3, ha4⟩ := haRest
  have ⟨hb0, hb1, hbRest⟩ := hv.looseB
  have ⟨hb2, hb3, hb4⟩ := hbRest
  have hs0 := hv.col0.2.2
  have hs1 := hv.col1.2.2
  have hs2 := hv.col2.2.2
  have hs3 := hv.col3.2.2
  have hs4 := hv.col4.2.2
  simp only [u64_mul_wrap_eq hb1, u64_mul_wrap_eq hb2, u64_mul_wrap_eq hb3,
    u64_mul_wrap_eq hb4] at hs0 hs1 hs2 hs3
  have hprod : ∀ {x y : Nat}, x < 2 ^ 53 → y < 2 ^ 53 → x * y < 1 * 2 ^ 106 := fun hx hy =>
    Nat.lt_of_lt_of_eq (Nat.mul_lt_mul_of_lt_of_lt hx hy) (by decide)
  have hp19 : ∀ {x y : Nat}, x < 2 ^ 53 → y < 2 ^ 53 → x * (19 * y) < 19 * 2 ^ 106 :=
    fun {x y} hx hy =>
    Nat.lt_of_lt_of_eq (Nat.mul_lt_mul_of_lt_of_lt hx (by omega : 19 * y < 19 * 2 ^ 53)) (by omega)
  have hcol :
    ∀ {lo hi t0 t1 t2 t3 t4 c0 c1 c2 c3 c4 cap : Nat},
      lo + 2 ^ 53 * hi = t0 + t1 + t2 + t3 + t4 →
        t0 < c0 * 2 ^ 106 →
        t1 < c1 * 2 ^ 106 →
        t2 < c2 * 2 ^ 106 →
        t3 < c3 * 2 ^ 106 → t4 < c4 * 2 ^ 106 → c0 + c1 + c2 + c3 + c4 ≤ cap → hi < cap * 2 ^ 53 :=
    fun {_lo hi _t0 _t1 _t2 _t3 _t4 c0 c1 c2 c3 c4 cap} hsum h0 h1 h2 h3 h4 hcap => by
    have hpow : cap * 2 ^ 106 = 2 ^ 53 * (cap * 2 ^ 53) := by rw [Nat.mul_left_comm, ← Nat.pow_add]
    have hle : (c0 + c1 + c2 + c3 + c4) * 2 ^ 106 ≤ cap * 2 ^ 106 := Nat.mul_le_mul_right _ hcap
    have htot : 2 ^ 53 * hi < 2 ^ 53 * (cap * 2 ^ 53) := by
      rw [← hpow]
      simp only [Nat.add_mul] at hle
      omega
    exact Nat.lt_of_mul_lt_mul_left htot
  exact
    ⟨hcol hs0 (hprod ha0 hb0) (hp19 ha1 hb4) (hp19 ha2 hb3) (hp19 ha3 hb2) (hp19 ha4 hb1)
        (by decide),
      hcol hs1 (hprod ha0 hb1) (hprod ha1 hb0) (hp19 ha2 hb4) (hp19 ha3 hb3) (hp19 ha4 hb2)
        (by decide),
      hcol hs2 (hprod ha0 hb2) (hprod ha1 hb1) (hprod ha2 hb0) (hp19 ha3 hb4) (hp19 ha4 hb3)
        (by decide),
      hcol hs3 (hprod ha0 hb3) (hprod ha1 hb2) (hprod ha2 hb1) (hprod ha3 hb0) (hp19 ha4 hb4)
        (by decide),
      hcol hs4 (hprod ha0 hb4) (hprod ha1 hb3) (hprod ha2 hb2) (hprod ha3 hb1) (hprod ha4 hb0)
        (by decide)⟩

/-- Proof-only input bounds for one multiplication column carry step. -/
private structure MulCarryPre (lo hi cprev : UInt64) : Prop where
  /-- Low 53-bit column accumulator bound. -/
  loLt : lo.toNat < 5 * 2 ^ 53
  /-- High column accumulator bound. -/
  hiLt : hi.toNat < 77 * 2 ^ 53
  /-- Incoming carry bound from the previous column. -/
  carryLt : cprev.toNat < 2 ^ 62

/-- Proof-only postcondition for one multiplication column carry step. -/
private structure MulCarryPost (lo hi cprev : UInt64) : Prop where
  /-- Masked 51-bit remainder equals `(lo + cprev) % 2^51`. -/
  remEq : ((lo + cprev) &&& limbMask).toNat = (lo.toNat + cprev.toNat) % 2 ^ 51
  /-- Outgoing carry equals `4 * hi + (lo + cprev) / 2^51`. -/
  carryEq :
    (hi * upFactor + ((lo + cprev) >>> limbBits)).toNat =
      4 * hi.toNat + (lo.toNat + cprev.toNat) / 2 ^ 51
  /-- Outgoing carry bound feeding the next column. -/
  carryLt : (hi * upFactor + ((lo + cprev) >>> limbBits)).toNat < 309 * 2 ^ 53

private theorem mul_carry_step (lo hi cprev : UInt64) (hb : MulCarryPre lo hi cprev) :
    MulCarryPost lo hi cprev := by
  have hlo := hb.loLt
  have hhi := hb.hiLt
  have hc := hb.carryLt
  have h4n : (upFactor : UInt64).toNat = 4 := rfl
  have ⟨ht, hmask, hsh⟩ := limb_carry_step (x := lo) (c := cprev) (by omega)
  have h4m : (hi * upFactor).toNat = 4 * hi.toNat := by
    have hlt : hi.toNat * (upFactor : UInt64).toNat < 2 ^ 64 := by
      rw [h4n]
      omega
    rw [u64_mul_lt hlt, h4n, Nat.mul_comm]
  have hca_lt : (hi * upFactor).toNat + ((lo + cprev) >>> limbBits).toNat < 2 ^ 64 := by omega
  have hca :
    (hi * upFactor + ((lo + cprev) >>> limbBits)).toNat =
      4 * hi.toNat + (lo.toNat + cprev.toNat) / 2 ^ 51 := by
    rw [u64_add_lt hca_lt, h4m, hsh]
  exact ⟨hmask, hca, by omega⟩

/-- Five-limb result obtained by carry-reducing the five `mulCol` accumulators in `cols`. -/
private def feMulCarryFe (cols : MulCols) : Fe :=
  let r0 := cols.lo0 &&& limbMask
  let c0 := cols.hi0 * upFactor + (cols.lo0 >>> limbBits)
  let t1 := cols.lo1 + c0
  let r1 := t1 &&& limbMask
  let c1 := cols.hi1 * upFactor + (t1 >>> limbBits)
  let t2 := cols.lo2 + c1
  let r2 := t2 &&& limbMask
  let c2 := cols.hi2 * upFactor + (t2 >>> limbBits)
  let t3 := cols.lo3 + c2
  let r3 := t3 &&& limbMask
  let c3 := cols.hi3 * upFactor + (t3 >>> limbBits)
  let t4 := cols.lo4 + c3
  let r4 := t4 &&& limbMask
  let c4 := cols.hi4 * upFactor + (t4 >>> limbBits)
  let t0' := r0 + wrapFactor * c4
  ⟨t0' &&& limbMask, r1 + (t0' >>> limbBits), r2, r3, r4⟩

/-- Pure natural-number top carry `c4` produced by the multiplication carry chain on `cols`. -/
private def feMulCarryTopNat (cols : MulCols) : Nat :=
  let c0 := 4 * cols.hi0.toNat + cols.lo0.toNat / 2 ^ 51
  let c1 := 4 * cols.hi1.toNat + (cols.lo1.toNat + c0) / 2 ^ 51
  let c2 := 4 * cols.hi2.toNat + (cols.lo2.toNat + c1) / 2 ^ 51
  let c3 := 4 * cols.hi3.toNat + (cols.lo3.toNat + c2) / 2 ^ 51
  4 * cols.hi4.toNat + (cols.lo4.toNat + c3) / 2 ^ 51

private theorem feMul_c0_eq (lo0 hi0 : UInt64) (hlo0 : lo0.toNat < 5 * 2 ^ 53)
    (hhi0 : hi0.toNat < 77 * 2 ^ 53) :
    (hi0 * upFactor + (lo0 >>> limbBits)).toNat = 4 * hi0.toNat + lo0.toNat / 2 ^ 51 := by
  have h4n : (upFactor : UInt64).toNat = 4 := rfl
  have h4m : (hi0 * upFactor).toNat = 4 * hi0.toNat := by
    have hlt : hi0.toNat * (upFactor : UInt64).toNat < 2 ^ 64 := by
      rw [h4n]
      omega
    rw [u64_mul_lt hlt, h4n, Nat.mul_comm]
  have hsh := u64_shr51 lo0
  have hadd_lt : (hi0 * upFactor).toNat + (lo0 >>> limbBits).toNat < 2 ^ 64 := by omega
  rw [u64_add_lt hadd_lt, h4m, hsh]

private theorem feMul_carry_chain {a b : Fe} {cols : MulCols} (hv : MulColsValid a b cols) :
    FeWeak (feMulCarryFe cols) ∧
      feVal (feMulCarryFe cols) + prime * feMulCarryTopNat cols =
        (cols.lo0.toNat + 2 ^ 53 * cols.hi0.toNat) +
          2 ^ 51 * (cols.lo1.toNat + 2 ^ 53 * cols.hi1.toNat) +
          2 ^ 102 * (cols.lo2.toNat + 2 ^ 53 * cols.hi2.toNat) +
          2 ^ 153 * (cols.lo3.toNat + 2 ^ 53 * cols.hi3.toNat) +
          2 ^ 204 * (cols.lo4.toNat + 2 ^ 53 * cols.hi4.toNat) := by
  have hhi := mulCol_hi_bound a b cols hv
  have hlo0 := hv.col0.1
  have h19n : (wrapFactor : UInt64).toNat = 19 := rfl
  have hr0 := u64_and_mask51 cols.lo0
  let c0 := cols.hi0 * upFactor + (cols.lo0 >>> limbBits)
  let c1 := cols.hi1 * upFactor + ((cols.lo1 + c0) >>> limbBits)
  let c2 := cols.hi2 * upFactor + ((cols.lo2 + c1) >>> limbBits)
  let c3 := cols.hi3 * upFactor + ((cols.lo3 + c2) >>> limbBits)
  let c4 := cols.hi4 * upFactor + ((cols.lo4 + c3) >>> limbBits)
  have hc0m : c0.toNat = 4 * cols.hi0.toNat + cols.lo0.toNat / 2 ^ 51 :=
    feMul_c0_eq cols.lo0 cols.hi0 hlo0 hhi.hi0Lt
  have hc0Lt : c0.toNat < 2 ^ 62 := by
    have := hhi.hi0Lt
    omega
  have hhi4Lt : cols.hi4.toNat < 77 * 2 ^ 53 := by
    have := hhi.hi4Lt
    omega
  have ⟨hr1, hc1m, hc1b⟩ := mul_carry_step cols.lo1 cols.hi1 c0 ⟨hv.col1.1, hhi.hi1Lt, hc0Lt⟩
  have ⟨hr2, hc2m, hc2b⟩ :=
    mul_carry_step cols.lo2 cols.hi2 c1 ⟨hv.col2.1, hhi.hi2Lt, Nat.lt_trans hc1b (by decide)⟩
  have ⟨hr3, hc3m, hc3b⟩ :=
    mul_carry_step cols.lo3 cols.hi3 c2 ⟨hv.col3.1, hhi.hi3Lt, Nat.lt_trans hc2b (by decide)⟩
  have ⟨hr4, hc4m, _⟩ :=
    mul_carry_step cols.lo4 cols.hi4 c3 ⟨hv.col4.1, hhi4Lt, Nat.lt_trans hc3b (by decide)⟩
  have hc4b : c4.toNat < 21 * 2 ^ 53 := by
    have := hhi.hi4Lt
    have := hv.col4.1
    have hc3b' : c3.toNat < 309 * 2 ^ 53 := hc3b
    dsimp only [c4]
    omega
  have hw4m : (wrapFactor * c4).toNat = 19 * c4.toNat := by
    have hlt : (wrapFactor : UInt64).toNat * c4.toNat < 2 ^ 64 := by
      rw [h19n]
      omega
    rw [u64_mul_lt hlt, h19n]
  have ⟨_, hr0'm, hc0'm⟩ :=
    limb_carry_step (x := cols.lo0 &&& limbMask) (c := wrapFactor * c4) (by omega)
  have hr1'm :=
    u64_add_lt (a := cols.lo1 + c0 &&& limbMask) (b :=
      ((cols.lo0 &&& limbMask) + wrapFactor * c4) >>> limbBits) (by omega)
  dsimp only [c0, c1, c2, c3,
    c4] at hc0m hr1 hc1m hr2 hc2m hr3 hc3m hr4 hc4m hc4b hw4m hr0'm hc0'm hr1'm
  dsimp only [feMulCarryFe, FeWeak, FeBound]
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega⟩, ?_⟩
  dsimp only [feVal, feMulCarryTopNat]
  simp only [hr0'm, hr1'm, hr2, hr3, hr4, hc0'm, hr0, hw4m, hr1, hc4m, hc3m, hc2m, hc1m, hc0m]
  exact
    feMulCarry_math cols.lo0.toNat cols.hi0.toNat cols.lo1.toNat cols.hi1.toNat cols.lo2.toNat
      cols.hi2.toNat cols.lo3.toNat cols.hi3.toNat cols.lo4.toNat cols.hi4.toNat

private theorem feMul_post_eq {a b : Fe} {lo0 hi0 lo1 hi1 lo2 hi2 lo3 hi3 lo4 hi4 : UInt64}
    (hv : MulColsValid a b ⟨lo0, hi0, lo1, hi1, lo2, hi2, lo3, hi3, lo4, hi4⟩) :
    FeWeak (feMulCarryFe ⟨lo0, hi0, lo1, hi1, lo2, hi2, lo3, hi3, lo4, hi4⟩) ∧
      feVal (feMulCarryFe ⟨lo0, hi0, lo1, hi1, lo2, hi2, lo3, hi3, lo4, hi4⟩) % prime =
        fmul (feVal a) (feVal b) := by
  let cols : MulCols := ⟨lo0, hi0, lo1, hi1, lo2, hi2, lo3, hi3, lo4, hi4⟩
  have ⟨hw, hchain⟩ := feMul_carry_chain hv
  have hs0 := hv.col0.2.2
  have hs1 := hv.col1.2.2
  have hs2 := hv.col2.2.2
  have hs3 := hv.col3.2.2
  have hs4 := hv.col4.2.2
  have ⟨_, hb1, hbRest⟩ := hv.looseB
  have ⟨hb2, hb3, hb4⟩ := hbRest
  simp only [u64_mul_wrap_eq hb1, u64_mul_wrap_eq hb2, u64_mul_wrap_eq hb3,
    u64_mul_wrap_eq hb4] at hs0 hs1 hs2 hs3
  refine ⟨hw, ?_⟩
  have hm2 :=
    feMulCols_math a.l0.toNat a.l1.toNat a.l2.toNat a.l3.toNat a.l4.toNat b.l0.toNat b.l1.toNat
      b.l2.toNat b.l3.toNat b.l4.toNat
  dsimp only [fmul]
  rw [← Nat.add_mul_mod_self_left (feVal (feMulCarryFe cols)) prime (feMulCarryTopNat cols), hchain,
    hs0, hs1, hs2, hs3, hs4]
  dsimp only [feVal, val] at hm2 ⊢
  rw [←
    Nat.add_mul_mod_self_left _ prime
      ((a.l1.toNat * b.l4.toNat + a.l2.toNat * b.l3.toNat + a.l3.toNat * b.l2.toNat +
          a.l4.toNat * b.l1.toNat) +
        2 ^ 51 * (a.l2.toNat * b.l4.toNat + a.l3.toNat * b.l3.toNat + a.l4.toNat * b.l2.toNat) +
        2 ^ 102 * (a.l3.toNat * b.l4.toNat + a.l4.toNat * b.l3.toNat) +
        2 ^ 153 * (a.l4.toNat * b.l4.toNat)),
    hm2]

/-- Carry bit `q` computed in `UInt64` by adding `19` across the five 51-bit limbs of `c`. -/
private def feCanonCarryU64 (c : Fe) : UInt64 :=
  let q0 := (c.l0 + wrapFactor) >>> limbBits
  let q1 := (c.l1 + q0) >>> limbBits
  let q2 := (c.l2 + q1) >>> limbBits
  let q3 := (c.l3 + q2) >>> limbBits
  (c.l4 + q3) >>> limbBits

/-- Proof-only properties of `feCanonCarryU64 c` for a strictly reduced field element `c`. -/
private structure FeCanonQCarry (c : Fe) : Prop where
  /-- Exact match between `UInt64` carry `feCanonCarryU64 c` and `feCanonCarryNat c`. -/
  valEq : (feCanonCarryU64 c).toNat = feCanonCarryNat c
  /-- Zero carry iff `feVal c < prime`. -/
  ltPrimeIff : (feCanonCarryU64 c).toNat = 0 ↔ feVal c < prime
  /-- Carry is `0` or `1`. -/
  isBit : (feCanonCarryU64 c).toNat = 0 ∨ (feCanonCarryU64 c).toNat = 1

private theorem feCanon_q_carry (c : Fe) (hc : FeReduced c) : FeCanonQCarry c := by
  have hqm := feCanon_q_math c hc
  have ⟨h0, h1, hrest⟩ := hc
  have ⟨h2, h3, h4⟩ := hrest
  have h19n : (wrapFactor : UInt64).toNat = 19 := rfl
  have hq0 := (limb_carry_step (x := c.l0) (c := wrapFactor) (by omega)).shrEq
  rw [h19n] at hq0
  have hq1 := (limb_carry_step (x := c.l1) (c := (c.l0 + wrapFactor) >>> limbBits) (by omega)).shrEq
  have hq2 :=
    (limb_carry_step (x := c.l2) (c := (c.l1 + (c.l0 + wrapFactor) >>> limbBits) >>> limbBits)
        (by omega)).shrEq
  have hq3 :=
    (limb_carry_step (x := c.l3) (c :=
        (c.l2 + (c.l1 + (c.l0 + wrapFactor) >>> limbBits) >>> limbBits) >>> limbBits)
        (by omega)).shrEq
  have hq4 :=
    (limb_carry_step (x := c.l4) (c :=
        (c.l3 + (c.l2 + (c.l1 + (c.l0 + wrapFactor) >>> limbBits) >>> limbBits) >>> limbBits) >>>
          limbBits)
        (by omega)).shrEq
  have hqe : (feCanonCarryU64 c).toNat = feCanonCarryNat c := by
    dsimp only [feCanonCarryU64, feCanonCarryNat]
    rw [hq4, hq3, hq2, hq1, hq0]
  refine ⟨hqe, ?_, ?_⟩
  · rw [hqe]
    exact hqm.1
  · rw [hqe]
    exact hqm.2

private theorem feCanon_post_eq (c : Fe) (hcR : FeReduced c) :
    let q0 := (c.l0 + wrapFactor) >>> limbBits
    let q1 := (c.l1 + q0) >>> limbBits
    let q2 := (c.l2 + q1) >>> limbBits
    let q3 := (c.l3 + q2) >>> limbBits
    let q := (c.l4 + q3) >>> limbBits
    let t0 := c.l0 + wrapFactor * q
    let r0 := t0 &&& limbMask
    let k0 := t0 >>> limbBits
    let t1 := c.l1 + k0
    let r1 := t1 &&& limbMask
    let k1 := t1 >>> limbBits
    let t2 := c.l2 + k1
    let r2 := t2 &&& limbMask
    let k2 := t2 >>> limbBits
    let t3 := c.l3 + k2
    let r3 := t3 &&& limbMask
    let k3 := t3 >>> limbBits
    let r4 := (c.l4 + k3) &&& limbMask
    let res : Fe := ⟨r0, r1, r2, r3, r4⟩
    FeReduced res ∧ feVal res < prime ∧ feVal res = feVal c % prime := by
  have hcm := feCanon_math c hcR
  have hqc := feCanon_q_carry c hcR
  have ⟨h0, h1, hrest⟩ := hcR
  have ⟨h2, h3, h4⟩ := hrest
  have h19n : (wrapFactor : UInt64).toNat = 19 := rfl
  let q := feCanonCarryU64 c
  have hqb : q.toNat < 2 := by
    have := hqc.isBit
    dsimp only [q]
    omega
  have h19q : (wrapFactor * q).toNat = 19 * q.toNat := by
    have hlt : (wrapFactor : UInt64).toNat * q.toNat < 2 ^ 64 := by
      rw [h19n]
      omega
    rw [u64_mul_lt hlt, h19n]
  have ⟨_, hr0, hk0⟩ := limb_carry_step (x := c.l0) (c := wrapFactor * q) (by omega)
  have ⟨_, hr1, hk1⟩ :=
    limb_carry_step (x := c.l1) (c := (c.l0 + wrapFactor * q) >>> limbBits) (by omega)
  have ⟨_, hr2, hk2⟩ :=
    limb_carry_step (x := c.l2) (c := (c.l1 + (c.l0 + wrapFactor * q) >>> limbBits) >>> limbBits)
      (by omega)
  have ⟨_, hr3, hk3⟩ :=
    limb_carry_step (x := c.l3) (c :=
      (c.l2 + (c.l1 + (c.l0 + wrapFactor * q) >>> limbBits) >>> limbBits) >>> limbBits) (by omega)
  have ⟨_, hr4, _⟩ :=
    limb_carry_step (x := c.l4) (c :=
      (c.l3 + (c.l2 + (c.l1 + (c.l0 + wrapFactor * q) >>> limbBits) >>> limbBits) >>> limbBits) >>>
        limbBits)
      (by omega)
  have hqe := hqc.valEq
  dsimp only [q, feCanonCarryU64] at h19q hr0 hk0 hr1 hk1 hr2 hk2 hr3 hk3 hr4 hqe
  dsimp only [FeReduced, FeBound]
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega⟩, ?_, ?_⟩
  · dsimp only [feVal]
    simp only [hr0, hr1, hr2, hr3, hr4, hk3, hk2, hk1, hk0, h19q, hqe]
    exact hcm.1
  · dsimp only [feVal]
    simp only [hr0, hr1, hr2, hr3, hr4, hk3, hk2, hk1, hk0, h19q, hqe]
    exact hcm.2

private theorem feEncode_words (c : Fe) (hc : FeReduced c) :
    let w0 := c.l0 + (c.l1 <<< 51)
    let w1 := (c.l1 >>> 13) + (c.l2 <<< 38)
    let w2 := (c.l2 >>> 26) + (c.l3 <<< 25)
    let w3 := (c.l3 >>> 39) + (c.l4 <<< 12)
    val4 #v[w0, w1, w2, w3] = feVal c := by
  rcases hc with ⟨h0, h1, h2, h3, h4⟩
  have hsh51 : (c.l1 <<< 51).toNat = 2 ^ 51 * (c.l1.toNat % 2 ^ 13) :=
    u64_shl_mod c.l1 (k := 51) (by decide)
  have hr13 : (c.l1 >>> 13).toNat = c.l1.toNat / 2 ^ 13 := u64_shr_const c.l1 (k := 13) (by decide)
  have hsh38 : (c.l2 <<< 38).toNat = 2 ^ 38 * (c.l2.toNat % 2 ^ 26) :=
    u64_shl_mod c.l2 (k := 38) (by decide)
  have hr26 : (c.l2 >>> 26).toNat = c.l2.toNat / 2 ^ 26 := u64_shr_const c.l2 (k := 26) (by decide)
  have hsh25 : (c.l3 <<< 25).toNat = 2 ^ 25 * (c.l3.toNat % 2 ^ 39) :=
    u64_shl_mod c.l3 (k := 25) (by decide)
  have hr39 : (c.l3 >>> 39).toNat = c.l3.toNat / 2 ^ 39 := u64_shr_const c.l3 (k := 39) (by decide)
  have hsh12 : (c.l4 <<< 12).toNat = 2 ^ 12 * c.l4.toNat := by
    have h : (c.l4 <<< 12).toNat = 2 ^ 12 * (c.l4.toNat % 2 ^ 52) :=
      u64_shl_mod c.l4 (k := 12) (by decide)
    rwa [Nat.mod_eq_of_lt (by omega : c.l4.toNat < 2 ^ 52)] at h
  have hw0 := u64_add_lt (a := c.l0) (b := c.l1 <<< 51) (by omega)
  have hw1 := u64_add_lt (a := c.l1 >>> 13) (b := c.l2 <<< 38) (by omega)
  have hw2 := u64_add_lt (a := c.l2 >>> 26) (b := c.l3 <<< 25) (by omega)
  have hw3 := u64_add_lt (a := c.l3 >>> 39) (b := c.l4 <<< 12) (by omega)
  dsimp only [val4, feVal, val]
  simp only [Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_zero,
    List.getElem_cons_succ]
  rw [hw0, hw1, hw2, hw3, hsh51, hr13, hsh38, hr26, hsh25, hr39, hsh12]
  have := Nat.div_add_mod c.l1.toNat (2 ^ 13)
  have := Nat.div_add_mod c.l2.toNat (2 ^ 26)
  have := Nat.div_add_mod c.l3.toNat (2 ^ 39)
  omega

private theorem feEncode_byte_eq (ws : Vector UInt64 4) (v : Nat) (hval : val4 ws = v) {j : Nat}
    (hj : j < 32) :
    ((ws[j / 8] >>> (UInt64.ofNat (j % 8) * 8)) &&& 0xff).toUInt8 =
      UInt8.ofNat ((v / 256 ^ j) % 256) := by
  subst hval
  have h8n : (8 : UInt64).toNat = 8 := rfl
  have hmod8 := u64_ofNat_toNat (n := j % 8) (by omega)
  have hmul : (UInt64.ofNat (j % 8) * 8).toNat = (j % 8) * 8 := by
    have hlt : (UInt64.ofNat (j % 8)).toNat * (8 : UInt64).toNat < 2 ^ 64 := by
      rw [hmod8, h8n]
      omega
    rw [u64_mul_lt hlt, hmod8, h8n]
  have hm8 : (UInt64.ofNat (j % 8) * 8).toNat % 64 = (j % 8) * 8 := by
    rw [hmul]
    exact Nat.mod_eq_of_lt (by omega)
  have hsh :
    ((ws[j / 8] >>> (UInt64.ofNat (j % 8) * 8)) &&& 0xff).toNat =
      (ws[j / 8].toNat / 256 ^ (j % 8)) % 256 := by
    rw [UInt64.toNat_and, show (0xff : UInt64).toNat = 2 ^ 8 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod, UInt64.toNat_shiftRight, hm8, Nat.shiftRight_eq_div_pow,
      show 2 ^ ((j % 8) * 8) = 256 ^ (j % 8) by
        rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul, Nat.mul_comm]]
  apply UInt8.toNat_inj.mp
  rw [UInt64.toNat_toUInt8, UInt8.toNat_ofNat', hsh, Nat.mod_mod_of_dvd _ (by decide : 256 ∣ 2 ^ 8),
    Nat.mod_eq_of_lt
      (Nat.lt_of_lt_of_eq (Nat.mod_lt _ (by decide : 0 < 256)) (by decide : 256 = 2 ^ 8)),
    ← val4_div_word ws (q := j / 8) (by omega)]
  have hje : 256 ^ j = 2 ^ (64 * (j / 8)) * 256 ^ (j % 8) := by
    rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_add]
    congr 1
    omega
  have hpow : 2 ^ 64 = 256 ^ (j % 8) * (256 * 256 ^ (7 - j % 8)) := by
    rw [show (2 ^ 64 : Nat) = 256 ^ 8 by decide, ← Nat.pow_succ', ← Nat.pow_add]
    congr 1
    omega
  conv =>
    rhs
    rw [hje, ← Nat.div_div_eq_div_mul]
  let m := val4 ws / 2 ^ (64 * (j / 8))
  have hdm := Nat.div_add_mod m (2 ^ 64)
  change (m % 2 ^ 64 / 256 ^ (j % 8)) % 256 = (m / 256 ^ (j % 8)) % 256
  conv =>
    rhs
    rw [← hdm, Nat.add_comm, hpow, Nat.mul_assoc,
      Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide : 0 < 256)), Nat.mul_assoc 256,
      Nat.add_mul_mod_self_left]
  rw [hpow]

/-- Loop invariant for accumulating 32 little-endian bytes into four 64-bit words. -/
private def DecodeStepInv (ws : Vector UInt64 4) (s : Vector UInt8 32) (i : Nat) : Prop :=
  (∀ j (hj : j < 4), ws[j].toNat < 2 ^ (8 * min 8 (i - 8 * j))) ∧ val4 ws = leNum (s.toList.take i)

/-- One byte-accumulation step of `feDecode255` on the 4-word buffer `ws`. -/
private def feDecodeStepWords (ws : Vector UInt64 4) (s : Vector UInt8 32) (i : Nat) (hi : i < 32) :
    Vector UInt64 4 :=
  ws.set (i / 8) (ws[i / 8] + (s[i].toUInt64 <<< (UInt64.ofNat (i % 8) * 8)))

private theorem feDecode_byte_shift (b : UInt8) {k : Nat} (hk : k < 8) :
    (b.toUInt64 <<< (UInt64.ofNat k * 8)).toNat = b.toNat * 2 ^ (8 * k) := by
  have h8n : (8 : UInt64).toNat = 8 := rfl
  have hmod8 := u64_ofNat_toNat (n := k) (by omega)
  have hsh_nat : (UInt64.ofNat k * 8).toNat = k * 8 := by
    have hlt : (UInt64.ofNat k).toNat * (8 : UInt64).toNat < 2 ^ 64 := by
      rw [hmod8, h8n]
      omega
    rw [u64_mul_lt hlt, hmod8, h8n]
  have hpow64 : 2 ^ (8 * (k + 1)) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
  have h256 : 256 * 2 ^ (8 * k) = 2 ^ (8 * (k + 1)) := by
    rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_add]
    congr 1
    omega
  have hmul_lt : b.toNat * 2 ^ (8 * k) < 2 ^ (8 * (k + 1)) := by
    rw [← h256]
    exact Nat.mul_lt_mul_of_pos_right b.toNat_lt (Nat.two_pow_pos _)
  rw [UInt64.toNat_shiftLeft, UInt8.toNat_toUInt64, hsh_nat,
    Nat.mod_eq_of_lt (by omega : k * 8 < 64), Nat.shiftLeft_eq, Nat.mul_comm k 8]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hmul_lt hpow64)

private theorem feDecode_step_math (ws : Vector UInt64 4) (s : Vector UInt8 32) {i : Nat}
    (hi : i < 32) (hinv : DecodeStepInv ws s i) :
    DecodeStepInv (feDecodeStepWords ws s i hi) s (i + 1) := by
  rcases hinv with ⟨hb, hv⟩
  have hqi : i / 8 < 4 := by omega
  have hcur : ws[i / 8].toNat < 2 ^ (8 * (i % 8)) := by
    have h := hb (i / 8) hqi
    rwa [show min 8 (i - 8 * (i / 8)) = i % 8 by omega] at h
  have hpow64 : 2 ^ (8 * (i % 8 + 1)) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
  have h256 : 256 * 2 ^ (8 * (i % 8)) = 2 ^ (8 * (i % 8 + 1)) := by
    rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_add]
    congr 1
    omega
  have hsh := feDecode_byte_shift s[i] (k := i % 8) (Nat.mod_lt _ (by decide))
  have hsum_lt : ws[i / 8].toNat + s[i].toNat * 2 ^ (8 * (i % 8)) < 2 ^ (8 * (i % 8 + 1)) := by
    calc
      ws[i / 8].toNat + s[i].toNat * 2 ^ (8 * (i % 8)) <
          2 ^ (8 * (i % 8)) + s[i].toNat * 2 ^ (8 * (i % 8)) :=
        Nat.add_lt_add_right hcur _
      _ = (s[i].toNat + 1) * 2 ^ (8 * (i % 8)) := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      _ ≤ 256 * 2 ^ (8 * (i % 8)) := Nat.mul_le_mul_right _ s[i].toNat_lt
      _ = 2 ^ (8 * (i % 8 + 1)) := h256
  have haddLt :
    ws[i / 8].toNat + (s[i].toUInt64 <<< (UInt64.ofNat (i % 8) * 8)).toNat < 2 ^ 64 := by
    rw [hsh]
    exact Nat.lt_of_lt_of_le hsum_lt hpow64
  have hadd := u64_add_lt haddLt
  dsimp only [feDecodeStepWords, DecodeStepInv]
  constructor
  · intro j hj
    rw [Vector.getElem_set]
    split
    next heq =>
      subst heq
      rw [hadd, hsh]
      rwa [show min 8 (i + 1 - 8 * (i / 8)) = i % 8 + 1 by omega]
    next hne =>
      have : min 8 (i - 8 * j) ≤ min 8 (i + 1 - 8 * j) := by omega
      exact Nat.lt_of_lt_of_le (hb j hj) (Nat.pow_le_pow_right (by decide) (by omega))
  · have hiLen : i < s.toList.length := by
      simp
      omega
    rw [val4_set_add ws hqi _ hadd, hsh, hv, leNum_take_succ s.toList hiLen, Vector.getElem_toList]
    have hpowi : 256 ^ i = 2 ^ (64 * (i / 8)) * 2 ^ (8 * (i % 8)) := by
      rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul, ← Nat.pow_add]
      congr 1
      omega
    rw [hpowi, Nat.mul_left_comm, Nat.mul_comm s[i].toNat]

private theorem val4_split255 (ws : Vector UInt64 4) :
    val4 ws % 2 ^ 255 =
        ws[0].toNat + 2 ^ 64 * ws[1].toNat + 2 ^ 128 * ws[2].toNat +
          2 ^ 192 * (ws[3].toNat % 2 ^ 63) ∧
      val4 ws / 2 ^ 255 = ws[3].toNat / 2 ^ 63 := by
  dsimp only [val4]
  have hb0 := ws[0].toNat_lt
  have hb1 := ws[1].toNat_lt
  have hb2 := ws[2].toNat_lt
  have hw3d := Nat.div_add_mod ws[3].toNat (2 ^ 63)
  have hm3 := Nat.mod_lt ws[3].toNat (by decide : 0 < 2 ^ 63)
  have hsplit :
    ws[0].toNat + 2 ^ 64 * ws[1].toNat + 2 ^ 128 * ws[2].toNat + 2 ^ 192 * ws[3].toNat =
      (ws[0].toNat + 2 ^ 64 * ws[1].toNat + 2 ^ 128 * ws[2].toNat +
          2 ^ 192 * (ws[3].toNat % 2 ^ 63)) +
        2 ^ 255 * (ws[3].toNat / 2 ^ 63) := by
    rw [show
        2 ^ 192 * ws[3].toNat = 2 ^ 192 * (2 ^ 63 * (ws[3].toNat / 2 ^ 63) + ws[3].toNat % 2 ^ 63)
        by rw [hw3d]]
    omega
  have hlt255 :
    ws[0].toNat + 2 ^ 64 * ws[1].toNat + 2 ^ 128 * ws[2].toNat + 2 ^ 192 * (ws[3].toNat % 2 ^ 63) <
      2 ^ 255 := by
    omega
  constructor
  · rw [hsplit, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt255]
  · rw [hsplit, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hlt255, Nat.zero_add]

/-- Five 51-bit limbs unpacked from four 64-bit little-endian words after masking bit 255. -/
private def feDecodeLimbs (ws : Vector UInt64 4) : Fe :=
  let w0 := ws[0]
  let w1 := ws[1]
  let w2 := ws[2]
  let w3 := ws[3] &&& 0x7fffffffffffffff
  ⟨w0 &&& limbMask, ((w0 >>> 51) + (w1 <<< 13)) &&& limbMask,
    ((w1 >>> 38) + (w2 <<< 26)) &&& limbMask, ((w2 >>> 25) + (w3 <<< 39)) &&& limbMask, w3 >>> 12⟩

private theorem feDecode_limbs (ws : Vector UInt64 4) :
    FeReduced (feDecodeLimbs ws) ∧ feVal (feDecodeLimbs ws) = val4 ws % 2 ^ 255 := by
  have hw3 : (ws[3] &&& (0x7fffffffffffffff : UInt64)).toNat = ws[3].toNat % 2 ^ 63 := by
    rw [UInt64.toNat_and, show (0x7fffffffffffffff : UInt64).toNat = 2 ^ 63 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod]
  have hl0 := u64_and_mask51 ws[0]
  have hl1 :
    (((ws[0] >>> 51) + (ws[1] <<< 13)) &&& limbMask).toNat =
      (ws[0].toNat / 2 ^ 51 + 2 ^ 13 * (ws[1].toNat % 2 ^ 38)) % 2 ^ 51 :=
    u64_pack51 ws[0] ws[1] (r := 51) (l := 13) ⟨by decide, by decide, by decide⟩
  have hl2 :
    (((ws[1] >>> 38) + (ws[2] <<< 26)) &&& limbMask).toNat =
      (ws[1].toNat / 2 ^ 38 + 2 ^ 26 * (ws[2].toNat % 2 ^ 25)) % 2 ^ 51 :=
    u64_pack51 ws[1] ws[2] (r := 38) (l := 26) ⟨by decide, by decide, by decide⟩
  have hl3 :
    (((ws[2] >>> 25) + ((ws[3] &&& 0x7fffffffffffffff) <<< 39)) &&& limbMask).toNat =
      (ws[2].toNat / 2 ^ 25 + 2 ^ 39 * ((ws[3] &&& 0x7fffffffffffffff).toNat % 2 ^ 12)) % 2 ^ 51 :=
    u64_pack51 ws[2] (ws[3] &&& 0x7fffffffffffffff) (r := 25) (l := 39)
      ⟨by decide, by decide, by decide⟩
  have hl4 :
    ((ws[3] &&& 0x7fffffffffffffff) >>> 12).toNat = (ws[3] &&& 0x7fffffffffffffff).toNat / 2 ^ 12 :=
    u64_shr_const (ws[3] &&& 0x7fffffffffffffff) (k := 12) (by decide)
  have hm3 := Nat.mod_lt ws[3].toNat (by decide : 0 < 2 ^ 63)
  dsimp only [feDecodeLimbs, FeReduced, FeBound]
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega⟩, ?_⟩
  rw [(val4_split255 ws).1]
  dsimp only [feVal, val]
  rw [hl0, hl1, hl2, hl3, hl4, hw3]
  have := Nat.div_add_mod ws[0].toNat (2 ^ 51)
  have := Nat.div_add_mod ws[1].toNat (2 ^ 38)
  have := Nat.div_add_mod ws[2].toNat (2 ^ 25)
  have := Nat.div_add_mod (ws[3].toNat % 2 ^ 63) (2 ^ 12)
  have hb0 := ws[0].toNat_lt
  have hb1 := ws[1].toNat_lt
  have hb2 := ws[2].toNat_lt
  omega

private theorem feDecode_canon_ok (y : Fe) (hred : FeReduced y) :
    ((feCanonCarryU64 y ^^^ 1).toNat = 0 ∨ (feCanonCarryU64 y ^^^ 1).toNat = 1) ∧
      ((feCanonCarryU64 y ^^^ 1).toNat = 1 ↔ feVal y < prime) := by
  have hqc := feCanon_q_carry y hred
  have hiff := hqc.ltPrimeIff
  rcases hqc.isBit with hq0 | hq1
  · have hqe : feCanonCarryU64 y = 0 := UInt64.toNat_inj.mp hq0
    have hltp : feVal y < prime := hiff.mp hq0
    have hxor : (feCanonCarryU64 y ^^^ 1).toNat = 1 := by
      rw [hqe]
      decide
    exact ⟨Or.inr hxor, by simp [hxor, hltp]⟩
  · have hqe : feCanonCarryU64 y = 1 := UInt64.toNat_inj.mp hq1
    have hge : ¬feVal y < prime := fun hc => by
      have hz := hiff.mpr hc
      omega
    have hxor : (feCanonCarryU64 y ^^^ 1).toNat = 0 := by
      rw [hqe]
      decide
    exact ⟨Or.inl hxor, by simp [hxor, hge]⟩

private theorem feDecode_post_eq (ws : Vector UInt64 4) (s_list : List UInt8)
    (lenEq : val4 ws = leNum s_list) :
    let sign := ws[3] >>> 63
    let w0 := ws[0]
    let w1 := ws[1]
    let w2 := ws[2]
    let w3 := ws[3] &&& 0x7fffffffffffffff
    let l0 := w0 &&& limbMask
    let l1 := ((w0 >>> 51) + (w1 <<< 13)) &&& limbMask
    let l2 := ((w1 >>> 38) + (w2 <<< 26)) &&& limbMask
    let l3 := ((w2 >>> 25) + (w3 <<< 39)) &&& limbMask
    let l4 := w3 >>> 12
    let q0 := (l0 + wrapFactor) >>> limbBits
    let q1 := (l1 + q0) >>> limbBits
    let q2 := (l2 + q1) >>> limbBits
    let q3 := (l3 + q2) >>> limbBits
    let q := (l4 + q3) >>> limbBits
    let ok := q ^^^ 1
    let y : Fe := ⟨l0, l1, l2, l3, l4⟩
    FeReduced y ∧
      (sign.toNat = 0 ∨ sign.toNat = 1) ∧
      (ok.toNat = 0 ∨ ok.toNat = 1) ∧
      feVal y = leNum s_list % 2 ^ 255 ∧
      sign.toNat = leNum s_list / 2 ^ 255 ∧ (ok.toNat = 1 ↔ leNum s_list % 2 ^ 255 < prime) := by
  have ⟨hred, hval⟩ := feDecode_limbs ws
  have ⟨hok01, hokIff⟩ := feDecode_canon_ok _ hred
  have hsgn : (ws[3] >>> (63 : UInt64)).toNat = ws[3].toNat / 2 ^ 63 :=
    u64_shr_const ws[3] (k := 63) (by decide)
  have hsign01 : (ws[3] >>> 63).toNat = 0 ∨ (ws[3] >>> 63).toNat = 1 := by
    have := ws[3].toNat_lt
    omega
  have hsgn255 : (ws[3] >>> 63).toNat = leNum s_list / 2 ^ 255 := by
    rw [hsgn, ← lenEq, (val4_split255 ws).2]
  rw [lenEq] at hval
  rw [hval] at hokIff
  exact ⟨hred, hsign01, hok01, hval, hsgn255, hokIff⟩

private theorem feIsZero_post_eq (r : Fe) (v : Nat) (hceq : feVal r = v % prime) :
    (((~~~(r.l0 ||| r.l1 ||| r.l2 ||| r.l3 ||| r.l4) &&&
            ((r.l0 ||| r.l1 ||| r.l2 ||| r.l3 ||| r.l4) - 1)) >>>
          63)).toNat =
      if v % prime = 0 then 1 else 0 := by
  let d := r.l0 ||| r.l1 ||| r.l2 ||| r.l3 ||| r.l4
  change (((~~~d &&& (d - 1)) >>> 63)).toNat = if v % prime = 0 then 1 else 0
  rw [ct_isZero64]
  by_cases h0 : d = 0
  · have hl : (r.l0 ||| r.l1 ||| r.l2 ||| r.l3 ||| r.l4) = 0 := h0
    simp only [u64_or_eq_zero] at hl
    have hv : v % prime = 0 := by
      rw [← hceq]
      simp only [feVal, val, hl.1.1.1.1, hl.1.1.1.2, hl.1.1.2, hl.1.2, hl.2]
      rfl
    simp [h0, hv]
  · have hv : v % prime ≠ 0 := by
      rw [← hceq]
      intro hvz
      dsimp only [feVal, val] at hvz
      simp only [Nat.add_eq_zero_iff, Nat.mul_eq_zero, show 2 ^ 51 ≠ 0 by decide,
        show 2 ^ 102 ≠ 0 by decide, show 2 ^ 153 ≠ 0 by decide, show 2 ^ 204 ≠ 0 by decide,
        false_or] at hvz
      apply h0
      dsimp only [d]
      simp only [u64_or_eq_zero]
      exact
        ⟨⟨⟨⟨UInt64.toNat_inj.mp hvz.1.1.1.1, UInt64.toNat_inj.mp hvz.1.1.1.2⟩,
              UInt64.toNat_inj.mp hvz.1.1.2⟩,
            UInt64.toNat_inj.mp hvz.1.2⟩,
          UInt64.toNat_inj.mp hvz.2⟩
    simp [h0, hv]

/-! ## Constant-Time Field Operations -/

private theorem fePowBits_bit01 (e : Vector UInt64 4) {k : Nat} (hk : k < 256) :
    ((e[k / 64] >>> UInt64.ofNat (k % 64)) &&& 1).toNat = 0 ∨
      ((e[k / 64] >>> UInt64.ofNat (k % 64)) &&& 1).toNat = 1 := by
  rw [val4_bit e hk]
  have := Nat.mod_lt (val4 e / 2 ^ k) (by decide : 0 < 2)
  omega

/-- Loop-step evidence for one constant-time square-and-multiply iteration in `fePowBits`. -/
private structure PowBitsStepHyp (base out sq mul : Fe) (e : Vector UInt64 4) (k : Nat) : Prop where
  /-- Squaring step produces a weakly reduced square of `out`. -/
  sqOk : FeWeak sq ∧ feVal sq % prime = fmul (feVal out) (feVal out)
  /-- Multiplication step produces a weakly reduced product `sq * base`. -/
  mulOk : FeWeak mul ∧ feVal mul % prime = fmul (feVal sq) (feVal base)
  /-- Bit index `k` is within the 256-bit exponent. -/
  kLt : k < 256

/-- Selected accumulator after one square-and-multiply step at exponent bit `k`. -/
private def powBitsStepFe (sq mul : Fe) (e : Vector UInt64 4) (k : Nat) (hk : k < 256) : Fe :=
  if ((e[k / 64]'(by omega) >>> UInt64.ofNat (k % 64)) &&& 1).toNat = 0 then sq else mul

private theorem fePowBits_step_inv {base out sq mul : Fe} {e : Vector UInt64 4} {k : Nat}
    (h : PowBitsStepHyp base out sq mul e k) :
    FeWeak (powBitsStepFe sq mul e k h.kLt) ∧
      powBits (feVal base) (val4 e) k (feVal (powBitsStepFe sq mul e k h.kLt)) % prime =
        powBits (feVal base) (val4 e) (k + 1) (feVal out) % prime := by
  have hk := h.kLt
  have hvb := val4_bit e hk
  dsimp only [powBitsStepFe, powBits]
  constructor
  · split
    · exact h.sqOk.1
    · exact h.mulOk.1
  · by_cases hb0 : ((e[k / 64]'(by omega) >>> UInt64.ofNat (k % 64)) &&& 1).toNat = 0
    · have hbne : (val4 e / 2 ^ k) % 2 ≠ 1 := by omega
      rw [ite_eq_left hb0, ite_eq_right hbne, ← h.sqOk.2, powBits_mod]
    · have hb1' : (val4 e / 2 ^ k) % 2 = 1 := by
        have := Nat.mod_lt (val4 e / 2 ^ k) (by decide : 0 < 2)
        omega
      have hmod_mul : ∀ x y : Nat, fmul x y = fmul (x % prime) y := fun x y => by
        simp only [fmul, mod_mul_left]
      rw [ite_eq_right hb0, ite_eq_left hb1']
      conv =>
        lhs
        rw [← powBits_mod, h.mulOk.2, hmod_mul, h.sqOk.2]

private theorem feByte_shift_lt {i : Nat} (_hi : i < 32) :
    Scalar.toNat ((i % 8).toUInt64 * 8) < 64 := by
  have h8n : (8 : UInt64).toNat = 8 := rfl
  have hlt : (UInt64.ofNat (i % 8)).toNat * (8 : UInt64).toNat < 2 ^ 64 := by
    rw [u64_ofNat_toNat (by omega), h8n]
    omega
  rw [Scalar.toNat_u64, u64_mul_lt hlt, u64_ofNat_toNat (by omega), h8n]
  omega

/-- Loop invariant for writing the first `k` little-endian bytes of `v` into `out`. -/
private def FeEncodeInv (out init : Vector UInt8 32) (v k : Nat) : Prop :=
  ∀ j (hj : j < 32), out[j] = if j < k then UInt8.ofNat ((v / 256 ^ j) % 256) else init[j]

private theorem feEncode_step_inv {out init : Vector UInt8 32} {ws : Vector UInt64 4} {v i : Nat}
    (hval : val4 ws = v) (hi : i < 32) (hinv : FeEncodeInv out init v i) :
    FeEncodeInv (out.set i ((ws[i / 8] >>> (UInt64.ofNat (i % 8) * 8)) &&& 0xff).toUInt8) init v
      (i + 1) := by
  intro j hj
  rw [Vector.getElem_set]
  by_cases hji : j = i
  · subst hji
    simp only [↓reduceIte, show j < j + 1 by omega]
    exact feEncode_byte_eq ws v hval hi
  · rw [ite_eq_right (fun h => hji h.symm), hinv j hj]
    by_cases hlt : j < i
    · simp [hlt, show j < i + 1 by omega]
    · simp [hlt, show ¬(j < i + 1) by omega]

private theorem feAdd_carryIn {f g : Fe} (hf : FeWeak f) (hg : FeWeak g) :
    FeCarryIn ⟨f.l0 + g.l0, f.l1 + g.l1, f.l2 + g.l2, f.l3 + g.l3, f.l4 + g.l4⟩ := by
  dsimp only [FeWeak, FeCarryIn, FeBound] at *
  have h0 := u64_add_lt (a := f.l0) (b := g.l0) (by omega)
  have h1 := u64_add_lt (a := f.l1) (b := g.l1) (by omega)
  have h2 := u64_add_lt (a := f.l2) (b := g.l2) (by omega)
  have h3 := u64_add_lt (a := f.l3) (b := g.l3) (by omega)
  have h4 := u64_add_lt (a := f.l4) (b := g.l4) (by omega)
  exact ⟨by omega, by omega, by omega, by omega, by omega⟩

private theorem feAdd_val_eq {f g : Fe} (hf : FeWeak f) (hg : FeWeak g) :
    feVal ⟨f.l0 + g.l0, f.l1 + g.l1, f.l2 + g.l2, f.l3 + g.l3, f.l4 + g.l4⟩ % prime =
      fadd (feVal f) (feVal g) := by
  dsimp only [FeWeak, FeBound, feVal, val, fadd] at *
  rw [u64_add_lt (by omega), u64_add_lt (by omega), u64_add_lt (by omega), u64_add_lt (by omega),
    u64_add_lt (by omega)]
  congr 1
  omega

/-- Proof-only column preconditions for the five `mulCol` calls in `feMul`. -/
private structure FeMulColsPre (f g : Fe) : Prop where
  /-- Column 0 precondition. -/
  col0 :
    MulColPre f.l0.toNat f.l1.toNat f.l2.toNat f.l3.toNat f.l4.toNat g.l0.toNat
      (g.l4 * wrapFactor).toNat (g.l3 * wrapFactor).toNat (g.l2 * wrapFactor).toNat
      (g.l1 * wrapFactor).toNat
  /-- Column 1 precondition. -/
  col1 :
    MulColPre f.l0.toNat f.l1.toNat f.l2.toNat f.l3.toNat f.l4.toNat g.l1.toNat g.l0.toNat
      (g.l4 * wrapFactor).toNat (g.l3 * wrapFactor).toNat (g.l2 * wrapFactor).toNat
  /-- Column 2 precondition. -/
  col2 :
    MulColPre f.l0.toNat f.l1.toNat f.l2.toNat f.l3.toNat f.l4.toNat g.l2.toNat g.l1.toNat
      g.l0.toNat (g.l4 * wrapFactor).toNat (g.l3 * wrapFactor).toNat
  /-- Column 3 precondition. -/
  col3 :
    MulColPre f.l0.toNat f.l1.toNat f.l2.toNat f.l3.toNat f.l4.toNat g.l3.toNat g.l2.toNat
      g.l1.toNat g.l0.toNat (g.l4 * wrapFactor).toNat
  /-- Column 4 precondition. -/
  col4 :
    MulColPre f.l0.toNat f.l1.toNat f.l2.toNat f.l3.toNat f.l4.toNat g.l4.toNat g.l3.toNat
      g.l2.toNat g.l1.toNat g.l0.toNat

private theorem feMul_cols_pre {f g : Fe} (hf : FeLoose f) (hg : FeLoose g) : FeMulColsPre f g := by
  dsimp only [FeLoose, FeBound] at hf hg
  have hf0 : f.l0.toNat < 2 ^ 53 := by omega
  have hf1 : f.l1.toNat < 2 ^ 53 := by omega
  have hf2 : f.l2.toNat < 2 ^ 53 := by omega
  have hf3 : f.l3.toNat < 2 ^ 53 := by omega
  have hf4 : f.l4.toNat < 2 ^ 53 := by omega
  have hw1 := u64_mul_wrap_lt (by omega : g.l1.toNat < 2 ^ 53)
  have hw2 := u64_mul_wrap_lt (by omega : g.l2.toNat < 2 ^ 53)
  have hw3 := u64_mul_wrap_lt (by omega : g.l3.toNat < 2 ^ 53)
  have hw4 := u64_mul_wrap_lt (by omega : g.l4.toNat < 2 ^ 53)
  exact
    { col0 := ⟨hf0, hf1, hf2, hf3, hf4, by omega, hw4, hw3, hw2, hw1⟩
      col1 := ⟨hf0, hf1, hf2, hf3, hf4, by omega, by omega, hw4, hw3, hw2⟩
      col2 := ⟨hf0, hf1, hf2, hf3, hf4, by omega, by omega, by omega, hw4, hw3⟩
      col3 := ⟨hf0, hf1, hf2, hf3, hf4, by omega, by omega, by omega, by omega, hw4⟩
      col4 := ⟨hf0, hf1, hf2, hf3, hf4, by omega, by omega, by omega, by omega, by omega⟩ }

section

-- Secrecy label shared by the compiled constant-time field operations.
variable {ℓ : Secrecy}
set_option mp.autoProve false

-- Carry-reduce a 5-limb field element in place.
public mp def feCarry (h : &mut Labeled ℓ Fe) requires FeCarryIn h ensures
  FeCarryOut h' ∧ FeWeak h' ∧ feVal h' % prime = feVal h % prime ∧ (FeCarryOut h → FeReduced h') :
  Unit := do
  let t0 := h.l0
  let c0 := t0 >>> limbBits
  let r0 := t0 &&& limbMask
  let t1 := h.l1 +% c0
  let c1 := t1 >>> limbBits
  let r1 := t1 &&& limbMask
  let t2 := h.l2 +% c1
  let c2 := t2 >>> limbBits
  let r2 := t2 &&& limbMask
  let t3 := h.l3 +% c2
  let c3 := t3 >>> limbBits
  let r3 := t3 &&& limbMask
  let t4 := h.l4 +% c3
  let c4 := t4 >>> limbBits
  let r4 := t4 &&& limbMask
  let t0' := r0 +% wrapFactor *% c4
  let c0' := t0' >>> limbBits
  let r0' := t0' &&& limbMask
  let r1' := r1 +% c0'
  h := ⟨r0', r1', r2, r3, r4⟩

mp prove feCarry by
  mp_vcgen
  mp_case obligation => simp_all [Scalar.toNat]
  mp_case post =>
    dsimp only [feCarry.Pre, feCarry.Post] at *
    exact feCarry_post_eq h h_pre

private theorem feCarry_out {h h' : Fe} (hc : feCarry.Post h () h') : FeCarryOut h' :=
  hc.1

private theorem feCarry_weak {h h' : Fe} (hc : feCarry.Post h () h') : FeWeak h' :=
  hc.2.1

private theorem feCarry_val {h h' : Fe} (hc : feCarry.Post h () h') :
    feVal h' % prime = feVal h % prime :=
  And.left hc.2.2

private theorem feCarry_reduced {h h' : Fe} (hc : feCarry.Post h () h') (ho : FeCarryOut h) :
    FeReduced h' :=
  And.right hc.2.2 ho

-- Add two weakly reduced field elements `f + g` into `h` and carry-reduce to weak bounds.
public mp def feAdd (h : &mut Labeled ℓ Fe) (f g : &Labeled ℓ Fe) requires
  FeWeak f ∧ FeWeak g ensures FeWeak h' ∧ feVal h' % prime = fadd (feVal f) (feVal g) : Unit := do
  h := ⟨f.l0 +% g.l0, f.l1 +% g.l1, f.l2 +% g.l2, f.l3 +% g.l3, f.l4 +% g.l4⟩
  feCarry (&mut h)

mp prove feAdd by
  mp_vcgen
  mp_case pre =>
    dsimp only [feAdd.Pre, feCarry.Pre] at *
    exact feAdd_carryIn h_pre.1 h_pre.2
  mp_case post =>
    dsimp only [feAdd.Pre, feAdd.Post] at *
    exact ⟨feCarry_weak h_feCarry, (feCarry_val h_feCarry).trans (feAdd_val_eq h_pre.1 h_pre.2)⟩

-- Subtract two weakly reduced field elements `f - g` into `h` and carry-reduce to weak bounds.
public mp def feSub (h : &mut Labeled ℓ Fe) (f g : &Labeled ℓ Fe) requires
  FeWeak f ∧ FeWeak g ensures FeWeak h' ∧ feVal h' % prime = fsub (feVal f) (feVal g) : Unit := do
  h :=
    ⟨f.l0 +% twoPrime0 -% g.l0, f.l1 +% twoPrimeN -% g.l1, f.l2 +% twoPrimeN -% g.l2,
      f.l3 +% twoPrimeN -% g.l3, f.l4 +% twoPrimeN -% g.l4⟩
  feCarry (&mut h)

mp prove feSub by
  mp_vcgen
  mp_case pre =>
    dsimp only [feSub.Pre, feCarry.Pre] at *
    exact (feSub_pre_eq f g h_pre.1 h_pre.2).1
  mp_case post =>
    dsimp only [feSub.Pre, feSub.Post] at *
    exact
      ⟨feCarry_weak h_feCarry, (feCarry_val h_feCarry).trans (feSub_pre_eq f g h_pre.1 h_pre.2).2⟩

-- Negate a weakly reduced field element `-f` into `h`.
public mp def feNeg (h : &mut Labeled ℓ Fe) (f : &Labeled ℓ Fe) requires FeWeak f ensures
  FeWeak h' ∧ feVal h' % prime = fneg (feVal f) : Unit := do
  let z : Labeled ℓ Fe := ⟨0, 0, 0, 0, 0⟩
  feSub (&mut h) (&z) (&f)

mp prove feNeg by
  mp_vcgen
  mp_case pre =>
    dsimp only [feNeg.Pre, feSub.Pre, FeWeak, FeBound] at *
    exact ⟨⟨by decide, by decide, by decide, by decide, by decide⟩, h_pre⟩
  mp_case post =>
    dsimp only [feNeg.Pre, feNeg.Post, feSub.Post] at *
    rcases h_feSub with ⟨hw, hm⟩
    exact
      ⟨hw, by
        rw [hm]
        rfl⟩

-- Constant-time conditional overwrite (`if c = 0 then dst else src`).
public mp def feCmov (dst : &mut Labeled ℓ Fe) (src : &Labeled ℓ Fe) (c : Labeled ℓ UInt64) requires
  c = 0 ∨ c = 1 ensures dst' = if c = 0 then dst else src : Unit := do
  let mask := 0 -% c
  dst :=
    ⟨(mask &&& (dst.l0 ^^^ src.l0)) ^^^ dst.l0, (mask &&& (dst.l1 ^^^ src.l1)) ^^^ dst.l1,
      (mask &&& (dst.l2 ^^^ src.l2)) ^^^ dst.l2, (mask &&& (dst.l3 ^^^ src.l3)) ^^^ dst.l3,
      (mask &&& (dst.l4 ^^^ src.l4)) ^^^ dst.l4⟩

mp prove feCmov by
  mp_vcgen
  dsimp only [feCmov.Pre, feCmov.Post] at *
  rcases h_pre with hc | hc
  · change c.toNat = (0 : UInt64).toNat at hc
    have h0 := UInt64.toNat_inj.mp hc
    subst h0
    simp
  · change c.toNat = (1 : UInt64).toNat at hc
    have h1 := UInt64.toNat_inj.mp hc
    subst h1
    rw [ct_xor_select 1 (Or.inr rfl), ct_xor_select 1 (Or.inr rfl), ct_xor_select 1 (Or.inr rfl),
      ct_xor_select 1 (Or.inr rfl), ct_xor_select 1 (Or.inr rfl)]
    simp

-- Constant-time conditional swap of two field elements (`if swap = 1` then swap else leave).
public mp def feCswap (a b : &mut Labeled ℓ Fe) (swap : Labeled ℓ UInt64) requires
  swap = 0 ∨ swap = 1 ensures a' = (if swap = 1 then b else a) ∧ b' = (if swap = 1 then a else b) :
  Unit := do
  let origA := a
  feCmov (&mut a) (&b) swap
  feCmov (&mut b) (&origA) swap

mp prove feCswap by
  mp_vcgen
  all_goals dsimp only [feCswap.Pre, feCswap.Post, feCmov.Pre, feCmov.Post] at *
  · exact h_pre
  · exact h_pre
  · rcases h_pre with hc | hc
    · have h0 : swap = 0 := UInt64.toNat_inj.mp hc
      subst h0
      simp [h_feCmov, h_feCmov_2]
    · have h1 : swap = 1 := UInt64.toNat_inj.mp hc
      subst h1
      simp [h_feCmov, h_feCmov_2]

-- Compute one 5-term schoolbook column sum in split 53-bit accumulators.
public mp def mulCol (lo hi : &mut Labeled ℓ UInt64)
  (x0 x1 x2 x3 x4 y0 y1 y2 y3 y4 : Labeled ℓ UInt64) requires
  MulColPre x0 x1 x2 x3 x4 y0 y1 y2 y3 y4 ensures MulColPost x0 x1 x2 x3 x4 y0 y1 y2 y3 y4 lo' hi' :
  Unit := do
  let mask53 : Labeled ℓ UInt64 := 0x1fffffffffffff
  lo :=
    ((x0 *% y0) &&& mask53) +% ((x1 *% y1) &&& mask53) +% ((x2 *% y2) &&& mask53) +%
      ((x3 *% y3) &&& mask53) +%
      ((x4 *% y4) &&& mask53)
  hi :=
    mulHi (x0 <<< splitShift) y0 +% mulHi (x1 <<< splitShift) y1 +% mulHi (x2 <<< splitShift) y2 +%
      mulHi (x3 <<< splitShift) y3 +%
      mulHi (x4 <<< splitShift) y4

mp prove mulCol by
  mp_vcgen
  mp_case obligation => simp_all [Scalar.toNat]
  mp_case post =>
    dsimp only [mulCol.Pre, mulCol.Post] at *
    exact mulCol_post_eq x0 x1 x2 x3 x4 y0 y1 y2 y3 y4 h_pre

-- Multiply two loose field elements `f * g` into `h` and carry-reduce to weak bounds.
public mp def feMul (h : &mut Labeled ℓ Fe) (f g : &Labeled ℓ Fe) requires
  FeLoose f ∧ FeLoose g ensures FeWeak h' ∧ feVal h' % prime = fmul (feVal f) (feVal g) : Unit := do
  let g1_19 := g.l1 *% wrapFactor
  let g2_19 := g.l2 *% wrapFactor
  let g3_19 := g.l3 *% wrapFactor
  let g4_19 := g.l4 *% wrapFactor
  let mut lo0 : Labeled ℓ UInt64 := 0
  let mut hi0 : Labeled ℓ UInt64 := 0
  let mut lo1 : Labeled ℓ UInt64 := 0
  let mut hi1 : Labeled ℓ UInt64 := 0
  let mut lo2 : Labeled ℓ UInt64 := 0
  let mut hi2 : Labeled ℓ UInt64 := 0
  let mut lo3 : Labeled ℓ UInt64 := 0
  let mut hi3 : Labeled ℓ UInt64 := 0
  let mut lo4 : Labeled ℓ UInt64 := 0
  let mut hi4 : Labeled ℓ UInt64 := 0
  mulCol (&mut lo0) (&mut hi0) f.l0 f.l1 f.l2 f.l3 f.l4 g.l0 g4_19 g3_19 g2_19 g1_19
  mulCol (&mut lo1) (&mut hi1) f.l0 f.l1 f.l2 f.l3 f.l4 g.l1 g.l0 g4_19 g3_19 g2_19
  mulCol (&mut lo2) (&mut hi2) f.l0 f.l1 f.l2 f.l3 f.l4 g.l2 g.l1 g.l0 g4_19 g3_19
  mulCol (&mut lo3) (&mut hi3) f.l0 f.l1 f.l2 f.l3 f.l4 g.l3 g.l2 g.l1 g.l0 g4_19
  mulCol (&mut lo4) (&mut hi4) f.l0 f.l1 f.l2 f.l3 f.l4 g.l4 g.l3 g.l2 g.l1 g.l0
  let t0 := lo0
  let r0 := t0 &&& limbMask
  let c0 := hi0 *% upFactor +% (t0 >>> limbBits)
  let t1 := lo1 +% c0
  let r1 := t1 &&& limbMask
  let c1 := hi1 *% upFactor +% (t1 >>> limbBits)
  let t2 := lo2 +% c1
  let r2 := t2 &&& limbMask
  let c2 := hi2 *% upFactor +% (t2 >>> limbBits)
  let t3 := lo3 +% c2
  let r3 := t3 &&& limbMask
  let c3 := hi3 *% upFactor +% (t3 >>> limbBits)
  let t4 := lo4 +% c3
  let r4 := t4 &&& limbMask
  let c4 := hi4 *% upFactor +% (t4 >>> limbBits)
  let t0' := r0 +% wrapFactor *% c4
  let r0' := t0' &&& limbMask
  let r1' := r1 +% (t0' >>> limbBits)
  h := ⟨r0', r1', r2, r3, r4⟩

mp prove feMul by
  mp_vcgen
  mp_case obligation => simp_all [Scalar.toNat]
  all_goals dsimp only [feMul.Pre, feMul.Post] at *
  · exact (feMul_cols_pre h_pre.1 h_pre.2).col0
  · exact (feMul_cols_pre h_pre.1 h_pre.2).col1
  · exact (feMul_cols_pre h_pre.1 h_pre.2).col2
  · exact (feMul_cols_pre h_pre.1 h_pre.2).col3
  · exact (feMul_cols_pre h_pre.1 h_pre.2).col4
  · exact feMul_post_eq ⟨h_pre.1, h_pre.2, h_mulCol, h_mulCol_2, h_mulCol_3, h_mulCol_4, h_mulCol_5⟩

-- Square a loose field element `f * f` into `h`.
public mp def feSq (h : &mut Labeled ℓ Fe) (f : &Labeled ℓ Fe) requires FeLoose f ensures
  FeWeak h' ∧ feVal h' % prime = fmul (feVal f) (feVal f) : Unit := feMul (&mut h) (&f) (&f)

mp prove feSq by
  mp_vcgen
  mp_case pre =>
    dsimp only [feSq.Pre, feMul.Pre] at *
    exact ⟨h_pre, h_pre⟩
  mp_case post =>
    dsimp only [feSq.Post, feMul.Post] at *
    exact h_feMul

-- Multiply a weakly reduced field element by `121665` (`a24` of Curve25519).
public mp def feMulA24 (h : &mut Labeled ℓ Fe) (f : &Labeled ℓ Fe) requires FeWeak f ensures
  FeWeak h' ∧ feVal h' % prime = fmul (feVal f) 121665 : Unit := do
  let a24 : Labeled ℓ Fe := ⟨121665, 0, 0, 0, 0⟩
  feMul (&mut h) (&f) (&a24)

mp prove feMulA24 by
  mp_vcgen
  mp_case pre =>
    dsimp only [feMulA24.Pre, feMul.Pre, FeLoose, FeBound] at *
    exact ⟨feLoose_of_weak h_pre, by decide, by decide, by decide, by decide, by decide⟩
  mp_case post =>
    dsimp only [feMulA24.Post, feMul.Post] at *
    rcases h_feMul with ⟨hw, hm⟩
    refine ⟨hw, hm.trans ?_⟩
    rfl

-- Fully normalize a weakly reduced field element in place into canonical `[0, prime)`.
public mp def feCanon (h : &mut Labeled ℓ Fe) requires FeWeak h ensures
  FeReduced h' ∧ feVal h' < prime ∧ feVal h' = feVal h % prime : Unit := do
  feCarry (&mut h)
  feCarry (&mut h)
  let q0 := (h.l0 +% wrapFactor) >>> limbBits
  let q1 := (h.l1 +% q0) >>> limbBits
  let q2 := (h.l2 +% q1) >>> limbBits
  let q3 := (h.l3 +% q2) >>> limbBits
  let q := (h.l4 +% q3) >>> limbBits
  let t0 := h.l0 +% wrapFactor *% q
  let r0 := t0 &&& limbMask
  let k0 := t0 >>> limbBits
  let t1 := h.l1 +% k0
  let r1 := t1 &&& limbMask
  let k1 := t1 >>> limbBits
  let t2 := h.l2 +% k1
  let r2 := t2 &&& limbMask
  let k2 := t2 >>> limbBits
  let t3 := h.l3 +% k2
  let r3 := t3 &&& limbMask
  let k3 := t3 >>> limbBits
  let r4 := (h.l4 +% k3) &&& limbMask
  h := ⟨r0, r1, r2, r3, r4⟩

mp prove feCanon by
  mp_vcgen
  mp_case obligation => simp_all [Scalar.toNat]
  all_goals dsimp only [feCanon.Pre, feCanon.Post, feCarry.Pre] at *
  · exact feCarryIn_of_weak h_pre
  · exact feCarryIn_of_weak (feCarry_weak h_feCarry)
  · have key := feCanon_post_eq _ (feCarry_reduced h_feCarry_2 (feCarry_out h_feCarry))
    exact ⟨key.1, key.2.1, by rw [key.2.2, feCarry_val h_feCarry_2, feCarry_val h_feCarry]⟩

-- Constant-time zero test (`1` if `feVal f ≡ 0 (mod prime)`, else `0`).
public mp def feIsZero (f : &Labeled ℓ Fe) requires FeWeak f ensures
  result = if feVal f % prime = 0 then 1 else 0 : Labeled ℓ UInt64 := do
  let mut c : Labeled ℓ Fe := f
  feCanon (&mut c)
  let d := c.l0 ||| c.l1 ||| c.l2 ||| c.l3 ||| c.l4
  return (~~~d &&& (d -% 1)) >>> 63

mp prove feIsZero by
  mp_vcgen
  mp_case obligation => simp_all [Scalar.toNat]
  mp_case pre => exact h_pre
  mp_case post =>
    dsimp only [feIsZero.Pre, feIsZero.Post, feCanon.Post] at *
    exact feIsZero_post_eq _ (feVal f) h_feCanon.2.2

-- Constant-time equality test modulo `prime` (`1` if `f ≡ g (mod prime)`, else `0`).
public mp def feEq (f g : &Labeled ℓ Fe) requires FeWeak f ∧ FeWeak g ensures
  result = if feVal f % prime = feVal g % prime then 1 else 0 : Labeled ℓ UInt64 := do
  let mut diff : Labeled ℓ Fe := ⟨0, 0, 0, 0, 0⟩
  feSub (&mut diff) (&f) (&g)
  return feIsZero (&diff)

mp prove feEq by
  mp_vcgen
  mp_case pre =>
    dsimp only [feEq.Pre, feSub.Pre, feIsZero.Pre, feSub.Post] at *
    first
    | exact h_pre
    | exact h_feSub.1
  mp_case post =>
    dsimp only [feEq.Post, feSub.Post, feIsZero.Post] at *
    rw [h_feIsZero, h_feSub.2]
    have ha := Nat.mod_lt (feVal f) (by decide : 0 < prime)
    have hb := Nat.mod_lt (feVal g) (by decide : 0 < prime)
    dsimp only [fsub]
    by_cases heq : feVal f % prime = feVal g % prime
    · have _hz : (feVal f % prime + prime - feVal g % prime) % prime = 0 := by
        rw [heq, Nat.add_sub_cancel_left, Nat.mod_self]
      simp [heq]
    · have hnz : (feVal f % prime + prime - feVal g % prime) % prime ≠ 0 := by
        by_cases hlt : feVal f % prime < feVal g % prime
        · rw [Nat.mod_eq_of_lt (by omega)]
          omega
        · have heq' :
            feVal f % prime + prime - feVal g % prime =
              (feVal f % prime - feVal g % prime) + prime * 1 := by
            omega
          rw [heq', Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
          omega
      simp [heq, hnz]

-- Constant-time modular exponentiation over the low `min bits 256` bits of `e`.
public mp def fePowBits (out : &mut Labeled ℓ Fe) (base : &Labeled ℓ Fe) (e : &Arr UInt64 4)
  (bits : usize) (init : &Labeled ℓ Fe) requires FeWeak base ∧ FeWeak init ∧ bits ≤ 256 ensures
  FeWeak out' ∧ feVal out' % prime = powBits (feVal base) (val4 e) bits (feVal init) % prime :
  Unit := do
  out := init
  let mut sq : Labeled ℓ Fe := ⟨0, 0, 0, 0, 0⟩
  let mut mul : Labeled ℓ Fe := ⟨0, 0, 0, 0, 0⟩
  for i in 0...<min bits 256
      invariant pref _ =>
      FeWeak out' ∧
        powBits (feVal base) (val4 e) (min bits 256 - pref.length) (feVal out') % prime =
          powBits (feVal base) (val4 e) (min bits 256) (feVal init) % prime do
    let k := bits - 1 - i
    feSq (&mut sq) (&out)
    feMul (&mut mul) (&sq) (&base)
    let bit : Labeled ℓ UInt64 := (e[k / 64] >>> (k % 64).toUInt64) &&& 1
    out := sq
    feCmov (&mut out) (&mul) bit

mp prove fePowBits by
  mp_vcgen
  all_goals
    try
      dsimp only [fePowBits.Pre, fePowBits.Post, feSq.Pre, feSq.Post, feMul.Pre, feMul.Post,
        feCmov.Pre, feCmov.Post] at *
  mp_case loop_entry => exact ⟨h_pre.2.1, rfl⟩
  mp_case obligation.loop_step =>
    exfalso
    have hsp := Range.split_eq hsplit
    simp only [Scalar.toNat_usize] at *
    have _h1 : Scalar.toNat (1 : usize) = 1 := rfl
    have _h64 : Scalar.toNat (64 : usize) = 64 := rfl
    have _hsm : 64 ≤ sizeMax := by decide
    have h_ibits : i < bits := Nat.lt_of_not_le fun h => h_else (decide_eq_true h)
    have _hsh : Scalar.toNat (UInt64.ofNat ((bits - 1 - i) % 64)) < 64 := by
      rw [Scalar.toNat_u64, u64_ofNat_toNat (by omega)]
      exact Nat.mod_lt _ (by decide)
    first
    | contradiction
    | omega
  mp_case pre =>
    first
    | exact feLoose_of_weak hinv.1
    | exact ⟨feLoose_of_weak h_feSq.1, feLoose_of_weak h_pre.1⟩
    | ( have _h_ibits : i < bits := Nat.lt_of_not_le fun h => h_else (decide_eq_true h)
        exact fePowBits_bit01 e (by omega))
  mp_case loop_step.i.then =>
    have hsp := (Range.split_eq hsplit).1
    simp only [Scalar.toNat_usize, Nat.zero_add] at hsp
    have hbi : bits ≤ i := of_decide_eq_true h_then
    obtain ⟨_, _, hbits⟩ := h_pre
    rw [length_range_usize 256, show min bits 256 - 256 = 0 by omega]
    rw [show min bits 256 - pref.length = 0 by omega] at hinv
    exact hinv
  mp_case loop_step.i.else =>
    have hsp := (Range.split_eq hsplit).1
    simp only [Scalar.toNat_usize, Nat.zero_add] at hsp
    have h_ibits : i < bits := Nat.lt_of_not_le fun h => h_else (decide_eq_true h)
    obtain ⟨_, _, hbits⟩ := h_pre
    have hm1 : min bits 256 - pref.length = (bits - 1 - i) + 1 := by omega
    have hm2 : min bits 256 - (pref ++ [i]).length = bits - 1 - i := by
      rw [List.length_append, List.length_singleton]
      omega
    have hstep := fePowBits_step_inv (e := e) (k := bits - 1 - i) ⟨h_feSq, h_feMul, by omega⟩
    dsimp only [powBitsStepFe] at hstep
    rw [h_feCmov, hm2]
    refine ⟨hstep.1, hstep.2.trans ?_⟩
    rw [← hm1]
    exact hinv.2
  mp_case loop_exit =>
    obtain ⟨_, _, hbits⟩ := h_pre
    rw [length_range_usize 256, show min bits 256 - 256 = 0 by omega, powBits,
      Nat.min_eq_left hbits.1] at hinv
    exact hinv

-- Field inverse `z^(p - 2) mod p` into `out` (yields `0` when `z ≡ 0`).
public mp def feInvert (out : &mut Labeled ℓ Fe) (z : &Labeled ℓ Fe) requires FeWeak z ensures
  FeWeak out' ∧ feVal out' % prime = finv (feVal z) : Unit := do
  let e : Arr UInt64 4 :=
    #v[0xffffffffffffffeb, 0xffffffffffffffff, 0xffffffffffffffff, 0x7fffffffffffffff]
  let one : Labeled ℓ Fe := ⟨1, 0, 0, 0, 0⟩
  fePowBits (&mut out) (&z) (&e) 255 (&one)

mp prove feInvert by
  mp_vcgen
  mp_case pre =>
    dsimp only [feInvert.Pre, fePowBits.Pre] at *
    refine ⟨h_pre, ?_, by decide⟩
    dsimp only [FeWeak, FeBound, Scalar.toNat_u64]
    exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  mp_case post =>
    dsimp only [feInvert.Post, fePowBits.Post] at *
    rcases h_fePowBits with ⟨hw, hm⟩
    refine ⟨hw, ?_⟩
    have hev :
      val4 #v[0xffffffffffffffeb, 0xffffffffffffffff, 0xffffffffffffffff, 0x7fffffffffffffff] =
        prime - 2 := by
      decide
    have h1 : feVal ⟨1, 0, 0, 0, 0⟩ = 1 := rfl
    dsimp only [finv]
    rw [hev, h1, ← powBits_base_mod (feVal z), show (255 : Nat) = 254 + 1 by rfl,
      Nat.mod_eq_of_lt (powBits_lt_prime (feVal z % prime) (prime - 2) 254 1)] at hm
    exact hm

-- Compute `z^((p - 5) / 8) mod p` into `out`, used in RFC 8032 point decompression.
public mp def fePow2523 (out : &mut Labeled ℓ Fe) (z : &Labeled ℓ Fe) requires FeWeak z ensures
  FeWeak out' ∧ feVal out' % prime = fpow2523 (feVal z) : Unit := do
  let e : Arr UInt64 4 :=
    #v[0xfffffffffffffffd, 0xffffffffffffffff, 0xffffffffffffffff, 0x0fffffffffffffff]
  let one : Labeled ℓ Fe := ⟨1, 0, 0, 0, 0⟩
  fePowBits (&mut out) (&z) (&e) 252 (&one)

mp prove fePow2523 by
  mp_vcgen
  mp_case pre =>
    dsimp only [fePow2523.Pre, fePowBits.Pre] at *
    refine ⟨h_pre, ?_, by decide⟩
    dsimp only [FeWeak, FeBound, Scalar.toNat_u64]
    exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  mp_case post =>
    dsimp only [fePow2523.Post, fePowBits.Post] at *
    rcases h_fePowBits with ⟨hw, hm⟩
    refine ⟨hw, ?_⟩
    have hev :
      val4 #v[0xfffffffffffffffd, 0xffffffffffffffff, 0xffffffffffffffff, 0x0fffffffffffffff] =
        (prime - 5) / 8 := by
      decide
    have h1 : feVal ⟨1, 0, 0, 0, 0⟩ = 1 := rfl
    dsimp only [fpow2523]
    rw [hev, h1, ← powBits_base_mod (feVal z), show (252 : Nat) = 251 + 1 by rfl,
      Nat.mod_eq_of_lt (powBits_lt_prime (feVal z % prime) ((prime - 5) / 8) 251 1)] at hm
    exact hm

-- Encode a weakly reduced field element into canonical little-endian 32-byte form.
public mp def feEncode (out : &mut Arr (Labeled ℓ UInt8) 32) (f : &Labeled ℓ Fe) requires
  FeWeak f ensures out'.toList = leBytes 32 (feVal f % prime) : Unit := do
  let mut c : Labeled ℓ Fe := f
  feCanon (&mut c)
  let w0 := c.l0 +% (c.l1 <<< 51)
  let w1 := (c.l1 >>> 13) +% (c.l2 <<< 38)
  let w2 := (c.l2 >>> 26) +% (c.l3 <<< 25)
  let w3 := (c.l3 >>> 39) +% (c.l4 <<< 12)
  let ws : Arr (Labeled ℓ UInt64) 4 := #v[w0, w1, w2, w3]
  for i in 0...<32
      invariant pref _ =>
      True ∧
        ∀ j (h : j < 32),
          out'[j] =
            if j < pref.length then UInt8.ofNat ((feVal f % prime / 256 ^ j) % 256) else out[j] do
    out[i] := ((ws[i / 8] >>> ((i % 8).toUInt64 *% 8)) &&& 0xff).toUInt8

mp prove feEncode by
  mp_vcgen
  all_goals try dsimp only [feEncode.Pre, feEncode.Post, feCanon.Pre, feCanon.Post] at *
  mp_case pre => exact h_pre
  mp_case loop_entry =>
    intro j hj
    simp
  mp_case obligation.loop_step =>
    exfalso
    have hsp := Range.split_eq hsplit
    simp only [Scalar.toNat_usize] at hsp
    have _hsm : 8 ≤ sizeMax := by decide
    have _hsh := feByte_shift_lt (i := i) (by omega)
    try
      simp only [UInt64.toNat_and, show (255 : UInt64).toNat = 2 ^ 8 - 1 by decide,
        Nat.and_two_pow_sub_one_eq_mod] at *
    first
    | contradiction
    |
      exact
        absurd (Nat.lt_of_lt_of_eq (Nat.mod_lt _ (by decide : 0 < 2 ^ 8)) (by decide : 2 ^ 8 = 256))
          (by assumption)
    | omega
  mp_case obligation =>
    exfalso
    simp only [Scalar.toNat_u64, show (51 : UInt64).toNat = 51 from rfl,
      show (13 : UInt64).toNat = 13 from rfl, show (38 : UInt64).toNat = 38 from rfl,
      show (26 : UInt64).toNat = 26 from rfl, show (25 : UInt64).toNat = 25 from rfl,
      show (39 : UInt64).toNat = 39 from rfl, show (12 : UInt64).toNat = 12 from rfl] at *
    omega
  mp_case loop_step =>
    have hsp := (Range.split_eq hsplit).1
    simp only [Scalar.toNat_usize, Nat.zero_add] at hsp
    have hws := feEncode_words _ h_feCanon.1
    rw [h_feCanon.2.2] at hws
    rw [List.length_append, List.length_singleton, ← hsp]
    rw [← hsp] at hinv
    exact feEncode_step_inv hws (by omega) hinv.2
  mp_case
    loop_exit =>
    have hlen32 : ({ lo := 0, hi := 32 } : Range usize).toList.length = 32 := by decide
    refine List.ext_getElem (by rw [Vector.length_toList, leBytes_length]) fun i hi1 _ => ?_
    have hi32 : i < 32 := by simpa using hi1
    have hget := hinv.2 i hi32
    rw [hlen32] at hget
    rw [Vector.getElem_toList, hget, leBytes_getElem 32 (feVal f % prime) i hi32]
    exact if_pos hi32

-- Decode 32 little-endian bytes into `y`, `signOut`, and canonical `< prime` flag (`1` iff `< prime`).
public mp def feDecode255 (y : &mut Labeled ℓ Fe) (signOut : &mut Labeled ℓ UInt64)
  (s : &Arr (Labeled ℓ UInt8) 32) ensures FeDecode255Post y' signOut' result s : Labeled ℓ UInt64 :=
  do
  let mut ws : Arr (Labeled ℓ UInt64) 4 := .replicate 4 0
  for i in 0...<32
      invariant pref _ =>
      (∀ j (h : j < 4), ws'[j].toNat < 2 ^ (8 * min 8 (pref.length - 8 * j))) ∧
        val4 ws' = leNum (s.toList.take pref.length) do
    let sh : UInt64 := (i % 8).toUInt64 *% 8
    let b : Labeled ℓ UInt64 := s[i].toUInt64 <<< sh
    ws[i / 8] := ws[i / 8] +% b
  let w0 := ws[0]
  let w1 := ws[1]
  let w2 := ws[2]
  let w3 := ws[3] &&& 0x7fffffffffffffff
  let l0 := w0 &&& limbMask
  let l1 := ((w0 >>> 51) +% (w1 <<< 13)) &&& limbMask
  let l2 := ((w1 >>> 38) +% (w2 <<< 26)) &&& limbMask
  let l3 := ((w2 >>> 25) +% (w3 <<< 39)) &&& limbMask
  let l4 := w3 >>> 12
  let q0 := (l0 +% wrapFactor) >>> limbBits
  let q1 := (l1 +% q0) >>> limbBits
  let q2 := (l2 +% q1) >>> limbBits
  let q3 := (l3 +% q2) >>> limbBits
  let q := (l4 +% q3) >>> limbBits
  y := ⟨l0, l1, l2, l3, l4⟩
  signOut := ws[3] >>> 63
  return q ^^^ 1

mp prove feDecode255 by
  mp_vcgen
  all_goals try dsimp only [feDecode255.Pre, feDecode255.Post] at *
  mp_case loop_entry =>
    constructor
    · intro j hj
      match j with
      | 0 | 1 | 2 | 3 => simp
      | _ + 4 => omega
    · simp [val4, leNum]
  mp_case obligation.loop_step =>
    exfalso
    have hsp := Range.split_eq hsplit
    simp only [Scalar.toNat_usize] at hsp
    have _hsm : 8 ≤ sizeMax := by decide
    have _hsh := feByte_shift_lt (i := i) (by omega)
    first
    | contradiction
    | omega
  mp_case obligation.loop_exit =>
    exfalso
    try simp only [Scalar.toNat_u64] at *
    have _ : (51 : UInt64).toNat = 51 := rfl
    have _ : (13 : UInt64).toNat = 13 := rfl
    have _ : (38 : UInt64).toNat = 38 := rfl
    have _ : (26 : UInt64).toNat = 26 := rfl
    have _ : (25 : UInt64).toNat = 25 := rfl
    have _ : (39 : UInt64).toNat = 39 := rfl
    have _ : (12 : UInt64).toNat = 12 := rfl
    have _ : (63 : UInt64).toNat = 63 := rfl
    omega
  mp_case loop_step =>
    have hsp := (Range.split_eq hsplit).1
    have hsp2 := (Range.split_eq hsplit).2
    simp only [Scalar.toNat_usize, Nat.zero_add] at hsp hsp2
    rw [List.length_append, List.length_singleton]
    have hs := feDecode_step_math ws' s (by omega) hinv
    simpa only [feDecodeStepWords, DecodeStepInv, ← hsp] using hs
  mp_case
    loop_exit =>
    have hlen32 : ({ lo := 0, hi := 32 } : Range usize).toList.length = 32 := by decide
    rw [hlen32] at hinv
    rw [List.take_of_length_le (by simp)] at hinv
    exact feDecode_post_eq _ s.toList hinv.2

end

end Millipede.Lib.Crypto.Field25519

mp unit

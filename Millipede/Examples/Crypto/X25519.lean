module

public import Millipede.Examples.Crypto.Field25519

/-!
# X25519

This module computes X25519 of RFC 7748 in constant-time mode, the Montgomery ladder on
Curve25519 over the field of `Examples/Crypto/Field25519.lean`, with each scalar bit chosen by masks
rather than branches. `x25519` is the function of section 5, `publicKey` its product with the
base point, released, and `isZero` the check of a shared secret that section 6.1 allows a protocol
to make.
-/

set_option experimental.vcgen true
set_option mp.constantTime true

namespace Millipede.Examples.X25519

open Millipede Millipede.Examples.Ct
open Millipede.Examples.Rfc7748 (prime)

/-- The bits of a scalar that the ladder runs over, from bit 254 down. -/
public abbrev scalarBits : Nat := 255

/-- The bytes of a scalar, of a u-coordinate and of a key. -/
public abbrev keyLen : Nat := 32

/-- The mask of a scalar's first byte, which clears its three low bits, so that the scalar is a
multiple of the cofactor 8, as section 5 clamps it. -/
public abbrev clampLow : UInt8 := 248

/-- The mask of a scalar's last byte, which clears its top bit. -/
public abbrev clampHigh : UInt8 := 127

/-- The bit set in a scalar's last byte, bit 254 of the scalar. -/
public abbrev clampTop : UInt8 := 64

/-- Any reduced field element represents a number strictly below `2 * prime`. -/
private theorem reduced_lt_two_prime {v : Vector UInt64 5} (hv : Reduced v) :
    feVal v < 2 * prime := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := hv
  simp only [feVal, val, prime]
  omega

/-- Addition modulo `prime` matches `Rfc7748.fadd`. -/
private theorem add_mod_eq_fadd (x y : Nat) :
    (x + y) % prime = Rfc7748.fadd (x % prime) (y % prime) := by
  rw [Rfc7748.fadd, Nat.add_mod]

/-- Difference with `2 * prime` offset modulo `prime` matches `Rfc7748.fsub` when `y < 2 * prime`. -/
private theorem sub_mod_eq_fsub {x y : Nat} (hy : y < 2 * prime) :
    (x + 2 * prime - y) % prime = Rfc7748.fsub (x % prime) (y % prime) := by
  have hp : 0 < prime := by unfold prime; omega
  have hyq : y / prime < 2 := Nat.div_lt_of_lt_mul hy
  have hxp := Nat.div_add_mod x prime
  have hyp := Nat.div_add_mod y prime
  have hym : y % prime < prime := Nat.mod_lt y hp
  let q := prime * (x / prime)
  have hxq : q + x % prime = x := hxp
  have heq : x + 2 * prime - y =
      (x % prime + prime - y % prime) + (q + prime * (1 - y / prime)) := by
    match hq : y / prime with
    | 0 =>
      rw [hq] at hyp
      simp only [Nat.mul_zero, Nat.zero_add, Nat.sub_zero, Nat.mul_one] at hyp ⊢
      omega
    | 1 =>
      rw [hq] at hyp
      simp only [Nat.mul_one, Nat.sub_self, Nat.mul_zero, Nat.add_zero] at hyp ⊢
      omega
    | _ + 2 => omega
  rw [heq, show q + prime * (1 - y / prime) = prime * (x / prime + (1 - y / prime)) from
    (Nat.mul_add prime _ _).symm, Nat.add_mul_mod_self_left, Rfc7748.fsub]

/-- Multiplication modulo `prime` matches `Rfc7748.fmul`. -/
private theorem mul_mod_eq_fmul (x y : Nat) :
    (x * y) % prime = Rfc7748.fmul (x % prime) (y % prime) := by
  rw [Rfc7748.fmul, Nat.mul_mod]

/-- Multiplication by `121665` modulo `prime` matches `Rfc7748.fmul Rfc7748.a24`. -/
private theorem mulA24_mod_eq_fmul (x : Nat) :
    (x * 121665) % prime = Rfc7748.fmul Rfc7748.a24 (x % prime) := by
  have ha24 : Rfc7748.a24 % prime = Rfc7748.a24 := by unfold Rfc7748.a24 prime; omega
  rw [Rfc7748.fmul, Nat.mul_comm]
  change (Rfc7748.a24 * x) % prime = _
  rw [Nat.mul_mod, ha24]

/-- One step of `Rfc7748.step` swaps by `st.swap ^^^ kt` and then runs the swap-free step. -/
private theorem step_eq_cswap_step0 (x1 kt : Nat) (st : Rfc7748.Ladder) :
    Rfc7748.step x1 kt st =
      let st1 := st.cswap (st.swap ^^^ kt)
      let st2 := Rfc7748.step x1 0 ⟨st1.x2, st1.z2, st1.x3, st1.z3, 0⟩
      ⟨st2.x2, st2.z2, st2.x3, st2.z3, kt⟩ := by
  simp [Rfc7748.step, Rfc7748.Ladder.cswap]

/-- Zero steps of `Rfc7748.steps` is the identity. -/
private theorem steps_zero (x1 k : Nat) (st : Rfc7748.Ladder) :
    Rfc7748.steps x1 k 0 st = st :=
  rfl

/-- `Rfc7748.inv` depends only on the residue modulo `prime`. -/
private theorem inv_mod_prime (z : Nat) : Rfc7748.inv z = Rfc7748.inv (z % prime) := by
  simp only [Rfc7748.inv, Nat.mod_mod]

/-- Unrolling one step of `Rfc7748.steps`. -/
private theorem steps_succ (x1 k n : Nat) (st : Rfc7748.Ladder) :
    Rfc7748.steps x1 k (n + 1) st =
      Rfc7748.steps x1 k n (Rfc7748.step x1 (k / 2 ^ n % 2) st) := by
  conv => lhs; unfold Rfc7748.steps

/-- Swapping reduced field elements by `s : UInt64` preserves `Reduced` and matches `Ladder.cswap`. -/
private theorem cswap_ladder {x2 z2 x3 z3 : Vector UInt64 5} (hx2 : Reduced x2) (hz2 : Reduced z2)
    (hx3 : Reduced x3) (hz3 : Reduced z3) {s : UInt64} (hs : s.toNat = 0 ∨ s.toNat = 1)
    (sw : Nat) :
    let x2c := if s.toNat = 1 then x3 else x2
    let x3c := if s.toNat = 1 then x2 else x3
    let z2c := if s.toNat = 1 then z3 else z2
    let z3c := if s.toNat = 1 then z2 else z3
    let st : Rfc7748.Ladder :=
      ⟨feVal x2 % prime, feVal z2 % prime, feVal x3 % prime, feVal z3 % prime, sw⟩
    let stc := st.cswap s.toNat
    Reduced x2c ∧ Reduced z2c ∧ Reduced x3c ∧ Reduced z3c ∧
    feVal x2c % prime = stc.x2 ∧ feVal z2c % prime = stc.z2 ∧
    feVal x3c % prime = stc.x3 ∧ feVal z3c % prime = stc.z3 := by
  rcases hs with h0 | h1
  · simp [Rfc7748.Ladder.cswap, h0, hx2, hz2, hx3, hz3]
  · simp [Rfc7748.Ladder.cswap, h1, hx2, hz2, hx3, hz3]

/-- Xor of two 0-or-1 `UInt64` bits is 0 or 1. -/
private theorem u64_bit_xor {a b : UInt64} (ha : a.toNat = 0 ∨ a.toNat = 1)
    (hb : b.toNat = 0 ∨ b.toNat = 1) : (a ^^^ b).toNat = 0 ∨ (a ^^^ b).toNat = 1 := by
  rw [UInt64.toNat_xor]
  rcases ha with h0 | h1 <;> rcases hb with h2 | h3 <;> simp [*]

/-- Two 64-bit words bitwise-ored equal zero iff both equal zero. -/
private theorem u64_or_eq_zero (a b : UInt64) : (a ||| b = 0) ↔ a = 0 ∧ b = 0 := by
  rw [← UInt64.toBitVec_inj, ← UInt64.toBitVec_inj, ← UInt64.toBitVec_inj,
    UInt64.toBitVec_or, UInt64.toBitVec_zero, BitVec.or_eq_zero_iff]

/-- Any number below `2^k` has bit `k` equal to `false`. -/
private theorem testBit_false_of_lt {x k : Nat} (hx : x < 2 ^ k) : x.testBit k = false := by
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hx]

/-- Byte 0 mask `&&& 248` clears the three low bits. -/
private theorem u8_and_248 (b : UInt8) : (b &&& 248).toNat = b.toNat / 8 * 8 := by
  have heq : b &&& (248 : UInt8) = (b >>> 3) <<< 3 := by
    rw [← UInt8.toBitVec_inj]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [UInt8.toBitVec_and, UInt8.toBitVec_shiftLeft, UInt8.toBitVec_shiftRight,
      BitVec.getLsbD_and]
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i <;> first | omega | simp
  rw [heq, UInt8.toNat_shiftLeft, UInt8.toNat_shiftRight]
  have hlt := b.toNat_lt
  simp [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  omega

/-- Byte 31 clamp `(b &&& 127) ||| 64` clears bit 7 and sets bit 6. -/
private theorem u8_and_127_or_64 (b : UInt8) : ((b &&& 127) ||| 64).toNat = b.toNat % 64 + 64 := by
  have heq : (b &&& (127 : UInt8)) ||| 64 = (b &&& 63) ||| 64 := by
    rw [← UInt8.toBitVec_inj]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [UInt8.toBitVec_or, UInt8.toBitVec_and, BitVec.getLsbD_or, BitVec.getLsbD_and]
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i <;> first | omega | simp
  rw [heq]
  have hlt1 : ((b &&& 63) ||| 64).toNat < 2 ^ 8 := ((b &&& 63) ||| 64).toNat_lt
  rw [UInt8.toNat_or, UInt8.toNat_and] at hlt1 ⊢
  have hmod : b.toNat &&& (63 : UInt8).toNat = b.toNat % 64 := by
    simpa [show (63 : UInt8).toNat = 2 ^ 6 - 1 by decide] using
      Nat.and_two_pow_sub_one_eq_mod b.toNat 6
  rw [hmod, show (64 : UInt8).toNat = 64 by decide] at hlt1 ⊢
  apply Nat.eq_of_testBit_eq
  intro i
  have hlt2 : b.toNat % 64 + 64 < 2 ^ 8 := by omega
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i
  · rw [Nat.testBit_or]; apply Bool.eq_iff_iff.mpr; simp [Nat.testBit, Nat.shiftRight_eq_div_pow]; omega
  · rw [Nat.testBit_or]; apply Bool.eq_iff_iff.mpr; simp [Nat.testBit, Nat.shiftRight_eq_div_pow]; omega
  · rw [Nat.testBit_or]; apply Bool.eq_iff_iff.mpr; simp [Nat.testBit, Nat.shiftRight_eq_div_pow]; omega
  · rw [Nat.testBit_or]; apply Bool.eq_iff_iff.mpr; simp [Nat.testBit, Nat.shiftRight_eq_div_pow]; omega
  · rw [Nat.testBit_or]; apply Bool.eq_iff_iff.mpr; simp [Nat.testBit, Nat.shiftRight_eq_div_pow]; omega
  · rw [Nat.testBit_or]; apply Bool.eq_iff_iff.mpr; simp [Nat.testBit, Nat.shiftRight_eq_div_pow]; omega
  · simp only [Nat.reduceAdd]
    have hb6 : b.toNat % 64 < 2 ^ 6 := by
      have := Nat.mod_lt b.toNat (by omega : 0 < 64)
      omega
    rw [Nat.testBit_or, testBit_false_of_lt hb6]
    apply Bool.eq_iff_iff.mpr; simp [Nat.testBit, Nat.shiftRight_eq_div_pow]
  · simp only [Nat.reduceAdd]
    have hb7 : b.toNat % 64 < 2 ^ 7 := by
      have := Nat.mod_lt b.toNat (by omega : 0 < 64)
      omega
    rw [Nat.testBit_or, testBit_false_of_lt hb7]
    simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (by omega : b.toNat % 64 + 64 < 128)]
  · have hpow : 2 ^ 8 ≤ 2 ^ (i + 8) := Nat.pow_le_pow_right (by omega) (by omega)
    exact (testBit_false_of_lt (Nat.lt_of_lt_of_le hlt1 hpow)).trans
      (testBit_false_of_lt (Nat.lt_of_lt_of_le hlt2 hpow)).symm

/-- Bit `t` of the 32-byte little-endian scalar `k` matches division and parity on its
little-endian number. -/
private theorem kt_eq_scalar_bit (k : Vector UInt8 32) {t : Nat} (ht : t < 256) :
    ((k[t / 8].toUInt64 >>> (t % 8).toUInt64) &&& 1).toNat =
      Rfc8439.leNum (k.toList.map UInt8.toNat) / 2 ^ t % 2 := by
  let l := k.toList.map UInt8.toNat
  have hlen : l.length = 32 := by simp [l]
  have hl : ∀ x ∈ l, x < 256 := by
    intro x hx
    simp only [l, List.mem_map] at hx
    rcases hx with ⟨b, _, rfl⟩
    exact b.toNat_lt
  have hdiv8 : t / 8 < 32 := by omega
  have hm8 : t % 8 < 8 := Nat.mod_lt t (by omega)
  have hdrop := (leNum_take_drop_eq l hl (t / 8)).2
  have hcons : l.drop (t / 8) = l[t / 8] :: l.drop (t / 8 + 1) :=
    (@List.getElem_cons_drop _ l (t / 8) (by omega)).symm
  have hpow : 2 ^ t = 2 ^ (8 * (t / 8)) * 2 ^ (t % 8) := by
    rw [← Nat.pow_add, Nat.div_add_mod]
  have h256 : 256 = 2 ^ (t % 8) * (2 * 2 ^ (7 - t % 8)) := by
    have h8 : 8 = t % 8 + (1 + (7 - t % 8)) := by omega
    rw [(show (256 : Nat) = 2 ^ 8 by decide).trans (congrArg (2 ^ ·) h8),
      Nat.pow_add, Nat.pow_add, Nat.pow_one]
  rw [hpow, ← Nat.div_div_eq_div_mul, ← hdrop, hcons, Rfc8439.leNum, List.foldr_cons, h256,
    Nat.mul_assoc, Nat.mul_assoc, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
    Nat.add_mul_mod_self_left]
  have hli : l[t / 8] = k[t / 8].toNat := by simp [l]
  have htshift : (t % 8).toUInt64.toNat % 64 = t % 8 := by
    rw [show (t % 8).toUInt64.toNat = (t % 8) % 2 ^ 64 from UInt64.toNat_ofNat']
    omega
  simp only [hli, UInt64.toNat_and, UInt64.reduceToNat, Nat.and_one_is_mod, UInt64.toNat_shiftRight,
    htshift, UInt8.toNat_toUInt64, Nat.shiftRight_eq_div_pow]

/-- Clamping bytes 0 and 31 of a 32-byte scalar matches `Rfc7748.clamp`. -/
private theorem leNum_clamp (s : Vector UInt8 32) :
    let s1 := s.set 0 (s[0] &&& 248)
    let s2 := s1.set 31 ((s1[31] &&& 127) ||| 64)
    Rfc8439.leNum (s2.toList.map UInt8.toNat) = Rfc7748.clamp (s.toList.map UInt8.toNat) := by
  let l := s.toList.map UInt8.toNat
  let s1 := s.set 0 (s[0] &&& 248)
  let s2 := s1.set 31 ((s1[31] &&& 127) ||| 64)
  let l2 := s2.toList.map UInt8.toNat
  have hlen : l.length = 32 := by simp [l]
  have hlen2 : l2.length = 32 := by simp [l2]
  have hl : ∀ x ∈ l, x < 256 := by
    intro x hx; simp only [l, List.mem_map] at hx; rcases hx with ⟨b, _, rfl⟩; exact b.toNat_lt
  have hl2 : ∀ x ∈ l2, x < 256 := by
    intro x hx; simp only [l2, List.mem_map] at hx; rcases hx with ⟨b, _, rfl⟩; exact b.toNat_lt
  have hs1_31 : s1[31] = s[31] := by simp [s1]
  have htd := leNum_take_drop_eq l hl 31
  have htd2 := leNum_take_drop_eq l2 hl2 31
  have hsplit : Rfc8439.leNum l =
      Rfc8439.leNum (l.take 31) + 2 ^ 248 * Rfc8439.leNum (l.drop 31) := by
    rw [htd.1, htd.2]
    exact (Nat.div_add_mod (Rfc8439.leNum l) (2 ^ 248)).symm.trans (Nat.add_comm _ _)
  have hsplit2 : Rfc8439.leNum l2 =
      Rfc8439.leNum (l2.take 31) + 2 ^ 248 * Rfc8439.leNum (l2.drop 31) := by
    rw [htd2.1, htd2.2]
    exact (Nat.div_add_mod (Rfc8439.leNum l2) (2 ^ 248)).symm.trans (Nat.add_comm _ _)
  have hdrop : l.drop 31 = [s[31].toNat] := by
    have hc := @List.getElem_cons_drop _ l 31 (by omega)
    have hnil : l.drop 32 = [] := List.drop_of_length_le (by omega)
    rw [hnil] at hc
    rw [← hc]
    simp [l]
  have hdrop2 : l2.drop 31 = [((s[31] &&& 127) ||| 64).toNat] := by
    have hc := @List.getElem_cons_drop _ l2 31 (by omega)
    have hnil : l2.drop 32 = [] := List.drop_of_length_le (by omega)
    rw [hnil] at hc
    rw [← hc]
    simp [l2, s2, hs1_31]
  have htail : (l.take 31).drop 1 = (l2.take 31).drop 1 := by
    apply List.ext_getElem
    · simp [hlen, hlen2]
    · intro i hi1 _
      simp only [List.length_drop, List.length_take, hlen] at hi1
      simp only [List.getElem_drop, List.getElem_take, l, l2, s2, s1,
        List.getElem_map, Vector.getElem_toList, Vector.getElem_set]
      have hne0 : (0 : Nat) ≠ 1 + i := by omega
      have hne31 : (31 : Nat) ≠ 1 + i := by omega
      simp [hne0, hne31]
  have htake : l.take 31 = s[0].toNat :: (l.take 31).drop 1 := by
    have hc := @List.getElem_cons_drop _ (l.take 31) 0 (by simp [hlen])
    simp only [List.drop_zero] at hc
    rw [← hc]
    simp [l]
  have htake2 : l2.take 31 = (s[0] &&& 248).toNat :: (l2.take 31).drop 1 := by
    have hc := @List.getElem_cons_drop _ (l2.take 31) 0 (by simp [hlen2])
    simp only [List.drop_zero] at hc
    rw [← hc]
    simp [l2, s2, s1]
  let lo := Rfc8439.leNum (l.take 31)
  have hlo_lt : lo < 2 ^ 248 := by
    dsimp only [lo]
    rw [htd.1]
    exact Nat.mod_lt _ (by decide)
  have htake_eq : Rfc8439.leNum (l2.take 31) = lo / 8 * 8 := by
    dsimp only [lo]
    rw [htake2, htake, ← htail, Rfc8439.leNum, List.foldr_cons, Rfc8439.leNum, List.foldr_cons,
      u8_and_248]
    omega
  have hsingle (a : Nat) : Rfc8439.leNum [a] = a := by simp [Rfc8439.leNum]
  change Rfc8439.leNum l2 = Rfc7748.clamp l
  rw [hsplit2, htake_eq, hdrop2, hsingle, u8_and_127_or_64, Rfc7748.clamp, hsplit, hdrop, hsingle]
  change lo / 8 * 8 + 2 ^ 248 * (s[31].toNat % 64 + 64) =
    (lo + 2 ^ 248 * s[31].toNat) % 2 ^ 255 / 8 * 8 % 2 ^ 254 + 2 ^ 254
  have hs31 : s[31].toNat < 256 := s[31].toNat_lt
  omega

-- One step of the ladder: from the points `(x2, z2)` and `(x3, z3)`, whose difference has the
-- u-coordinate `x1`, the double of the first and the sum of the two.
set_option mp.autoProve false in
mp def ladderStep (x1 : &Fe) (x2 z2 x3 z3 : &mut Fe)
    ensures Reduced x1 → Reduced x2 → Reduced z2 → Reduced x3 → Reduced z3 →
      Reduced x2' ∧ Reduced z2' ∧ Reduced x3' ∧ Reduced z3' ∧
      let st' := Rfc7748.step (feVal x1 % prime) 0
        ⟨feVal x2 % prime, feVal z2 % prime, feVal x3 % prime, feVal z3 % prime, 0⟩
      feVal x2' % prime = st'.x2 ∧ feVal z2' % prime = st'.z2 ∧
      feVal x3' % prime = st'.x3 ∧ feVal z3' % prime = st'.z3 : Unit := do
  let mut a : Fe := .replicate _ 0
  let mut aa : Fe := .replicate _ 0
  let mut b : Fe := .replicate _ 0
  let mut bb : Fe := .replicate _ 0
  let mut e : Fe := .replicate _ 0
  let mut c : Fe := .replicate _ 0
  let mut d : Fe := .replicate _ 0
  let mut da : Fe := .replicate _ 0
  let mut cb : Fe := .replicate _ 0
  let mut t : Fe := .replicate _ 0
  let mut u : Fe := .replicate _ 0
  feAdd (&mut a) (&x2) (&z2)
  feMul (&mut aa) (&a) (&a)
  feSub (&mut b) (&x2) (&z2)
  feMul (&mut bb) (&b) (&b)
  feSub (&mut e) (&aa) (&bb)
  feAdd (&mut c) (&x3) (&z3)
  feSub (&mut d) (&x3) (&z3)
  feMul (&mut da) (&d) (&a)
  feMul (&mut cb) (&c) (&b)
  feAdd (&mut t) (&da) (&cb)
  feMul (&mut x3) (&t) (&t)
  feSub (&mut t) (&da) (&cb)
  feMul (&mut u) (&t) (&t)
  feMul (&mut z3) (&x1) (&u)
  feMul (&mut x2) (&aa) (&bb)
  feMulA24 (&mut t) (&e)
  feAdd (&mut u) (&aa) (&t)
  feMul (&mut z2) (&e) (&u)

mp prove ladderStep by
  mp_vcgen
  all_goals try exact True.intro
  mp_case post =>
    simp only [ladderStep.Post, feAdd.Post, feSub.Post, feMul.Post, feMulA24.Post] at *
    intro hx1 hx2 hz2 hx3 hz3
    obtain ⟨haL, haV⟩ := h_feAdd hx2 hz2
    obtain ⟨haaR, haaV⟩ := h_feMul haL haL
    obtain ⟨hbL, hbV⟩ := h_feSub hx2 hz2
    obtain ⟨hbbR, hbbV⟩ := h_feMul_2 hbL hbL
    obtain ⟨heL, heV⟩ := h_feSub_2 haaR hbbR
    obtain ⟨hcL, hcV⟩ := h_feAdd_2 hx3 hz3
    obtain ⟨hdL, hdV⟩ := h_feSub_3 hx3 hz3
    obtain ⟨hdaR, hdaV⟩ := h_feMul_3 hdL haL
    obtain ⟨hcbR, hcbV⟩ := h_feMul_4 hcL hbL
    obtain ⟨ht1L, ht1V⟩ := h_feAdd_3 hdaR hcbR
    obtain ⟨hx3R, hx3V⟩ := h_feMul_5 ht1L ht1L
    obtain ⟨ht2L, ht2V⟩ := h_feSub_4 hdaR hcbR
    obtain ⟨hu1R, hu1V⟩ := h_feMul_6 ht2L ht2L
    obtain ⟨hz3R, hz3V⟩ := h_feMul_7 hx1.loose hu1R.loose
    obtain ⟨hx2R, hx2V⟩ := h_feMul_8 haaR.loose hbbR.loose
    obtain ⟨ht3R, ht3V⟩ := h_feMulA24 heL
    obtain ⟨hu2L, hu2V⟩ := h_feAdd_4 haaR ht3R
    obtain ⟨hz2R, hz2V⟩ := h_feMul_9 heL hu2L
    have haM := congrArg (· % prime) haV
    rw [add_mod_eq_fadd] at haM
    have hbM := congrArg (· % prime) hbV
    rw [sub_mod_eq_fsub (reduced_lt_two_prime hz2)] at hbM
    rw [mul_mod_eq_fmul, haM] at haaV
    rw [mul_mod_eq_fmul, hbM] at hbbV
    have heM := congrArg (· % prime) heV
    rw [sub_mod_eq_fsub (reduced_lt_two_prime hbbR), haaV, hbbV] at heM
    have hcM := congrArg (· % prime) hcV
    rw [add_mod_eq_fadd] at hcM
    have hdM := congrArg (· % prime) hdV
    rw [sub_mod_eq_fsub (reduced_lt_two_prime hz3)] at hdM
    rw [mul_mod_eq_fmul, hdM, haM] at hdaV
    rw [mul_mod_eq_fmul, hcM, hbM] at hcbV
    have ht1M := congrArg (· % prime) ht1V
    rw [add_mod_eq_fadd, hdaV, hcbV] at ht1M
    have ht2M := congrArg (· % prime) ht2V
    rw [sub_mod_eq_fsub (reduced_lt_two_prime hcbR), hdaV, hcbV] at ht2M
    rw [mul_mod_eq_fmul, ht2M] at hu1V
    rw [mulA24_mod_eq_fmul, heM] at ht3V
    have hu2M := congrArg (· % prime) hu2V
    rw [add_mod_eq_fadd, haaV, ht3V] at hu2M
    refine ⟨hx2R, hz2R, hx3R, hz3R, ?_⟩
    dsimp only [Rfc7748.step, Rfc7748.Ladder.cswap]
    simp only [Nat.xor_self, Nat.zero_ne_add_one, ↓reduceIte]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hx2V, mul_mod_eq_fmul, haaV, hbbV]
    · rw [hz2V, mul_mod_eq_fmul, heM, hu2M]
    · rw [hx3V, mul_mod_eq_fmul, ht1M]
    · rw [hz3V, mul_mod_eq_fmul, hu1V]

-- The ladder of section 5 of RFC 7748 over the low `bits` bits of the scalar `k`, from the top
-- one down, on the point whose u-coordinate is `x1`: `(x2, z2)` ends as the projective
-- u-coordinate of the product. The number of bits is a parameter rather than the constant 255,
-- since the proof that a body agrees with its Core term grows with a constant number of
-- iterations, and past the kernel's depth for a body as long as `ladderStep`'s.
set_option mp.autoProve false in
mp def ladder (x2 z2 : &mut Fe) (k : &Arr (Secret UInt8) 32) (x1 : &Fe) (bits : usize)
    requires bits ≤ scalarBits
    ensures Reduced x1 →
      Reduced x2' ∧ Reduced z2' ∧
      let st0 : Rfc7748.Ladder := ⟨1, 0, feVal x1 % prime, 1, 0⟩
      let st := Rfc7748.steps (feVal x1 % prime) (Rfc8439.leNum (k.toList.map UInt8.toNat)) bits st0
      let st' := st.cswap st.swap
      feVal x2' % prime = st'.x2 ∧ feVal z2' % prime = st'.z2 : Unit := do
  x2 := #v[1, 0, 0, 0, 0]
  z2 := .replicate _ 0
  let mut x3 : Fe := x1
  let mut z3 : Fe := #v[1, 0, 0, 0, 0]
  let mut swap : Secret UInt64 := 0
  for i in 0...<min bits scalarBits invariant pref _ =>
      Reduced x1 →
      Reduced x2' ∧ Reduced z2' ∧ Reduced x3' ∧ Reduced z3' ∧
      (swap'.toNat = 0 ∨ swap'.toNat = 1) ∧
      Rfc7748.steps (feVal x1 % prime) (Rfc8439.leNum (k.toList.map UInt8.toNat))
        (bits - min pref.length bits)
        ⟨feVal x2' % prime, feVal z2' % prime, feVal x3' % prime, feVal z3' % prime,
          swap'.toNat⟩ =
      Rfc7748.steps (feVal x1 % prime) (Rfc8439.leNum (k.toList.map UInt8.toNat)) bits
        ⟨1, 0, feVal x1 % prime, 1, 0⟩ do
    let t := bits - 1 - i
    let kt := (k[t / 8].toUInt64 >>> (t % 8).toUInt64) &&& 1
    swap := swap ^^^ kt
    feCswap (&mut x2) (&mut x3) swap
    feCswap (&mut z2) (&mut z3) swap
    swap := kt
    ladderStep (&x1) (&mut x2) (&mut z2) (&mut x3) (&mut z3)
  feCswap (&mut x2) (&mut x3) swap
  feCswap (&mut z2) (&mut z3) swap

mp prove ladder by
  mp_vcgen
  all_goals try exact True.intro
  all_goals try (
    (try have := Range.split_usize (n := 255) ‹_ = _ ++ _ :: _›)
    simp_all [ladder.Pre, decide_eq_true_eq, Scalar.toNat_usize, sizeMax] <;> omega)
  mp_case loop_entry.i =>
    have hr1 : Reduced #v[1, 0, 0, 0, 0] := by simp [Reduced]
    have hr0 : Reduced #v[0, 0, 0, 0, 0] := by simp [Reduced]
    have hv1 : feVal #v[1, 0, 0, 0, 0] % prime = 1 := by simp [feVal, val, prime]
    have hv0 : feVal #v[0, 0, 0, 0, 0] % prime = 0 := by simp [feVal, val]
    refine ⟨hr1, hr0, ‹Reduced x1›, hr1, Or.inl rfl, ?_⟩
    simp only [List.length_nil, Nat.zero_min, Nat.sub_zero, UInt64.reduceToNat, hv1, hv0]
  mp_case loop_step.i.then =>
    obtain ⟨rfl, _⟩ := Range.split_usize (n := 255) hsplit
    simp only [ladder.Pre, decide_eq_true_eq, Range.toList, List.length_map, List.length_range',
      Scalar.toNat_usize] at *
    rw [Nat.min_eq_right h_then, Nat.min_eq_right (by omega : bits ≤ 255 - 0)] at *
    exact hinv
  mp_case loop_step.i.else =>
    obtain ⟨rfl, _⟩ := Range.split_usize (n := 255) hsplit
    simp only [ladder.Pre, feCswap.Post, ladderStep.Post, decide_eq_true_eq,
      List.length_append, List.length_singleton, Scalar.toNat_usize] at *
    intro hx1
    obtain ⟨hx2R, hz2R, hx3R, hz3R, hsw, hsteps⟩ := hinv hx1
    have hlt : pref.length < bits := by omega
    have htl : bits - 1 - pref.length < 256 := by omega
    let t := bits - 1 - pref.length
    let kt := (k[t / 8].toUInt64 >>> UInt64.ofNat (t % 8)) &&& 1
    have hkt_bit : kt.toNat = Rfc8439.leNum (k.toList.map UInt8.toNat) / 2 ^ t % 2 :=
      kt_eq_scalar_bit k htl
    have hkt01 : kt.toNat = 0 ∨ kt.toNat = 1 := by
      have : kt.toNat < 2 := by rw [hkt_bit]; exact Nat.mod_lt _ (by omega)
      omega
    have hxor01 := u64_bit_xor hsw hkt01
    have hxor01' := hxor01
    dsimp only [kt, t] at hxor01'
    have hc1 := h_feCswap hxor01'
    have hc2 := h_feCswap_2 hxor01'
    have hcw := cswap_ladder hx2R hz2R hx3R hz3R hxor01' (swap'.toNat)
    dsimp only [kt, t] at hcw
    obtain ⟨hx2cR, hz2cR, hx3cR, hz3cR, hx2cV, hz2cV, hx3cV, hz3cV⟩ := hcw
    rw [← hc1.1] at hx2cR hx2cV
    rw [← hc1.2] at hx3cR hx3cV
    rw [← hc2.1] at hz2cR hz2cV
    rw [← hc2.2] at hz3cR hz3cV
    obtain ⟨hx2nR, hz2nR, hx3nR, hz3nR, hx2nV, hz2nV, hx3nV, hz3nV⟩ :=
      h_ladderStep hx1 hx2cR hz2cR hx3cR hz3cR
    dsimp only [kt, t] at hkt_bit hkt01
    refine ⟨hx2nR, hz2nR, hx3nR, hz3nR, hkt01, ?_⟩
    rw [Nat.min_eq_left (by omega : pref.length + 1 ≤ bits)]
    rw [Nat.min_eq_left (by omega : pref.length ≤ bits)] at hsteps
    rw [show bits - pref.length = t + 1 by omega, steps_succ] at hsteps
    rw [show bits - (pref.length + 1) = t by omega, ← hsteps]
    congr 1
    rw [step_eq_cswap_step0]
    rw [hx2nV, hz2nV, hx3nV, hz3nV, hx2cV, hz2cV, hx3cV, hz3cV, UInt64.toNat_xor, hkt_bit]
  mp_case loop_exit.i =>
    simp only [ladder.Pre, ladder.Post, feCswap.Post, Range.toList, List.length_map,
      List.length_range', Scalar.toNat_usize] at *
    intro hx1
    obtain ⟨hx2R, hz2R, hx3R, hz3R, hsw, hsteps⟩ := hinv hx1
    rw [Nat.min_eq_right (by omega : bits ≤ 255 - 0), Nat.sub_self, steps_zero] at hsteps
    have hc1 := h_feCswap hsw
    have hc2 := h_feCswap_2 hsw
    have hcw := cswap_ladder hx2R hz2R hx3R hz3R hsw (swap'.toNat)
    obtain ⟨hx2cR, hz2cR, _, _, hx2cV, hz2cV, _, _⟩ := hcw
    rw [← hc1.1] at hx2cR hx2cV
    rw [← hc2.1] at hz2cR hz2cV
    refine ⟨hx2cR, hz2cR, ?_⟩
    have hsw_eq := congrArg Rfc7748.Ladder.swap hsteps
    dsimp only at hsw_eq
    rw [hx2cV, hz2cV, hsteps, ← hsw_eq]
    exact ⟨rfl, rfl⟩

-- X25519 of RFC 7748: the 32 bytes of the u-coordinate of `scalar`, clamped, times the point
-- whose u-coordinate is `point`, into `out`.
set_option mp.autoProve false in
public mp def x25519 (out : &mut Arr (Secret UInt8) keyLen) (scalar : &Arr (Secret UInt8) keyLen)
    (point : &Arr UInt8 keyLen)
    ensures out'.toList.map UInt8.toNat =
      Rfc7748.x25519 (scalar.toList.map UInt8.toNat) (point.toList.map UInt8.toNat) : Unit := do
  let mut k : Arr (Secret UInt8) keyLen := scalar
  k[0] := k[0] &&& clampLow
  k[keyLen - 1] := (k[keyLen - 1] &&& clampHigh) ||| clampTop
  let mut x1 : Fe := .replicate _ 0
  feDecode (&mut x1) (&point)
  let mut x2 : Fe := .replicate _ 0
  let mut z2 : Fe := .replicate _ 0
  ladder (&mut x2) (&mut z2) (&k) (&x1) scalarBits
  let mut zi : Fe := .replicate _ 0
  feInvert (&mut zi) (&z2)
  let mut r : Fe := .replicate _ 0
  feMul (&mut r) (&x2) (&zi)
  feEncode (&mut out) (&r)

mp prove x25519 by
  mp_vcgen
  all_goals try exact True.intro
  all_goals try simp only [ladder.Pre]
  all_goals try omega
  mp_case post =>
    simp only [x25519.Post, feDecode.Post, ladder.Post, feInvert.Post, feMul.Post, feEncode.Post] at *
    obtain ⟨hx1R, hx1V⟩ := h_feDecode
    obtain ⟨hx2R, hz2R, hx2V, hz2V⟩ := h_ladder hx1R
    obtain ⟨hziR, hziV⟩ := h_feInvert hz2R
    obtain ⟨hrR, hrV⟩ := h_feMul hx2R.loose hziR.loose
    rw [h_feEncode hrR, hrV, mul_mod_eq_fmul, hx2V, hziV, inv_mod_prime, hz2V,
      leNum_clamp scalar, hx1V]
    dsimp only [Rfc7748.x25519, Rfc7748.ladder]

-- The bytes of a public key, released, since a public key is what a peer is sent.
set_option mp.autoProve false in
mp def releaseKey (k : &Arr (Secret UInt8) keyLen) (out : &mut Arr UInt8 keyLen)
    ensures out' = k : Unit := do
  for i in 0...<keyLen invariant pref _ =>
      ∀ j, j < keyLen → j < pref.length → out'[j]! = k[j]! do
    out[i] := declassify k[i]

mp prove releaseKey by
  mp_vcgen
  all_goals try (
    (try have := Range.split_usize (n := 32) ‹_ = _ ++ _ :: _›)
    simp_all <;> omega)
  mp_case loop_step.i =>
    obtain ⟨rfl, _⟩ := Range.split_usize (n := 32) hsplit
    intro j hj hl
    simp only [List.length_append, List.length_singleton] at hl
    by_cases hjp : j < pref.length
    · have hne : pref.length ≠ j := by omega
      rw [getElem!_pos (Vector.set _ _ _) j (by omega), Vector.getElem_set]
      simp only [hne, ↓reduceIte, ← getElem!_pos out' j (by omega)]
      exact hinv j hj hjp
    · have hjeq : j = pref.length := by omega
      subst hjeq
      rw [getElem!_pos (Vector.set _ _ _) pref.length (by omega), Vector.getElem_set]
      simp only [↓reduceIte, getElem!_pos k pref.length (by omega)]
  mp_case loop_exit.i =>
    simp only [releaseKey.Post, Range.toList, List.length_map, List.length_range',
      Scalar.toNat_usize] at *
    apply Vector.ext
    intro j hj
    rw [← getElem!_pos out' j hj, ← getElem!_pos k j hj]
    exact hinv j hj (by omega)

-- The public key of the private key `scalar`: X25519 of the scalar and the base point 9, released
-- into `pub`.
set_option mp.autoProve false in
public mp def publicKey (scalar : &Arr (Secret UInt8) keyLen) (pub : &mut Arr UInt8 keyLen)
    ensures pub'.toList.map UInt8.toNat =
      Rfc7748.x25519 (scalar.toList.map UInt8.toNat) Rfc7748.basePoint : Unit := do
  let base : Arr UInt8 keyLen :=
    #x"0900000000000000000000000000000000000000000000000000000000000000"
  let mut k : Arr (Secret UInt8) keyLen := .replicate _ 0
  x25519 (&mut k) (&scalar) (&base)
  releaseKey (&k) (&mut pub)

mp prove publicKey by
  mp_vcgen
  all_goals try exact True.intro
  mp_case post =>
    simp only [publicKey.Post, x25519.Post, releaseKey.Post] at *
    rw [h_releaseKey, h_x25519]
    apply congrArg
    decide

-- Whether the 32 bytes of `k` are all zero, released, since a shared secret of zero, from a point
-- of small order, is a failure the protocol reports. Its time does not depend on `k`.
set_option mp.autoProve false in
public mp def isZero (k : &Arr (Secret UInt8) keyLen)
    ensures result = decide (∀ i, i < keyLen → k[i]! = 0) : Bool := do
  let mut acc : Secret UInt64 := 0
  for i in 0...<keyLen invariant pref _ =>
      acc' = 0 ↔ ∀ j, j < pref.length → k[j]! = 0 do
    acc := acc ||| k[i].toUInt64
  declassify (ctIsZero acc) != 0

mp prove isZero by
  mp_vcgen
  all_goals try (
    (try have := Range.split_usize (n := 32) ‹_ = _ ++ _ :: _›)
    simp_all [ctIsZero.Pre] <;> omega)
  mp_case loop_step.i =>
    obtain ⟨rfl, _⟩ := Range.split_usize (n := 32) hsplit
    rw [u64_or_eq_zero, hinv]
    simp only [List.length_append, List.length_singleton]
    have hk_zero : k[pref.length].toUInt64 = 0 ↔ k[pref.length]! = 0 := by
      rw [getElem!_pos k pref.length (by omega), ← UInt64.toNat_inj, ← UInt8.toNat_inj,
        UInt8.toNat_toUInt64, UInt64.toNat_zero, UInt8.toNat_zero]
    rw [hk_zero]
    constructor
    · rintro ⟨hall, hcur⟩ j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
      · exact hall j hlt
      · exact hcur
    · intro hall
      exact ⟨fun j hj => hall j (by omega), hall pref.length (by omega)⟩
  mp_case loop_exit.i =>
    simp only [isZero.Post, ctIsZero.Post, Range.toList, List.length_map, List.length_range',
      Scalar.toNat_usize] at *
    by_cases h0 : acc' = 0
    · have ha := hinv.mp h0
      have h0n : acc'.toNat = 0 := by rw [h0]; rfl
      simp only [h0n, ↓reduceIte] at h_ctIsZero
      rw [UInt64.toNat_inj.mp (h_ctIsZero.trans
        (by decide : 2 ^ 64 - 1 = (18446744073709551615 : UInt64).toNat))]
      simp
      exact fun i hi => ha i (by omega)
    · have hna : ¬ ∀ j, j < 32 → k[j]! = 0 := fun hall => h0 (hinv.mpr hall)
      have h0n : acc'.toNat ≠ 0 := fun h =>
        h0 (UInt64.toNat_inj.mp (h.trans UInt64.toNat_zero.symm))
      simp only [h0n, ↓reduceIte] at h_ctIsZero
      rw [UInt64.toNat_inj.mp (h_ctIsZero.trans UInt64.toNat_zero.symm)]
      simp [hna]

end Millipede.Examples.X25519

mp unit

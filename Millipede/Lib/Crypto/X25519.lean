module

public import Millipede.Lib.Crypto.Field25519
public import Millipede.Lib.Crypto.CtA
public import Millipede.Lib.Crypto.Rfc7748

/-!
# X25519

This module computes X25519 of RFC 7748 in constant-time mode, the Montgomery ladder on
Curve25519 over the field of `Lib/Crypto/Field25519.lean`, with each scalar bit chosen by masks
rather than branches. `x25519` is the function of section 5, `publicKey` its product with the
base point, released, and `isZero` the check of a shared secret that section 6.1 allows a protocol
to make.
-/

set_option experimental.vcgen true
set_option mp.constantTime true

namespace Millipede.Lib.Crypto.X25519

open Millipede Millipede.Lib.Crypto.Ct Millipede.Lib.Crypto.Field25519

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

/-- `Field25519.prime` equals `Rfc7748.prime`. -/
private theorem prime_eq : Field25519.prime = Rfc7748.prime := rfl

/-- `Field25519.fadd` matches `Rfc7748.fadd` modulo `prime`. -/
private theorem fadd_eq (a b : Nat) :
    Field25519.fadd a b = Rfc7748.fadd (a % prime) (b % prime) := by
  simp only [Field25519.fadd, Rfc7748.fadd, prime_eq]
  rw [Nat.add_mod]

/-- `Field25519.fsub` matches `Rfc7748.fsub` on reduced residues. -/
private theorem fsub_eq (a b : Nat) :
    Field25519.fsub a b = Rfc7748.fsub (a % prime) (b % prime) := by
  simp only [Field25519.fsub, Rfc7748.fsub, prime_eq]

/-- `Field25519.fmul` matches `Rfc7748.fmul` modulo `prime`. -/
private theorem fmul_eq (a b : Nat) :
    Field25519.fmul a b = Rfc7748.fmul (a % prime) (b % prime) := by
  simp only [Field25519.fmul, Rfc7748.fmul, prime_eq]
  rw [Nat.mul_mod]

/-- `Field25519.fmul _ 121665` matches `Rfc7748.fmul Rfc7748.a24`. -/
private theorem fmulA24_eq (a : Nat) :
    Field25519.fmul a 121665 = Rfc7748.fmul Rfc7748.a24 (a % prime) := by
  have ha24 : Rfc7748.a24 % prime = Rfc7748.a24 := by unfold Rfc7748.a24 prime; omega
  simp only [Field25519.fmul, Rfc7748.fmul, prime_eq]
  rw [Nat.mul_comm a 121665]
  change (Rfc7748.a24 * a) % prime = (Rfc7748.a24 * (a % prime)) % prime
  rw [Nat.mul_mod, ha24]

/-- `Field25519.powBits` matches `Rfc7748.powBits`. -/
private theorem powBits_eq (b e n a : Nat) :
    Field25519.powBits b e n a = Rfc7748.powBits b e n a := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    simp [Field25519.powBits, Rfc7748.powBits, Field25519.fmul, Rfc7748.fmul, prime_eq, ih]

/-- `Field25519.finv` matches `Rfc7748.inv`. -/
private theorem finv_eq (z : Nat) : Field25519.finv z = Rfc7748.inv (z % prime) := by
  simp only [Field25519.finv, Rfc7748.inv, prime_eq, Nat.mod_mod]
  exact powBits_eq _ _ _ _

/-- `Field25519.leNum bs` equals `Rfc8439.leNum (bs.map UInt8.toNat)`. -/
private theorem leNum_eq (bs : List UInt8) :
    Field25519.leNum bs = Rfc8439.leNum (bs.map UInt8.toNat) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    change b.toNat + 256 * Field25519.leNum bs =
      b.toNat + 256 * Rfc8439.leNum (bs.map UInt8.toNat)
    rw [ih]

/-- `(Field25519.leBytes n v).map UInt8.toNat` equals `Rfc8439.leBytes n v`. -/
private theorem leBytes_map_eq (n v : Nat) :
    (Field25519.leBytes n v).map UInt8.toNat = Rfc8439.leBytes n v := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    simp only [Field25519.leBytes, Rfc8439.leBytes, List.map_cons, ih]
    congr 1
    rw [UInt8.toNat_ofNat']
    omega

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

/-- Unrolling one step of `Rfc7748.steps`. -/
private theorem steps_succ (x1 k n : Nat) (st : Rfc7748.Ladder) :
    Rfc7748.steps x1 k (n + 1) st =
      Rfc7748.steps x1 k n (Rfc7748.step x1 (k / 2 ^ n % 2) st) := by
  conv => lhs; unfold Rfc7748.steps

/-- Swapping weakly reduced field elements by `s : UInt64` preserves `FeWeak` and matches `Ladder.cswap`. -/
private theorem cswap_ladder {x2 z2 x3 z3 : Field25519.Fe} (hx2 : FeWeak x2) (hz2 : FeWeak z2)
    (hx3 : FeWeak x3) (hz3 : FeWeak z3) {s : UInt64} (hs : s.toNat = 0 ∨ s.toNat = 1)
    (sw : Nat) :
    let x2c := if s.toNat = 1 then x3 else x2
    let x3c := if s.toNat = 1 then x2 else x3
    let z2c := if s.toNat = 1 then z3 else z2
    let z3c := if s.toNat = 1 then z2 else z3
    let st : Rfc7748.Ladder :=
      ⟨feVal x2 % prime, feVal z2 % prime, feVal x3 % prime, feVal z3 % prime, sw⟩
    let stc := st.cswap s.toNat
    FeWeak x2c ∧ FeWeak z2c ∧ FeWeak x3c ∧ FeWeak z3c ∧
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

/-- Splitting `Rfc8439.leNum` at byte `k`. -/
private theorem leNum_take_drop_eq (l : List Nat) (hl : ∀ x ∈ l, x < 256) (k : Nat) :
    Rfc8439.leNum (l.take k) = Rfc8439.leNum l % 2 ^ (8 * k) ∧
    Rfc8439.leNum (l.drop k) = Rfc8439.leNum l / 2 ^ (8 * k) := by
  induction k generalizing l with
  | zero => simp [Rfc8439.leNum, Nat.mod_one]
  | succ k ih =>
    cases l with
    | nil => simp [Rfc8439.leNum]
    | cons b l =>
      have hb : b < 256 := hl b (by simp)
      have hl' : ∀ x ∈ l, x < 256 := fun x hx => hl x (by simp [hx])
      have hpow : 2 ^ (8 * (k + 1)) = 256 * 2 ^ (8 * k) := by
        rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm]
      obtain ⟨ht, hd⟩ := ih l hl'
      change Rfc8439.leNum (b :: l.take k) = Rfc8439.leNum (b :: l) % 2 ^ (8 * (k + 1)) ∧
        Rfc8439.leNum (l.drop k) = Rfc8439.leNum (b :: l) / 2 ^ (8 * (k + 1))
      have hcons : ∀ x xs, Rfc8439.leNum (x :: xs) = x + 256 * Rfc8439.leNum xs :=
        fun _ _ => rfl
      have hdiv := Nat.div_add_mod (Rfc8439.leNum l) (2 ^ (8 * k))
      have hlt := Nat.mod_lt (Rfc8439.leNum l) (Nat.two_pow_pos (8 * k))
      rw [hcons, hcons, ht, hd, hpow]
      have hpos : 0 < 256 * 2 ^ (8 * k) := Nat.mul_pos (by decide) (Nat.two_pow_pos _)
      have hmod : (b + 256 * Rfc8439.leNum l) % (256 * 2 ^ (8 * k)) =
          b + 256 * (Rfc8439.leNum l % 2 ^ (8 * k)) := by
        conv =>
          lhs
          rw [← hdiv]
          rw [show b + 256 * (2 ^ (8 * k) * (Rfc8439.leNum l / 2 ^ (8 * k)) +
              Rfc8439.leNum l % 2 ^ (8 * k)) =
            (b + 256 * (Rfc8439.leNum l % 2 ^ (8 * k))) +
              (256 * 2 ^ (8 * k)) * (Rfc8439.leNum l / 2 ^ (8 * k)) from by
            rw [Nat.mul_add, ← Nat.mul_assoc]; omega]
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      have hdiv' : (b + 256 * Rfc8439.leNum l) / (256 * 2 ^ (8 * k)) =
          Rfc8439.leNum l / 2 ^ (8 * k) := by
        conv =>
          lhs
          rw [← hdiv]
          rw [show b + 256 * (2 ^ (8 * k) * (Rfc8439.leNum l / 2 ^ (8 * k)) +
              Rfc8439.leNum l % 2 ^ (8 * k)) =
            (b + 256 * (Rfc8439.leNum l % 2 ^ (8 * k))) +
              (256 * 2 ^ (8 * k)) * (Rfc8439.leNum l / 2 ^ (8 * k)) from by
            rw [Nat.mul_add, ← Nat.mul_assoc]; omega]
          rw [Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt (by omega), Nat.zero_add]
      rw [hmod, hdiv']
      exact ⟨rfl, rfl⟩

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
mp def ladderStep (x1 : &Labeled Secrecy.secret Fe) (x2 z2 x3 z3 : &mut Labeled Secrecy.secret Fe)
    requires FeWeak x1 ∧ FeWeak x2 ∧ FeWeak z2 ∧ FeWeak x3 ∧ FeWeak z3
    ensures FeWeak x2' ∧ FeWeak z2' ∧ FeWeak x3' ∧ FeWeak z3' ∧
      let st' := Rfc7748.step (feVal x1 % prime) 0
        ⟨feVal x2 % prime, feVal z2 % prime, feVal x3 % prime, feVal z3 % prime, 0⟩
      feVal x2' % prime = st'.x2 ∧ feVal z2' % prime = st'.z2 ∧
      feVal x3' % prime = st'.x3 ∧ feVal z3' % prime = st'.z3 : Unit := do
  let mut a : Labeled Secrecy.secret Fe := ⟨0, 0, 0, 0, 0⟩
  let mut aa : Labeled Secrecy.secret Fe := ⟨0, 0, 0, 0, 0⟩
  let mut b : Labeled Secrecy.secret Fe := ⟨0, 0, 0, 0, 0⟩
  let mut bb : Labeled Secrecy.secret Fe := ⟨0, 0, 0, 0, 0⟩
  let mut e : Labeled Secrecy.secret Fe := ⟨0, 0, 0, 0, 0⟩
  let mut c : Labeled Secrecy.secret Fe := ⟨0, 0, 0, 0, 0⟩
  let mut d : Labeled Secrecy.secret Fe := ⟨0, 0, 0, 0, 0⟩
  let mut da : Labeled Secrecy.secret Fe := ⟨0, 0, 0, 0, 0⟩
  let mut cb : Labeled Secrecy.secret Fe := ⟨0, 0, 0, 0, 0⟩
  let mut t : Labeled Secrecy.secret Fe := ⟨0, 0, 0, 0, 0⟩
  let mut u : Labeled Secrecy.secret Fe := ⟨0, 0, 0, 0, 0⟩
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
  mp_case post =>
    simp only [ladderStep.Post, ladderStep.Pre, feAdd.Post, feSub.Post, feMul.Post,
      feMulA24.Post] at *
    obtain ⟨_hx1, _hx2, _hz2, _hx3, _hz3⟩ := h_pre
    obtain ⟨_haW, haV⟩ := h_feAdd
    obtain ⟨haaW, haaV⟩ := h_feMul
    obtain ⟨hbW, hbV⟩ := h_feSub
    obtain ⟨hbbW, hbbV⟩ := h_feMul_2
    obtain ⟨heW, heV⟩ := h_feSub_2
    obtain ⟨hcW, hcV⟩ := h_feAdd_2
    obtain ⟨hdW, hdV⟩ := h_feSub_3
    obtain ⟨hdaW, hdaV⟩ := h_feMul_3
    obtain ⟨hcbW, hcbV⟩ := h_feMul_4
    obtain ⟨ht1W, ht1V⟩ := h_feAdd_3
    obtain ⟨hx3W, hx3V⟩ := h_feMul_5
    obtain ⟨ht2W, ht2V⟩ := h_feSub_4
    obtain ⟨hu1W, hu1V⟩ := h_feMul_6
    obtain ⟨hz3W, hz3V⟩ := h_feMul_7
    obtain ⟨hx2W, hx2V⟩ := h_feMul_8
    obtain ⟨ht3W, ht3V⟩ := h_feMulA24
    obtain ⟨hu2W, hu2V⟩ := h_feAdd_4
    obtain ⟨hz2W, hz2V⟩ := h_feMul_9
    rw [fadd_eq] at haV hcV
    rw [fsub_eq] at hbV
    rw [fmul_eq, haV] at haaV
    rw [fmul_eq, hbV] at hbbV
    rw [fsub_eq, haaV, hbbV] at heV
    rw [fsub_eq] at hdV
    rw [fmul_eq, hdV, haV] at hdaV
    rw [fmul_eq, hcV, hbV] at hcbV
    rw [fadd_eq, hdaV, hcbV] at ht1V
    rw [fsub_eq, hdaV, hcbV] at ht2V
    rw [fmul_eq, ht1V] at hx3V
    rw [fmul_eq, ht2V] at hu1V
    rw [fmul_eq, hu1V] at hz3V
    rw [fmul_eq, haaV, hbbV] at hx2V
    rw [fmulA24_eq, heV] at ht3V
    rw [fadd_eq, haaV, ht3V] at hu2V
    rw [fmul_eq, heV, hu2V] at hz2V
    refine ⟨hx2W, hz2W, hx3W, hz3W, ?_⟩
    dsimp only [Rfc7748.step, Rfc7748.Ladder.cswap]
    simp only [Nat.xor_self, Nat.zero_ne_add_one, ↓reduceIte]
    exact ⟨hx2V, hz2V, hx3V, hz3V⟩
  all_goals (dsimp only [ladderStep.Pre, feAdd.Pre, feSub.Pre, feMul.Pre, feMulA24.Pre,
    feAdd.Post, feSub.Post, feMul.Post, feMulA24.Post] at *; simp_all [feLoose_of_weak])

-- The ladder of section 5 of RFC 7748 over the low `bits` bits of the scalar `k`, from the top
-- one down, on the point whose u-coordinate is `x1`: `(x2, z2)` ends as the projective
-- u-coordinate of the product.
set_option mp.autoProve false in
mp def ladder (x2 z2 : &mut Labeled Secrecy.secret Fe) (k : &Arr (Secret UInt8) 32)
    (x1 : &Labeled Secrecy.secret Fe) (bits : usize)
    requires bits ≤ scalarBits ∧ FeWeak x1
    ensures FeWeak x2' ∧ FeWeak z2' ∧
      let st0 : Rfc7748.Ladder := ⟨1, 0, feVal x1 % prime, 1, 0⟩
      let st := Rfc7748.steps (feVal x1 % prime) (Rfc8439.leNum (k.toList.map UInt8.toNat)) bits st0
      let st' := st.cswap st.swap
      feVal x2' % prime = st'.x2 ∧ feVal z2' % prime = st'.z2 : Unit := do
  x2 := ⟨1, 0, 0, 0, 0⟩
  z2 := ⟨0, 0, 0, 0, 0⟩
  let mut x3 : Labeled Secrecy.secret Fe := x1
  let mut z3 : Labeled Secrecy.secret Fe := ⟨1, 0, 0, 0, 0⟩
  let mut swap : Secret UInt64 := 0
  for i in 0...<min bits scalarBits invariant pref _ =>
      FeWeak x2' ∧ FeWeak z2' ∧ FeWeak x3' ∧ FeWeak z3' ∧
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
    simp_all [ladder.Pre, feCswap.Pre, ladderStep.Pre, decide_eq_true_eq,
      Scalar.toNat_usize, sizeMax] <;> omega)
  mp_case loop_entry.i =>
    have hr1 : FeWeak ⟨1, 0, 0, 0, 0⟩ := by simp [FeWeak, FeBound]
    have hr0 : FeWeak ⟨0, 0, 0, 0, 0⟩ := by simp [FeWeak, FeBound]
    have hv1 : feVal ⟨1, 0, 0, 0, 0⟩ % prime = 1 := by simp [feVal, val, prime]
    have hv0 : feVal ⟨0, 0, 0, 0, 0⟩ % prime = 0 := by simp [feVal, val]
    refine ⟨hr1, hr0, h_pre.2.1, hr1, Or.inl rfl, ?_⟩
    simp only [List.length_nil, Nat.zero_min, Nat.sub_zero, UInt64.reduceToNat, hv1, hv0]
  mp_case loop_step.i.then =>
    obtain ⟨rfl, _⟩ := Range.split_usize (n := 255) hsplit
    simp only [ladder.Pre, decide_eq_true_eq, Range.toList, List.length_map, List.length_range',
      Scalar.toNat_usize] at *
    rw [Nat.min_eq_right h_then, Nat.min_eq_right (by omega : bits ≤ 255 - 0)] at *
    exact hinv
  mp_case pre.Millipede.Lib.Crypto.X25519.ladderStep =>
    obtain ⟨rfl, _⟩ := Range.split_usize (n := 255) hsplit
    obtain ⟨hx2R, hz2R, hx3R, hz3R, hsw, _⟩ := hinv
    have hlt : pref.length < bits := by
      simp only [ladder.Pre, decide_eq_true_eq, Scalar.toNat_usize] at *
      omega
    have htl : bits - 1 - pref.length < 256 := by omega
    let t := bits - 1 - pref.length
    let kt := (k[t / 8].toUInt64 >>> UInt64.ofNat (t % 8)) &&& 1
    have hkt_bit : kt.toNat = Rfc8439.leNum (k.toList.map UInt8.toNat) / 2 ^ t % 2 :=
      kt_eq_scalar_bit k htl
    have hkt01 : kt.toNat = 0 ∨ kt.toNat = 1 := by
      have : kt.toNat < 2 := by rw [hkt_bit]; exact Nat.mod_lt _ (by omega)
      omega
    have hxor01 := u64_bit_xor hsw hkt01
    have hc1 := h_feCswap
    have hc2 := h_feCswap_2
    try dsimp only [feCswap.Post] at hc1 hc2
    have hcw := cswap_ladder hx2R hz2R hx3R hz3R hxor01 (swap'.toNat)
    obtain ⟨hx2cR, hz2cR, hx3cR, hz3cR, _⟩ := hcw
    rw [← hc1.1] at hx2cR
    rw [← hc1.2] at hx3cR
    rw [← hc2.1] at hz2cR
    rw [← hc2.2] at hz3cR
    exact ⟨h_pre.2.1, hx2cR, hz2cR, hx3cR, hz3cR⟩
  mp_case loop_step.i.else =>
    obtain ⟨rfl, _⟩ := Range.split_usize (n := 255) hsplit
    simp only [ladder.Pre, feCswap.Post, ladderStep.Post, decide_eq_true_eq,
      List.length_append, List.length_singleton, Scalar.toNat_usize] at *
    obtain ⟨hx2R, hz2R, hx3R, hz3R, hsw, hsteps⟩ := hinv
    have _hlt : pref.length < bits := by omega
    have htl : bits - 1 - pref.length < 256 := by omega
    let t := bits - 1 - pref.length
    let kt := (k[t / 8].toUInt64 >>> UInt64.ofNat (t % 8)) &&& 1
    have hkt_bit : kt.toNat = Rfc8439.leNum (k.toList.map UInt8.toNat) / 2 ^ t % 2 :=
      kt_eq_scalar_bit k htl
    have hkt01 : kt.toNat = 0 ∨ kt.toNat = 1 := by
      have : kt.toNat < 2 := by rw [hkt_bit]; exact Nat.mod_lt _ (by omega)
      omega
    have hxor01 := u64_bit_xor hsw hkt01
    have hc1 := h_feCswap
    have hc2 := h_feCswap_2
    try dsimp only [feCswap.Post] at hc1 hc2
    have hcw := cswap_ladder hx2R hz2R hx3R hz3R hxor01 (swap'.toNat)
    dsimp only [kt, t] at hcw
    obtain ⟨hx2cR, hz2cR, hx3cR, hz3cR, hx2cV, hz2cV, hx3cV, hz3cV⟩ := hcw
    rw [← hc1.1] at hx2cR hx2cV
    rw [← hc1.2] at hx3cR hx3cV
    rw [← hc2.1] at hz2cR hz2cV
    rw [← hc2.2] at hz3cR hz3cV
    obtain ⟨hx2nR, hz2nR, hx3nR, hz3nR, hx2nV, hz2nV, hx3nV, hz3nV⟩ := h_ladderStep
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
    obtain ⟨hx2R, hz2R, hx3R, hz3R, hsw, hsteps⟩ := hinv
    rw [Nat.min_eq_right (by omega : bits ≤ 255 - 0), Nat.sub_self, steps_zero] at hsteps
    have hc1 := h_feCswap
    have hc2 := h_feCswap_2
    try dsimp only [feCswap.Post] at hc1 hc2
    have hcw := cswap_ladder hx2R hz2R hx3R hz3R hsw (swap'.toNat)
    obtain ⟨hx2cR, hz2cR, _, _, hx2cV, hz2cV, _, _⟩ := hcw
    rw [← hc1.1] at hx2cR hx2cV
    rw [← hc2.1] at hz2cR hz2cV
    refine ⟨hx2cR, hz2cR, ?_⟩
    have hsw_eq := congrArg Rfc7748.Ladder.swap hsteps
    dsimp only at hsw_eq
    rw [hx2cV, hz2cV, hsteps, ← hsw_eq]
    exact ⟨rfl, rfl⟩
  all_goals (
    obtain ⟨rfl, _⟩ := Range.split_usize (n := 255) hsplit
    dsimp only [feCswap.Pre]
    have hkt : ((k[(bits - 1 - pref.length) / 8].toUInt64 >>>
        UInt64.ofNat ((bits - 1 - pref.length) % 8)) &&& 1).toNat = 0 ∨
        ((k[(bits - 1 - pref.length) / 8].toUInt64 >>>
        UInt64.ofNat ((bits - 1 - pref.length) % 8)) &&& 1).toNat = 1 := by
      simp only [UInt64.toNat_and, UInt64.reduceToNat, Nat.and_one_is_mod]; omega
    exact u64_bit_xor hinv.2.2.2.2.1 hkt)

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
  let mut x1 : Labeled Secrecy.secret Fe := ⟨0, 0, 0, 0, 0⟩
  let mut sign : Secret UInt64 := 0
  let _ := feDecode255 (&mut x1) (&mut sign) (&point)
  let mut x2 : Labeled Secrecy.secret Fe := ⟨0, 0, 0, 0, 0⟩
  let mut z2 : Labeled Secrecy.secret Fe := ⟨0, 0, 0, 0, 0⟩
  ladder (&mut x2) (&mut z2) (&k) (&x1) scalarBits
  let mut zi : Labeled Secrecy.secret Fe := ⟨0, 0, 0, 0, 0⟩
  feInvert (&mut zi) (&z2)
  let mut r : Labeled Secrecy.secret Fe := ⟨0, 0, 0, 0, 0⟩
  feMul (&mut r) (&x2) (&zi)
  feEncode (&mut out) (&r)

mp prove x25519 by
  mp_vcgen
  all_goals try exact True.intro
  all_goals try simp only [ladder.Pre, feInvert.Pre, feMul.Pre, feEncode.Pre] at *
  all_goals try (simp_all [feDecode255.Post, ladder.Post, feInvert.Post, feMul.Post,
    feWeak_of_reduced, feLoose_of_weak] <;> omega)
  mp_case post =>
    simp only [x25519.Post, feDecode255.Post, ladder.Post, feInvert.Post, feMul.Post,
      feEncode.Post] at *
    obtain ⟨hx1R, _, _, hx1V, _, _⟩ := h_feDecode255
    obtain ⟨hx2W, hz2W, hx2V, hz2V⟩ := h_ladder
    obtain ⟨hziW, hziV⟩ := h_feInvert
    obtain ⟨hrW, hrV⟩ := h_feMul
    have hclamp := leNum_clamp scalar
    dsimp only at hclamp
    have hout := congrArg (List.map UInt8.toNat) h_feEncode
    rw [leBytes_map_eq, hrV, fmul_eq, hx2V, hziV, finv_eq, hz2V, hclamp,
      hx1V, leNum_eq] at hout
    exact hout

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

end Millipede.Lib.Crypto.X25519

mp unit

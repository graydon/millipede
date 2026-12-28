module

public import Millipede.Meta

/-!
# Constant-time `GF(2^255 - 19)` Field Arithmetic

This module provides constant-time `GF(2^255 - 19)` arithmetic (`mp.constantTime true`) using five
51-bit limbs in `UInt64` words with `mulHi` for 128-bit schoolbook products, alongside pure Lean
specifications (`val`, `fadd`, `fsub`, `fmul`, `fneg`, `powBits`, `finv`, `fpow2523`) and `mp prove`
functional correctness contracts. Every operation is generic over a secrecy label `ℓ : Secrecy`.
-/

set_option experimental.vcgen true
set_option mp.constantTime true

namespace Millipede.Lib.Crypto.Field25519

open Millipede

/-! ## Constants & Pure Specifications -/

/-- The prime `2^255 - 19` of `GF(2^255 - 19)`. -/
@[expose] public def prime : Nat := 2 ^ 255 - 19

/-- Bit width of each field limb. -/
public abbrev limbBits : UInt64 := 51

/-- Low 51-bit limb mask (`2^51 - 1`). -/
public abbrev limbMask : UInt64 := 0x7ffffffffffff

/-- Wrap factor `19` from `2^255 ≡ 19 (mod prime)`. -/
public abbrev wrapFactor : UInt64 := 19

/-- Shift `64 - 53 = 11` before `mulHi` to extract bits `53..` of a 106-bit product. -/
public abbrev splitShift : UInt64 := 11

/-- Carry factor `4 = 2^53 / 2^51` between adjacent multiplication columns. -/
public abbrev upFactor : UInt64 := 4

/-- Bottom limb of `2 * prime`, `2 * (2^51 - 19)`. -/
public abbrev twoPrime0 : UInt64 := 4503599627370458

/-- Upper limbs `1..4` of `2 * prime`, `2 * (2^51 - 1)`. -/
public abbrev twoPrimeN : UInt64 := 4503599627370494

/-- Natural number encoded by little-endian bytes. -/
@[expose] public def leNum (bs : List UInt8) : Nat :=
  bs.foldr (fun b acc => b.toNat + 256 * acc) 0

/-- Encode natural number `v` into `n` little-endian bytes modulo `256^n`. -/
@[expose] public def leBytes : Nat → Nat → List UInt8
  | 0, _ => []
  | n + 1, v => UInt8.ofNat (v % 256) :: leBytes n (v / 256)

/-- Natural number represented by five 51-bit limbs. -/
@[expose] public def val (l0 l1 l2 l3 l4 : Nat) : Nat :=
  l0 + 2 ^ 51 * l1 + 2 ^ 102 * l2 + 2 ^ 153 * l3 + 2 ^ 204 * l4

/-- Natural number represented by four 64-bit words, least significant first. -/
@[expose] public def val4 (v : Vector UInt64 4) : Nat :=
  v[0].toNat + 2 ^ 64 * v[1].toNat + 2 ^ 128 * v[2].toNat + 2 ^ 192 * v[3].toNat

/-- Addition in `GF(prime)`. -/
@[expose] public def fadd (a b : Nat) : Nat := (a + b) % prime

/-- Subtraction in `GF(prime)`. -/
@[expose] public def fsub (a b : Nat) : Nat := (a % prime + prime - b % prime) % prime

/-- Multiplication in `GF(prime)`. -/
@[expose] public def fmul (a b : Nat) : Nat := (a * b) % prime

/-- Negation in `GF(prime)`. -/
@[expose] public def fneg (a : Nat) : Nat := fsub 0 a

/-- Modular exponentiation of `b` by the low `n` bits of `e`, starting from `acc`. -/
@[expose] public def powBits (b e : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc =>
    let sq := fmul acc acc
    powBits b e n (if (e / 2 ^ n) % 2 = 1 then fmul sq b else sq)

/-- Field inverse `z^(p - 2) mod p` (giving `0` for `0`). -/
@[expose] public def finv (z : Nat) : Nat := powBits (z % prime) (prime - 2) 255 1

/-- Exponent `z^((p - 5) / 8) mod p` used in RFC 8032 point decompression. -/
@[expose] public def fpow2523 (z : Nat) : Nat := powBits (z % prime) ((prime - 5) / 8) 252 1

/-- Five-limb `GF(2^255 - 19)` representation. -/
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
@[expose] public def feVal (f : Fe) : Nat :=
  val f.l0.toNat f.l1.toNat f.l2.toNat f.l3.toNat f.l4.toNat

/-- Uniform upper bound predicate on every limb of `f`. -/
@[expose] public def FeBound (b : Nat) (f : Fe) : Prop :=
  f.l0.toNat < b ∧ f.l1.toNat < b ∧ f.l2.toNat < b ∧ f.l3.toNat < b ∧ f.l4.toNat < b

/-- Weakly reduced field element (`limbs < 2^51 + 2^12`), uniform invariant across field ops. -/
@[expose] public def FeWeak (f : Fe) : Prop := FeBound (2 ^ 51 + 2 ^ 12) f

/-- Loose field element (`limbs < 2^53`), input bound for `feMul`. -/
@[expose] public def FeLoose (f : Fe) : Prop := FeBound (2 ^ 53) f

/-- Single-carry input bound (`limbs < 2^60`). -/
@[expose] public def FeCarryIn (f : Fe) : Prop := FeBound (2 ^ 60) f

/-- Strictly reduced field element (`limbs < 2^51`). -/
@[expose] public def FeReduced (f : Fe) : Prop := FeBound (2 ^ 51) f

/-- Output bound of one `feCarry` pass (`l1 < 2^51 + 2`, all other limbs `< 2^51`). -/
@[expose] public def FeCarryOut (f : Fe) : Prop :=
  f.l0.toNat < 2 ^ 51 ∧ f.l1.toNat < 2 ^ 51 + 2 ∧ f.l2.toNat < 2 ^ 51 ∧
    f.l3.toNat < 2 ^ 51 ∧ f.l4.toNat < 2 ^ 51

/-- Precondition for 5-term split column accumulation `mulCol`. -/
@[expose] public def MulColPre (x0 x1 x2 x3 x4 y0 y1 y2 y3 y4 : Nat) : Prop :=
  x0 < 2 ^ 53 ∧ x1 < 2 ^ 53 ∧ x2 < 2 ^ 53 ∧ x3 < 2 ^ 53 ∧ x4 < 2 ^ 53 ∧
    y0 < 2 ^ 58 ∧ y1 < 2 ^ 58 ∧ y2 < 2 ^ 58 ∧ y3 < 2 ^ 58 ∧ y4 < 2 ^ 58

/-- Postcondition for `mulCol`. -/
@[expose] public def MulColPost (x0 x1 x2 x3 x4 y0 y1 y2 y3 y4 lo hi : Nat) : Prop :=
  lo < 5 * 2 ^ 53 ∧ hi < 5 * 2 ^ 58 ∧
    lo + 2 ^ 53 * hi =
      x0 * y0 + x1 * y1 + x2 * y2 + x3 * y3 + x4 * y4

/-! ## Pure Mathematical & `UInt64` Lemmas -/

public theorem feWeak_of_carryOut {f : Fe} (h : FeCarryOut f) : FeWeak f := by
  dsimp only [FeCarryOut, FeWeak, FeBound] at *; omega

public theorem feWeak_of_reduced {f : Fe} (h : FeReduced f) : FeWeak f := by
  dsimp only [FeReduced, FeWeak, FeBound] at *; omega

public theorem feLoose_of_weak {f : Fe} (h : FeWeak f) : FeLoose f := by
  dsimp only [FeWeak, FeLoose, FeBound] at *; omega

public theorem feCarryIn_of_weak {f : Fe} (h : FeWeak f) : FeCarryIn f := by
  dsimp only [FeWeak, FeCarryIn, FeBound] at *; omega

public theorem feCarryIn_of_loose {f : Fe} (h : FeLoose f) : FeCarryIn f := by
  dsimp only [FeLoose, FeCarryIn, FeBound] at *; omega

public theorem fmul_comm (a b : Nat) : fmul a b = fmul b a := by simp [fmul, Nat.mul_comm]

public theorem mod_mul_left (a b : Nat) : (a % prime * b) % prime = (a * b) % prime := by
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

public theorem mod_mul_right (a b : Nat) : (a * (b % prime)) % prime = (a * b) % prime := by
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

private theorem fneg_eq (a : Nat) :
    fneg a = if a % prime = 0 then 0 else prime - a % prime := by
  have hlt := Nat.mod_lt a (by decide : 0 < prime)
  simp only [fneg, fsub, Nat.zero_mod, Nat.zero_add]
  split
  next h => simp [h]
  next h => exact Nat.mod_eq_of_lt (by omega)

public theorem fneg_fneg (a : Nat) : fneg (fneg a) = a % prime := by
  have hlt := Nat.mod_lt a (by decide : 0 < prime)
  rw [fneg_eq, fneg_eq]
  by_cases ha : a % prime = 0
  · simp [ha]
  · have hpos : prime - a % prime < prime := by omega
    simp [ha, Nat.mod_eq_of_lt hpos, show prime - a % prime ≠ 0 by omega]
    omega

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
        rw [show a * b = (prime * (a / prime) + a % prime) * b by rw [hq],
          Nat.add_mul, Nat.mul_assoc, Nat.add_comm (prime * (a / prime * b)) _, ← Nat.add_assoc,
          hdiv, ← Nat.mul_add]
      rw [eq1, Nat.mul_mod_right]
    have hlt1 := Nat.mod_lt ((prime - a % prime) * b) (by decide : 0 < prime)
    have hlt2 := Nat.mod_lt (a * b) (by decide : 0 < prime)
    by_cases hmb : (a * b) % prime = 0
    · simp only [hmb, ↓reduceIte]
      rw [hmb, Nat.add_zero, Nat.mod_eq_of_lt hlt1] at hsum
      exact hsum
    · simp only [hmb, ↓reduceIte]
      by_cases hsum0 : ((prime - a % prime) * b) % prime + (a * b) % prime < prime
      · rw [Nat.mod_eq_of_lt hsum0] at hsum; omega
      · have : ((prime - a % prime) * b) % prime + (a * b) % prime =
            (((prime - a % prime) * b) % prime + (a * b) % prime - prime) + prime * 1 := by omega
        rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)] at hsum
        omega

public theorem fmul_fneg_right (a b : Nat) : fmul a (fneg b) = fneg (fmul a b) := by
  rw [fmul_comm, fmul_fneg_left, fmul_comm]

public theorem fneg_mul_fneg (a b : Nat) : fmul (fneg a) (fneg b) = fmul a b := by
  rw [fmul_fneg_left, fmul_fneg_right, fneg_fneg]
  exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide : 0 < prime))

public theorem powBits_mod (b e n a : Nat) :
    powBits b e n (a % prime) % prime = powBits b e n a % prime := by
  induction n generalizing a with
  | zero => exact Nat.mod_mod a prime
  | succ n _ => simp only [powBits, fmul, mod_mul_left, mod_mul_right]

public theorem powBits_base_mod (b e n a : Nat) :
    powBits (b % prime) e n a = powBits b e n a := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp only [powBits, fmul, mod_mul_right]; exact ih _

public theorem powBits_lt_prime (b e n a : Nat) :
    powBits b e (n + 1) a < prime := by
  induction n generalizing a with
  | zero =>
    simp only [powBits, fmul]
    split <;> exact Nat.mod_lt _ (by decide : 0 < prime)
  | succ n ih =>
    simp only [powBits]
    exact ih _

public theorem u64_add_lt {a b : UInt64} (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt h

public theorem u64_sub_le {a b : UInt64} (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat := by
  have ha := a.toNat_lt; have hb := b.toNat_lt
  rw [UInt64.toNat_sub, show 2 ^ 64 - b.toNat + a.toNat = (a.toNat - b.toNat) + 2 ^ 64 by omega,
    Nat.add_mod_right]
  exact Nat.mod_eq_of_lt (by omega)

public theorem u64_mul_lt {a b : UInt64} (h : a.toNat * b.toNat < 2 ^ 64) :
    (a * b).toNat = a.toNat * b.toNat := by
  rw [UInt64.toNat_mul]; exact Nat.mod_eq_of_lt h

public theorem u64_xor_cancel (x y : UInt64) : x ^^^ (x ^^^ y) = y := by
  rw [← UInt64.xor_assoc, UInt64.xor_self, UInt64.zero_xor]

public theorem ct_xor_select (c : UInt64) (hc : c = 0 ∨ c = 1) (a b : UInt64) :
    ((0 - c) &&& (a ^^^ b)) ^^^ a = if c = 0 then a else b := by
  rcases hc with rfl | rfl <;> apply UInt64.eq_of_toBitVec_eq <;>
    simp [BitVec.xor_comm, ← BitVec.xor_assoc]

public theorem u64_toNat_not (a : UInt64) : (~~~a).toNat = 2 ^ 64 - 1 - a.toNat := by
  have hx := a.toNat_lt
  change (~~~a.toBitVec).toNat = 2 ^ 64 - 1 - a.toNat
  rw [BitVec.toNat_not, UInt64.toNat_toBitVec]

public theorem ct_isZero64 (d : UInt64) :
    ((~~~d &&& (d - 1)) >>> 63) = if d = 0 then 1 else 0 := by
  by_cases h0 : d = 0
  · subst h0; decide
  · have hdpos : 0 < d.toNat := Nat.pos_of_ne_zero fun hz => h0 (UInt64.toNat_inj.mp hz)
    have hlt := d.toNat_lt
    have h1 : (1 : UInt64).toNat = 1 := rfl
    have hbound : (~~~d &&& (d - 1)).toNat < 2 ^ 63 := by
      rw [UInt64.toNat_and]
      by_cases hhi : 2 ^ 63 ≤ d.toNat
      · calc (~~~d).toNat &&& (d - 1).toNat
            ≤ (~~~d).toNat := Nat.and_le_left
          _ = 2 ^ 64 - 1 - d.toNat := u64_toNat_not d
          _ < 2 ^ 63 := by omega
      · calc (~~~d).toNat &&& (d - 1).toNat
            ≤ (d - 1).toNat := Nat.and_le_right
          _ = d.toNat - 1 := by rw [u64_sub_le (by rw [h1]; omega), h1]
          _ < 2 ^ 63 := by omega
    simp only [h0, ↓reduceIte]; apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_shiftRight, show (63 : UInt64).toNat % 64 = 63 by decide,
      Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_lt hbound

public theorem u64_or_eq_zero (a b : UInt64) : (a ||| b) = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    have hnat : (a ||| b).toNat = 0 := by rw [h]; rfl
    rw [UInt64.toNat_or, Nat.or_eq_zero_iff] at hnat
    exact ⟨UInt64.toNat_inj.mp hnat.1, UInt64.toNat_inj.mp hnat.2⟩
  · rintro ⟨rfl, rfl⟩; rfl

private theorem u64_and_mask51 (x : UInt64) : (x &&& limbMask).toNat = x.toNat % 2 ^ 51 := by
  rw [UInt64.toNat_and, show limbMask.toNat = 2 ^ 51 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]

private theorem u64_and_mask53 (x : UInt64) :
    (x &&& (0x1fffffffffffff : UInt64)).toNat = x.toNat % 2 ^ 53 := by
  rw [UInt64.toNat_and, show (0x1fffffffffffff : UInt64).toNat = 2 ^ 53 - 1 by decide,
    Nat.and_two_pow_sub_one_eq_mod]

private theorem u64_shr51 (x : UInt64) : (x >>> limbBits).toNat = x.toNat / 2 ^ 51 := by
  rw [UInt64.toNat_shiftRight, show limbBits.toNat % 64 = 51 by decide, Nat.shiftRight_eq_div_pow]

private theorem u64_shl11 {x : UInt64} (h : x.toNat < 2 ^ 53) :
    (x <<< splitShift).toNat = x.toNat * 2 ^ 11 := by
  rw [UInt64.toNat_shiftLeft, show splitShift.toNat % 64 = 11 by decide, Nat.shiftLeft_eq]
  exact Nat.mod_eq_of_lt (by omega)

private theorem u64_ofNat_toNat {n : Nat} (hn : n < 2 ^ 64) : (UInt64.ofNat n).toNat = n :=
  UInt64.toNat_ofNat_of_lt' (Nat.lt_of_lt_of_eq hn (by decide))

public theorem val4_bit (e : Vector UInt64 4) {k : Nat} (hk : k < 256) :
    ((e[k / 64] >>> UInt64.ofNat (k % 64)) &&& 1).toNat = (val4 e / 2 ^ k) % 2 := by
  have hr : k % 64 < 64 := Nat.mod_lt k (by decide)
  have hand : ∀ w : UInt64, (w &&& (1 : UInt64)).toNat = w.toNat % 2 := fun w => by
    rw [UInt64.toNat_and, show (1 : UInt64).toNat = 2 ^ 1 - 1 by decide]
    exact Nat.and_two_pow_sub_one_eq_mod w.toNat 1
  have hsh : ∀ w : UInt64, (w >>> UInt64.ofNat (k % 64)).toNat = w.toNat / 2 ^ (k % 64) := fun w => by
    rw [UInt64.toNat_shiftRight, u64_ofNat_toNat (by omega), Nat.mod_eq_of_lt hr]
    exact Nat.shiftRight_eq_div_pow w.toNat (k % 64)
  rw [hand, hsh]
  dsimp only [val4]
  have he0 := e[0].toNat_lt; have he1 := e[1].toNat_lt; have he2 := e[2].toNat_lt; have he3 := e[3].toNat_lt
  have hdiv : ∀ n q r : Nat, n / 2 ^ (q + r) = (n / 2 ^ q) / 2 ^ r := fun n q r => by
    rw [Nat.pow_add, Nat.div_div_eq_div_mul]
  have hp : 2 ^ 64 = 2 ^ (k % 64) * (2 * 2 ^ (63 - k % 64)) := by
    rw [← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega
  rcases Nat.lt_trichotomy (k / 64) 1 with hq0 | hq1 | hq23
  · have hq : k / 64 = 0 := by omega
    have hke : k = k % 64 := by omega
    have hget : e[k / 64] = e[0] := by congr 1
    rw [hget]; conv => rhs; rw [hke]
    rw [show e[0].toNat + 2 ^ 64 * e[1].toNat + 2 ^ 128 * e[2].toNat + 2 ^ 192 * e[3].toNat =
      e[0].toNat + 2 ^ 64 * (e[1].toNat + 2 ^ 64 * e[2].toNat + 2 ^ 128 * e[3].toNat) by omega,
      hp, Nat.mul_assoc, Nat.add_mul_div_left _ _ (Nat.two_pow_pos (k % 64)),
      Nat.mul_assoc 2, Nat.add_mul_mod_self_left]
  · have hke : k = 64 + k % 64 := by omega
    have hget : e[k / 64] = e[1] := by congr 1
    rw [hget]; conv => rhs; rw [hke]
    rw [hdiv,
      show (e[0].toNat + 2 ^ 64 * e[1].toNat + 2 ^ 128 * e[2].toNat + 2 ^ 192 * e[3].toNat) / 2 ^ 64 =
        e[1].toNat + 2 ^ 64 * (e[2].toNat + 2 ^ 64 * e[3].toNat) by omega,
      hp, Nat.mul_assoc, Nat.add_mul_div_left _ _ (Nat.two_pow_pos (k % 64)),
      Nat.mul_assoc 2, Nat.add_mul_mod_self_left]
  · by_cases hq2 : k / 64 = 2
    · have hke : k = 128 + k % 64 := by omega
      have hget : e[k / 64] = e[2] := by congr 1
      rw [hget]; conv => rhs; rw [hke]
      rw [hdiv,
        show (e[0].toNat + 2 ^ 64 * e[1].toNat + 2 ^ 128 * e[2].toNat + 2 ^ 192 * e[3].toNat) / 2 ^ 128 =
          e[2].toNat + 2 ^ 64 * e[3].toNat by omega,
        hp, Nat.mul_assoc, Nat.add_mul_div_left _ _ (Nat.two_pow_pos (k % 64)),
        Nat.mul_assoc 2, Nat.add_mul_mod_self_left]
    · have hq3 : k / 64 = 3 := by omega
      have hke : k = 192 + k % 64 := by omega
      have hget : e[k / 64] = e[3] := by congr 1
      rw [hget]; conv => rhs; rw [hke]
      rw [hdiv,
        show (e[0].toNat + 2 ^ 64 * e[1].toNat + 2 ^ 128 * e[2].toNat + 2 ^ 192 * e[3].toNat) / 2 ^ 192 =
          e[3].toNat by omega]

public theorem leNum_append (xs ys : List UInt8) :
    leNum (xs ++ ys) = leNum xs + 256 ^ xs.length * leNum ys := by
  induction xs with
  | nil => simp [leNum]
  | cons x xs ih =>
    simp only [leNum, List.foldr_cons, List.cons_append, List.length_cons] at ih ⊢
    rw [ih, Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm 256 (256 ^ xs.length), ← Nat.pow_succ, Nat.add_assoc]

private theorem list_take_succ {α : Type} (xs : List α) {i : Nat} (hi : i < xs.length) :
    xs.take (i + 1) = xs.take i ++ [xs[i]] := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => simp
    | succ i => simp only [List.take_succ_cons, List.cons_append, ih (by simp at hi; omega), List.getElem_cons_succ]

public theorem leNum_take_succ (bs : List UInt8) {i : Nat} (hi : i < bs.length) :
    leNum (bs.take (i + 1)) = leNum (bs.take i) + 256 ^ i * bs[i].toNat := by
  rw [list_take_succ bs hi, leNum_append, List.length_take, Nat.min_eq_left (Nat.le_of_lt hi)]
  simp [leNum]

public theorem leBytes_length (n v : Nat) : (leBytes n v).length = n := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => simp [leBytes, ih]

public theorem leBytes_getElem (n v i : Nat) (hi : i < n) :
    (leBytes n v)[i]'(by rw [leBytes_length]; exact hi) = UInt8.ofNat ((v / 256 ^ i) % 256) := by
  induction n generalizing v i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [leBytes]
    | succ i =>
      simp only [leBytes, List.getElem_cons_succ, ih (v / 256) i (by omega),
        Nat.div_div_eq_div_mul, ← Nat.pow_succ']

private theorem mul53_split (x y : UInt64) (hx : x.toNat < 2 ^ 53) (hy : y.toNat < 2 ^ 58) :
    ((x * y) &&& (0x1fffffffffffff : UInt64)).toNat < 2 ^ 53 ∧
    (mulHi (x <<< splitShift) y).toNat < 2 ^ 58 ∧
    ((x * y) &&& (0x1fffffffffffff : UInt64)).toNat + 2 ^ 53 * (mulHi (x <<< splitShift) y).toNat =
      x.toNat * y.toNat := by
  have hlo : ((x * y) &&& (0x1fffffffffffff : UInt64)).toNat = (x.toNat * y.toNat) % 2 ^ 53 := by
    rw [u64_and_mask53, UInt64.toNat_mul]
    exact Nat.mod_mod_of_dvd _ (by decide : 2 ^ 53 ∣ 2 ^ 64)
  have hhi : (mulHi (x <<< splitShift) y).toNat = (x.toNat * y.toNat) / 2 ^ 53 := by
    rw [toNat_mulHi, u64_shl11 hx,
      show x.toNat * 2 ^ 11 * y.toNat = (x.toNat * y.toNat) * 2 ^ 11 by rw [Nat.mul_right_comm],
      show (2 ^ 64 : Nat) = 2 ^ 53 * 2 ^ 11 by decide,
      Nat.mul_div_mul_right _ _ (by decide)]
  have hmul : x.toNat * y.toNat < 2 ^ 53 * 2 ^ 58 := Nat.mul_lt_mul_of_lt_of_lt hx hy
  rw [hlo, hhi]
  exact ⟨Nat.mod_lt _ (by decide), Nat.div_lt_of_lt_mul hmul,
    by rw [Nat.add_comm]; exact Nat.div_add_mod _ _⟩

private theorem feCarry_math (l0 l1 l2 l3 l4 : Nat) :
    let c0 := l0 / 2 ^ 51; let r0 := l0 % 2 ^ 51
    let t1 := l1 + c0; let c1 := t1 / 2 ^ 51; let r1 := t1 % 2 ^ 51
    let t2 := l2 + c1; let c2 := t2 / 2 ^ 51; let r2 := t2 % 2 ^ 51
    let t3 := l3 + c2; let c3 := t3 / 2 ^ 51; let r3 := t3 % 2 ^ 51
    let t4 := l4 + c3; let c4 := t4 / 2 ^ 51; let r4 := t4 % 2 ^ 51
    let t0' := r0 + 19 * c4; let c0' := t0' / 2 ^ 51; let r0' := t0' % 2 ^ 51
    let r1' := r1 + c0'
    val r0' r1' r2 r3 r4 + prime * c4 = val l0 l1 l2 l3 l4 := by
  dsimp only [val, prime]
  have e0 := Nat.div_add_mod l0 (2 ^ 51)
  have e1 := Nat.div_add_mod (l1 + l0 / 2 ^ 51) (2 ^ 51)
  have e2 := Nat.div_add_mod (l2 + (l1 + l0 / 2 ^ 51) / 2 ^ 51) (2 ^ 51)
  have e3 := Nat.div_add_mod (l3 + (l2 + (l1 + l0 / 2 ^ 51) / 2 ^ 51) / 2 ^ 51) (2 ^ 51)
  have e4 := Nat.div_add_mod (l4 + (l3 + (l2 + (l1 + l0 / 2 ^ 51) / 2 ^ 51) / 2 ^ 51) / 2 ^ 51) (2 ^ 51)
  have e5 := Nat.div_add_mod (l0 % 2 ^ 51 + 19 * ((l4 + (l3 + (l2 + (l1 + l0 / 2 ^ 51) / 2 ^ 51) / 2 ^ 51) / 2 ^ 51) / 2 ^ 51)) (2 ^ 51)
  omega

private theorem feMulCarry_math (lo0 hi0 lo1 hi1 lo2 hi2 lo3 hi3 lo4 hi4 : Nat) :
    let t0 := lo0; let r0 := t0 % 2 ^ 51; let c0 := 4 * hi0 + t0 / 2 ^ 51
    let t1 := lo1 + c0; let r1 := t1 % 2 ^ 51; let c1 := 4 * hi1 + t1 / 2 ^ 51
    let t2 := lo2 + c1; let r2 := t2 % 2 ^ 51; let c2 := 4 * hi2 + t2 / 2 ^ 51
    let t3 := lo3 + c2; let r3 := t3 % 2 ^ 51; let c3 := 4 * hi3 + t3 / 2 ^ 51
    let t4 := lo4 + c3; let r4 := t4 % 2 ^ 51; let c4 := 4 * hi4 + t4 / 2 ^ 51
    let t0' := r0 + 19 * c4; let r0' := t0' % 2 ^ 51; let r1' := r1 + t0' / 2 ^ 51
    val r0' r1' r2 r3 r4 + prime * c4 =
      val (lo0 + 2 ^ 53 * hi0) (lo1 + 2 ^ 53 * hi1) (lo2 + 2 ^ 53 * hi2)
        (lo3 + 2 ^ 53 * hi3) (lo4 + 2 ^ 53 * hi4) := by
  dsimp only [val, prime]
  have e0 := Nat.div_add_mod lo0 (2 ^ 51)
  have e1 := Nat.div_add_mod (lo1 + (4 * hi0 + lo0 / 2 ^ 51)) (2 ^ 51)
  have e2 := Nat.div_add_mod (lo2 + (4 * hi1 + (lo1 + (4 * hi0 + lo0 / 2 ^ 51)) / 2 ^ 51)) (2 ^ 51)
  have e3 := Nat.div_add_mod (lo3 + (4 * hi2 + (lo2 + (4 * hi1 + (lo1 + (4 * hi0 + lo0 / 2 ^ 51)) / 2 ^ 51)) / 2 ^ 51)) (2 ^ 51)
  have e4 := Nat.div_add_mod (lo4 + (4 * hi3 + (lo3 + (4 * hi2 + (lo2 + (4 * hi1 + (lo1 + (4 * hi0 + lo0 / 2 ^ 51)) / 2 ^ 51)) / 2 ^ 51)) / 2 ^ 51)) (2 ^ 51)
  have e5 := Nat.div_add_mod (lo0 % 2 ^ 51 + 19 * (4 * hi4 + (lo4 + (4 * hi3 + (lo3 + (4 * hi2 + (lo2 + (4 * hi1 + (lo1 + (4 * hi0 + lo0 / 2 ^ 51)) / 2 ^ 51)) / 2 ^ 51)) / 2 ^ 51)) / 2 ^ 51)) (2 ^ 51)
  omega

private theorem feMulCols_math (a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : Nat) :
    let c0 := a0 * b0 + a1 * (19 * b4) + a2 * (19 * b3) + a3 * (19 * b2) + a4 * (19 * b1)
    let c1 := a0 * b1 + a1 * b0 + a2 * (19 * b4) + a3 * (19 * b3) + a4 * (19 * b2)
    let c2 := a0 * b2 + a1 * b1 + a2 * b0 + a3 * (19 * b4) + a4 * (19 * b3)
    let c3 := a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0 + a4 * (19 * b4)
    let c4 := a0 * b4 + a1 * b3 + a2 * b2 + a3 * b1 + a4 * b0
    let ov := (a1 * b4 + a2 * b3 + a3 * b2 + a4 * b1) +
      2 ^ 51 * (a2 * b4 + a3 * b3 + a4 * b2) +
      2 ^ 102 * (a3 * b4 + a4 * b3) + 2 ^ 153 * (a4 * b4)
    val c0 c1 c2 c3 c4 + prime * ov = val a0 a1 a2 a3 a4 * val b0 b1 b2 b3 b4 := by
  dsimp only [val]
  have h19p : prime + 19 = 2 ^ 255 := by decide
  have p51_204 : 2 ^ 51 * 2 ^ 204 = 2 ^ 255 := by decide
  have p102_153 : 2 ^ 102 * 2 ^ 153 = 2 ^ 255 := by decide
  have p102_204 : 2 ^ 102 * 2 ^ 204 = 2 ^ 51 * 2 ^ 255 := by decide
  have p153_153 : 2 ^ 153 * 2 ^ 153 = 2 ^ 51 * 2 ^ 255 := by decide
  have p153_204 : 2 ^ 153 * 2 ^ 204 = 2 ^ 102 * 2 ^ 255 := by decide
  have p204_204 : 2 ^ 204 * 2 ^ 204 = 2 ^ 153 * 2 ^ 255 := by decide
  have p51_51 : 2 ^ 51 * 2 ^ 51 = 2 ^ 102 := by decide
  have p51_102 : 2 ^ 51 * 2 ^ 102 = 2 ^ 153 := by decide
  have p51_153 : 2 ^ 51 * 2 ^ 153 = 2 ^ 204 := by decide
  have p102_102 : 2 ^ 102 * 2 ^ 102 = 2 ^ 204 := by decide
  have hlow : ∀ (p00 p01 p10 p02 p11 p20 p03 p12 p21 p30 p04 p13 p22 p31 p40
      p14 p23 p32 p41 p24 p33 p42 p34 p43 p44 : Nat),
      (p00 + 19 * p14 + 19 * p23 + 19 * p32 + 19 * p41) +
        2 ^ 51 * (p01 + p10 + 19 * p24 + 19 * p33 + 19 * p42) +
        2 ^ 102 * (p02 + p11 + p20 + 19 * p34 + 19 * p43) +
        2 ^ 153 * (p03 + p12 + p21 + p30 + 19 * p44) +
        2 ^ 204 * (p04 + p13 + p22 + p31 + p40) +
        prime * ((p14 + p23 + p32 + p41) + 2 ^ 51 * (p24 + p33 + p42) +
          2 ^ 102 * (p34 + p43) + 2 ^ 153 * p44) =
      (p00 + 2 ^ 51 * p01 + 2 ^ 102 * p02 + 2 ^ 153 * p03 + 2 ^ 204 * p04) +
        2 ^ 51 * (p10 + 2 ^ 51 * p11 + 2 ^ 102 * p12 + 2 ^ 153 * p13 + 2 ^ 204 * p14) +
        2 ^ 102 * (p20 + 2 ^ 51 * p21 + 2 ^ 102 * p22 + 2 ^ 153 * p23 + 2 ^ 204 * p24) +
        2 ^ 153 * (p30 + 2 ^ 51 * p31 + 2 ^ 102 * p32 + 2 ^ 153 * p33 + 2 ^ 204 * p34) +
        2 ^ 204 * (p40 + 2 ^ 51 * p41 + 2 ^ 102 * p42 + 2 ^ 153 * p43 + 2 ^ 204 * p44) := by
    intro p00 p01 p10 p02 p11 p20 p03 p12 p21 p30 p04 p13 p22 p31 p40
      p14 p23 p32 p41 p24 p33 p42 p34 p43 p44
    dsimp only [prime] at *; omega
  have hex := hlow (a0 * b0) (a0 * b1) (a1 * b0) (a0 * b2) (a1 * b1) (a2 * b0)
    (a0 * b3) (a1 * b2) (a2 * b1) (a3 * b0) (a0 * b4) (a1 * b3) (a2 * b2) (a3 * b1) (a4 * b0)
    (a1 * b4) (a2 * b3) (a3 * b2) (a4 * b1) (a2 * b4) (a3 * b3) (a4 * b2) (a3 * b4) (a4 * b3) (a4 * b4)
  simp only [Nat.add_mul, Nat.mul_assoc] at hex ⊢
  simp only [Nat.mul_add] at hex ⊢
  simp only [Nat.mul_left_comm a0, Nat.mul_left_comm a1, Nat.mul_left_comm a2,
    Nat.mul_left_comm a3, Nat.mul_left_comm a4]
  exact hex

private theorem feCanon_q_math (c0 c1 c2 c3 c4 : Nat)
    (h0 : c0 < 2 ^ 51) (h1 : c1 < 2 ^ 51) (h2 : c2 < 2 ^ 51) (h3 : c3 < 2 ^ 51) (h4 : c4 < 2 ^ 51) :
    let q0 := (c0 + 19) / 2 ^ 51
    let q1 := (c1 + q0) / 2 ^ 51
    let q2 := (c2 + q1) / 2 ^ 51
    let q3 := (c3 + q2) / 2 ^ 51
    let q := (c4 + q3) / 2 ^ 51
    (q = 0 ↔ val c0 c1 c2 c3 c4 < prime) ∧ (q = 0 ∨ q = 1) := by
  dsimp only [val, prime]
  let q0 := (c0 + 19) / 2 ^ 51; let q1 := (c1 + q0) / 2 ^ 51
  let q2 := (c2 + q1) / 2 ^ 51; let q3 := (c3 + q2) / 2 ^ 51
  let q := (c4 + q3) / 2 ^ 51
  have e0 := Nat.div_add_mod (c0 + 19) (2 ^ 51)
  have e1 := Nat.div_add_mod (c1 + q0) (2 ^ 51)
  have e2 := Nat.div_add_mod (c2 + q1) (2 ^ 51)
  have e3 := Nat.div_add_mod (c3 + q2) (2 ^ 51)
  have e4 := Nat.div_add_mod (c4 + q3) (2 ^ 51)
  have hqsum : c0 + 19 + 2 ^ 51 * c1 + 2 ^ 102 * c2 + 2 ^ 153 * c3 + 2 ^ 204 * c4 =
      (c0 + 19) % 2 ^ 51 + 2 ^ 51 * ((c1 + q0) % 2 ^ 51) + 2 ^ 102 * ((c2 + q1) % 2 ^ 51) +
      2 ^ 153 * ((c3 + q2) % 2 ^ 51) + 2 ^ 204 * ((c4 + q3) % 2 ^ 51) + 2 ^ 255 * q := by
    change _ = _ + 2 ^ 255 * ((c4 + q3) / 2 ^ 51); omega
  have hremlt : (c0 + 19) % 2 ^ 51 + 2 ^ 51 * ((c1 + q0) % 2 ^ 51) +
      2 ^ 102 * ((c2 + q1) % 2 ^ 51) + 2 ^ 153 * ((c3 + q2) % 2 ^ 51) +
      2 ^ 204 * ((c4 + q3) % 2 ^ 51) < 2 ^ 255 := by omega
  have hlt255 : c0 + 2 ^ 51 * c1 + 2 ^ 102 * c2 + 2 ^ 153 * c3 + 2 ^ 204 * c4 < 2 ^ 255 := by omega
  change (q = 0 ↔ _) ∧ (q = 0 ∨ q = 1)
  constructor
  · constructor <;> intro h <;> omega
  · by_cases hp : c0 + 2 ^ 51 * c1 + 2 ^ 102 * c2 + 2 ^ 153 * c3 + 2 ^ 204 * c4 < 2 ^ 255 - 19
    · left; omega
    · right; omega

private theorem feCanon_math (c0 c1 c2 c3 c4 : Nat)
    (h0 : c0 < 2 ^ 51) (h1 : c1 < 2 ^ 51) (h2 : c2 < 2 ^ 51) (h3 : c3 < 2 ^ 51) (h4 : c4 < 2 ^ 51) :
    let q0 := (c0 + 19) / 2 ^ 51
    let q1 := (c1 + q0) / 2 ^ 51
    let q2 := (c2 + q1) / 2 ^ 51
    let q3 := (c3 + q2) / 2 ^ 51
    let q := (c4 + q3) / 2 ^ 51
    let t0 := c0 + 19 * q; let r0 := t0 % 2 ^ 51; let k0 := t0 / 2 ^ 51
    let t1 := c1 + k0; let r1 := t1 % 2 ^ 51; let k1 := t1 / 2 ^ 51
    let t2 := c2 + k1; let r2 := t2 % 2 ^ 51; let k2 := t2 / 2 ^ 51
    let t3 := c3 + k2; let r3 := t3 % 2 ^ 51; let k3 := t3 / 2 ^ 51
    let r4 := (c4 + k3) % 2 ^ 51
    val r0 r1 r2 r3 r4 < prime ∧ val r0 r1 r2 r3 r4 = val c0 c1 c2 c3 c4 % prime := by
  dsimp only [val, prime]
  let q0 := (c0 + 19) / 2 ^ 51; let q1 := (c1 + q0) / 2 ^ 51
  let q2 := (c2 + q1) / 2 ^ 51; let q3 := (c3 + q2) / 2 ^ 51
  let q := (c4 + q3) / 2 ^ 51
  have e0 := Nat.div_add_mod (c0 + 19) (2 ^ 51)
  have e1 := Nat.div_add_mod (c1 + q0) (2 ^ 51)
  have e2 := Nat.div_add_mod (c2 + q1) (2 ^ 51)
  have e3 := Nat.div_add_mod (c3 + q2) (2 ^ 51)
  have e4 := Nat.div_add_mod (c4 + q3) (2 ^ 51)
  have hlt255 : c0 + 2 ^ 51 * c1 + 2 ^ 102 * c2 + 2 ^ 153 * c3 + 2 ^ 204 * c4 < 2 ^ 255 := by omega
  have hqsum : c0 + 19 + 2 ^ 51 * c1 + 2 ^ 102 * c2 + 2 ^ 153 * c3 + 2 ^ 204 * c4 =
      (c0 + 19) % 2 ^ 51 + 2 ^ 51 * ((c1 + q0) % 2 ^ 51) + 2 ^ 102 * ((c2 + q1) % 2 ^ 51) +
      2 ^ 153 * ((c3 + q2) % 2 ^ 51) + 2 ^ 204 * ((c4 + q3) % 2 ^ 51) + 2 ^ 255 * q := by
    change _ = _ + 2 ^ 255 * ((c4 + q3) / 2 ^ 51); omega
  have hremlt : (c0 + 19) % 2 ^ 51 + 2 ^ 51 * ((c1 + q0) % 2 ^ 51) +
      2 ^ 102 * ((c2 + q1) % 2 ^ 51) + 2 ^ 153 * ((c3 + q2) % 2 ^ 51) +
      2 ^ 204 * ((c4 + q3) % 2 ^ 51) < 2 ^ 255 := by omega
  by_cases hp : c0 + 2 ^ 51 * c1 + 2 ^ 102 * c2 + 2 ^ 153 * c3 + 2 ^ 204 * c4 < 2 ^ 255 - 19
  · have hq0 : q = 0 := by omega
    have hr0 : (c0 + 19 * q) / 2 ^ 51 = 0 := by rw [hq0]; omega
    have hr0m : (c0 + 19 * q) % 2 ^ 51 = c0 := by rw [hq0]; simpa using Nat.mod_eq_of_lt h0
    have hr1 : (c1 + (c0 + 19 * q) / 2 ^ 51) / 2 ^ 51 = 0 := by rw [hr0]; omega
    have hr1m : (c1 + (c0 + 19 * q) / 2 ^ 51) % 2 ^ 51 = c1 := by rw [hr0]; simpa using Nat.mod_eq_of_lt h1
    have hr2 : (c2 + (c1 + (c0 + 19 * q) / 2 ^ 51) / 2 ^ 51) / 2 ^ 51 = 0 := by rw [hr1]; omega
    have hr2m : (c2 + (c1 + (c0 + 19 * q) / 2 ^ 51) / 2 ^ 51) % 2 ^ 51 = c2 := by rw [hr1]; simpa using Nat.mod_eq_of_lt h2
    have hr3 : (c3 + (c2 + (c1 + (c0 + 19 * q) / 2 ^ 51) / 2 ^ 51) / 2 ^ 51) / 2 ^ 51 = 0 := by rw [hr2]; omega
    have hr3m : (c3 + (c2 + (c1 + (c0 + 19 * q) / 2 ^ 51) / 2 ^ 51) / 2 ^ 51) % 2 ^ 51 = c3 := by rw [hr2]; simpa using Nat.mod_eq_of_lt h3
    have hr4m : (c4 + (c3 + (c2 + (c1 + (c0 + 19 * q) / 2 ^ 51) / 2 ^ 51) / 2 ^ 51) / 2 ^ 51) % 2 ^ 51 = c4 := by rw [hr3]; simpa using Nat.mod_eq_of_lt h4
    change val _ _ _ _ _ < 2 ^ 255 - 19 ∧ val _ _ _ _ _ = _
    dsimp only [val]
    rw [hr0m, hr1m, hr2m, hr3m, hr4m, Nat.mod_eq_of_lt hp]
    exact ⟨hp, rfl⟩
  · have hge : 2 ^ 255 - 19 ≤ c0 + 2 ^ 51 * c1 + 2 ^ 102 * c2 + 2 ^ 153 * c3 + 2 ^ 204 * c4 := by omega
    have hmod : (c0 + 2 ^ 51 * c1 + 2 ^ 102 * c2 + 2 ^ 153 * c3 + 2 ^ 204 * c4) % (2 ^ 255 - 19) =
        c0 + 2 ^ 51 * c1 + 2 ^ 102 * c2 + 2 ^ 153 * c3 + 2 ^ 204 * c4 - (2 ^ 255 - 19) := by
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
    have hq1 : q = 1 := by omega
    let t0 := c0 + 19 * q; let k0 := t0 / 2 ^ 51
    let t1 := c1 + k0; let k1 := t1 / 2 ^ 51
    let t2 := c2 + k1; let k2 := t2 / 2 ^ 51
    let t3 := c3 + k2; let k3 := t3 / 2 ^ 51
    let t4 := c4 + k3; let k4 := t4 / 2 ^ 51
    have f0 := Nat.div_add_mod t0 (2 ^ 51)
    have f1 := Nat.div_add_mod t1 (2 ^ 51)
    have f2 := Nat.div_add_mod t2 (2 ^ 51)
    have f3 := Nat.div_add_mod t3 (2 ^ 51)
    have f4 := Nat.div_add_mod t4 (2 ^ 51)
    have hfsum : c0 + 19 + 2 ^ 51 * c1 + 2 ^ 102 * c2 + 2 ^ 153 * c3 + 2 ^ 204 * c4 =
        t0 % 2 ^ 51 + 2 ^ 51 * (t1 % 2 ^ 51) + 2 ^ 102 * (t2 % 2 ^ 51) +
        2 ^ 153 * (t3 % 2 ^ 51) + 2 ^ 204 * (t4 % 2 ^ 51) + 2 ^ 255 * k4 := by
      have : t0 = c0 + 19 := by dsimp only [t0]; rw [hq1, Nat.mul_one]
      omega
    have hk4 : k4 = 1 := by
      have : t0 % 2 ^ 51 + 2 ^ 51 * (t1 % 2 ^ 51) + 2 ^ 102 * (t2 % 2 ^ 51) +
          2 ^ 153 * (t3 % 2 ^ 51) + 2 ^ 204 * (t4 % 2 ^ 51) < 2 ^ 255 := by omega
      omega
    omega

private theorem feCarry_post_eq (a : Fe) (hcin : FeCarryIn a) :
    let r : Fe :=
      { l0 := (a.l0 &&& limbMask) +
          wrapFactor * (a.l4 + (a.l3 + (a.l2 + (a.l1 + a.l0 >>> limbBits) >>> limbBits) >>> limbBits) >>> limbBits) >>> limbBits &&&
          limbMask,
        l1 := (a.l1 + a.l0 >>> limbBits &&& limbMask) +
          ((a.l0 &&& limbMask) +
            wrapFactor * (a.l4 + (a.l3 + (a.l2 + (a.l1 + a.l0 >>> limbBits) >>> limbBits) >>> limbBits) >>> limbBits) >>> limbBits) >>>
          limbBits,
        l2 := a.l2 + (a.l1 + a.l0 >>> limbBits) >>> limbBits &&& limbMask,
        l3 := a.l3 + (a.l2 + (a.l1 + a.l0 >>> limbBits) >>> limbBits) >>> limbBits &&& limbMask,
        l4 := a.l4 + (a.l3 + (a.l2 + (a.l1 + a.l0 >>> limbBits) >>> limbBits) >>> limbBits) >>> limbBits &&&
          limbMask }
    FeCarryOut r ∧ FeWeak r ∧ feVal r % prime = feVal a % prime ∧ (FeCarryOut a → FeReduced r) := by
  dsimp only [FeCarryIn, FeBound] at hcin
  rcases hcin with ⟨h0, h1, h2, h3, h4⟩
  let c0 := a.l0 >>> limbBits; let r0 := a.l0 &&& limbMask
  let t1 := a.l1 + c0; let c1 := t1 >>> limbBits; let r1 := t1 &&& limbMask
  let t2 := a.l2 + c1; let c2 := t2 >>> limbBits; let r2 := t2 &&& limbMask
  let t3 := a.l3 + c2; let c3 := t3 >>> limbBits; let r3 := t3 &&& limbMask
  let t4 := a.l4 + c3; let c4 := t4 >>> limbBits; let r4 := t4 &&& limbMask
  let w4 := wrapFactor * c4; let t0' := r0 + w4; let c0' := t0' >>> limbBits
  let r0' := t0' &&& limbMask; let r1' := r1 + c0'
  change FeCarryOut ⟨r0', r1', r2, r3, r4⟩ ∧ FeWeak ⟨r0', r1', r2, r3, r4⟩ ∧
    feVal ⟨r0', r1', r2, r3, r4⟩ % prime = feVal a % prime ∧
    (FeCarryOut a → FeReduced ⟨r0', r1', r2, r3, r4⟩)
  have hc0 : c0.toNat = a.l0.toNat / 2 ^ 51 := u64_shr51 a.l0
  have hr0 : r0.toNat = a.l0.toNat % 2 ^ 51 := u64_and_mask51 a.l0
  have ht1 : t1.toNat = a.l1.toNat + c0.toNat := u64_add_lt (by omega)
  have hc1 : c1.toNat = t1.toNat / 2 ^ 51 := u64_shr51 t1
  have hr1 : r1.toNat = t1.toNat % 2 ^ 51 := u64_and_mask51 t1
  have ht2 : t2.toNat = a.l2.toNat + c1.toNat := u64_add_lt (by omega)
  have hc2 : c2.toNat = t2.toNat / 2 ^ 51 := u64_shr51 t2
  have hr2 : r2.toNat = t2.toNat % 2 ^ 51 := u64_and_mask51 t2
  have ht3 : t3.toNat = a.l3.toNat + c2.toNat := u64_add_lt (by omega)
  have hc3 : c3.toNat = t3.toNat / 2 ^ 51 := u64_shr51 t3
  have hr3 : r3.toNat = t3.toNat % 2 ^ 51 := u64_and_mask51 t3
  have ht4 : t4.toNat = a.l4.toNat + c3.toNat := u64_add_lt (by omega)
  have hc4 : c4.toNat = t4.toNat / 2 ^ 51 := u64_shr51 t4
  have hr4 : r4.toNat = t4.toNat % 2 ^ 51 := u64_and_mask51 t4
  have h19 : (wrapFactor : UInt64).toNat = 19 := rfl
  have hw4 : w4.toNat = 19 * c4.toNat := by rw [u64_mul_lt (by rw [h19]; omega), h19]
  have ht0' : t0'.toNat = r0.toNat + 19 * c4.toNat := by rw [u64_add_lt (by omega), hw4]
  have hc0' : c0'.toNat = t0'.toNat / 2 ^ 51 := u64_shr51 t0'
  have hr0' : r0'.toNat = t0'.toNat % 2 ^ 51 := u64_and_mask51 t0'
  have hr1' : r1'.toNat = r1.toNat + c0'.toNat := u64_add_lt (by omega)
  have hco : FeCarryOut ⟨r0', r1', r2, r3, r4⟩ := by
    dsimp only [FeCarryOut]; exact ⟨by omega, by omega, by omega, by omega, by omega⟩
  refine ⟨hco, feWeak_of_carryOut hco, ?_, ?_⟩
  · have hm := feCarry_math a.l0.toNat a.l1.toNat a.l2.toNat a.l3.toNat a.l4.toNat
    dsimp only [feVal]
    simp only [hr0', hr1', hr2, hr3, hr4, hc0', ht0', hr0, hr1, ht4, ht3, ht2, ht1,
      hc4, hc3, hc2, hc1, hc0]
    rw [← hm, Nat.add_mul_mod_self_left]
  · intro ⟨ca0, ca1, ca2, ca3, ca4⟩
    dsimp only [FeReduced, FeBound]
    refine ⟨by omega, ?_, by omega, by omega, by omega⟩
    by_cases hc4z : c4.toNat = 0 <;> omega

private theorem val_add_two_prime_sub (a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : Nat)
    (hb0 : b0 ≤ 4503599627370458) (hb1 : b1 ≤ 4503599627370494)
    (hb2 : b2 ≤ 4503599627370494) (hb3 : b3 ≤ 4503599627370494) (hb4 : b4 ≤ 4503599627370494) :
    val (a0 + 4503599627370458 - b0) (a1 + 4503599627370494 - b1)
      (a2 + 4503599627370494 - b2) (a3 + 4503599627370494 - b3)
      (a4 + 4503599627370494 - b4) =
    val a0 a1 a2 a3 a4 + 2 * prime - val b0 b1 b2 b3 b4 := by
  have h2p : val 4503599627370458 4503599627370494 4503599627370494
      4503599627370494 4503599627370494 = 2 * prime := by decide
  dsimp only [val] at *; omega

private theorem add_two_prime_sub_mod {a b : Nat} (hb : b < 2 * prime) :
    (a + 2 * prime - b) % prime = fsub a b := by
  have ha := Nat.div_add_mod a prime
  have hbp := Nat.mod_lt b (by decide : 0 < prime)
  simp only [fsub]
  by_cases hlt : b < prime
  · rw [Nat.mod_eq_of_lt hlt,
      show a + 2 * prime - b = (a % prime + prime - b) + prime * (a / prime + 1) by rw [Nat.mul_add]; omega,
      Nat.add_mul_mod_self_left]
  · have hm : b % prime = b - prime := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hm, show a + 2 * prime - b = (a % prime + prime - (b - prime)) + prime * (a / prime) by omega,
      Nat.add_mul_mod_self_left]

private theorem feSub_pre_eq (a b : Fe) (ha : FeWeak a) (hb : FeWeak b) :
    let s : Fe := ⟨a.l0 + twoPrime0 - b.l0, a.l1 + twoPrimeN - b.l1,
      a.l2 + twoPrimeN - b.l2, a.l3 + twoPrimeN - b.l3, a.l4 + twoPrimeN - b.l4⟩
    FeCarryIn s ∧ feVal s % prime = fsub (feVal a) (feVal b) := by
  dsimp only [FeWeak, FeCarryIn, FeBound] at ha hb ⊢
  rcases ha with ⟨ha0, ha1, ha2, ha3, ha4⟩
  rcases hb with ⟨hb0, hb1, hb2, hb3, hb4⟩
  have h2p0 : (twoPrime0 : UInt64).toNat = 4503599627370458 := rfl
  have h2pn : (twoPrimeN : UInt64).toNat = 4503599627370494 := rfl
  have hs0 : (a.l0 + twoPrime0 - b.l0).toNat = a.l0.toNat + 4503599627370458 - b.l0.toNat := by
    rw [u64_sub_le, u64_add_lt (by rw [h2p0]; omega), h2p0]; rw [u64_add_lt (by rw [h2p0]; omega), h2p0]; omega
  have hs1 : (a.l1 + twoPrimeN - b.l1).toNat = a.l1.toNat + 4503599627370494 - b.l1.toNat := by
    rw [u64_sub_le, u64_add_lt (by rw [h2pn]; omega), h2pn]; rw [u64_add_lt (by rw [h2pn]; omega), h2pn]; omega
  have hs2 : (a.l2 + twoPrimeN - b.l2).toNat = a.l2.toNat + 4503599627370494 - b.l2.toNat := by
    rw [u64_sub_le, u64_add_lt (by rw [h2pn]; omega), h2pn]; rw [u64_add_lt (by rw [h2pn]; omega), h2pn]; omega
  have hs3 : (a.l3 + twoPrimeN - b.l3).toNat = a.l3.toNat + 4503599627370494 - b.l3.toNat := by
    rw [u64_sub_le, u64_add_lt (by rw [h2pn]; omega), h2pn]; rw [u64_add_lt (by rw [h2pn]; omega), h2pn]; omega
  have hs4 : (a.l4 + twoPrimeN - b.l4).toNat = a.l4.toNat + 4503599627370494 - b.l4.toNat := by
    rw [u64_sub_le, u64_add_lt (by rw [h2pn]; omega), h2pn]; rw [u64_add_lt (by rw [h2pn]; omega), h2pn]; omega
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega⟩, ?_⟩
  dsimp only [feVal]
  rw [hs0, hs1, hs2, hs3, hs4, val_add_two_prime_sub _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)]
  have hlt : feVal b < 2 * prime := by dsimp only [feVal, val, prime]; omega
  exact add_two_prime_sub_mod hlt

private theorem mulCol_post_eq (x0 x1 x2 x3 x4 y0 y1 y2 y3 y4 : UInt64)
    (hpre : MulColPre x0.toNat x1.toNat x2.toNat x3.toNat x4.toNat y0.toNat y1.toNat y2.toNat y3.toNat y4.toNat) :
    MulColPost x0.toNat x1.toNat x2.toNat x3.toNat x4.toNat y0.toNat y1.toNat y2.toNat y3.toNat y4.toNat
      ((((x0 * y0) &&& 0x1fffffffffffff) + ((x1 * y1) &&& 0x1fffffffffffff) +
         ((x2 * y2) &&& 0x1fffffffffffff) + ((x3 * y3) &&& 0x1fffffffffffff) +
         ((x4 * y4) &&& 0x1fffffffffffff)).toNat)
      ((mulHi (x0 <<< splitShift) y0 + mulHi (x1 <<< splitShift) y1 +
         mulHi (x2 <<< splitShift) y2 + mulHi (x3 <<< splitShift) y3 +
         mulHi (x4 <<< splitShift) y4).toNat) := by
  dsimp only [MulColPre, MulColPost] at *
  rcases hpre with ⟨hx0, hx1, hx2, hx3, hx4, hy0, hy1, hy2, hy3, hy4⟩
  have ⟨hl0, hh0, hs0⟩ := mul53_split x0 y0 hx0 hy0
  have ⟨hl1, hh1, hs1⟩ := mul53_split x1 y1 hx1 hy1
  have ⟨hl2, hh2, hs2⟩ := mul53_split x2 y2 hx2 hy2
  have ⟨hl3, hh3, hs3⟩ := mul53_split x3 y3 hx3 hy3
  have ⟨hl4, hh4, hs4⟩ := mul53_split x4 y4 hx4 hy4
  have ha1 := u64_add_lt (a := x0 * y0 &&& 0x1fffffffffffff) (b := x1 * y1 &&& 0x1fffffffffffff) (by omega)
  have ha2 := u64_add_lt (a := (x0 * y0 &&& 0x1fffffffffffff) + (x1 * y1 &&& 0x1fffffffffffff))
    (b := x2 * y2 &&& 0x1fffffffffffff) (by rw [ha1]; omega)
  have ha3 := u64_add_lt (a := (x0 * y0 &&& 0x1fffffffffffff) + (x1 * y1 &&& 0x1fffffffffffff) +
    (x2 * y2 &&& 0x1fffffffffffff)) (b := x3 * y3 &&& 0x1fffffffffffff) (by rw [ha2]; omega)
  have ha4 := u64_add_lt (a := (x0 * y0 &&& 0x1fffffffffffff) + (x1 * y1 &&& 0x1fffffffffffff) +
    (x2 * y2 &&& 0x1fffffffffffff) + (x3 * y3 &&& 0x1fffffffffffff))
    (b := x4 * y4 &&& 0x1fffffffffffff) (by rw [ha3]; omega)
  have hb1 := u64_add_lt (a := mulHi (x0 <<< splitShift) y0) (b := mulHi (x1 <<< splitShift) y1) (by omega)
  have hb2 := u64_add_lt (a := mulHi (x0 <<< splitShift) y0 + mulHi (x1 <<< splitShift) y1)
    (b := mulHi (x2 <<< splitShift) y2) (by rw [hb1]; omega)
  have hb3 := u64_add_lt (a := mulHi (x0 <<< splitShift) y0 + mulHi (x1 <<< splitShift) y1 +
    mulHi (x2 <<< splitShift) y2) (b := mulHi (x3 <<< splitShift) y3) (by rw [hb2]; omega)
  have hb4 := u64_add_lt (a := mulHi (x0 <<< splitShift) y0 + mulHi (x1 <<< splitShift) y1 +
    mulHi (x2 <<< splitShift) y2 + mulHi (x3 <<< splitShift) y3)
    (b := mulHi (x4 <<< splitShift) y4) (by rw [hb3]; omega)
  rw [ha4, ha3, ha2, ha1, hb4, hb3, hb2, hb1]
  exact ⟨by omega, by omega, by omega⟩

private theorem feMul_post_eq (a b : Fe) (lo0 hi0 lo1 hi1 lo2 hi2 lo3 hi3 lo4 hi4 : UInt64)
    (ha : FeLoose a) (hb : FeLoose b)
    (hp0 : MulColPost a.l0.toNat a.l1.toNat a.l2.toNat a.l3.toNat a.l4.toNat
      b.l0.toNat (b.l4 * wrapFactor).toNat (b.l3 * wrapFactor).toNat (b.l2 * wrapFactor).toNat (b.l1 * wrapFactor).toNat lo0.toNat hi0.toNat)
    (hp1 : MulColPost a.l0.toNat a.l1.toNat a.l2.toNat a.l3.toNat a.l4.toNat
      b.l1.toNat b.l0.toNat (b.l4 * wrapFactor).toNat (b.l3 * wrapFactor).toNat (b.l2 * wrapFactor).toNat lo1.toNat hi1.toNat)
    (hp2 : MulColPost a.l0.toNat a.l1.toNat a.l2.toNat a.l3.toNat a.l4.toNat
      b.l2.toNat b.l1.toNat b.l0.toNat (b.l4 * wrapFactor).toNat (b.l3 * wrapFactor).toNat lo2.toNat hi2.toNat)
    (hp3 : MulColPost a.l0.toNat a.l1.toNat a.l2.toNat a.l3.toNat a.l4.toNat
      b.l3.toNat b.l2.toNat b.l1.toNat b.l0.toNat (b.l4 * wrapFactor).toNat lo3.toNat hi3.toNat)
    (hp4 : MulColPost a.l0.toNat a.l1.toNat a.l2.toNat a.l3.toNat a.l4.toNat
      b.l4.toNat b.l3.toNat b.l2.toNat b.l1.toNat b.l0.toNat lo4.toNat hi4.toNat) :
    let t0 := lo0; let r0 := t0 &&& limbMask; let c0 := hi0 * upFactor + (t0 >>> limbBits)
    let t1 := lo1 + c0; let r1 := t1 &&& limbMask; let c1 := hi1 * upFactor + (t1 >>> limbBits)
    let t2 := lo2 + c1; let r2 := t2 &&& limbMask; let c2 := hi2 * upFactor + (t2 >>> limbBits)
    let t3 := lo3 + c2; let r3 := t3 &&& limbMask; let c3 := hi3 * upFactor + (t3 >>> limbBits)
    let t4 := lo4 + c3; let r4 := t4 &&& limbMask; let c4 := hi4 * upFactor + (t4 >>> limbBits)
    let t0' := r0 + wrapFactor * c4; let r0' := t0' &&& limbMask; let r1' := r1 + (t0' >>> limbBits)
    let res : Fe := ⟨r0', r1', r2, r3, r4⟩
    FeWeak res ∧ feVal res % prime = fmul (feVal a) (feVal b) := by
  dsimp only [FeLoose, FeWeak, FeBound, MulColPost] at ha hb hp0 hp1 hp2 hp3 hp4 ⊢
  rcases ha with ⟨ha0, ha1, ha2, ha3, ha4⟩
  rcases hb with ⟨hb0, hb1, hb2, hb3, hb4⟩
  rcases hp0 with ⟨hlo0, _, hs0⟩; rcases hp1 with ⟨hlo1, _, hs1⟩
  rcases hp2 with ⟨hlo2, _, hs2⟩; rcases hp3 with ⟨hlo3, _, hs3⟩
  rcases hp4 with ⟨hlo4, _, hs4⟩
  have h19n : (wrapFactor : UInt64).toNat = 19 := rfl
  have h4n : (upFactor : UInt64).toNat = 4 := rfl
  have hw : ∀ w : UInt64, w.toNat < 2 ^ 53 → (w * wrapFactor).toNat = 19 * w.toNat := fun w hw => by
    rw [u64_mul_lt (by rw [h19n]; omega), h19n]; omega
  have hw1 := hw b.l1 hb1; have hw2 := hw b.l2 hb2; have hw3 := hw b.l3 hb3; have hw4 := hw b.l4 hb4
  simp only [hw1, hw2, hw3, hw4] at hs0 hs1 hs2 hs3
  have hprod : ∀ x y : Nat, x < 2 ^ 53 → y < 2 ^ 53 → x * y < 2 ^ 106 := fun x y hx hy =>
    Nat.lt_of_lt_of_eq (Nat.mul_lt_mul_of_lt_of_lt hx hy) (by decide)
  have hp19 : ∀ x y : Nat, x < 2 ^ 53 → y < 2 ^ 53 → x * (19 * y) < 19 * 2 ^ 106 := fun x y hx hy =>
    Nat.lt_of_lt_of_eq (Nat.mul_lt_mul_of_lt_of_lt hx (by omega : 19 * y < 19 * 2 ^ 53)) (by omega)
  have hp0b : hi0.toNat < 77 * 2 ^ 53 := by
    have := hprod a.l0.toNat b.l0.toNat ha0 hb0
    have := hp19 a.l1.toNat b.l4.toNat ha1 hb4; have := hp19 a.l2.toNat b.l3.toNat ha2 hb3
    have := hp19 a.l3.toNat b.l2.toNat ha3 hb2; have := hp19 a.l4.toNat b.l1.toNat ha4 hb1
    omega
  have hp1b : hi1.toNat < 77 * 2 ^ 53 := by
    have := hprod a.l0.toNat b.l1.toNat ha0 hb1; have := hprod a.l1.toNat b.l0.toNat ha1 hb0
    have := hp19 a.l2.toNat b.l4.toNat ha2 hb4; have := hp19 a.l3.toNat b.l3.toNat ha3 hb3
    have := hp19 a.l4.toNat b.l2.toNat ha4 hb2
    omega
  have hp2b : hi2.toNat < 77 * 2 ^ 53 := by
    have := hprod a.l0.toNat b.l2.toNat ha0 hb2; have := hprod a.l1.toNat b.l1.toNat ha1 hb1
    have := hprod a.l2.toNat b.l0.toNat ha2 hb0; have := hp19 a.l3.toNat b.l4.toNat ha3 hb4
    have := hp19 a.l4.toNat b.l3.toNat ha4 hb3
    omega
  have hp3b : hi3.toNat < 77 * 2 ^ 53 := by
    have := hprod a.l0.toNat b.l3.toNat ha0 hb3; have := hprod a.l1.toNat b.l2.toNat ha1 hb2
    have := hprod a.l2.toNat b.l1.toNat ha2 hb1; have := hprod a.l3.toNat b.l0.toNat ha3 hb0
    have := hp19 a.l4.toNat b.l4.toNat ha4 hb4
    omega
  have hp4b : hi4.toNat < 5 * 2 ^ 53 := by
    have := hprod a.l0.toNat b.l4.toNat ha0 hb4; have := hprod a.l1.toNat b.l3.toNat ha1 hb3
    have := hprod a.l2.toNat b.l2.toNat ha2 hb2; have := hprod a.l3.toNat b.l1.toNat ha3 hb1
    have := hprod a.l4.toNat b.l0.toNat ha4 hb0
    omega
  have hstep : ∀ (lo hi cprev : UInt64),
      lo.toNat < 5 * 2 ^ 53 → hi.toNat < 77 * 2 ^ 53 → cprev.toNat < 2 ^ 62 →
      let t := lo + cprev
      (t &&& limbMask).toNat = (lo.toNat + cprev.toNat) % 2 ^ 51 ∧
      (hi * upFactor + (t >>> limbBits)).toNat = 4 * hi.toNat + (lo.toNat + cprev.toNat) / 2 ^ 51 ∧
      (hi * upFactor + (t >>> limbBits)).toNat < 309 * 2 ^ 53 := by
    intro lo hi cprev hlo hhi hc
    have ht : (lo + cprev).toNat = lo.toNat + cprev.toNat := u64_add_lt (by omega)
    have h4m : (hi * upFactor).toNat = 4 * hi.toNat := by rw [u64_mul_lt (by rw [h4n]; omega), h4n]; omega
    have hsh : ((lo + cprev) >>> limbBits).toNat = (lo.toNat + cprev.toNat) / 2 ^ 51 := by
      rw [u64_shr51, ht]
    have hca : (hi * upFactor + ((lo + cprev) >>> limbBits)).toNat =
        4 * hi.toNat + (lo.toNat + cprev.toNat) / 2 ^ 51 := by
      rw [u64_add_lt (by rw [h4m, hsh]; omega), h4m, hsh]
    exact ⟨by rw [u64_and_mask51, ht], hca, by rw [hca]; omega⟩
  let c0 := hi0 * upFactor + (lo0 >>> limbBits)
  let c1 := hi1 * upFactor + ((lo1 + c0) >>> limbBits)
  let c2 := hi2 * upFactor + ((lo2 + c1) >>> limbBits)
  let c3 := hi3 * upFactor + ((lo3 + c2) >>> limbBits)
  let c4 := hi4 * upFactor + ((lo4 + c3) >>> limbBits)
  have hr0 : (lo0 &&& limbMask).toNat = lo0.toNat % 2 ^ 51 := u64_and_mask51 lo0
  have hc0m : c0.toNat = 4 * hi0.toNat + lo0.toNat / 2 ^ 51 := by
    dsimp only [c0]
    have h4m : (hi0 * upFactor).toNat = 4 * hi0.toNat := by rw [u64_mul_lt (by rw [h4n]; omega), h4n]; omega
    have hsh := u64_shr51 lo0
    rw [u64_add_lt (by rw [h4m, hsh]; omega), h4m, hsh]
  have hc0b : c0.toNat < 309 * 2 ^ 53 := by rw [hc0m]; omega
  obtain ⟨hr1, hc1m, hc1b⟩ :=
    hstep lo1 hi1 c0 hlo1 hp1b (Nat.lt_of_lt_of_le hc0b (by decide : 309 * 2 ^ 53 ≤ 2 ^ 62))
  change c1.toNat = _ at hc1m; change c1.toNat < 309 * 2 ^ 53 at hc1b
  obtain ⟨hr2, hc2m, hc2b⟩ :=
    hstep lo2 hi2 c1 hlo2 hp2b (Nat.lt_of_lt_of_le hc1b (by decide : 309 * 2 ^ 53 ≤ 2 ^ 62))
  change c2.toNat = _ at hc2m; change c2.toNat < 309 * 2 ^ 53 at hc2b
  obtain ⟨hr3, hc3m, hc3b⟩ :=
    hstep lo3 hi3 c2 hlo3 hp3b (Nat.lt_of_lt_of_le hc2b (by decide : 309 * 2 ^ 53 ≤ 2 ^ 62))
  change c3.toNat = _ at hc3m; change c3.toNat < 309 * 2 ^ 53 at hc3b
  obtain ⟨hr4, hc4m, _⟩ := hstep lo4 hi4 c3 hlo4
    (Nat.lt_of_lt_of_le hp4b (by decide : 5 * 2 ^ 53 ≤ 77 * 2 ^ 53))
    (Nat.lt_of_lt_of_le hc3b (by decide : 309 * 2 ^ 53 ≤ 2 ^ 62))
  change c4.toNat = _ at hc4m
  have hc4b : c4.toNat < 20 * 2 ^ 53 + 2 ^ 11 := by rw [hc4m]; omega
  have hw4m : (wrapFactor * c4).toNat = 19 * c4.toNat := by
    rw [u64_mul_lt (by rw [h19n]; omega), h19n]
  let t0'Val := lo0.toNat % 2 ^ 51 +
    19 * (4 * hi4.toNat + (lo4.toNat + (4 * hi3.toNat + (lo3.toNat + (4 * hi2.toNat +
      (lo2.toNat + (4 * hi1.toNat + (lo1.toNat + (4 * hi0.toNat + lo0.toNat / 2 ^ 51)) / 2 ^ 51)) / 2 ^ 51)) / 2 ^ 51)) / 2 ^ 51)
  have ht0'm : ((lo0 &&& limbMask) + wrapFactor * c4).toNat = t0'Val := by
    rw [u64_add_lt (by rw [hr0, hw4m]; omega), hr0, hw4m, hc4m, hc3m, hc2m, hc1m, hc0m]
  have hr0'm : (((lo0 &&& limbMask) + wrapFactor * c4) &&& limbMask).toNat = t0'Val % 2 ^ 51 := by
    rw [u64_and_mask51, ht0'm]
  have hc0'm : (((lo0 &&& limbMask) + wrapFactor * c4) >>> limbBits).toNat = t0'Val / 2 ^ 51 := by
    rw [u64_shr51, ht0'm]
  have hr1'm : ((lo1 + c0 &&& limbMask) + (((lo0 &&& limbMask) + wrapFactor * c4) >>> limbBits)).toNat =
      (lo1.toNat + (4 * hi0.toNat + lo0.toNat / 2 ^ 51)) % 2 ^ 51 + t0'Val / 2 ^ 51 := by
    rw [u64_add_lt (by rw [hr1, hc0'm]; omega), hr1, hc0'm, hc0m]
  have hlt51 : ∀ n : Nat, n % 2 ^ 51 < 2 ^ 51 + 2 ^ 12 := fun n =>
    Nat.lt_trans (Nat.mod_lt n (by decide : 0 < 2 ^ 51)) (by decide : 2 ^ 51 < 2 ^ 51 + 2 ^ 12)
  refine ⟨⟨by rw [hr0'm]; exact hlt51 _,
    by rw [hr1'm]; omega, by rw [hr2]; exact hlt51 _,
    by rw [hr3]; exact hlt51 _, by rw [hr4]; exact hlt51 _⟩, ?_⟩
  have hm1 := feMulCarry_math lo0.toNat hi0.toNat lo1.toNat hi1.toNat
    lo2.toNat hi2.toNat lo3.toNat hi3.toNat lo4.toNat hi4.toNat
  have hm2 := feMulCols_math a.l0.toNat a.l1.toNat a.l2.toNat a.l3.toNat a.l4.toNat
    b.l0.toNat b.l1.toNat b.l2.toNat b.l3.toNat b.l4.toNat
  dsimp only [feVal, fmul]
  rw [hr0'm, hr1'm, hr2, hr3, hr4, hc3m, hc2m, hc1m, hc0m]
  dsimp only [t0'Val]
  rw [← Nat.add_mul_mod_self_left _ prime (4 * hi4.toNat + (lo4.toNat + (4 * hi3.toNat +
      (lo3.toNat + (4 * hi2.toNat + (lo2.toNat + (4 * hi1.toNat + (lo1.toNat +
        (4 * hi0.toNat + lo0.toNat / 2 ^ 51)) / 2 ^ 51)) / 2 ^ 51)) / 2 ^ 51)) / 2 ^ 51), hm1]
  rw [hs0, hs1, hs2, hs3, hs4]
  rw [← Nat.add_mul_mod_self_left _ prime ((a.l1.toNat * b.l4.toNat + a.l2.toNat * b.l3.toNat +
      a.l3.toNat * b.l2.toNat + a.l4.toNat * b.l1.toNat) +
      2 ^ 51 * (a.l2.toNat * b.l4.toNat + a.l3.toNat * b.l3.toNat + a.l4.toNat * b.l2.toNat) +
      2 ^ 102 * (a.l3.toNat * b.l4.toNat + a.l4.toNat * b.l3.toNat) + 2 ^ 153 * (a.l4.toNat * b.l4.toNat)),
    hm2]

private theorem feCanon_post_eq (c : Fe) (hcR : FeReduced c) :
    let q0 := (c.l0 + wrapFactor) >>> limbBits
    let q1 := (c.l1 + q0) >>> limbBits
    let q2 := (c.l2 + q1) >>> limbBits
    let q3 := (c.l3 + q2) >>> limbBits
    let q := (c.l4 + q3) >>> limbBits
    let t0 := c.l0 + wrapFactor * q
    let r0 := t0 &&& limbMask; let k0 := t0 >>> limbBits
    let t1 := c.l1 + k0; let r1 := t1 &&& limbMask; let k1 := t1 >>> limbBits
    let t2 := c.l2 + k1; let r2 := t2 &&& limbMask; let k2 := t2 >>> limbBits
    let t3 := c.l3 + k2; let r3 := t3 &&& limbMask; let k3 := t3 >>> limbBits
    let r4 := (c.l4 + k3) &&& limbMask
    let res : Fe := ⟨r0, r1, r2, r3, r4⟩
    FeReduced res ∧ feVal res < prime ∧ feVal res = feVal c % prime := by
  dsimp only [FeReduced, FeBound] at hcR ⊢
  rcases hcR with ⟨h0, h1, h2, h3, h4⟩
  let q0 := (c.l0 + wrapFactor) >>> limbBits; let q1 := (c.l1 + q0) >>> limbBits
  let q2 := (c.l2 + q1) >>> limbBits; let q3 := (c.l3 + q2) >>> limbBits
  let q := (c.l4 + q3) >>> limbBits
  let t0 := c.l0 + wrapFactor * q; let r0 := t0 &&& limbMask; let k0 := t0 >>> limbBits
  let t1 := c.l1 + k0; let r1 := t1 &&& limbMask; let k1 := t1 >>> limbBits
  let t2 := c.l2 + k1; let r2 := t2 &&& limbMask; let k2 := t2 >>> limbBits
  let t3 := c.l3 + k2; let r3 := t3 &&& limbMask; let k3 := t3 >>> limbBits
  let r4 := (c.l4 + k3) &&& limbMask
  change FeReduced ⟨r0, r1, r2, r3, r4⟩ ∧ feVal ⟨r0, r1, r2, r3, r4⟩ < prime ∧
    feVal ⟨r0, r1, r2, r3, r4⟩ = feVal c % prime
  have h19n : (wrapFactor : UInt64).toNat = 19 := rfl
  have hadd19 : (c.l0 + wrapFactor).toNat = c.l0.toNat + 19 := by
    rw [u64_add_lt (by rw [h19n]; omega), h19n]
  have hstep : ∀ x prev : UInt64, x.toNat < 2 ^ 51 → prev.toNat < 2 ^ 51 →
      (x + prev).toNat = x.toNat + prev.toNat ∧
      ((x + prev) &&& limbMask).toNat = (x.toNat + prev.toNat) % 2 ^ 51 ∧
      ((x + prev) >>> limbBits).toNat = (x.toNat + prev.toNat) / 2 ^ 51 := fun x prev hx hp =>
    let ha := u64_add_lt (a := x) (b := prev) (by omega)
    ⟨ha, by rw [u64_and_mask51, ha], by rw [u64_shr51, ha]⟩
  have hq0 : q0.toNat = (c.l0.toNat + 19) / 2 ^ 51 := by rw [u64_shr51, hadd19]
  have hq1 : q1.toNat = (c.l1.toNat + q0.toNat) / 2 ^ 51 := by
    have ha := u64_add_lt (a := c.l1) (b := q0) (by omega); rw [u64_shr51, ha]
  have hq2 : q2.toNat = (c.l2.toNat + q1.toNat) / 2 ^ 51 := by
    have ha := u64_add_lt (a := c.l2) (b := q1) (by omega); rw [u64_shr51, ha]
  have hq3 : q3.toNat = (c.l3.toNat + q2.toNat) / 2 ^ 51 := by
    have ha := u64_add_lt (a := c.l3) (b := q2) (by omega); rw [u64_shr51, ha]
  have hq4 : q.toNat = (c.l4.toNat + q3.toNat) / 2 ^ 51 := by
    have ha := u64_add_lt (a := c.l4) (b := q3) (by omega); rw [u64_shr51, ha]
  have h19q : (wrapFactor * q).toNat = 19 * q.toNat := by
    rw [u64_mul_lt (by rw [h19n]; omega), h19n]
  have ht0 : t0.toNat = c.l0.toNat + 19 * q.toNat := by rw [u64_add_lt (by rw [h19q]; omega), h19q]
  have hr0 : r0.toNat = t0.toNat % 2 ^ 51 := u64_and_mask51 t0
  have hk0 : k0.toNat = t0.toNat / 2 ^ 51 := u64_shr51 t0
  have hk0b : k0.toNat < 2 ^ 51 := by rw [hk0, ht0]; omega
  have ⟨_, hr1, hk1⟩ := hstep c.l1 k0 h1 hk0b
  have hk1b : k1.toNat < 2 ^ 51 := by rw [hk1]; omega
  have ⟨_, hr2, hk2⟩ := hstep c.l2 k1 h2 hk1b
  have hk2b : k2.toNat < 2 ^ 51 := by rw [hk2]; omega
  have ⟨_, hr3, hk3⟩ := hstep c.l3 k2 h3 hk2b
  have hk3b : k3.toNat < 2 ^ 51 := by rw [hk3]; omega
  have ⟨_, hr4, _⟩ := hstep c.l4 k3 h4 hk3b
  have hcm := feCanon_math c.l0.toNat c.l1.toNat c.l2.toNat c.l3.toNat c.l4.toNat h0 h1 h2 h3 h4
  refine ⟨⟨by rw [hr0]; exact Nat.mod_lt _ (by decide),
    by rw [hr1]; exact Nat.mod_lt _ (by decide),
    by rw [hr2]; exact Nat.mod_lt _ (by decide),
    by rw [hr3]; exact Nat.mod_lt _ (by decide),
    by rw [hr4]; exact Nat.mod_lt _ (by decide)⟩, ?_, ?_⟩
  · dsimp only [feVal]; rw [hr0, hr1, hr2, hr3, hr4, hk3, hk2, hk1, hk0, ht0, hq4, hq3, hq2, hq1, hq0]
    exact hcm.1
  · dsimp only [feVal]; rw [hr0, hr1, hr2, hr3, hr4, hk3, hk2, hk1, hk0, ht0, hq4, hq3, hq2, hq1, hq0]
    exact hcm.2

private theorem feEncode_words (c : Fe) (hc : FeReduced c) :
    let w0 := c.l0 + (c.l1 <<< 51)
    let w1 := (c.l1 >>> 13) + (c.l2 <<< 38)
    let w2 := (c.l2 >>> 26) + (c.l3 <<< 25)
    let w3 := (c.l3 >>> 39) + (c.l4 <<< 12)
    val4 #v[w0, w1, w2, w3] = feVal c := by
  dsimp only [FeReduced, FeBound] at hc
  rcases hc with ⟨h0, h1, h2, h3, h4⟩
  have hsh51 : (c.l1 <<< (51 : UInt64)).toNat = 2 ^ 51 * (c.l1.toNat % 2 ^ 13) := by
    rw [UInt64.toNat_shiftLeft, show (51 : UInt64).toNat % 64 = 51 by decide, Nat.shiftLeft_eq]
    have := Nat.div_add_mod c.l1.toNat (2 ^ 13)
    rw [show (c.l1.toNat * 2 ^ 51) = (c.l1.toNat % 2 ^ 13 * 2 ^ 51) + 2 ^ 64 * (c.l1.toNat / 2 ^ 13) by omega,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]; omega
  have hr13 : (c.l1 >>> (13 : UInt64)).toNat = c.l1.toNat / 2 ^ 13 := by
    rw [UInt64.toNat_shiftRight, show (13 : UInt64).toNat % 64 = 13 by decide, Nat.shiftRight_eq_div_pow]
  have hsh38 : (c.l2 <<< (38 : UInt64)).toNat = 2 ^ 38 * (c.l2.toNat % 2 ^ 26) := by
    rw [UInt64.toNat_shiftLeft, show (38 : UInt64).toNat % 64 = 38 by decide, Nat.shiftLeft_eq]
    have := Nat.div_add_mod c.l2.toNat (2 ^ 26)
    rw [show (c.l2.toNat * 2 ^ 38) = (c.l2.toNat % 2 ^ 26 * 2 ^ 38) + 2 ^ 64 * (c.l2.toNat / 2 ^ 26) by omega,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]; omega
  have hr26 : (c.l2 >>> (26 : UInt64)).toNat = c.l2.toNat / 2 ^ 26 := by
    rw [UInt64.toNat_shiftRight, show (26 : UInt64).toNat % 64 = 26 by decide, Nat.shiftRight_eq_div_pow]
  have hsh25 : (c.l3 <<< (25 : UInt64)).toNat = 2 ^ 25 * (c.l3.toNat % 2 ^ 39) := by
    rw [UInt64.toNat_shiftLeft, show (25 : UInt64).toNat % 64 = 25 by decide, Nat.shiftLeft_eq]
    have := Nat.div_add_mod c.l3.toNat (2 ^ 39)
    rw [show (c.l3.toNat * 2 ^ 25) = (c.l3.toNat % 2 ^ 39 * 2 ^ 25) + 2 ^ 64 * (c.l3.toNat / 2 ^ 39) by omega,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]; omega
  have hr39 : (c.l3 >>> (39 : UInt64)).toNat = c.l3.toNat / 2 ^ 39 := by
    rw [UInt64.toNat_shiftRight, show (39 : UInt64).toNat % 64 = 39 by decide, Nat.shiftRight_eq_div_pow]
  have hsh12 : (c.l4 <<< (12 : UInt64)).toNat = 2 ^ 12 * c.l4.toNat := by
    rw [UInt64.toNat_shiftLeft, show (12 : UInt64).toNat % 64 = 12 by decide, Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mul_comm]
  have hw0 : (c.l0 + (c.l1 <<< 51)).toNat = c.l0.toNat + 2 ^ 51 * (c.l1.toNat % 2 ^ 13) := by
    rw [u64_add_lt (by rw [hsh51]; omega), hsh51]
  have hw1 : ((c.l1 >>> 13) + (c.l2 <<< 38)).toNat = c.l1.toNat / 2 ^ 13 + 2 ^ 38 * (c.l2.toNat % 2 ^ 26) := by
    rw [u64_add_lt (by rw [hr13, hsh38]; omega), hr13, hsh38]
  have hw2 : ((c.l2 >>> 26) + (c.l3 <<< 25)).toNat = c.l2.toNat / 2 ^ 26 + 2 ^ 25 * (c.l3.toNat % 2 ^ 39) := by
    rw [u64_add_lt (by rw [hr26, hsh25]; omega), hr26, hsh25]
  have hw3 : ((c.l3 >>> 39) + (c.l4 <<< 12)).toNat = c.l3.toNat / 2 ^ 39 + 2 ^ 12 * c.l4.toNat := by
    rw [u64_add_lt (by rw [hr39, hsh12]; omega), hr39, hsh12]
  dsimp only [val4, feVal, val]
  simp only [Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_zero, List.getElem_cons_succ]
  rw [hw0, hw1, hw2, hw3]
  have := Nat.div_add_mod c.l1.toNat (2 ^ 13)
  have := Nat.div_add_mod c.l2.toNat (2 ^ 26)
  have := Nat.div_add_mod c.l3.toNat (2 ^ 39)
  omega

private theorem feEncode_byte_eq (ws : Vector UInt64 4) (v : Nat) (hval : val4 ws = v)
    {j : Nat} (hj : j < 32) :
    ((ws[j / 8] >>> (UInt64.ofNat (j % 8) * 8)) &&& 0xff).toUInt8 = UInt8.ofNat ((v / 256 ^ j) % 256) := by
  subst hval
  have h8n : (8 : UInt64).toNat = 8 := rfl
  have hmul : (UInt64.ofNat (j % 8) * 8).toNat = (j % 8) * 8 := by
    rw [u64_mul_lt (by rw [u64_ofNat_toNat (by omega), h8n]; omega),
      u64_ofNat_toNat (by omega), h8n]
  have hm8 : (UInt64.ofNat (j % 8) * 8).toNat % 64 = (j % 8) * 8 := by
    rw [hmul]; exact Nat.mod_eq_of_lt (by omega)
  have hsh : ((ws[j / 8] >>> (UInt64.ofNat (j % 8) * 8)) &&& 0xff).toNat =
      (ws[j / 8].toNat / 256 ^ (j % 8)) % 256 := by
    rw [UInt64.toNat_and, show (0xff : UInt64).toNat = 2 ^ 8 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod,
      UInt64.toNat_shiftRight, hm8, Nat.shiftRight_eq_div_pow,
      show 2 ^ ((j % 8) * 8) = 256 ^ (j % 8) by
        rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul, Nat.mul_comm]]
  apply UInt8.toNat_inj.mp
  rw [UInt64.toNat_toUInt8, UInt8.toNat_ofNat', hsh,
    Nat.mod_mod_of_dvd _ (by decide : 256 ∣ 2 ^ 8),
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_eq (Nat.mod_lt _ (by decide : 0 < 256)) (by decide : 256 = 2 ^ 8))]
  dsimp only [val4] at *
  have hb0 := ws[0].toNat_lt; have hb1 := ws[1].toNat_lt; have hb2 := ws[2].toNat_lt
  have hpow : 2 ^ 64 = 256 ^ (j % 8) * (256 * 256 ^ (7 - j % 8)) := by
    have h64 : 2 ^ 64 = 256 ^ 8 := by decide
    rw [h64, ← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega
  have hdiv : ∀ m : Nat, 256 ^ (8 * m + j % 8) = (2 ^ 64) ^ m * 256 ^ (j % 8) := by
    intro m; rw [Nat.pow_add, show 256 ^ (8 * m) = (2 ^ 64) ^ m by
      rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul, ← Nat.pow_mul]; congr 1; omega]
  rcases Nat.lt_trichotomy (j / 8) 1 with hq0 | hq1 | hq23
  · have hj0 : j = j % 8 := by omega
    have hg : ws[j / 8] = ws[0] := by congr 1; omega
    rw [hg]; conv => rhs; rw [hj0]
    rw [show ws[0].toNat + 2 ^ 64 * ws[1].toNat + 2 ^ 128 * ws[2].toNat + 2 ^ 192 * ws[3].toNat =
      ws[0].toNat + 2 ^ 64 * (ws[1].toNat + 2 ^ 64 * ws[2].toNat + 2 ^ 128 * ws[3].toNat) by omega,
      hpow, Nat.mul_assoc, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)),
      Nat.mul_assoc 256, Nat.add_mul_mod_self_left]
  · have hj1 : j = 8 * 1 + j % 8 := by omega
    have hg : ws[j / 8] = ws[1] := by congr 1
    rw [hg]; conv => rhs; rw [hj1]
    rw [hdiv 1, ← Nat.div_div_eq_div_mul,
      show (2 ^ 64 : Nat) ^ 1 = 2 ^ 64 by decide,
      show (ws[0].toNat + 2 ^ 64 * ws[1].toNat + 2 ^ 128 * ws[2].toNat + 2 ^ 192 * ws[3].toNat) / 2 ^ 64 =
        ws[1].toNat + 2 ^ 64 * (ws[2].toNat + 2 ^ 64 * ws[3].toNat) by omega,
      hpow, Nat.mul_assoc, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)),
      Nat.mul_assoc 256, Nat.add_mul_mod_self_left]
  · by_cases hq2 : j / 8 = 2
    · have hj2 : j = 8 * 2 + j % 8 := by omega
      have hg : ws[j / 8] = ws[2] := by congr 1
      rw [hg]; conv => rhs; rw [hj2]
      rw [hdiv 2, ← Nat.div_div_eq_div_mul,
        show (2 ^ 64 : Nat) ^ 2 = 2 ^ 128 by decide,
        show (ws[0].toNat + 2 ^ 64 * ws[1].toNat + 2 ^ 128 * ws[2].toNat + 2 ^ 192 * ws[3].toNat) / 2 ^ 128 =
          ws[2].toNat + 2 ^ 64 * ws[3].toNat by omega,
        hpow, Nat.mul_assoc, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)),
        Nat.mul_assoc 256, Nat.add_mul_mod_self_left]
    · have hq3 : j / 8 = 3 := by omega
      have hj3 : j = 8 * 3 + j % 8 := by omega
      have hg : ws[j / 8] = ws[3] := by congr 1
      rw [hg]; conv => rhs; rw [hj3]
      rw [hdiv 3, ← Nat.div_div_eq_div_mul,
        show (2 ^ 64 : Nat) ^ 3 = 2 ^ 192 by decide,
        show (ws[0].toNat + 2 ^ 64 * ws[1].toNat + 2 ^ 128 * ws[2].toNat + 2 ^ 192 * ws[3].toNat) / 2 ^ 192 =
          ws[3].toNat by omega]

private theorem feDecode_step_math (ws : Vector UInt64 4) (s : Vector UInt8 32) {i : Nat} (hi : i < 32)
    (hb : ∀ j (hj : j < 4), ws[j].toNat < 2 ^ (8 * min 8 (i - 8 * j)))
    (hv : val4 ws = leNum (s.toList.take i)) :
    let sh := UInt64.ofNat (i % 8) * 8
    let ws' := ws.set (i / 8) (ws[i / 8] + (s[i].toUInt64 <<< sh))
    (∀ j (hj : j < 4), ws'[j].toNat < 2 ^ (8 * min 8 (i + 1 - 8 * j))) ∧
    val4 ws' = leNum (s.toList.take (i + 1)) := by
  have hqi : i / 8 < 4 := by omega
  have hbi := s[i].toNat_lt
  have hmin : min 8 (i - 8 * (i / 8)) = i % 8 := by omega
  have hcur : ws[i / 8].toNat < 2 ^ (8 * (i % 8)) := by
    have := hb (i / 8) hqi; rwa [hmin] at this
  have hpow64 : 2 ^ (8 * (i % 8 + 1)) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
  have h256 : 256 * 2 ^ (8 * (i % 8)) = 2 ^ (8 * (i % 8 + 1)) := by
    rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_add]; congr 1; omega
  have h8n : (8 : UInt64).toNat = 8 := rfl
  have hsh_nat : (UInt64.ofNat (i % 8) * 8).toNat = (i % 8) * 8 := by
    rw [u64_mul_lt (by rw [u64_ofNat_toNat (by omega), h8n]; omega),
      u64_ofNat_toNat (by omega), h8n]
  have hmul_lt : s[i].toNat * 2 ^ (8 * (i % 8)) < 2 ^ (8 * (i % 8 + 1)) := by
    rw [← h256]; exact Nat.mul_lt_mul_of_pos_right hbi (Nat.two_pow_pos _)
  have hsh : (s[i].toUInt64 <<< (UInt64.ofNat (i % 8) * 8)).toNat = s[i].toNat * 2 ^ (8 * (i % 8)) := by
    rw [UInt64.toNat_shiftLeft, UInt8.toNat_toUInt64, hsh_nat,
      Nat.mod_eq_of_lt (by omega : i % 8 * 8 < 64), Nat.shiftLeft_eq, Nat.mul_comm (i % 8) 8]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hmul_lt hpow64)
  have hsum_lt : ws[i / 8].toNat + s[i].toNat * 2 ^ (8 * (i % 8)) < 2 ^ (8 * (i % 8 + 1)) := by
    calc ws[i / 8].toNat + s[i].toNat * 2 ^ (8 * (i % 8))
        < 2 ^ (8 * (i % 8)) + s[i].toNat * 2 ^ (8 * (i % 8)) := Nat.add_lt_add_right hcur _
      _ = (s[i].toNat + 1) * 2 ^ (8 * (i % 8)) := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      _ ≤ 256 * 2 ^ (8 * (i % 8)) := Nat.mul_le_mul_right _ hbi
      _ = 2 ^ (8 * (i % 8 + 1)) := h256
  have hadd : (ws[i / 8] + (s[i].toUInt64 <<< (UInt64.ofNat (i % 8) * 8))).toNat =
      ws[i / 8].toNat + s[i].toNat * 2 ^ (8 * (i % 8)) := by
    rw [u64_add_lt (by rw [hsh]; exact Nat.lt_of_lt_of_le hsum_lt hpow64), hsh]
  constructor
  · intro j hj
    rw [Vector.getElem_set]
    split
    next heq =>
      subst heq; rw [hadd]
      have : min 8 (i + 1 - 8 * (i / 8)) = i % 8 + 1 := by omega
      rwa [this]
    next hne =>
      have : min 8 (i - 8 * j) ≤ min 8 (i + 1 - 8 * j) := by omega
      exact Nat.lt_of_lt_of_le (hb j hj) (Nat.pow_le_pow_right (by decide) (by omega))
  · rw [leNum_take_succ s.toList (by simp; omega), ← hv]
    simp only [Vector.getElem_toList]
    have hpowi : 256 ^ i = (2 ^ 64) ^ (i / 8) * 2 ^ (8 * (i % 8)) := by
      rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_add]; congr 1; omega
    dsimp only [val4]
    rw [Vector.getElem_set, Vector.getElem_set, Vector.getElem_set, Vector.getElem_set]
    have hdist : ∀ (C w s p : Nat), C * (w + s * p) = C * w + C * p * s := fun C w s p => by
      rw [Nat.mul_add, Nat.mul_left_comm C s p, Nat.mul_comm s (C * p)]
    rcases Nat.lt_trichotomy (i / 8) 1 with hq0 | hq1 | hq23
    · have h0 : i / 8 = 0 := by omega
      have hadd0 := hadd; rw [show ws[i / 8] = ws[0] by congr 1] at hadd0
      simp only [h0, ↓reduceIte, show ¬(0 = 1) by decide, show ¬(0 = 2) by decide, show ¬(0 = 3) by decide]
      rw [hadd0, hpowi, h0, show (2 ^ 64 : Nat) ^ 0 = 1 from rfl, Nat.one_mul,
        Nat.mul_comm (2 ^ (8 * (i % 8))) s[i].toNat]; omega
    · have hadd1 := hadd; rw [show ws[i / 8] = ws[1] by congr 1] at hadd1
      simp only [hq1, ↓reduceIte, show ¬(1 = 0) by decide, show ¬(1 = 2) by decide, show ¬(1 = 3) by decide]
      rw [hadd1, hpowi, hq1, show (2 ^ 64 : Nat) ^ 1 = 2 ^ 64 from rfl, hdist]; omega
    · by_cases hq2 : i / 8 = 2
      · have hadd2 := hadd; rw [show ws[i / 8] = ws[2] by congr 1] at hadd2
        simp only [hq2, ↓reduceIte, show ¬(2 = 0) by decide, show ¬(2 = 1) by decide, show ¬(2 = 3) by decide]
        rw [hadd2, hpowi, hq2, show (2 ^ 64 : Nat) ^ 2 = 2 ^ 128 by decide, hdist]; omega
      · have hq3 : i / 8 = 3 := by omega
        have hadd3 := hadd; rw [show ws[i / 8] = ws[3] by congr 1] at hadd3
        simp only [hq3, ↓reduceIte, show ¬(3 = 0) by decide, show ¬(3 = 1) by decide, show ¬(3 = 2) by decide]
        rw [hadd3, hpowi, hq3, show (2 ^ 64 : Nat) ^ 3 = 2 ^ 192 by decide, hdist]; omega

private theorem feDecode_post_eq (ws : Vector UInt64 4) (s_list : List UInt8)
    (lenEq : val4 ws = leNum s_list) (_hle : leNum s_list < 2 ^ 256) :
    let sign := ws[3] >>> 63
    let w0 := ws[0]; let w1 := ws[1]; let w2 := ws[2]; let w3 := ws[3] &&& 0x7fffffffffffffff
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
    FeReduced y ∧ (sign.toNat = 0 ∨ sign.toNat = 1) ∧ (ok.toNat = 0 ∨ ok.toNat = 1) ∧
      feVal y = leNum s_list % 2 ^ 255 ∧ sign.toNat = leNum s_list / 2 ^ 255 ∧
      (ok.toNat = 1 ↔ leNum s_list % 2 ^ 255 < prime) := by
  have hsgn : (ws[3] >>> (63 : UInt64)).toNat = ws[3].toNat / 2 ^ 63 := by
    rw [UInt64.toNat_shiftRight, show (63 : UInt64).toNat % 64 = 63 by decide, Nat.shiftRight_eq_div_pow]
  have hw3 : (ws[3] &&& (0x7fffffffffffffff : UInt64)).toNat = ws[3].toNat % 2 ^ 63 := by
    rw [UInt64.toNat_and, show (0x7fffffffffffffff : UInt64).toNat = 2 ^ 63 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod]
  have hsign01 : ws[3] >>> 63 = 0 ∨ ws[3] >>> 63 = 1 := by
    have := ws[3].toNat_lt
    have h0u : (0 : UInt64).toNat = 0 := rfl
    have h1u : (1 : UInt64).toNat = 1 := rfl
    rcases Nat.lt_or_ge (ws[3].toNat / 2 ^ 63) 1 with h | h
    · left; apply UInt64.toNat_inj.mp; rw [hsgn, h0u]; omega
    · right; apply UInt64.toNat_inj.mp; rw [hsgn, h1u]; omega
  let w0 := ws[0]; let w1 := ws[1]; let w2 := ws[2]; let w3 := ws[3] &&& 0x7fffffffffffffff
  have hw3lt : w3.toNat < 2 ^ 63 := by dsimp only [w3]; rw [hw3]; exact Nat.mod_lt _ (by decide)
  have hl0 : (w0 &&& limbMask).toNat = w0.toNat % 2 ^ 51 := u64_and_mask51 w0
  have hl1 : (((w0 >>> 51) + (w1 <<< 13)) &&& limbMask).toNat =
      (w0.toNat / 2 ^ 51 + 2 ^ 13 * (w1.toNat % 2 ^ 38)) % 2 ^ 51 := by
    have ha : (w0 >>> (51 : UInt64)).toNat = w0.toNat / 2 ^ 51 := u64_shr51 w0
    have hb : (w1 <<< (13 : UInt64)).toNat = 2 ^ 13 * (w1.toNat % 2 ^ 51) := by
      rw [UInt64.toNat_shiftLeft, show (13 : UInt64).toNat % 64 = 13 by decide, Nat.shiftLeft_eq]
      have := Nat.div_add_mod w1.toNat (2 ^ 51)
      rw [show w1.toNat * 2 ^ 13 = (w1.toNat % 2 ^ 51 * 2 ^ 13) + 2 ^ 64 * (w1.toNat / 2 ^ 51) by omega,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]; omega
    rw [u64_and_mask51, u64_add_lt (by have := w0.toNat_lt; omega), ha, hb]
    have := Nat.div_add_mod (w1.toNat % 2 ^ 51) (2 ^ 38)
    have : w1.toNat % 2 ^ 51 % 2 ^ 38 = w1.toNat % 2 ^ 38 := Nat.mod_mod_of_dvd _ (by decide)
    rw [show w0.toNat / 2 ^ 51 + 2 ^ 13 * (w1.toNat % 2 ^ 51) =
      (w0.toNat / 2 ^ 51 + 2 ^ 13 * (w1.toNat % 2 ^ 38)) + 2 ^ 51 * ((w1.toNat % 2 ^ 51) / 2 ^ 38) by omega,
      Nat.add_mul_mod_self_left]
  have hl2 : (((w1 >>> 38) + (w2 <<< 26)) &&& limbMask).toNat =
      (w1.toNat / 2 ^ 38 + 2 ^ 26 * (w2.toNat % 2 ^ 25)) % 2 ^ 51 := by
    have ha : (w1 >>> (38 : UInt64)).toNat = w1.toNat / 2 ^ 38 := by
      rw [UInt64.toNat_shiftRight, show (38 : UInt64).toNat % 64 = 38 by decide, Nat.shiftRight_eq_div_pow]
    have hb : (w2 <<< (26 : UInt64)).toNat = 2 ^ 26 * (w2.toNat % 2 ^ 38) := by
      rw [UInt64.toNat_shiftLeft, show (26 : UInt64).toNat % 64 = 26 by decide, Nat.shiftLeft_eq]
      have := Nat.div_add_mod w2.toNat (2 ^ 38)
      rw [show w2.toNat * 2 ^ 26 = (w2.toNat % 2 ^ 38 * 2 ^ 26) + 2 ^ 64 * (w2.toNat / 2 ^ 38) by omega,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]; omega
    rw [u64_and_mask51, u64_add_lt (by have := w1.toNat_lt; omega), ha, hb]
    have := Nat.div_add_mod (w2.toNat % 2 ^ 38) (2 ^ 25)
    have : w2.toNat % 2 ^ 38 % 2 ^ 25 = w2.toNat % 2 ^ 25 := Nat.mod_mod_of_dvd _ (by decide)
    rw [show w1.toNat / 2 ^ 38 + 2 ^ 26 * (w2.toNat % 2 ^ 38) =
      (w1.toNat / 2 ^ 38 + 2 ^ 26 * (w2.toNat % 2 ^ 25)) + 2 ^ 51 * ((w2.toNat % 2 ^ 38) / 2 ^ 25) by omega,
      Nat.add_mul_mod_self_left]
  have hl3 : (((w2 >>> 25) + (w3 <<< 39)) &&& limbMask).toNat =
      (w2.toNat / 2 ^ 25 + 2 ^ 39 * (w3.toNat % 2 ^ 12)) % 2 ^ 51 := by
    have ha : (w2 >>> (25 : UInt64)).toNat = w2.toNat / 2 ^ 25 := by
      rw [UInt64.toNat_shiftRight, show (25 : UInt64).toNat % 64 = 25 by decide, Nat.shiftRight_eq_div_pow]
    have hb : (w3 <<< (39 : UInt64)).toNat = 2 ^ 39 * (w3.toNat % 2 ^ 25) := by
      rw [UInt64.toNat_shiftLeft, show (39 : UInt64).toNat % 64 = 39 by decide, Nat.shiftLeft_eq]
      have := Nat.div_add_mod w3.toNat (2 ^ 25)
      rw [show w3.toNat * 2 ^ 39 = (w3.toNat % 2 ^ 25 * 2 ^ 39) + 2 ^ 64 * (w3.toNat / 2 ^ 25) by omega,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]; omega
    rw [u64_and_mask51, u64_add_lt (by have := w2.toNat_lt; omega), ha, hb]
    have := Nat.div_add_mod (w3.toNat % 2 ^ 25) (2 ^ 12)
    have : w3.toNat % 2 ^ 25 % 2 ^ 12 = w3.toNat % 2 ^ 12 := Nat.mod_mod_of_dvd _ (by decide)
    rw [show w2.toNat / 2 ^ 25 + 2 ^ 39 * (w3.toNat % 2 ^ 25) =
      (w2.toNat / 2 ^ 25 + 2 ^ 39 * (w3.toNat % 2 ^ 12)) + 2 ^ 51 * ((w3.toNat % 2 ^ 25) / 2 ^ 12) by omega,
      Nat.add_mul_mod_self_left]
  have hl4 : (w3 >>> (12 : UInt64)).toNat = w3.toNat / 2 ^ 12 := by
    rw [UInt64.toNat_shiftRight, show (12 : UInt64).toNat % 64 = 12 by decide, Nat.shiftRight_eq_div_pow]
  have hred : FeReduced ⟨w0 &&& limbMask, ((w0 >>> 51) + (w1 <<< 13)) &&& limbMask,
      ((w1 >>> 38) + (w2 <<< 26)) &&& limbMask, ((w2 >>> 25) + (w3 <<< 39)) &&& limbMask, w3 >>> 12⟩ := by
    dsimp only [FeReduced, FeBound]
    refine ⟨by rw [hl0]; exact Nat.mod_lt _ (by decide),
      by rw [hl1]; exact Nat.mod_lt _ (by decide),
      by rw [hl2]; exact Nat.mod_lt _ (by decide),
      by rw [hl3]; exact Nat.mod_lt _ (by decide),
      by rw [hl4]; omega⟩
  have hval255 : feVal ⟨w0 &&& limbMask, ((w0 >>> 51) + (w1 <<< 13)) &&& limbMask,
      ((w1 >>> 38) + (w2 <<< 26)) &&& limbMask, ((w2 >>> 25) + (w3 <<< 39)) &&& limbMask, w3 >>> 12⟩ =
      leNum s_list % 2 ^ 255 := by
    rw [← lenEq]; dsimp only [feVal, val, val4]
    rw [hl0, hl1, hl2, hl3, hl4, hw3]
    have hb0 := ws[0].toNat_lt; have hb1 := ws[1].toNat_lt; have hb2 := ws[2].toNat_lt
    have hw3d := Nat.div_add_mod ws[3].toNat (2 ^ 63)
    have hm3 := Nat.mod_lt ws[3].toNat (by decide : 0 < 2 ^ 63)
    have hmod255 : (ws[0].toNat + 2 ^ 64 * ws[1].toNat + 2 ^ 128 * ws[2].toNat + 2 ^ 192 * ws[3].toNat) % 2 ^ 255 =
        ws[0].toNat + 2 ^ 64 * ws[1].toNat + 2 ^ 128 * ws[2].toNat + 2 ^ 192 * (ws[3].toNat % 2 ^ 63) := by
      have hsplit : ws[0].toNat + 2 ^ 64 * ws[1].toNat + 2 ^ 128 * ws[2].toNat + 2 ^ 192 * ws[3].toNat =
          (ws[0].toNat + 2 ^ 64 * ws[1].toNat + 2 ^ 128 * ws[2].toNat + 2 ^ 192 * (ws[3].toNat % 2 ^ 63)) +
            2 ^ 255 * (ws[3].toNat / 2 ^ 63) := by
        rw [show 2 ^ 192 * ws[3].toNat = 2 ^ 192 * (2 ^ 63 * (ws[3].toNat / 2 ^ 63) + ws[3].toNat % 2 ^ 63) by rw [hw3d]]
        omega
      rw [hsplit, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    dsimp only [w0, w1, w2, w3] at *; rw [hmod255]
    have := Nat.div_add_mod ws[0].toNat (2 ^ 51)
    have := Nat.div_add_mod ws[1].toNat (2 ^ 38)
    have := Nat.div_add_mod ws[2].toNat (2 ^ 25)
    have := Nat.div_add_mod (ws[3].toNat % 2 ^ 63) (2 ^ 12)
    omega
  have hsgn255 : (ws[3] >>> 63).toNat = leNum s_list / 2 ^ 255 := by
    rw [hsgn, ← lenEq]; dsimp only [val4]
    have hb0 := ws[0].toNat_lt; have hb1 := ws[1].toNat_lt; have hb2 := ws[2].toNat_lt
    have hw3d := Nat.div_add_mod ws[3].toNat (2 ^ 63)
    have hm3 := Nat.mod_lt ws[3].toNat (by decide : 0 < 2 ^ 63)
    have hsplit : ws[0].toNat + 2 ^ 64 * ws[1].toNat + 2 ^ 128 * ws[2].toNat + 2 ^ 192 * ws[3].toNat =
        (ws[0].toNat + 2 ^ 64 * ws[1].toNat + 2 ^ 128 * ws[2].toNat + 2 ^ 192 * (ws[3].toNat % 2 ^ 63)) +
          2 ^ 255 * (ws[3].toNat / 2 ^ 63) := by
      rw [show 2 ^ 192 * ws[3].toNat = 2 ^ 192 * (2 ^ 63 * (ws[3].toNat / 2 ^ 63) + ws[3].toNat % 2 ^ 63) by rw [hw3d]]
      omega
    have hlt255 : ws[0].toNat + 2 ^ 64 * ws[1].toNat + 2 ^ 128 * ws[2].toNat +
        2 ^ 192 * (ws[3].toNat % 2 ^ 63) < 2 ^ 255 := by omega
    rw [hsplit, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hlt255, Nat.zero_add]
  let l0 := w0 &&& limbMask; let l1 := ((w0 >>> 51) + (w1 <<< 13)) &&& limbMask
  let l2 := ((w1 >>> 38) + (w2 <<< 26)) &&& limbMask; let l3 := ((w2 >>> 25) + (w3 <<< 39)) &&& limbMask
  let l4 := w3 >>> 12
  let q0 := (l0 + wrapFactor) >>> limbBits; let q1 := (l1 + q0) >>> limbBits
  let q2 := (l2 + q1) >>> limbBits; let q3 := (l3 + q2) >>> limbBits
  let q := (l4 + q3) >>> limbBits
  have h19n : (wrapFactor : UInt64).toNat = 19 := rfl
  rcases hred with ⟨hl0b, hl1b, hl2b, hl3b, hl4b⟩
  change l0.toNat < 2 ^ 51 at hl0b; change l1.toNat < 2 ^ 51 at hl1b
  change l2.toNat < 2 ^ 51 at hl2b; change l3.toNat < 2 ^ 51 at hl3b; change l4.toNat < 2 ^ 51 at hl4b
  have hq0 : q0.toNat = (l0.toNat + 19) / 2 ^ 51 := by
    rw [u64_shr51, u64_add_lt (by rw [h19n]; omega), h19n]
  have hq1 : q1.toNat = (l1.toNat + q0.toNat) / 2 ^ 51 := by
    rw [u64_shr51, u64_add_lt (by omega)]
  have hq2 : q2.toNat = (l2.toNat + q1.toNat) / 2 ^ 51 := by
    rw [u64_shr51, u64_add_lt (by omega)]
  have hq3 : q3.toNat = (l3.toNat + q2.toNat) / 2 ^ 51 := by
    rw [u64_shr51, u64_add_lt (by omega)]
  have hq4 : q.toNat = (l4.toNat + q3.toNat) / 2 ^ 51 := by
    rw [u64_shr51, u64_add_lt (by omega)]
  have hqm := feCanon_q_math l0.toNat l1.toNat l2.toNat l3.toNat l4.toNat hl0b hl1b hl2b hl3b hl4b
  dsimp only at hqm
  rw [← hq0, ← hq1, ← hq2, ← hq3, ← hq4] at hqm
  have hq01 : q = 0 ∨ q = 1 := by
    rcases hqm.2 with h | h
    · left; exact UInt64.toNat_inj.mp h
    · right; exact UInt64.toNat_inj.mp h
  have hok01 : q ^^^ 1 = 0 ∨ q ^^^ 1 = 1 := by
    rcases hq01 with h | h <;> simp [h]
  have hsign01' : (ws[3] >>> 63).toNat = 0 ∨ (ws[3] >>> 63).toNat = 1 := by
    rcases hsign01 with h | h
    · left; rw [h]; rfl
    · right; rw [h]; rfl
  have hok01' : (q ^^^ 1).toNat = 0 ∨ (q ^^^ 1).toNat = 1 := by
    rcases hok01 with h | h
    · left; rw [h]; rfl
    · right; rw [h]; rfl
  have hiff : ((q ^^^ 1).toNat = 1 ↔ leNum s_list % 2 ^ 255 < prime) := by
    rw [← hval255]
    change (q ^^^ 1).toNat = 1 ↔ feVal ⟨l0, l1, l2, l3, l4⟩ < prime
    dsimp only [feVal]
    rcases hq01 with h | h
    · have hz : q.toNat = 0 := by rw [h]; rfl
      have hltp : val l0.toNat l1.toNat l2.toNat l3.toNat l4.toNat < prime := hqm.1.mp hz
      rw [h, show ((0 : UInt64) ^^^ 1).toNat = 1 by decide]
      constructor <;> intro _
      · exact hltp
      · rfl
    · have ho : q.toNat = 1 := by rw [h]; rfl
      have hge : ¬ val l0.toNat l1.toNat l2.toNat l3.toNat l4.toNat < prime := by
        intro hc; exact absurd (hqm.1.mpr hc) (by omega)
      rw [h, show ((1 : UInt64) ^^^ 1).toNat = 0 by decide]
      constructor <;> intro hc
      · exact absurd hc (by decide)
      · exact absurd hc hge
  exact ⟨⟨hl0b, hl1b, hl2b, hl3b, hl4b⟩, hsign01', hok01', hval255, hsgn255, hiff⟩

private theorem feIsZero_post_eq (r : Fe) (v : Nat) (hceq : feVal r = v % prime) :
    (((~~~(r.l0 ||| r.l1 ||| r.l2 ||| r.l3 ||| r.l4) &&&
      ((r.l0 ||| r.l1 ||| r.l2 ||| r.l3 ||| r.l4) - 1)) >>> 63)).toNat =
      if v % prime = 0 then 1 else 0 := by
  let d := r.l0 ||| r.l1 ||| r.l2 ||| r.l3 ||| r.l4
  change (((~~~d &&& (d - 1)) >>> 63)).toNat = if v % prime = 0 then 1 else 0
  rw [ct_isZero64]
  by_cases h0 : d = 0
  · have hl : (r.l0 ||| r.l1 ||| r.l2 ||| r.l3 ||| r.l4) = 0 := h0
    simp only [u64_or_eq_zero] at hl
    have hv : v % prime = 0 := by
      rw [← hceq]; simp only [feVal, val, hl.1.1.1.1, hl.1.1.1.2, hl.1.1.2, hl.1.2, hl.2]; rfl
    simp [h0, hv]
  · have hv : v % prime ≠ 0 := by
      rw [← hceq]; intro hvz
      dsimp only [feVal, val] at hvz
      simp only [Nat.add_eq_zero_iff, Nat.mul_eq_zero,
        show 2 ^ 51 ≠ 0 by decide, show 2 ^ 102 ≠ 0 by decide,
        show 2 ^ 153 ≠ 0 by decide, show 2 ^ 204 ≠ 0 by decide, false_or] at hvz
      apply h0; dsimp only [d]; simp only [u64_or_eq_zero]
      exact ⟨⟨⟨⟨UInt64.toNat_inj.mp hvz.1.1.1.1, UInt64.toNat_inj.mp hvz.1.1.1.2⟩,
        UInt64.toNat_inj.mp hvz.1.1.2⟩, UInt64.toNat_inj.mp hvz.1.2⟩,
        UInt64.toNat_inj.mp hvz.2⟩
    simp [h0, hv]

/-! ## Constant-Time Field Operations -/

section
variable {ℓ : Secrecy}
set_option mp.autoProve false

-- Carry-reduce a 5-limb field element in place.
public mp def feCarry (h : &mut Labeled ℓ Fe)
    requires FeCarryIn h
    ensures FeCarryOut h' ∧ FeWeak h' ∧ feVal h' % prime = feVal h % prime ∧
      (FeCarryOut h → FeReduced h') : Unit := do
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

-- Add two weakly reduced field elements `f + g` into `h` and carry-reduce to weak bounds.
public mp def feAdd (h : &mut Labeled ℓ Fe) (f g : &Labeled ℓ Fe)
    requires FeWeak f ∧ FeWeak g
    ensures FeWeak h' ∧ feVal h' % prime = fadd (feVal f) (feVal g) : Unit := do
  h := ⟨f.l0 +% g.l0, f.l1 +% g.l1, f.l2 +% g.l2, f.l3 +% g.l3, f.l4 +% g.l4⟩
  feCarry (&mut h)

mp prove feAdd by
  mp_vcgen
  mp_case pre =>
    dsimp only [feAdd.Pre, feCarry.Pre, FeWeak, FeCarryIn, FeBound] at *
    rcases h_pre with ⟨⟨_ha0, _ha1, _ha2, _ha3, _ha4⟩, ⟨_hb0, _hb1, _hb2, _hb3, _hb4⟩⟩
    exact ⟨by rw [u64_add_lt (by omega)]; omega, by rw [u64_add_lt (by omega)]; omega,
      by rw [u64_add_lt (by omega)]; omega, by rw [u64_add_lt (by omega)]; omega,
      by rw [u64_add_lt (by omega)]; omega⟩
  mp_case post =>
    dsimp only [feAdd.Pre, feAdd.Post, feCarry.Post, FeWeak, FeBound] at *
    rcases h_pre with ⟨⟨_ha0, _ha1, _ha2, _ha3, _ha4⟩, ⟨_hb0, _hb1, _hb2, _hb3, _hb4⟩⟩
    rcases h_feCarry with ⟨_, hw, hm, _⟩
    refine ⟨hw, ?_⟩
    rw [hm]; dsimp only [feVal, val, fadd]
    rw [u64_add_lt (by omega), u64_add_lt (by omega), u64_add_lt (by omega),
      u64_add_lt (by omega), u64_add_lt (by omega)]
    congr 1; omega

-- Subtract two weakly reduced field elements `f - g` into `h` and carry-reduce to weak bounds.
public mp def feSub (h : &mut Labeled ℓ Fe) (f g : &Labeled ℓ Fe)
    requires FeWeak f ∧ FeWeak g
    ensures FeWeak h' ∧ feVal h' % prime = fsub (feVal f) (feVal g) : Unit := do
  h := ⟨f.l0 +% twoPrime0 -% g.l0, f.l1 +% twoPrimeN -% g.l1, f.l2 +% twoPrimeN -% g.l2,
     f.l3 +% twoPrimeN -% g.l3, f.l4 +% twoPrimeN -% g.l4⟩
  feCarry (&mut h)

mp prove feSub by
  mp_vcgen
  mp_case pre =>
    dsimp only [feSub.Pre, feCarry.Pre] at *
    exact (feSub_pre_eq f g h_pre.1 h_pre.2).1
  mp_case post =>
    dsimp only [feSub.Pre, feSub.Post, feCarry.Post] at *
    rcases h_feCarry with ⟨_, hw, hm, _⟩
    exact ⟨hw, by rw [hm, (feSub_pre_eq f g h_pre.1 h_pre.2).2]⟩

-- Negate a weakly reduced field element `-f` into `h`.
public mp def feNeg (h : &mut Labeled ℓ Fe) (f : &Labeled ℓ Fe)
    requires FeWeak f
    ensures FeWeak h' ∧ feVal h' % prime = fneg (feVal f) : Unit := do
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
    exact ⟨hw, by rw [hm]; rfl⟩

-- Constant-time conditional overwrite (`if c = 0 then dst else src`).
public mp def feCmov (dst : &mut Labeled ℓ Fe) (src : &Labeled ℓ Fe) (c : Labeled ℓ UInt64)
    requires c = 0 ∨ c = 1
    ensures dst' = if c = 0 then dst else src : Unit := do
  let mask := 0 -% c
  dst := ⟨(mask &&& (dst.l0 ^^^ src.l0)) ^^^ dst.l0,
    (mask &&& (dst.l1 ^^^ src.l1)) ^^^ dst.l1,
    (mask &&& (dst.l2 ^^^ src.l2)) ^^^ dst.l2,
    (mask &&& (dst.l3 ^^^ src.l3)) ^^^ dst.l3,
    (mask &&& (dst.l4 ^^^ src.l4)) ^^^ dst.l4⟩

mp prove feCmov by
  mp_vcgen
  dsimp only [feCmov.Pre, feCmov.Post] at *
  rcases h_pre with hc | hc
  · change c.toNat = (0 : UInt64).toNat at hc
    have := UInt64.toNat_inj.mp hc; subst this; simp
  · change c.toNat = (1 : UInt64).toNat at hc
    have := UInt64.toNat_inj.mp hc; subst this
    rw [ct_xor_select 1 (Or.inr rfl), ct_xor_select 1 (Or.inr rfl),
      ct_xor_select 1 (Or.inr rfl), ct_xor_select 1 (Or.inr rfl), ct_xor_select 1 (Or.inr rfl)]
    simp

-- Constant-time conditional swap of two field elements (`if swap = 1` then swap else leave).
public mp def feCswap (a b : &mut Labeled ℓ Fe) (swap : Labeled ℓ UInt64)
    requires swap = 0 ∨ swap = 1
    ensures a' = (if swap = 1 then b else a) ∧ b' = (if swap = 1 then a else b) : Unit := do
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
      subst h0; simp [h_feCmov, h_feCmov_2]
    · have h1 : swap = 1 := UInt64.toNat_inj.mp hc
      subst h1; simp [h_feCmov, h_feCmov_2]

-- Compute one 5-term schoolbook column sum in split 53-bit accumulators.
public mp def mulCol (lo hi : &mut Labeled ℓ UInt64)
    (x0 x1 x2 x3 x4 y0 y1 y2 y3 y4 : Labeled ℓ UInt64)
    requires MulColPre x0 x1 x2 x3 x4 y0 y1 y2 y3 y4
    ensures MulColPost x0 x1 x2 x3 x4 y0 y1 y2 y3 y4 lo' hi' : Unit := do
  let mask53 : Labeled ℓ UInt64 := 0x1fffffffffffff
  lo := ((x0 *% y0) &&& mask53) +% ((x1 *% y1) &&& mask53) +%
    ((x2 *% y2) &&& mask53) +% ((x3 *% y3) &&& mask53) +% ((x4 *% y4) &&& mask53)
  hi := mulHi (x0 <<< splitShift) y0 +% mulHi (x1 <<< splitShift) y1 +%
    mulHi (x2 <<< splitShift) y2 +% mulHi (x3 <<< splitShift) y3 +%
    mulHi (x4 <<< splitShift) y4

mp prove mulCol by
  mp_vcgen
  mp_case obligation => simp_all [Scalar.toNat]
  mp_case post =>
    dsimp only [mulCol.Pre, mulCol.Post] at *
    exact mulCol_post_eq x0 x1 x2 x3 x4 y0 y1 y2 y3 y4 h_pre

-- Multiply two loose field elements `f * g` into `h` and carry-reduce to weak bounds.
public mp def feMul (h : &mut Labeled ℓ Fe) (f g : &Labeled ℓ Fe)
    requires FeLoose f ∧ FeLoose g
    ensures FeWeak h' ∧ feVal h' % prime = fmul (feVal f) (feVal g) : Unit := do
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
  all_goals dsimp only [feMul.Pre, feMul.Post, MulColPre, FeLoose, FeBound] at *
  · rcases h_pre with ⟨⟨ha0, ha1, ha2, ha3, ha4⟩, ⟨_hb0, hb1, hb2, hb3, hb4⟩⟩
    have h19 : ∀ w : UInt64, w.toNat < 2 ^ 53 → (w * wrapFactor).toNat < 2 ^ 58 := fun w hw => by
      have h19n : (wrapFactor : UInt64).toNat = 19 := rfl
      rw [u64_mul_lt (by rw [h19n]; omega), h19n]; omega
    exact ⟨ha0, ha1, ha2, ha3, ha4, by omega, h19 g.l4 hb4, h19 g.l3 hb3, h19 g.l2 hb2, h19 g.l1 hb1⟩
  · rcases h_pre with ⟨⟨ha0, ha1, ha2, ha3, ha4⟩, ⟨_hb0, _hb1, hb2, hb3, hb4⟩⟩
    have h19 : ∀ w : UInt64, w.toNat < 2 ^ 53 → (w * wrapFactor).toNat < 2 ^ 58 := fun w hw => by
      have h19n : (wrapFactor : UInt64).toNat = 19 := rfl
      rw [u64_mul_lt (by rw [h19n]; omega), h19n]; omega
    exact ⟨ha0, ha1, ha2, ha3, ha4, by omega, by omega, h19 g.l4 hb4, h19 g.l3 hb3, h19 g.l2 hb2⟩
  · rcases h_pre with ⟨⟨ha0, ha1, ha2, ha3, ha4⟩, ⟨_hb0, _hb1, _hb2, hb3, hb4⟩⟩
    have h19 : ∀ w : UInt64, w.toNat < 2 ^ 53 → (w * wrapFactor).toNat < 2 ^ 58 := fun w hw => by
      have h19n : (wrapFactor : UInt64).toNat = 19 := rfl
      rw [u64_mul_lt (by rw [h19n]; omega), h19n]; omega
    exact ⟨ha0, ha1, ha2, ha3, ha4, by omega, by omega, by omega, h19 g.l4 hb4, h19 g.l3 hb3⟩
  · rcases h_pre with ⟨⟨ha0, ha1, ha2, ha3, ha4⟩, ⟨_hb0, _hb1, _hb2, _hb3, hb4⟩⟩
    have h19 : ∀ w : UInt64, w.toNat < 2 ^ 53 → (w * wrapFactor).toNat < 2 ^ 58 := fun w hw => by
      have h19n : (wrapFactor : UInt64).toNat = 19 := rfl
      rw [u64_mul_lt (by rw [h19n]; omega), h19n]; omega
    exact ⟨ha0, ha1, ha2, ha3, ha4, by omega, by omega, by omega, by omega, h19 g.l4 hb4⟩
  · rcases h_pre with ⟨⟨ha0, ha1, ha2, ha3, ha4⟩, ⟨_hb0, _hb1, _hb2, _hb3, _hb4⟩⟩
    exact ⟨ha0, ha1, ha2, ha3, ha4, by omega, by omega, by omega, by omega, by omega⟩
  · exact feMul_post_eq f g _ _ _ _ _ _ _ _ _ _ h_pre.1 h_pre.2
      h_mulCol h_mulCol_2 h_mulCol_3 h_mulCol_4 h_mulCol_5

-- Square a loose field element `f * f` into `h`.
public mp def feSq (h : &mut Labeled ℓ Fe) (f : &Labeled ℓ Fe)
    requires FeLoose f
    ensures FeWeak h' ∧ feVal h' % prime = fmul (feVal f) (feVal f) : Unit :=
  feMul (&mut h) (&f) (&f)

mp prove feSq by
  mp_vcgen
  mp_case pre => dsimp only [feSq.Pre, feMul.Pre] at *; exact ⟨h_pre, h_pre⟩
  mp_case post => dsimp only [feSq.Post, feMul.Post] at *; exact h_feMul

-- Multiply a weakly reduced field element by `121665` (`a24` of Curve25519).
public mp def feMulA24 (h : &mut Labeled ℓ Fe) (f : &Labeled ℓ Fe)
    requires FeWeak f
    ensures FeWeak h' ∧ feVal h' % prime = fmul (feVal f) 121665 : Unit := do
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
public mp def feCanon (h : &mut Labeled ℓ Fe)
    requires FeWeak h
    ensures FeReduced h' ∧ feVal h' < prime ∧ feVal h' = feVal h % prime : Unit := do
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
  all_goals dsimp only [feCanon.Pre, feCanon.Post, feCarry.Pre, feCarry.Post] at *
  · exact feCarryIn_of_weak h_pre
  · exact feCarryIn_of_weak h_feCarry.2.1
  · rcases h_feCarry with ⟨hco1, _, hm1, _⟩
    rcases h_feCarry_2 with ⟨_, _, hm2, hred⟩
    have key := feCanon_post_eq _ (hred hco1)
    exact ⟨key.1, key.2.1, by rw [key.2.2, hm2, hm1]⟩

-- Constant-time zero test (`1` if `feVal f ≡ 0 (mod prime)`, else `0`).
public mp def feIsZero (f : &Labeled ℓ Fe)
    requires FeWeak f
    ensures result = if feVal f % prime = 0 then 1 else 0 : Labeled ℓ UInt64 := do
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
public mp def feEq (f g : &Labeled ℓ Fe)
    requires FeWeak f ∧ FeWeak g
    ensures result = if feVal f % prime = feVal g % prime then 1 else 0 : Labeled ℓ UInt64 := do
  let mut diff : Labeled ℓ Fe := ⟨0, 0, 0, 0, 0⟩
  feSub (&mut diff) (&f) (&g)
  return feIsZero (&diff)

mp prove feEq by
  mp_vcgen
  mp_case pre =>
    dsimp only [feEq.Pre, feSub.Pre, feIsZero.Pre, feSub.Post] at *
    first | exact h_pre | exact h_feSub.1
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
        · rw [Nat.mod_eq_of_lt (by omega)]; omega
        · have : feVal f % prime + prime - feVal g % prime =
              (feVal f % prime - feVal g % prime) + prime * 1 := by omega
          rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]; omega
      simp [heq, hnz]

-- Constant-time modular exponentiation over the low `min bits 256` bits of `e`.
public mp def fePowBits (out : &mut Labeled ℓ Fe) (base : &Labeled ℓ Fe) (e : &Arr UInt64 4)
    (bits : usize) (init : &Labeled ℓ Fe)
    requires FeWeak base ∧ FeWeak init ∧ bits ≤ 256
    ensures FeWeak out' ∧
      feVal out' % prime = powBits (feVal base) (val4 e) bits (feVal init) % prime : Unit := do
  out := init
  let mut sq : Labeled ℓ Fe := ⟨0, 0, 0, 0, 0⟩
  let mut mul : Labeled ℓ Fe := ⟨0, 0, 0, 0, 0⟩
  for i in 0...<min bits 256 invariant pref _ =>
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
  all_goals try dsimp only [fePowBits.Pre, fePowBits.Post, feSq.Pre, feSq.Post,
    feMul.Pre, feMul.Post, feCmov.Pre, feCmov.Post] at *
  mp_case loop_entry => exact ⟨h_pre.2.1, rfl⟩
  mp_case obligation.loop_step =>
    exfalso
    have hsp := Range.split_eq hsplit
    simp only [Scalar.toNat_usize] at *
    have _h1 : Scalar.toNat (1 : usize) = 1 := rfl
    have _h64 : Scalar.toNat (64 : usize) = 64 := rfl
    have _hsm : 64 ≤ sizeMax := by decide
    have h_ibits : i < bits := Nat.lt_of_not_le fun h => h_else (decide_eq_true h)
    have _hk_lt : bits - 1 - i < 256 := by omega
    have _hmod : (bits - 1 - i) % 64 ≤ sizeMax := by omega
    have _hsh : Scalar.toNat (UInt64.ofNat ((bits - 1 - i) % 64)) < 64 := by
      rw [Scalar.toNat_u64, u64_ofNat_toNat (by omega)]; exact Nat.mod_lt _ (by decide)
    first | contradiction | omega
  mp_case pre =>
    first
    | exact feLoose_of_weak hinv.1
    | exact ⟨feLoose_of_weak h_feSq.1, feLoose_of_weak h_pre.1⟩
    | (have _h_ibits : i < bits := Nat.lt_of_not_le fun h => h_else (decide_eq_true h)
       have hlt256 : bits - 1 - i < 256 := by omega
       have hvb := val4_bit e hlt256
       rcases Nat.lt_or_ge ((val4 e / 2 ^ (bits - 1 - i)) % 2) 1 with h0 | h1
       · left; rw [hvb]; exact Nat.eq_zero_of_le_zero (by omega)
       · right; rw [hvb]; have := Nat.mod_lt (val4 e / 2 ^ (bits - 1 - i)) (by decide : 0 < 2); omega)
  mp_case loop_step.i.then =>
    have hsp := (Range.split_eq hsplit).1
    simp only [Scalar.toNat_usize, Nat.zero_add] at hsp
    have hlen256 := length_range_usize 256
    have hbi : bits ≤ i := of_decide_eq_true h_then
    have _ := h_pre.2.2.1
    rw [hlen256, show min bits 256 - 256 = 0 by omega]
    rw [show min bits 256 - pref.length = 0 by omega] at hinv
    exact hinv
  mp_case loop_step.i.else =>
    have hsp := (Range.split_eq hsplit).1
    simp only [Scalar.toNat_usize, Nat.zero_add] at hsp
    have h_ibits : i < bits := Nat.lt_of_not_le fun h => h_else (decide_eq_true h)
    have hlt256 : bits - 1 - i < 256 := by omega
    have hvb := val4_bit e hlt256
    have hm1 : min bits 256 - pref.length = (bits - 1 - i) + 1 := by
      have := h_pre.2.2.1; omega
    have hm2 : min bits 256 - (pref ++ [i]).length = bits - 1 - i := by
      have := h_pre.2.2.1; rw [List.length_append, List.length_singleton]; omega
    have hinv2 := hinv.2
    rw [hm1, powBits] at hinv2
    constructor
    · rw [h_feCmov]; split
      · exact h_feSq.1
      · exact h_feMul.1
    · rw [h_feCmov, hm2, ← hinv2]
      by_cases hb0 : ((e[(bits - 1 - i) / 64] >>> UInt64.ofNat ((bits - 1 - i) % 64)) &&& 1).toNat = 0
      · have _hb0' : (val4 e / 2 ^ (bits - 1 - i)) % 2 = 0 := by
          rw [← hvb, hb0]
        have hbne : (val4 e / 2 ^ (bits - 1 - i)) % 2 ≠ 1 := by omega
        rw [if_pos hb0, if_neg hbne, ← h_feSq.2, powBits_mod]
      · have hb1' : (val4 e / 2 ^ (bits - 1 - i)) % 2 = 1 := by
          have := Nat.mod_lt (val4 e / 2 ^ (bits - 1 - i)) (by decide : 0 < 2)
          omega
        have hmod_mul : ∀ x y : Nat, fmul x y = fmul (x % prime) y := fun x y => by
          simp only [fmul, mod_mul_left]
        rw [if_neg hb0, if_pos hb1']
        conv => lhs; rw [← powBits_mod, h_feMul.2, hmod_mul, h_feSq.2]
  mp_case loop_exit =>
    have hlen256 := length_range_usize 256
    rw [hlen256] at hinv
    have hmin_le : min bits 256 ≤ 256 := Nat.min_le_right _ _
    have hm0 : min bits 256 - 256 = 0 := by omega
    have hm1 : min bits 256 = bits := Nat.min_eq_left h_pre.2.2.1
    rw [hm0, powBits, hm1] at hinv
    exact ⟨hinv.1, hinv.2⟩

-- Field inverse `z^(p - 2) mod p` into `out` (yields `0` when `z ≡ 0`).
public mp def feInvert (out : &mut Labeled ℓ Fe) (z : &Labeled ℓ Fe)
    requires FeWeak z
    ensures FeWeak out' ∧ feVal out' % prime = finv (feVal z) : Unit := do
  let e : Arr UInt64 4 :=
    #v[0xffffffffffffffeb, 0xffffffffffffffff, 0xffffffffffffffff, 0x7fffffffffffffff]
  let one : Labeled ℓ Fe := ⟨1, 0, 0, 0, 0⟩
  fePowBits (&mut out) (&z) (&e) 255 (&one)

mp prove feInvert by
  mp_vcgen
  mp_case pre =>
    dsimp only [feInvert.Pre, fePowBits.Pre] at *
    refine ⟨h_pre, ?_, by decide⟩
    dsimp only [FeWeak, FeBound, Scalar.toNat_u64]; exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  mp_case post =>
    dsimp only [feInvert.Post, fePowBits.Post] at *
    rcases h_fePowBits with ⟨hw, hm⟩
    refine ⟨hw, ?_⟩
    have hev : val4 #v[0xffffffffffffffeb, 0xffffffffffffffff, 0xffffffffffffffff, 0x7fffffffffffffff] = prime - 2 := by
      decide
    have h1 : feVal ⟨1, 0, 0, 0, 0⟩ = 1 := rfl
    dsimp only [finv]
    rw [hev, h1, ← powBits_base_mod (feVal z), show (255 : Nat) = 254 + 1 by rfl,
      Nat.mod_eq_of_lt (powBits_lt_prime _ _ _ _)] at hm
    exact hm

-- Compute `z^((p - 5) / 8) mod p` into `out`, used in RFC 8032 point decompression.
public mp def fePow2523 (out : &mut Labeled ℓ Fe) (z : &Labeled ℓ Fe)
    requires FeWeak z
    ensures FeWeak out' ∧ feVal out' % prime = fpow2523 (feVal z) : Unit := do
  let e : Arr UInt64 4 :=
    #v[0xfffffffffffffffd, 0xffffffffffffffff, 0xffffffffffffffff, 0x0fffffffffffffff]
  let one : Labeled ℓ Fe := ⟨1, 0, 0, 0, 0⟩
  fePowBits (&mut out) (&z) (&e) 252 (&one)

mp prove fePow2523 by
  mp_vcgen
  mp_case pre =>
    dsimp only [fePow2523.Pre, fePowBits.Pre] at *
    refine ⟨h_pre, ?_, by decide⟩
    dsimp only [FeWeak, FeBound, Scalar.toNat_u64]; exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  mp_case post =>
    dsimp only [fePow2523.Post, fePowBits.Post] at *
    rcases h_fePowBits with ⟨hw, hm⟩
    refine ⟨hw, ?_⟩
    have hev : val4 #v[0xfffffffffffffffd, 0xffffffffffffffff, 0xffffffffffffffff, 0x0fffffffffffffff] =
        (prime - 5) / 8 := by decide
    have h1 : feVal ⟨1, 0, 0, 0, 0⟩ = 1 := rfl
    dsimp only [fpow2523]
    rw [hev, h1, ← powBits_base_mod (feVal z), show (252 : Nat) = 251 + 1 by rfl,
      Nat.mod_eq_of_lt (powBits_lt_prime _ _ _ _)] at hm
    exact hm

-- Encode a weakly reduced field element into canonical little-endian 32-byte form.
public mp def feEncode (out : &mut Arr (Labeled ℓ UInt8) 32) (f : &Labeled ℓ Fe)
    requires FeWeak f
    ensures out'.toList = leBytes 32 (feVal f % prime) : Unit := do
  let mut c : Labeled ℓ Fe := f
  feCanon (&mut c)
  let w0 := c.l0 +% (c.l1 <<< 51)
  let w1 := (c.l1 >>> 13) +% (c.l2 <<< 38)
  let w2 := (c.l2 >>> 26) +% (c.l3 <<< 25)
  let w3 := (c.l3 >>> 39) +% (c.l4 <<< 12)
  let ws : Arr (Labeled ℓ UInt64) 4 := #v[w0, w1, w2, w3]
  for i in 0...<32 invariant pref _ =>
      True ∧ ∀ j (h : j < 32), out'[j] = if j < pref.length then
        UInt8.ofNat ((feVal f % prime / 256 ^ j) % 256) else out[j] do
    out[i] := ((ws[i / 8] >>> ((i % 8).toUInt64 *% 8)) &&& 0xff).toUInt8

mp prove feEncode by
  mp_vcgen
  all_goals try dsimp only [feEncode.Pre, feEncode.Post, feCanon.Pre, feCanon.Post] at *
  mp_case pre => exact h_pre
  mp_case loop_entry => intro j hj; simp
  mp_case obligation.loop_step =>
    exfalso
    have hsp := Range.split_eq hsplit
    simp only [Scalar.toNat_usize] at hsp
    have _h0 : Scalar.toNat (0 : usize) = 0 := rfl
    have _h32 : Scalar.toNat (32 : usize) = 32 := rfl
    have _h8 : Scalar.toNat (8 : usize) = 8 := rfl
    have h8n : (8 : UInt64).toNat = 8 := rfl
    have _hlt32 : i < 32 := by omega
    have _himod : i % 8 ≤ sizeMax := by
      have _hsm : 8 ≤ sizeMax := by decide
      omega
    have _hsh : Scalar.toNat ((i % 8).toUInt64 * 8) < 64 := by
      rw [Scalar.toNat_u64, u64_mul_lt (by rw [u64_ofNat_toNat (by omega), h8n]; omega),
        u64_ofNat_toNat (by omega), h8n]; omega
    try simp only [UInt64.toNat_and, show (255 : UInt64).toNat = 2 ^ 8 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod] at *
    first
    | contradiction
    | exact absurd (Nat.lt_of_lt_of_eq (Nat.mod_lt _ (by decide : 0 < 2 ^ 8)) (by decide : 2 ^ 8 = 256)) (by assumption)
    | omega
  mp_case obligation =>
    exfalso
    have _ : (51 : UInt64).toNat = 51 := rfl
    have _ : (13 : UInt64).toNat = 13 := rfl
    have _ : (38 : UInt64).toNat = 38 := rfl
    have _ : (26 : UInt64).toNat = 26 := rfl
    have _ : (25 : UInt64).toNat = 25 := rfl
    have _ : (39 : UInt64).toNat = 39 := rfl
    have _ : (12 : UInt64).toNat = 12 := rfl
    simp only [Scalar.toNat_u64] at *
    omega
  mp_case loop_step =>
    have hsp := (Range.split_eq hsplit).1
    simp only [Scalar.toNat_usize, Nat.zero_add] at hsp
    intro j hj
    rw [Vector.getElem_set]
    by_cases hji : j = pref.length
    · subst hji; rw [List.length_append, List.length_singleton]
      have hws := feEncode_words _ h_feCanon.1
      rw [h_feCanon.2.2] at hws
      have hbe := feEncode_byte_eq _ _ hws (by omega)
      simp only [hsp, ↓reduceIte, show pref.length < pref.length + 1 by omega]; exact hbe
    · rw [List.length_append, List.length_singleton, hinv.2 j hj]
      simp only [hsp, show ¬(pref.length = j) from fun h => hji h.symm, ↓reduceIte]
      by_cases hlt : j < pref.length
      · have hlt1 : j < pref.length + 1 := by omega
        simp [hlt, hlt1]
      · have hlt1 : ¬(j < pref.length + 1) := by omega
        simp [hlt, hlt1]
  mp_case loop_exit =>
    have hlen32 : ({ lo := 0, hi := 32 } : Range usize).toList.length = 32 := by decide
    refine List.ext_getElem (by rw [Vector.length_toList, leBytes_length]) fun i hi1 _ => ?_
    have hi32 : i < 32 := by simpa using hi1
    have hget := hinv.2 i hi32
    rw [hlen32] at hget
    rw [Vector.getElem_toList, hget, leBytes_getElem 32 (feVal f % prime) i hi32]
    exact if_pos hi32

-- Decode 32 little-endian bytes into `y`, `signOut`, and canonical `< prime` flag (`1` iff `< prime`).
public mp def feDecode255 (y : &mut Labeled ℓ Fe) (signOut : &mut Labeled ℓ UInt64)
    (s : &Arr (Labeled ℓ UInt8) 32)
    ensures FeReduced y' ∧ (signOut' = 0 ∨ signOut' = 1) ∧ (result = 0 ∨ result = 1) ∧
      feVal y' = leNum s.toList % 2 ^ 255 ∧ signOut' = leNum s.toList / 2 ^ 255 ∧
      (result = 1 ↔ leNum s.toList % 2 ^ 255 < prime) : Labeled ℓ UInt64 := do
  let mut ws : Arr (Labeled ℓ UInt64) 4 := .replicate 4 0
  for i in 0...<32 invariant pref _ =>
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
    have _h0 : Scalar.toNat (0 : usize) = 0 := rfl
    have _h32 : Scalar.toNat (32 : usize) = 32 := rfl
    have _h8 : Scalar.toNat (8 : usize) = 8 := rfl
    have h8n : (8 : UInt64).toNat = 8 := rfl
    have _hlt32 : i < 32 := by omega
    have _himod : i % 8 ≤ sizeMax := by
      have _hsm : 8 ≤ sizeMax := by decide
      omega
    have _hsh : Scalar.toNat ((i % 8).toUInt64 * 8) < 64 := by
      rw [Scalar.toNat_u64, u64_mul_lt (by rw [u64_ofNat_toNat (by omega), h8n]; omega),
        u64_ofNat_toNat (by omega), h8n]; omega
    first | contradiction | omega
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
    have hs := feDecode_step_math ws' s (by omega) hinv.1 hinv.2
    simpa only [← hsp] using hs
  mp_case loop_exit =>
    have hlen32 : ({ lo := 0, hi := 32 } : Range usize).toList.length = 32 := by decide
    rw [hlen32] at hinv
    rw [List.take_of_length_le (by simp)] at hinv
    have hlt256 : leNum s.toList < 2 ^ 256 := by
      rw [← hinv.2]; dsimp only [val4]
      have h0 := hinv.1 0 (by decide); have h1 := hinv.1 1 (by decide)
      have h2 := hinv.1 2 (by decide); have h3 := hinv.1 3 (by decide)
      simp at h0 h1 h2 h3; omega
    exact feDecode_post_eq _ s.toList hinv.2 hlt256

end

end Millipede.Lib.Crypto.Field25519

mp unit

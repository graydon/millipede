module

public import Millipede.Meta

/-!
# ML-KEM-768 arithmetic and NTT

This module implements constant-time arithmetic modulo 3329, the 256-point forward and inverse
Number Theoretic Transforms of FIPS 203, and basecase multiplication in the NTT domain. Every
`mp def` is checked with `set_option mp.constantTime true` and proved overflow-free and equal to
its specification.

Montgomery reduction with `R = 2^16` keeps twiddle factors scaled in `zetasTab` so each butterfly
computes `(zeta * x) % 3329` within canonical `[0, 3329)` bounds, and Barrett reduction with
`10321339 / 2^35` reduces products up to `2^32` in constant time.
-/

set_option experimental.vcgen true
set_option mp.constantTime true

namespace Millipede.Lib.Crypto.MlKem

open Millipede
-- Secrecy label variable for constant-time polymorphic functions.
variable {ℓ : Secrecy}

/-! ## Parameters and Montgomery/Barrett constants -/

/-- The ML-KEM prime modulus `q = 3329`. -/
public abbrev q : Nat :=
  3329

/-- The modulus as a 64-bit word. -/
public abbrev qU64 : UInt64 :=
  3329

/-- The polynomial degree `n = 256`. -/
public abbrev nPoly : Nat :=
  256

/-- The Montgomery radix `R = 2^16`. -/
public abbrev montR : Nat :=
  65536

/-- `-q^(-1) mod 2^16`, satisfying `3329 * 3327 ≡ -1 (mod 2^16)`. -/
public abbrev montQInv : UInt64 :=
  3327

/-- `R^(-1) mod 3329`. -/
public abbrev montRInv : Nat :=
  169

/-- `R^2 mod 3329`, used to enter the Montgomery domain. -/
public abbrev montR2 : UInt64 :=
  1353

/-- `floor(2^35 / 3329)` for constant-time Barrett reduction. -/
public abbrev barrettMul : UInt64 :=
  10321339

/-- Right shift for Barrett reduction. -/
public abbrev barrettShift : UInt64 :=
  35

/-- `128^(-1) mod 3329` for inverse NTT scaling. -/
public abbrev inv128 : Nat :=
  3303

/-- `(128^(-1) * 2^16) mod 3329` for Montgomery inverse NTT scaling. -/
public abbrev inv128Mont : UInt64 :=
  512

/-- A 256-coefficient polynomial with secrecy label `ℓ`. -/
public abbrev Poly (ℓ : Secrecy) :=
  Arr (Labeled ℓ UInt64) 256

/-- A 256-coefficient polynomial whose entries are all canonical modulo 3329. -/
@[expose]
public def PolyBound (f : Vector UInt64 256) : Prop :=
  ∀ i (hi : i < 256), f[i].toNat < q

/-- The coefficient list of a polynomial as a 256-element `Vector Nat`. -/
@[expose]
public def polyCoeffs (f : Vector UInt64 256) : Vector Nat 256 :=
  f.map UInt64.toNat

/-- Coefficient `i` of a `Vector Nat 256`, or 0 past the end. -/
@[expose]
public def coeffN (v : Vector Nat 256) (i : Nat) : Nat :=
  if h : i < 256 then v[i] else 0

/-- Coefficient `i` of a `Vector UInt64 256` as a natural number, or 0 past the end. -/
@[expose]
public def coeff (v : Vector UInt64 256) (i : Nat) : Nat :=
  if h : i < 256 then v[i].toNat else 0

@[simp]
public theorem coeffN_eq (v : Vector Nat 256) (i : Nat) (hi : i < 256) : coeffN v i = v[i] := by
  simp [coeffN, hi]

@[simp]
public theorem coeff_eq (v : Vector UInt64 256) (i : Nat) (hi : i < 256) :
    coeff v i = v[i].toNat := by simp [coeff, hi]

@[simp]
public theorem getElem_polyCoeffs (f : Vector UInt64 256) (i : Nat) (hi : i < 256) :
    (polyCoeffs f)[i] = f[i].toNat := by simp [polyCoeffs]

@[simp]
public theorem coeffN_polyCoeffs (f : Vector UInt64 256) (i : Nat) :
    coeffN (polyCoeffs f) i = coeff f i := by
  by_cases hi : i < 256
  · simp [hi]
  · simp [coeffN, coeff, hi]

/-! ## Twiddle factor table -/

/-- Reverse the low 7 bits of `r`. -/
@[expose]
public def bitRev7 (r : Nat) : Nat :=
  (r % 2) * 64 + (r / 2 % 2) * 32 + (r / 4 % 2) * 16 + (r / 8 % 2) * 8 + (r / 16 % 2) * 4 +
    (r / 32 % 2) * 2 +
    (r / 64 % 2)

/-- The `i`-th FIPS 203 twiddle factor `17^(bitRev7 i) mod 3329`. -/
@[expose]
public def zetaNat (i : Nat) : Nat :=
  (17 ^ bitRev7 i) % q

/-- The `i`-th twiddle factor in Montgomery form `(zetaNat i * 2^16) mod 3329`. -/
@[expose]
public def zetaMontNat (i : Nat) : Nat :=
  (zetaNat i * montR) % q

/-- The basecase multiplication root `17^(2 * bitRev7 i + 1) mod 3329`. -/
@[expose]
public def gammaNat (i : Nat) : Nat :=
  (17 ^ (2 * bitRev7 i + 1)) % q

/-- The 128 precomputed Montgomery twiddle factors of FIPS 203. -/
mp table zetasTab : Arr UInt64 128 := Arr.ofFn fun i => (zetaMontNat i).toUInt64

public theorem zetasTab_toNat (i : Nat) (hi : i < 128) : zetasTab[i].toNat = zetaMontNat i := by
  rw [zetasTab.get i hi]
  have hlt : zetaMontNat i < q := Nat.mod_lt _ (by decide)
  exact UInt64.toNat_ofNat_of_lt' (Nat.lt_trans hlt (by decide))

public theorem zetaNat_lt (i : Nat) : zetaNat i < q :=
  Nat.mod_lt _ (by decide)

public theorem zetaMontNat_lt (i : Nat) : zetaMontNat i < q :=
  Nat.mod_lt _ (by decide)

public theorem gammaNat_lt (i : Nat) : gammaNat i < q :=
  Nat.mod_lt _ (by decide)

public theorem zetaMont_mul_RInv (i : Nat) : (zetaMontNat i * montRInv) % q = zetaNat i := by
  have hlt := zetaNat_lt i
  rw [zetaMontNat, Nat.mod_mul_mod, Nat.mul_assoc, ←
    Nat.mul_mod_mod (zetaNat i) (montR * montRInv) q,
    show (montR * montRInv) % q = 1 from by decide, Nat.mul_one, Nat.mod_eq_of_lt hlt]

/-! ## Pure arithmetic lemmas -/

/-- Branchless conditional addition of `3329` after subtracting `b ≤ 3329` from `a < b + 3329`. -/
private theorem toNat_sub_condAddQ (a b : UInt64) (ha : a.toNat < b.toNat + 3329)
    (hb : b.toNat ≤ 3329) :
    ((a - b) + ((3329 : UInt64) &&& ((0 : UInt64) - ((a - b) >>> (63 : UInt64))))).toNat =
      if b.toNat ≤ a.toNat then a.toNat - b.toNat else a.toNat + 3329 - b.toNat := by
  let d : UInt64 := a - b
  let mask : UInt64 := (0 : UInt64) - (d >>> (63 : UInt64))
  change (d + ((3329 : UInt64) &&& mask)).toNat = _
  by_cases hge : b.toNat ≤ a.toNat
  · have hd : d.toNat = a.toNat - b.toNat :=
      UInt64.toNat_sub_of_le a b (UInt64.le_iff_toNat_le.mpr hge)
    have hshr : (d >>> (63 : UInt64)).toNat = 0 := by
      rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow,
        show (63 : UInt64).toNat % 64 = 63 from rfl, hd]
      exact Nat.div_eq_of_lt (by omega)
    have hmask : mask = 0 :=
      UInt64.toNat_inj.mp
        (by
          rw [UInt64.toNat_sub_of_le 0 _ (UInt64.le_iff_toNat_le.mpr (by simp [hshr])), hshr]
          decide)
    rw [ite_eq_left hge, UInt64.toNat_add, hd,
      show ((3329 : UInt64) &&& mask).toNat = 0 by simp [hmask], Nat.add_zero,
      Nat.mod_eq_of_lt (by omega)]
  · have hd : d.toNat = 2 ^ 64 - b.toNat + a.toNat := by
      rw [UInt64.toNat_sub, Nat.mod_eq_of_lt (by omega)]
    have hshr : (d >>> (63 : UInt64)).toNat = 1 := by
      rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow,
        show (63 : UInt64).toNat % 64 = 63 from rfl, hd]
      omega
    have hmask : mask.toNat = 2 ^ 64 - 1 := by
      rw [UInt64.toNat_sub, hshr, show (0 : UInt64).toNat = 0 from rfl,
        Nat.mod_eq_of_lt (by decide)]
    have hand : ((3329 : UInt64) &&& mask).toNat = 3329 := by
      rw [UInt64.toNat_and, show (3329 : UInt64).toNat = 3329 from rfl, hmask,
        Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by decide)]
    rw [ite_eq_right hge, UInt64.toNat_add,
      show d.toNat + ((3329 : UInt64) &&& mask).toNat = 2 ^ 64 + (a.toNat + 3329 - b.toNat) by
        omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

/-- Branchless conditional subtraction of `3329` from `u < 2 * 3329`. -/
public theorem toNat_condSubQ (u : UInt64) (hu : u.toNat < 2 * 3329) :
    ((u - (3329 : UInt64)) +
            ((3329 : UInt64) &&&
              ((0 : UInt64) - ((u - (3329 : UInt64)) >>> (63 : UInt64))))).toNat <
        3329 ∧
      ((u - (3329 : UInt64)) +
            ((3329 : UInt64) &&&
              ((0 : UInt64) - ((u - (3329 : UInt64)) >>> (63 : UInt64))))).toNat =
        u.toNat % 3329 := by
  have h3329 : (3329 : UInt64).toNat = 3329 := rfl
  rw [toNat_sub_condAddQ u 3329 (by omega) (by omega), h3329]
  by_cases hge : 3329 ≤ u.toNat
  · rw [ite_eq_left hge, Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
    exact ⟨by omega, rfl⟩
  · rw [ite_eq_right hge, Nat.add_sub_cancel, Nat.mod_eq_of_lt (by omega)]
    exact ⟨by omega, rfl⟩

/-- Branchless modular subtraction `a - b mod 3329` for `a, b < 3329`. -/
public theorem toNat_subQ (a b : UInt64) (ha : a.toNat < 3329) (hb : b.toNat < 3329) :
    ((a - b) + ((3329 : UInt64) &&& ((0 : UInt64) - ((a - b) >>> (63 : UInt64))))).toNat < 3329 ∧
      ((a - b) + ((3329 : UInt64) &&& ((0 : UInt64) - ((a - b) >>> (63 : UInt64))))).toNat =
        (a.toNat + 3329 - b.toNat) % 3329 := by
  rw [toNat_sub_condAddQ a b (by omega) (by omega)]
  by_cases hge : b.toNat ≤ a.toNat
  · rw [ite_eq_left hge, show a.toNat + 3329 - b.toNat = 3329 + (a.toNat - b.toNat) by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    exact ⟨by omega, rfl⟩
  · rw [ite_eq_right hge, Nat.mod_eq_of_lt (by omega)]
    exact ⟨by omega, rfl⟩

/-- Product of two canonical `UInt64` residues modulo `3329` does not overflow `UInt64` and fits under `3329^2`. -/
private theorem mul_u64_lt_q2 {a b : UInt64} (ha : a.toNat < 3329) (hb : b.toNat < 3329) :
    a.toNat * b.toNat < 3329 * 3329 ∧ (a * b).toNat = a.toNat * b.toNat := by
  have hlt : a.toNat * b.toNat < 3329 * 3329 :=
    Nat.mul_lt_mul_of_lt_of_le ha (Nat.le_of_lt hb) (by decide)
  exact ⟨hlt, by rw [UInt64.toNat_mul, Nat.mod_eq_of_lt (by omega)]⟩

/-- Barrett reduction of `x < 2^32` produces `r < 2 * 3329` congruent to `x mod 3329`. -/
public theorem toNat_barrettPre (x : UInt64) (hx : x.toNat < 2 ^ 32) :
    (x - ((x * (10321339 : UInt64)) >>> (35 : UInt64)) * (3329 : UInt64)).toNat < 2 * 3329 ∧
      (x - ((x * (10321339 : UInt64)) >>> (35 : UInt64)) * (3329 : UInt64)).toNat % 3329 =
        x.toNat % 3329 := by
  let t : UInt64 := (x * (10321339 : UInt64)) >>> (35 : UInt64)
  change
    (x - t * (3329 : UInt64)).toNat < 2 * 3329 ∧
      (x - t * (3329 : UInt64)).toNat % 3329 = x.toNat % 3329
  have ht : t.toNat = x.toNat * 10321339 / 2 ^ 35 := by
    rw [UInt64.toNat_shiftRight, UInt64.toNat_mul,
      show (10321339 : UInt64).toNat = 10321339 from rfl, Nat.mod_eq_of_lt (by omega),
      Nat.shiftRight_eq_div_pow, show (35 : UInt64).toNat % 64 = 35 from rfl]
  have hlo : t.toNat * 3329 ≤ x.toNat := by
    have h2 : t.toNat * 3329 * 2 ^ 35 ≤ x.toNat * (10321339 * 3329) := by
      rw [Nat.mul_right_comm, ← Nat.mul_assoc]
      exact
        Nat.mul_le_mul_right 3329
          (Nat.le_trans (Nat.le_of_eq (congrArg (· * 2 ^ 35) ht)) (Nat.div_mul_le_self _ _))
    exact
      Nat.le_of_mul_le_mul_right (Nat.le_trans h2 (Nat.mul_le_mul_left _ (by decide))) (by decide)
  have hhi : x.toNat < (t.toNat + 2) * 3329 := by
    have h1 : x.toNat * 10321339 < (t.toNat + 1) * 2 ^ 35 := by
      simpa [ht, Nat.mul_comm _ (2 ^ 35)] using
        Nat.lt_mul_div_succ (x.toNat * 10321339) (by decide : 0 < 2 ^ 35)
    have h2 : x.toNat * (10321339 * 3329) < (t.toNat + 1) * 3329 * 2 ^ 35 := by
      rw [← Nat.mul_assoc, Nat.mul_right_comm (t.toNat + 1)]
      exact Nat.mul_lt_mul_of_pos_right h1 (by decide)
    have h4 : x.toNat * 837 < 3329 * 2 ^ 35 :=
      Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hx (by decide)) (by decide)
    have h5 : x.toNat * 2 ^ 35 < (t.toNat + 2) * 3329 * 2 ^ 35 := by
      rw [show (2 ^ 35 : Nat) = 10321339 * 3329 + 837 by decide, Nat.mul_add,
        show (t.toNat + 2) * 3329 = (t.toNat + 1) * 3329 + 3329 by omega, Nat.add_mul]
      exact Nat.add_lt_add h2 h4
    exact Nat.lt_of_mul_lt_mul_right h5
  have htq : (t * (3329 : UInt64)).toNat = t.toNat * 3329 := by
    rw [UInt64.toNat_mul, show (3329 : UInt64).toNat = 3329 from rfl, Nat.mod_eq_of_lt (by omega)]
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simpa [htq] using hlo)), htq]
  refine ⟨by omega, ?_⟩
  exact (Nat.add_mul_mod_self_left _ 3329 t.toNat).symm.trans (congrArg (· % 3329) (by omega))

/-- Montgomery pre-reduction of `a < 3329 * 2^16` produces `u < 2 * 3329` with `u ≡ a * 169 (mod 3329)`. -/
public theorem toNat_montPre (a : UInt64) (ha : a.toNat < 3329 * 65536) :
    ((a + (((a &&& (65535 : UInt64)) * (3327 : UInt64)) &&& (65535 : UInt64)) * (3329 : UInt64)) >>>
            (16 : UInt64)).toNat <
        2 * 3329 ∧
      ((a +
                (((a &&& (65535 : UInt64)) * (3327 : UInt64)) &&& (65535 : UInt64)) *
                  (3329 : UInt64)) >>>
              (16 : UInt64)).toNat %
          3329 =
        (a.toNat * 169) % 3329 := by
  let t : UInt64 := ((a &&& (65535 : UInt64)) * (3327 : UInt64)) &&& (65535 : UInt64)
  let u : UInt64 := (a + t * (3329 : UInt64)) >>> (16 : UInt64)
  change u.toNat < 2 * 3329 ∧ u.toNat % 3329 = (a.toNat * 169) % 3329
  have hlow : (a &&& (65535 : UInt64)).toNat = a.toNat % 65536 := by
    rw [UInt64.toNat_and, show (65535 : UInt64).toNat = 2 ^ 16 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  have ht_eq : t.toNat = ((a.toNat % 65536) * 3327) % 65536 := by
    rw [UInt64.toNat_and, UInt64.toNat_mul, hlow, show (3327 : UInt64).toNat = 3327 from rfl,
      Nat.mod_eq_of_lt (by omega), show (65535 : UInt64).toNat = 2 ^ 16 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  have ht_lt : t.toNat < 65536 := by
    rw [ht_eq]
    exact Nat.mod_lt _ (by decide)
  have hsum : (a + t * (3329 : UInt64)).toNat = a.toNat + t.toNat * 3329 := by
    rw [UInt64.toNat_add, UInt64.toNat_mul, show (3329 : UInt64).toNat = 3329 from rfl,
      Nat.mod_eq_of_lt (show t.toNat * 3329 < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by omega)]
  have hdiv : (a.toNat + t.toNat * 3329) % 65536 = 0 := by
    rw [Nat.add_mod, ht_eq, Nat.mod_mul_mod, ← Nat.add_mod, ← Nat.mod_add_mod,
      show a.toNat % 65536 + a.toNat % 65536 * 3327 * 3329 = (a.toNat % 65536 * 169) * 65536 by
        omega,
      Nat.mul_mod_left]
  have hu_mul : u.toNat * 65536 = a.toNat + t.toNat * 3329 := by
    rw [show u.toNat = (a.toNat + t.toNat * 3329) / 65536 by
        rw [UInt64.toNat_shiftRight, hsum, Nat.shiftRight_eq_div_pow,
          show (16 : UInt64).toNat % 64 = 16 from rfl]]
    exact Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hdiv)
  refine ⟨by omega, ?_⟩
  rw [show u.toNat % 3329 = (u.toNat * (65536 * 169)) % 3329 by
      rw [show 65536 * 169 = 1 + 3327 * 3329 by decide, Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc,
        Nat.add_mul_mod_self_right],
    ← Nat.mul_assoc, hu_mul, Nat.add_mul, Nat.mul_right_comm t.toNat 3329 169,
    Nat.add_mul_mod_self_right]

/-! ## Constant-time modular arithmetic -/

set_option mp.autoProve false in
-- Branchless reduction of `u < 2 * q` modulo `q = 3329`.
public mp def inline condSubQ (u : Labeled ℓ UInt64) requires u < 2 * q ensures
  result < q ∧ result = u % q : Labeled ℓ UInt64 := do
  let d := u -% qU64
  let mask := (0 : UInt64) -% (d >>> 63)
  d +% (qU64 &&& mask)

mp prove condSubQ by
  intro u
  vcgen [condSubQ]
  · simp only [condSubQ.Pre, condSubQ.Post, Scalar.toNat] at *
    exact toNat_condSubQ u (by omega)
  all_goals exfalso
  all_goals simp_all [Scalar.toNat]

set_option mp.autoProve false in
-- Constant-time addition modulo `3329`.
public mp def inline addQ (a b : Labeled ℓ UInt64) requires a < q ∧ b < q ensures
  result < q ∧ result = (a + b) % q : Labeled ℓ UInt64 := condSubQ (a +% b)

mp prove addQ by
  intro a b
  vcgen [addQ]
  all_goals simp only [addQ.Pre, addQ.Post, condSubQ.Pre, condSubQ.Post, UInt64.toNat_add] at *
  · omega
  · rw [Nat.mod_eq_of_lt (show a.toNat + b.toNat < 2 ^ 64 by omega)] at *
    exact ‹_ < 3329 ∧ _ = (a.toNat + b.toNat) % 3329›
  all_goals exfalso
  all_goals simp_all

set_option mp.autoProve false in
-- Constant-time subtraction modulo `3329`.
public mp def inline subQ (a b : Labeled ℓ UInt64) requires a < q ∧ b < q ensures
  result < q ∧ result = (a + q - b) % q : Labeled ℓ UInt64 := do
  let d := a -% b
  let mask := (0 : UInt64) -% (d >>> 63)
  d +% (qU64 &&& mask)

mp prove subQ by
  intro a b
  vcgen [subQ]
  · simp only [subQ.Pre, subQ.Post, Scalar.toNat] at *
    exact toNat_subQ a b (by omega) (by omega)
  all_goals exfalso
  all_goals simp_all [Scalar.toNat]

set_option mp.autoProve false in
-- Constant-time Barrett reduction modulo `3329` for `x < 2^32`.
public mp def inline barrettReduce (x : Labeled ℓ UInt64) requires x < 2 ^ 32 ensures
  result < q ∧ result = x % q : Labeled ℓ UInt64 := do
  let t := (x *% barrettMul) >>> barrettShift
  let r := x -% t *% qU64
  condSubQ r

mp prove barrettReduce by
  intro x
  vcgen [barrettReduce]
  all_goals
    simp only [barrettReduce.Pre, barrettReduce.Post, condSubQ.Pre, condSubQ.Post,
      Scalar.toNat] at *
  · exact (toNat_barrettPre x (by omega)).1
  · rcases ‹_ < 3329 ∧ _ = _ % 3329› with ⟨hlt, heq⟩
    exact ⟨hlt, heq.trans (toNat_barrettPre x (by omega)).2⟩
  all_goals exfalso
  all_goals simp_all

set_option mp.autoProve false in
-- Constant-time Montgomery reduction modulo `3329` for `a < 3329 * 2^16`.
public mp def inline montReduce (a : Labeled ℓ UInt64) requires a < q * montR ensures
  result < q ∧ result = (a * montRInv) % q : Labeled ℓ UInt64 := do
  let t := ((a &&& 65535) *% montQInv) &&& 65535
  let u := (a +% t *% qU64) >>> 16
  condSubQ u

mp prove montReduce by
  intro a
  vcgen [montReduce]
  all_goals
    simp only [montReduce.Pre, montReduce.Post, condSubQ.Pre, condSubQ.Post, Scalar.toNat] at *
  · exact (toNat_montPre a (by omega)).1
  · rcases ‹_ < 3329 ∧ _ = _ % 3329› with ⟨hlt, heq⟩
    exact ⟨hlt, heq.trans (toNat_montPre a (by omega)).2⟩
  all_goals exfalso
  all_goals simp_all

set_option mp.autoProve false in
-- Constant-time Montgomery multiplication `(a * b * 2^(-16)) mod 3329`.
public mp def inline montMul (a b : Labeled ℓ UInt64) requires a < q ∧ b < q ensures
  result < q ∧ result = (a * b * montRInv) % q : Labeled ℓ UInt64 := montReduce (a *% b)

mp prove montMul by
  intro a b
  vcgen [montMul]
  all_goals simp only [montMul.Pre, montMul.Post, montReduce.Pre, montReduce.Post] at *
  · have ⟨h1, h2⟩ := mul_u64_lt_q2 (a := a) (b := b) (by omega) (by omega)
    omega
  · have ⟨_, h2⟩ := mul_u64_lt_q2 (a := a) (b := b) (by omega) (by omega)
    simpa only [h2] using ‹_ < 3329 ∧ _ = ((a * b).toNat * 169) % 3329›
  all_goals exfalso
  all_goals simp_all

set_option mp.autoProve false in
-- Convert `a < 3329` to Montgomery form `(a * 2^16) mod 3329`.
public mp def inline toMont (a : Labeled ℓ UInt64) requires a < q ensures
  result < q ∧ result = (a * montR) % q : Labeled ℓ UInt64 := montMul a montR2

mp prove toMont by
  intro a
  vcgen [toMont]
  all_goals simp only [toMont.Pre, toMont.Post, montMul.Pre, montMul.Post] at *
  · exact ⟨by omega, by decide⟩
  · rcases ‹_ < 3329 ∧ _ = _ % 3329› with ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rw [h2, show (1353 : UInt64).toNat = 1353 from by decide, Nat.mul_assoc, ←
      Nat.mul_mod_mod a.toNat (1353 * 169) 3329,
      show (1353 * 169) % 3329 = 65536 % 3329 from by decide, Nat.mul_mod_mod]
  all_goals exfalso
  all_goals simp_all

-- Convert from Montgomery form back to canonical `[0, 3329)`.
public mp def inline fromMont (a : Labeled ℓ UInt64) requires a < q ensures
  result < q ∧ result = (a * montRInv) % q : Labeled ℓ UInt64 := montReduce a

/-- Converting into and out of Montgomery form is the identity modulo 3329. -/
public theorem fromMont_toMont (a : Nat) : ((a * montR) % q * montRInv) % q = a % q := by
  rw [Nat.mod_mul_mod, Nat.mul_assoc, ← Nat.mul_mod_mod a (montR * montRInv) q,
    show (montR * montRInv) % q = 1 from by decide, Nat.mul_one]

/-! ## Pure specifications of NTT, InvNTT, and polynomial multiplication -/

/-- One layer of the forward NTT on a 256-element vector, with `blocks * halfLen = 128`. -/
@[expose]
public def fwdLayerSpec (halfLen blocks : Nat) (v : Vector Nat 256) : Vector Nat 256 :=
  Vector.ofFn fun idx =>
    let b := idx.1 / (2 * halfLen)
    let pos := idx.1 % (2 * halfLen)
    let z := zetaNat (blocks + b)
    if pos < halfLen then (coeffN v idx.1 + z * coeffN v (idx.1 + halfLen)) % q
    else (coeffN v (idx.1 - halfLen) + q - (z * coeffN v idx.1) % q) % q

/-- One layer of the inverse NTT on a 256-element vector, with `blocks * halfLen = 128`. -/
@[expose]
public def invLayerSpec (halfLen blocks : Nat) (v : Vector Nat 256) : Vector Nat 256 :=
  Vector.ofFn fun idx =>
    let b := idx.1 / (2 * halfLen)
    let pos := idx.1 % (2 * halfLen)
    let z := zetaNat (2 * blocks - 1 - b)
    if pos < halfLen then (coeffN v idx.1 + coeffN v (idx.1 + halfLen)) % q
    else (z * ((coeffN v idx.1 + q - coeffN v (idx.1 - halfLen) % q) % q)) % q

/-- Pure FIPS 203 forward 256-point NTT over `Z_3329`. -/
@[expose]
public def nttSpec (v : Vector Nat 256) : Vector Nat 256 :=
  fwdLayerSpec 2 64 <|
    fwdLayerSpec 4 32 <|
    fwdLayerSpec 8 16 <|
    fwdLayerSpec 16 8 <| fwdLayerSpec 32 4 <| fwdLayerSpec 64 2 <| fwdLayerSpec 128 1 v

/-- Pure FIPS 203 inverse 256-point NTT over `Z_3329`. -/
@[expose]
public def invNttSpec (v : Vector Nat 256) : Vector Nat 256 :=
  let w :=
    invLayerSpec 128 1 <|
      invLayerSpec 64 2 <|
      invLayerSpec 32 4 <|
      invLayerSpec 16 8 <| invLayerSpec 8 16 <| invLayerSpec 4 32 <| invLayerSpec 2 64 v
  w.map fun x => (x * inv128) % q

/-- Pure FIPS 203 basecase multiplication in `Z_q[X]/(X^2 - gamma)`. -/
@[expose]
public def basecaseMulSpec (a0 a1 b0 b1 gamma : Nat) : Nat × Nat :=
  ((a0 * b0 + a1 * b1 * gamma) % q, (a0 * b1 + a1 * b0) % q)

/-- Pure FIPS 203 NTT-domain pointwise polynomial multiplication. -/
@[expose]
public def mulNttsSpec (f g : Vector Nat 256) : Vector Nat 256 :=
  Vector.ofFn fun idx =>
    let pair := idx.1 / 2
    let isOdd := idx.1 % 2
    let a0 := coeffN f (2 * pair)
    let a1 := coeffN f (2 * pair + 1)
    let b0 := coeffN g (2 * pair)
    let b1 := coeffN g (2 * pair + 1)
    let res := basecaseMulSpec a0 a1 b0 b1 (gammaNat pair)
    if isOdd == 0 then res.1 else res.2

/-- Negacyclic convolution `f * g mod (X^256 + 1, 3329)` at coefficient `r`. -/
@[expose]
public def negacyclicAt (f g : Vector Nat 256) (r : Nat) : Nat :=
  let pos :=
    (List.range 256).foldl (fun acc i => if i ≤ r then acc + coeffN f i * coeffN g (r - i) else acc)
      0
  let neg :=
    (List.range 256).foldl
      (fun acc i => if r < i then acc + coeffN f i * coeffN g (r + 256 - i) else acc) 0
  (((pos : Int) - neg) % q).toNat

/-- Negacyclic polynomial product in `Z_3329[X]/(X^256 + 1)`. -/
@[expose]
public def negacyclicConv (f g : Vector Nat 256) : Vector Nat 256 :=
  Vector.ofFn fun r => negacyclicAt f g r.1

/-! ## Pure loop helpers for NTT and basecase multiplication -/

/-- Partial forward-butterfly block update after `step` iterations on `[start, start + halfLen)`. -/
@[expose]
public def nttBlockAt (start halfLen z step : Nat) (v : Vector UInt64 256) (i : Nat) : Nat :=
  if start ≤ i ∧ i < start + step then (coeff v i + z * coeff v (i + halfLen)) % q
  else
    if start + halfLen ≤ i ∧ i < start + halfLen + step then
      (coeff v (i - halfLen) + q - (z * coeff v i) % q) % q
    else coeff v i

/-- Partial inverse-butterfly block update after `step` iterations on `[start, start + halfLen)`. -/
@[expose]
public def invBlockAt (start halfLen z step : Nat) (v : Vector UInt64 256) (i : Nat) : Nat :=
  if start ≤ i ∧ i < start + step then (coeff v i + coeff v (i + halfLen)) % q
  else
    if start + halfLen ≤ i ∧ i < start + halfLen + step then
      (z * ((coeff v i + q - coeff v (i - halfLen) % q) % q)) % q
    else coeff v i

/-- Prefix of `fwdLayerSpec` after completing `step` blocks of width `2 * halfLen`. -/
@[expose]
public def fwdLayerPrefix (halfLen blocks step : Nat) (v : Vector Nat 256) (i : Nat) : Nat :=
  if i < step * (2 * halfLen) then coeffN (fwdLayerSpec halfLen blocks v) i else coeffN v i

/-- Prefix of `invLayerSpec` after completing `step` blocks of width `2 * halfLen`. -/
@[expose]
public def invLayerPrefix (halfLen blocks step : Nat) (v : Vector Nat 256) (i : Nat) : Nat :=
  if i < step * (2 * halfLen) then coeffN (invLayerSpec halfLen blocks v) i else coeffN v i

public theorem nttBlock_bounds (k halfLen blocks : Nat) (hprod : halfLen * blocks = 128)
    (hk : k < blocks) : k * (2 * halfLen) + 2 * halfLen ≤ 256 := by
  have h1 : (k + 1) * (2 * halfLen) ≤ blocks * (2 * halfLen) :=
    Nat.mul_le_mul_right (2 * halfLen) hk
  have h2 : blocks * (2 * halfLen) = 256 := by
    calc
      blocks * (2 * halfLen) = 2 * (halfLen * blocks) := by ac_rfl
      _ = 256 := by rw [hprod]
  rw [Nat.add_mul, Nat.one_mul] at h1
  exact Nat.le_trans h1 (Nat.le_of_eq h2)

public theorem polyCoeffs_eq_of_pointwise (f : Vector UInt64 256) (spec : Vector Nat 256)
    (h : ∀ i (hi : i < 256), f[i].toNat = spec[i]) : polyCoeffs f = spec := by
  apply Vector.ext
  intro i hi
  simp only [getElem_polyCoeffs]
  exact h i hi

/-- Geometry and polynomial state for one butterfly step inside a contiguous NTT block. This is
data holding the current and initial polynomials, block origin, half-length, twiddle factor, and
butterfly index. -/
private structure BlockStep where
  /-- polynomial before this butterfly write -/
  fCurr : Vector UInt64 256
  /-- polynomial at block entry -/
  fInit : Vector UInt64 256
  /-- starting coefficient index of the active block -/
  start : Nat
  /-- half the block width -/
  halfLen : Nat
  /-- twiddle factor modulo `q` -/
  z : Nat
  /-- index of the butterfly being written within the block -/
  j : Nat

/-- Proof-only preconditions for advancing a forward or inverse butterfly block by one index with
outputs `r0` and `r1`; `isFwd` selects the direction. -/
private structure BlockStepHyp (isFwd : Bool) (s : BlockStep) (r0 r1 : UInt64) : Prop where
  /-- butterfly index lies within the half-block -/
  hj : s.j < s.halfLen
  /-- active block lies inside the 256-coefficient polynomial -/
  hbd : s.start + 2 * s.halfLen ≤ 256
  /-- current polynomial is reduced modulo `q` -/
  hBound : PolyBound s.fCurr
  /-- current polynomial matches the partial block specification after `s.j` steps -/
  hCurr :
    ∀ i (hi : i < 256),
      s.fCurr[i].toNat =
        if isFwd then nttBlockAt s.start s.halfLen s.z s.j s.fInit i
        else invBlockAt s.start s.halfLen s.z s.j s.fInit i
  /-- lower butterfly output is reduced modulo `q` -/
  hr0Lt : r0.toNat < q
  /-- upper butterfly output is reduced modulo `q` -/
  hr1Lt : r1.toNat < q
  /-- lower butterfly output matches the forward or inverse sum -/
  hr0Eq :
    r0.toNat =
      if isFwd then
        ((s.fCurr[s.start + s.j]'(by omega)).toNat +
            ((s.fCurr[s.start + s.j + s.halfLen]'(by omega)).toNat * s.z) % q) %
          q
      else
        ((s.fCurr[s.start + s.j]'(by omega)).toNat +
            (s.fCurr[s.start + s.j + s.halfLen]'(by omega)).toNat) %
          q
  /-- upper butterfly output matches the forward or inverse difference -/
  hr1Eq :
    r1.toNat =
      if isFwd then
        ((s.fCurr[s.start + s.j]'(by omega)).toNat + q -
            ((s.fCurr[s.start + s.j + s.halfLen]'(by omega)).toNat * s.z) % q) %
          q
      else
        (((s.fCurr[s.start + s.j + s.halfLen]'(by omega)).toNat + q -
                (s.fCurr[s.start + s.j]'(by omega)).toNat) %
              q *
            s.z) %
          q

/-- Updating an unrelated index `i` preserves `nttBlockAt` and `invBlockAt` from step `j` to `j + 1`. -/
private theorem blockAt_unchanged {isFwd : Bool} {s : BlockStep} {i : Nat}
    (h1 : s.start + s.j + s.halfLen ≠ i) (h2 : s.start + s.j ≠ i) (hj : s.j < s.halfLen) :
    (if isFwd then nttBlockAt s.start s.halfLen s.z s.j s.fInit i
      else invBlockAt s.start s.halfLen s.z s.j s.fInit i) =
      (if isFwd then nttBlockAt s.start s.halfLen s.z (s.j + 1) s.fInit i
      else invBlockAt s.start s.halfLen s.z (s.j + 1) s.fInit i) := by
  cases isFwd <;> simp only [nttBlockAt, invBlockAt, Bool.false_eq_true, ↓reduceIte] <;>
    ( by_cases c1 : s.start ≤ i ∧ i < s.start + s.j
      · have c1' : s.start ≤ i ∧ i < s.start + (s.j + 1) := by omega
        simp only [c1.1, c1.2, c1'.2, and_self, ↓reduceIte]
      · have nc1 : ¬(s.start ≤ i ∧ i < s.start + (s.j + 1)) := by omega
        simp only [c1, nc1, ↓reduceIte]
        by_cases c2 : s.start + s.halfLen ≤ i ∧ i < s.start + s.halfLen + s.j
        · have c2' : s.start + s.halfLen ≤ i ∧ i < s.start + s.halfLen + (s.j + 1) := by omega
          simp only [c2.1, c2.2, c2'.2, and_self, ↓reduceIte]
        · have nc2 : ¬(s.start + s.halfLen ≤ i ∧ i < s.start + s.halfLen + (s.j + 1)) := by omega
          simp only [c2, nc2, ↓reduceIte])

/-- Updating positions `s.start + s.j` and `s.start + s.j + s.halfLen` with a valid butterfly pair
preserves `PolyBound` and advances the partial block specification from `s.j` to `s.j + 1`. -/
private theorem blockAt_step {isFwd : Bool} {r0 r1 : UInt64} (s : BlockStep)
    (h : BlockStepHyp isFwd s r0 r1) :
    PolyBound
        ((s.fCurr.set (s.start + s.j) r0
              (by
                have := h.hj; have := h.hbd; omega)).set
          (s.start + s.j + s.halfLen) r1
          (by
            have := h.hj; have := h.hbd; omega)) ∧
      ∀ i (hi : i < 256),
        ((s.fCurr.set (s.start + s.j) r0
                    (by
                      have := h.hj; have := h.hbd; omega)).set
                (s.start + s.j + s.halfLen) r1
                (by
                  have := h.hj; have := h.hbd; omega))[i].toNat =
          if isFwd then nttBlockAt s.start s.halfLen s.z (s.j + 1) s.fInit i
          else invBlockAt s.start s.halfLen s.z (s.j + 1) s.fInit i := by
  have hj := h.hj
  have hbd := h.hbd
  have hinit :
    ∀ idx (hidx : idx < 256),
      ¬(s.start ≤ idx ∧ idx < s.start + s.j) →
        ¬(s.start + s.halfLen ≤ idx ∧ idx < s.start + s.halfLen + s.j) →
        s.fCurr[idx].toNat = s.fInit[idx].toNat :=
    fun idx hidx h1 h2 => by
    have hp := h.hCurr idx hidx
    cases isFwd <;>
      simpa only [nttBlockAt, invBlockAt, coeff_eq _ idx hidx, h1, h2, Bool.false_eq_true,
        ↓reduceIte] using hp
  have hi0_init := hinit (s.start + s.j) (by omega) (by omega) (by omega)
  have hi1_init := hinit (s.start + s.j + s.halfLen) (by omega) (by omega) (by omega)
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · simp only [Vector.getElem_set]
    split
    · exact h.hr1Lt
    · split
      · exact h.hr0Lt
      · exact h.hBound i hi
  · simp only [Vector.getElem_set]
    split
    · rename_i h1
      subst h1
      have hlt0 : s.fInit[s.start + s.j].toNat < 3329 := by
        rw [← hi0_init]
        exact h.hBound (s.start + s.j) (by omega)
      cases isFwd <;>
        simp only [h.hr1Eq, hi0_init, hi1_init, nttBlockAt, invBlockAt, Bool.false_eq_true,
          show
              ¬(s.start ≤ s.start + s.j + s.halfLen ∧
                  s.start + s.j + s.halfLen < s.start + (s.j + 1))
              by omega,
          show s.start + s.halfLen ≤ s.start + s.j + s.halfLen by omega,
          show s.start + s.j + s.halfLen < s.start + s.halfLen + (s.j + 1) by omega, and_self,
          ↓reduceIte, show s.start + s.j + s.halfLen - s.halfLen = s.start + s.j by omega,
          coeff_eq _ (s.start + s.j) (by omega), coeff_eq _ (s.start + s.j + s.halfLen) (by omega)]
      · rw [Nat.mod_eq_of_lt hlt0, Nat.mul_comm s.z]
      · rw [Nat.mul_comm s.z]
    · split
      · rename_i _ h2
        subst h2
        cases isFwd <;>
          simp only [h.hr0Eq, hi0_init, hi1_init, nttBlockAt, invBlockAt, Bool.false_eq_true,
            show s.start ≤ s.start + s.j by omega,
            show s.start + s.j < s.start + (s.j + 1) by omega, and_self, ↓reduceIte,
            coeff_eq _ (s.start + s.j) (by omega),
            coeff_eq _ (s.start + s.j + s.halfLen) (by omega)]
        rw [Nat.add_mod_mod, Nat.mul_comm s.z]
      · rename_i h1 h2
        exact (h.hCurr i hi).trans (blockAt_unchanged h1 h2 hj)

/-- Geometry and polynomial vectors for one block iteration of a forward or inverse NTT layer. This
is data holding the layer dimensions, block index, initial spec vector, and before/after states. -/
private structure LayerStep where
  /-- polynomial before executing block `k` -/
  fCurr : Vector UInt64 256
  /-- polynomial after executing block `k` -/
  fNext : Vector UInt64 256
  /-- layer input polynomial in pure `Nat` form -/
  vInit : Vector Nat 256
  /-- half the width of each butterfly block -/
  halfLen : Nat
  /-- number of butterfly blocks in the layer -/
  blocks : Nat
  /-- index of the block just executed -/
  k : Nat

/-- Proof-only preconditions for advancing a forward or inverse layer prefix from block `s.k` to
`s.k + 1`; `isFwd` selects the direction. -/
private structure LayerStepHyp (isFwd : Bool) (s : LayerStep) : Prop where
  /-- layer geometry satisfies `halfLen * blocks = 128` -/
  hprod : s.halfLen * s.blocks = 128
  /-- block index is within the layer -/
  hk : s.k < s.blocks
  /-- polynomial before block `s.k` matches the prefix specification -/
  hCurr :
    ∀ i (hi : i < 256),
      s.fCurr[i].toNat =
        if isFwd then fwdLayerPrefix s.halfLen s.blocks s.k s.vInit i
        else invLayerPrefix s.halfLen s.blocks s.k s.vInit i
  /-- polynomial after block `s.k` matches the single-block butterfly update -/
  hStep :
    ∀ i (hi : i < 256),
      s.fNext[i].toNat =
        if isFwd then
          nttBlockAt (s.k * (2 * s.halfLen)) s.halfLen (zetaNat (s.blocks + s.k)) s.halfLen s.fCurr
            i
        else
          invBlockAt (s.k * (2 * s.halfLen)) s.halfLen (zetaNat (2 * s.blocks - 1 - s.k)) s.halfLen
            s.fCurr i

/-- Completing butterfly block `s.k` advances the forward or inverse layer prefix from `s.k` to
`s.k + 1` at every coefficient index. -/
private theorem layerPrefix_step {isFwd : Bool} (s : LayerStep) (h : LayerStepHyp isFwd s) :
    ∀ i (hi : i < 256),
      s.fNext[i].toNat =
        if isFwd then fwdLayerPrefix s.halfLen s.blocks (s.k + 1) s.vInit i
        else invLayerPrefix s.halfLen s.blocks (s.k + 1) s.vInit i := by
  intro i hi
  have hcur_eq := h.hStep i hi
  have hbd := nttBlock_bounds s.k s.halfLen s.blocks h.hprod h.hk
  have hread :
    ∀ m (hm : m < 256), s.k * (2 * s.halfLen) ≤ m → s.fCurr[m].toNat = coeffN s.vInit m := by
    intro m hm hge
    have hc := h.hCurr m hm
    cases isFwd <;>
      simpa only [fwdLayerPrefix, invLayerPrefix, show ¬(m < s.k * (2 * s.halfLen)) by omega,
        Bool.false_eq_true, ↓reduceIte] using hc
  have hnext : (s.k + 1) * (2 * s.halfLen) = s.k * (2 * s.halfLen) + 2 * s.halfLen := by
    rw [Nat.add_mul, Nat.one_mul]
  by_cases c1 : s.k * (2 * s.halfLen) ≤ i ∧ i < s.k * (2 * s.halfLen) + s.halfLen
  · have hdiv : i / (2 * s.halfLen) = s.k := Nat.div_eq_of_lt_le (by omega) (by omega)
    have hmod : i % (2 * s.halfLen) < s.halfLen := by
      rw [Nat.mod_eq_sub_div_mul, hdiv]
      omega
    cases isFwd <;>
      simp only [nttBlockAt, invBlockAt, c1.1, c1.2, and_self, Bool.false_eq_true,
        ↓reduceIte] at hcur_eq <;>
      rw [coeff_eq _ i hi, coeff_eq _ (i + s.halfLen) (by omega), hread i hi (by omega),
        hread (i + s.halfLen) (by omega) (by omega)] at hcur_eq <;>
      simp only [fwdLayerPrefix, invLayerPrefix, hnext,
        show i < s.k * (2 * s.halfLen) + 2 * s.halfLen by omega, Bool.false_eq_true, ↓reduceIte,
        hcur_eq, coeffN, fwdLayerSpec, invLayerSpec, hi, ↓reduceDIte, Vector.getElem_ofFn, hdiv,
        hmod]
  · by_cases c2 :
      s.k * (2 * s.halfLen) + s.halfLen ≤ i ∧ i < s.k * (2 * s.halfLen) + s.halfLen + s.halfLen
    · have hdiv : i / (2 * s.halfLen) = s.k := Nat.div_eq_of_lt_le (by omega) (by omega)
      have hmod : ¬(i % (2 * s.halfLen) < s.halfLen) := by
        rw [Nat.mod_eq_sub_div_mul, hdiv]
        omega
      cases isFwd <;>
        simp only [nttBlockAt, invBlockAt, c1, c2.1, c2.2, and_self, Bool.false_eq_true,
          ↓reduceIte] at hcur_eq <;>
        rw [coeff_eq _ (i - s.halfLen) (by omega), coeff_eq _ i hi,
          hread (i - s.halfLen) (by omega) (by omega), hread i hi (by omega)] at hcur_eq <;>
        simp only [fwdLayerPrefix, invLayerPrefix, hnext,
          show i < s.k * (2 * s.halfLen) + 2 * s.halfLen by omega, Bool.false_eq_true, ↓reduceIte,
          hcur_eq, coeffN, fwdLayerSpec, invLayerSpec, hi, ↓reduceDIte, Vector.getElem_ofFn, hdiv,
          hmod]
    · have hc := h.hCurr i hi
      have hlt_iff : (i < (s.k + 1) * (2 * s.halfLen)) ↔ (i < s.k * (2 * s.halfLen)) := by omega
      cases isFwd <;>
        simp only [nttBlockAt, invBlockAt, c1, c2, Bool.false_eq_true, ↓reduceIte,
          coeff_eq _ i hi] at hcur_eq <;>
        simpa only [hcur_eq, fwdLayerPrefix, invLayerPrefix, hlt_iff, Bool.false_eq_true,
          ↓reduceIte] using hc

/-- Layer geometry `halfLen * blocks = 128` with `1 ≤ blocks` implies `1 ≤ halfLen ≤ 128`. -/
private theorem layer_halfLen_bounds {halfLen blocks : Nat} (hprod : halfLen * blocks = 128)
    (hpos : 1 ≤ blocks) : 1 ≤ halfLen ∧ halfLen ≤ 128 := by
  have hhl_pos : 1 ≤ halfLen := by
    cases halfLen with
    | zero => simp at hprod
    | succ _ => omega
  have hle : blocks ≤ 128 := by
    have := Nat.mul_le_mul_right blocks hhl_pos
    omega
  have hdiv : halfLen = 128 / blocks := by rw [← hprod, Nat.mul_div_cancel _ (by omega)]
  rw [hdiv]
  exact ⟨Nat.div_pos hle (by omega), Nat.div_le_self _ _⟩

public theorem gammaNat_even (k : Nat) (hk : k < 64) : gammaNat (2 * k) = zetaNat (64 + k) := by
  have hbr : ∀ j : Fin 64, 2 * bitRev7 (2 * j.1) + 1 = bitRev7 (64 + j.1) := by decide
  simp only [gammaNat, zetaNat, hbr ⟨k, hk⟩]

public theorem gammaNat_odd (k : Nat) (hk : k < 64) :
    gammaNat (2 * k + 1) = (q - zetaNat (64 + k)) % q := by
  have hbr : ∀ j : Fin 64, 2 * bitRev7 (2 * j.1 + 1) + 1 = 128 + bitRev7 (64 + j.1) := by decide
  simp only [gammaNat, zetaNat, hbr ⟨k, hk⟩]
  rw [Nat.pow_add, Nat.mul_mod, show 17 ^ 128 % 3329 = 3328 from by decide]
  let x := 17 ^ bitRev7 (64 + k) % 3329
  have hx : x < 3329 := Nat.mod_lt _ (by decide)
  change (3328 * x) % 3329 = (3329 - x) % 3329
  cases hxval : x with
  | zero => rfl
  | succ n =>
    rw [show 3328 * (n + 1) = (3329 - (n + 1)) + 3329 * n by omega, Nat.add_mul_mod_self_left]

public theorem toNat_basecaseC0 (a b z : Nat) (hz : z < q) :
    (a % q + q - (b % q * z) % q) % q = (a + q - (b * z) % q) % q ∧
      ((a % q + (b % q * z) % q) % q = (a + b * z) % q) ∧
      ((a % q + q - (b % q * z) % q) % q = (a + b * ((q - z) % q)) % q) := by
  dsimp only [q] at hz ⊢
  have hbm : (b % 3329 * z) % 3329 = (b * z) % 3329 := Nat.mod_mul_mod b z 3329
  have hlt : (b * z) % 3329 < 3329 := Nat.mod_lt _ (by decide)
  have hsub : (a % 3329 + 3329 - (b * z) % 3329) % 3329 = (a + 3329 - (b * z) % 3329) % 3329 := by
    have := Nat.div_add_mod a 3329
    have := Nat.mod_lt a (by decide : 0 < 3329)
    rw [show a + 3329 - (b * z) % 3329 = (a % 3329 + 3329 - (b * z) % 3329) + 3329 * (a / 3329) by
        omega,
      Nat.add_mul_mod_self_left]
  refine ⟨by rw [hbm, hsub], by rw [hbm, ← Nat.add_mod], ?_⟩
  rw [hbm, hsub]
  rcases Nat.eq_zero_or_pos z with rfl | hz0
  · simp
  · rcases Nat.eq_zero_or_pos b with rfl | hb0
    · simp
    · rw [Nat.mod_eq_of_lt (show 3329 - z < 3329 by omega)]
      have hprod : b * (3329 - z) + b * z = b * 3329 := by
        rw [← Nat.mul_add, Nat.sub_add_cancel (Nat.le_of_lt hz)]
      have := Nat.div_add_mod (b * z) 3329
      have := (Nat.div_lt_iff_lt_mul (by decide : 0 < 3329)).mpr (Nat.mul_lt_mul_of_pos_left hz hb0)
      rw [show a + b * (3329 - z) = (a + 3329 - (b * z) % 3329) + 3329 * (b - b * z / 3329 - 1) by
          omega,
        Nat.add_mul_mod_self_left]

public theorem length_range_nat (n : Nat) :
    ({ lo := 0, hi := n } : Range Nat).toList.length = n := by simp [Range.toList]

/-! ## Constant-time NTT, InvNTT, and polynomial operations -/

/-- Proof-only precondition for one NTT butterfly block `[start, start + 2 * halfLen)` with twiddle
factor `zetaMont`. -/
public structure NttBlockPre (start halfLen zetaMont : Nat) : Prop where
  /-- block end fits inside the 256-coefficient polynomial -/
  hEnd : start + 2 * halfLen ≤ 256
  /-- half-block length is positive -/
  hPos : 1 ≤ halfLen
  /-- half-block length is at most 128 -/
  hLe : halfLen ≤ 128
  /-- Montgomery twiddle factor is reduced modulo `q` -/
  hZeta : zetaMont < q

/-- Proof-only precondition for one NTT layer with `halfLen * blocks = 128` using table `zTab`. -/
public structure NttLayerPre (halfLen blocks : Nat) (zTab : Vector UInt64 128) : Prop where
  /-- half-block length times block count equals 128 -/
  hProd : halfLen * blocks = 128
  /-- at least one block -/
  hPos : 1 ≤ blocks
  /-- at most 64 blocks -/
  hLe : blocks ≤ 64
  /-- twiddle table equals the canonical `zetasTab` -/
  hTab : zTab = zetasTab

set_option mp.autoProve false in
-- Butterfly step over one contiguous block `[start, start + 2 * halfLen)`.
public mp def nttBlock (f : &mut Poly ℓ) (start halfLen : usize) (zetaMont : UInt64) requires
  NttBlockPre start halfLen zetaMont ∧ PolyBound f ensures
  PolyBound f' ∧
    ∀ i (hi : i < 256),
      f'[i].toNat = nttBlockAt start halfLen ((zetaMont * montRInv) % q) halfLen f i :
  Unit := do
  for j in 0...<min halfLen 128
      invariant pref _ =>
      PolyBound f' ∧
        ∀ i (hi : i < 256),
          f'[i].toNat =
            nttBlockAt start halfLen ((zetaMont.toNat * montRInv) % q) (min pref.length halfLen) f
              i do
    let i0 := start + j
    let i1 := i0 + halfLen
    let u := f[i0]
    let v := montMul f[i1] zetaMont
    f[i0] := addQ u v
    f[i1] := subQ u v

mp prove nttBlock by
  mp_vcgen
  all_goals try simp only [nttBlock.Pre] at *
  all_goals try have := h_pre.1.hEnd
  all_goals try have := h_pre.1.hLe
  mp_case obligation =>
    exfalso
    try have := Range.split_usize ‹_ = _ ++ _ :: _›
    try simp only [decide_eq_true_eq, Scalar.toNat_usize, Scalar.bound_usize, sizeMax] at *
    have := h_pre.1.hPos
    omega
  mp_case loop_entry.j =>
    refine ⟨h_pre.2.1, fun i hi => ?_⟩
    simp only [nttBlockAt, List.length_nil, Nat.zero_min, Nat.add_zero, coeff_eq _ i hi]
    split <;> try omega
    split <;>
      first
      | omega
      | rfl
  mp_case pre =>
    have := Range.split_usize ‹_ = _ ++ _ :: _›
    simp only [montMul.Pre, addQ.Pre, subQ.Pre, decide_eq_true_eq, Scalar.toNat_usize,
      Scalar.bound_usize, sizeMax] at *
    have := h_pre.1.hZeta
    first
    | omega
    | exact ⟨hinv.1 _ (by omega), by omega⟩
    | exact ⟨‹montMul.Post _ _ _›.1, hinv.1 _ (by omega)⟩
    | exact ⟨hinv.1 _ (by omega), ‹montMul.Post _ _ _›.1⟩
  mp_case loop_step.j.then =>
    obtain ⟨hj, _⟩ := Range.split_usize ‹_ = _ ++ _ :: _›
    simp only [length_range_nat, decide_eq_true_eq] at *
    rw [Nat.min_eq_right (by omega)] at hinv ⊢
    exact hinv
  mp_case loop_step.j.else =>
    obtain ⟨hj, _⟩ := Range.split_usize ‹_ = _ ++ _ :: _›
    simp only [decide_eq_true_eq] at *
    rcases ‹_ < 3329 ∧ _ = (_ * _ * 169) % 3329› with ⟨_, hv⟩
    rcases ‹_ < 3329 ∧ _ = (_ + _) % 3329› with ⟨hr0L, hr0E⟩
    rcases ‹_ < 3329 ∧ _ = (_ + 3329 - _) % 3329› with ⟨hr1L, hr1E⟩
    rw [Nat.mul_assoc _ zetaMont.toNat 169, ←
      Nat.mul_mod_mod (f'[start + j + halfLen].toNat) (zetaMont.toNat * 169) 3329] at hv
    rw [hv] at hr0E hr1E
    rw [← hj, Nat.min_eq_left (by omega)] at hinv
    simpa [List.length_append, List.length_singleton, ← hj,
      Nat.min_eq_left (show j + 1 ≤ halfLen by omega)] using
      blockAt_step (isFwd := true) ⟨f', f, start, halfLen, (zetaMont.toNat * 169) % 3329, j⟩
        ⟨show j < halfLen by omega, show start + 2 * halfLen ≤ 256 by omega, hinv.1, hinv.2, hr0L,
          hr1L, hr0E, hr1E⟩
  mp_case loop_exit =>
    simp only [nttBlock.Post, length_range_nat] at *
    rwa [Nat.min_eq_right (by omega)] at hinv

set_option mp.autoProve false in
-- One forward NTT layer with `blocks * halfLen = 128`, updating 256 coefficients in place.
public mp def nttLayer (f : &mut Poly ℓ) (halfLen blocks : usize) (zTab : &Arr UInt64 128) requires
  NttLayerPre halfLen blocks zTab ∧ PolyBound f ensures
  PolyBound f' ∧ polyCoeffs f' = fwdLayerSpec halfLen blocks (polyCoeffs f) : Unit := do
  let stride : usize := 2 * halfLen
  for k in 0...<min blocks 64
      invariant pref _ =>
      PolyBound f' ∧
        ∀ i (hi : i < 256),
          f'[i].toNat = fwdLayerPrefix halfLen blocks (min pref.length blocks) (polyCoeffs f) i do
    let start : usize := k * stride
    nttBlock (&mut f) start halfLen zTab[blocks + k]

mp prove nttLayer by
  mp_vcgen
  mp_case obligation =>
    exfalso
    try have := Range.split_usize ‹_ = _ ++ _ :: _›
    try
      simp only [nttLayer.Pre, decide_eq_true_eq, Scalar.toNat_usize, Scalar.bound_usize,
        sizeMax] at *
    have := h_pre.1.hLe
    try have := nttBlock_bounds k halfLen blocks h_pre.1.hProd (by omega)
    try have := (layer_halfLen_bounds h_pre.1.hProd h_pre.1.hPos).2
    omega
  mp_case loop_entry.k =>
    simp only [nttLayer.Pre] at *
    exact ⟨h_pre.2.1, fun i hi => by simp [fwdLayerPrefix, coeffN_polyCoeffs, coeff_eq _ i hi]⟩
  mp_case pre =>
    try have := Range.split_usize ‹_ = _ ++ _ :: _›
    try
      simp only [nttLayer.Pre, nttBlock.Pre, decide_eq_true_eq, Scalar.toNat_usize,
        Scalar.bound_usize, sizeMax] at *
    have hhl := layer_halfLen_bounds h_pre.1.hProd h_pre.1.hPos
    have := h_pre.1.hLe
    first
    | omega
    | ( have hz : zTab[blocks + k].toNat < 3329 := by
          rw [h_pre.1.hTab, zetasTab_toNat _ (by omega)]
          exact zetaMontNat_lt _
        exact
          ⟨⟨nttBlock_bounds k halfLen blocks h_pre.1.hProd (by omega), hhl.1, hhl.2, hz⟩, hinv.1, by
            omega, by omega⟩)
  mp_case loop_step.k.then =>
    obtain ⟨hk, _⟩ := Range.split_usize ‹_ = _ ++ _ :: _›
    simp only [nttLayer.Pre, length_range_nat, decide_eq_true_eq] at *
    have := h_pre.1.hLe
    repeat rw [Nat.min_eq_right (by omega)] at hinv ⊢
    exact hinv
  mp_case loop_step.k.else =>
    obtain ⟨hk, _⟩ := Range.split_usize ‹_ = _ ++ _ :: _›
    simp only [nttLayer.Pre, nttBlock.Post, decide_eq_true_eq, Scalar.toNat_usize] at *
    obtain ⟨hb', hstep⟩ := ‹PolyBound _ ∧ _›
    have := h_pre.1.hLe
    rw [h_pre.1.hTab, zetasTab_toNat _ (by omega), zetaMont_mul_RInv] at hstep
    rw [← hk, Nat.min_eq_left (by omega)] at hinv
    refine ⟨hb', ?_⟩
    simpa [List.length_append, List.length_singleton, ← hk,
      Nat.min_eq_left (show k + 1 ≤ blocks by omega)] using
      layerPrefix_step (isFwd := true) ⟨_, _, polyCoeffs f, halfLen, blocks, k⟩
        ⟨h_pre.1.hProd, show k < blocks by omega, hinv.2, hstep⟩
  mp_case loop_exit =>
    simp only [nttLayer.Pre, nttLayer.Post, length_range_nat] at *
    have := h_pre.1.hLe
    rw [Nat.min_eq_right (by omega)] at hinv
    refine ⟨hinv.1, polyCoeffs_eq_of_pointwise _ _ fun i hi => ?_⟩
    have htot : blocks * (2 * halfLen) = 256 := by
      rw [Nat.mul_left_comm, Nat.mul_comm blocks, h_pre.1.hProd]
    simpa only [fwdLayerPrefix, htot, hi, ↓reduceIte, coeffN_eq _ i hi] using hinv.2 i hi

set_option mp.autoProve false in
-- Constant-time in-place forward 256-point NTT of FIPS 203.
public mp def ntt (f : &mut Poly ℓ) requires PolyBound f ensures
  PolyBound f' ∧ polyCoeffs f' = nttSpec (polyCoeffs f) : Unit := do
  let zTab := zetasTab.make ()
  nttLayer (&mut f) 128 1 (&zTab)
  nttLayer (&mut f) 64 2 (&zTab)
  nttLayer (&mut f) 32 4 (&zTab)
  nttLayer (&mut f) 16 8 (&zTab)
  nttLayer (&mut f) 8 16 (&zTab)
  nttLayer (&mut f) 4 32 (&zTab)
  nttLayer (&mut f) 2 64 (&zTab)

mp prove ntt by
  mp_vcgen
  mp_case pre =>
    try simp only [ntt.Pre, zetasTab.make.Post, nttLayer.Pre, nttLayer.Post] at *
    try mp_split_hyps
    first
    | trivial
    | refine ⟨⟨by decide, by decide, by decide, by assumption⟩, by assumption, by omega, by omega⟩
  all_goals
    try simp only [ntt.Post, nttLayer.Post] at *
    try mp_split_hyps
    refine ⟨by assumption, ?_⟩
    simp_all only [nttSpec]

set_option mp.autoProve false in
-- Inverse-butterfly step over one contiguous block `[start, start + 2 * halfLen)`.
public mp def invBlock (f : &mut Poly ℓ) (start halfLen : usize) (zetaMont : UInt64) requires
  NttBlockPre start halfLen zetaMont ∧ PolyBound f ensures
  PolyBound f' ∧
    ∀ i (hi : i < 256),
      f'[i].toNat = invBlockAt start halfLen ((zetaMont * montRInv) % q) halfLen f i :
  Unit := do
  for j in 0...<min halfLen 128
      invariant pref _ =>
      PolyBound f' ∧
        ∀ i (hi : i < 256),
          f'[i].toNat =
            invBlockAt start halfLen ((zetaMont.toNat * montRInv) % q) (min pref.length halfLen) f
              i do
    let i0 := start + j
    let i1 := i0 + halfLen
    let t := f[i0]
    let u := f[i1]
    f[i0] := addQ t u
    f[i1] := montMul (subQ u t) zetaMont

mp prove invBlock by
  mp_vcgen
  all_goals try simp only [invBlock.Pre] at *
  all_goals try have := h_pre.1.hEnd
  all_goals try have := h_pre.1.hLe
  mp_case obligation =>
    exfalso
    try have := Range.split_usize ‹_ = _ ++ _ :: _›
    try simp only [decide_eq_true_eq, Scalar.toNat_usize, Scalar.bound_usize, sizeMax] at *
    have := h_pre.1.hPos
    omega
  mp_case loop_entry.j =>
    refine ⟨h_pre.2.1, fun i hi => ?_⟩
    simp only [invBlockAt, List.length_nil, Nat.zero_min, Nat.add_zero, coeff_eq _ i hi]
    split <;> try omega
    split <;>
      first
      | omega
      | rfl
  mp_case pre =>
    have := Range.split_usize ‹_ = _ ++ _ :: _›
    simp only [addQ.Pre, subQ.Pre, montMul.Pre, decide_eq_true_eq, Scalar.toNat_usize,
      Scalar.bound_usize, sizeMax] at *
    have := h_pre.1.hZeta
    first
    | omega
    | exact ⟨hinv.1 _ (by omega), hinv.1 _ (by omega)⟩
    | exact ⟨‹subQ.Post _ _ _›.1, by omega⟩
  mp_case loop_step.j.then =>
    obtain ⟨hj, _⟩ := Range.split_usize ‹_ = _ ++ _ :: _›
    simp only [length_range_nat, decide_eq_true_eq] at *
    rw [Nat.min_eq_right (by omega)] at hinv ⊢
    exact hinv
  mp_case loop_step.j.else =>
    obtain ⟨hj, _⟩ := Range.split_usize ‹_ = _ ++ _ :: _›
    simp only [addQ.Post, subQ.Post, montMul.Post, decide_eq_true_eq] at *
    rcases ‹_ < 3329 ∧ _ = (f'[start + j].toNat + f'[start + j + halfLen].toNat) % 3329› with
      ⟨hr0L, hr0E⟩
    rcases ‹_ < 3329 ∧ _ = (f'[start + j + halfLen].toNat + 3329 - f'[start + j].toNat) % 3329› with
      ⟨_, hsub⟩
    rcases ‹_ < 3329 ∧ _ = _ * zetaMont.toNat * 169 % 3329› with ⟨hr1L, hr1E⟩
    rw [hsub, Nat.mul_assoc _ zetaMont.toNat 169, ←
      Nat.mul_mod_mod ((f'[start + j + halfLen].toNat + 3329 - f'[start + j].toNat) % 3329)
        (zetaMont.toNat * 169) 3329] at hr1E
    rw [← hj, Nat.min_eq_left (by omega)] at hinv
    simpa [List.length_append, List.length_singleton, ← hj,
      Nat.min_eq_left (show j + 1 ≤ halfLen by omega)] using
      blockAt_step (isFwd := false) ⟨f', f, start, halfLen, (zetaMont.toNat * 169) % 3329, j⟩
        ⟨show j < halfLen by omega, show start + 2 * halfLen ≤ 256 by omega, hinv.1, hinv.2, hr0L,
          hr1L, hr0E, hr1E⟩
  mp_case loop_exit =>
    simp only [invBlock.Post, length_range_nat] at *
    rwa [Nat.min_eq_right (by omega)] at hinv

set_option mp.autoProve false in
-- One inverse NTT layer with `blocks * halfLen = 128`, updating 256 coefficients in place.
public mp def invLayer (f : &mut Poly ℓ) (halfLen blocks : usize) (zTab : &Arr UInt64 128) requires
  NttLayerPre halfLen blocks zTab ∧ PolyBound f ensures
  PolyBound f' ∧ polyCoeffs f' = invLayerSpec halfLen blocks (polyCoeffs f) : Unit := do
  let stride : usize := 2 * halfLen
  for k in 0...<min blocks 64
      invariant pref _ =>
      PolyBound f' ∧
        ∀ i (hi : i < 256),
          f'[i].toNat = invLayerPrefix halfLen blocks (min pref.length blocks) (polyCoeffs f) i do
    let start : usize := k * stride
    invBlock (&mut f) start halfLen zTab[2 * blocks - 1 - k]

mp prove invLayer by
  mp_vcgen
  mp_case obligation =>
    exfalso
    try have := Range.split_usize ‹_ = _ ++ _ :: _›
    try
      simp only [invLayer.Pre, decide_eq_true_eq, Scalar.toNat_usize, Scalar.bound_usize,
        sizeMax] at *
    have := h_pre.1.hLe
    try have := nttBlock_bounds k halfLen blocks h_pre.1.hProd (by omega)
    try have := (layer_halfLen_bounds h_pre.1.hProd h_pre.1.hPos).2
    omega
  mp_case loop_entry.k =>
    simp only [invLayer.Pre] at *
    exact ⟨h_pre.2.1, fun i hi => by simp [invLayerPrefix, coeffN_polyCoeffs, coeff_eq _ i hi]⟩
  mp_case pre =>
    try have := Range.split_usize ‹_ = _ ++ _ :: _›
    try
      simp only [invLayer.Pre, invBlock.Pre, decide_eq_true_eq, Scalar.toNat_usize,
        Scalar.bound_usize, sizeMax] at *
    have hhl := layer_halfLen_bounds h_pre.1.hProd h_pre.1.hPos
    have := h_pre.1.hLe
    first
    | omega
    | ( have hz : zTab[2 * blocks - 1 - k].toNat < 3329 := by
          rw [h_pre.1.hTab, zetasTab_toNat _ (by omega)]
          exact zetaMontNat_lt _
        exact
          ⟨⟨nttBlock_bounds k halfLen blocks h_pre.1.hProd (by omega), hhl.1, hhl.2, hz⟩, hinv.1, by
            omega, by omega⟩)
  mp_case loop_step.k.then =>
    obtain ⟨hk, _⟩ := Range.split_usize ‹_ = _ ++ _ :: _›
    simp only [invLayer.Pre, length_range_nat, decide_eq_true_eq] at *
    have := h_pre.1.hLe
    repeat rw [Nat.min_eq_right (by omega)] at hinv ⊢
    exact hinv
  mp_case loop_step.k.else =>
    obtain ⟨hk, _⟩ := Range.split_usize ‹_ = _ ++ _ :: _›
    simp only [invLayer.Pre, invBlock.Post, decide_eq_true_eq, Scalar.toNat_usize] at *
    obtain ⟨hb', hstep⟩ := ‹PolyBound _ ∧ _›
    have := h_pre.1.hLe
    rw [h_pre.1.hTab, zetasTab_toNat _ (by omega), zetaMont_mul_RInv] at hstep
    rw [← hk, Nat.min_eq_left (by omega)] at hinv
    refine ⟨hb', ?_⟩
    simpa [List.length_append, List.length_singleton, ← hk,
      Nat.min_eq_left (show k + 1 ≤ blocks by omega)] using
      layerPrefix_step (isFwd := false) ⟨_, _, polyCoeffs f, halfLen, blocks, k⟩
        ⟨h_pre.1.hProd, show k < blocks by omega, hinv.2, hstep⟩
  mp_case loop_exit =>
    simp only [invLayer.Pre, invLayer.Post, length_range_nat] at *
    have := h_pre.1.hLe
    rw [Nat.min_eq_right (by omega)] at hinv
    refine ⟨hinv.1, polyCoeffs_eq_of_pointwise _ _ fun i hi => ?_⟩
    have htot : blocks * (2 * halfLen) = 256 := by
      rw [Nat.mul_left_comm, Nat.mul_comm blocks, h_pre.1.hProd]
    simpa only [invLayerPrefix, htot, hi, ↓reduceIte, coeffN_eq _ i hi] using hinv.2 i hi

set_option mp.autoProve false in
-- Multiply each coefficient by `inv128 = 3303 mod 3329`.
public mp def scaleInv128 (f : &mut Poly ℓ) requires PolyBound f ensures
  PolyBound f' ∧ polyCoeffs f' = (polyCoeffs f).map (fun x => (x * inv128) % q) : Unit := do
  for i in 0...<256
      invariant pref _ =>
      ∀ j (hj : j < 256),
        f'[j].toNat < q ∧
          (j < pref.length → f'[j].toNat = (f[j].toNat * inv128) % q) ∧
          (pref.length ≤ j → f'[j].toNat = f[j].toNat) do
    f[i] := montMul f[i] inv128Mont

mp prove scaleInv128 by
  mp_vcgen
  mp_case obligation =>
    exfalso
    try have := Range.split_usize ‹_ = _ ++ _ :: _›
    try simp only [Scalar.toNat_usize, Scalar.bound_usize, sizeMax] at *
    omega
  mp_case loop_entry.i => exact ⟨‹scaleInv128.Pre _› ‹_› ‹_›, fun h => by simp at h, fun _ => rfl⟩
  mp_case pre =>
    have := Range.split_usize ‹_ = _ ++ _ :: _›
    simp only [montMul.Pre] at *
    first
    | exact ⟨(hinv _ (by omega)).1, by decide⟩
    | omega
  mp_case loop_step.i =>
    obtain ⟨hi, _⟩ := Range.split_usize ‹_ = _ ++ _ :: _›
    try simp only [montMul.Post] at *
    rcases ‹_ < 3329 ∧ _ = (_ * _ * 169) % 3329› with ⟨hrL, hrE⟩
    have hcur : f'[i].toNat = f[i].toNat := (hinv i (by omega)).2.2 (by omega)
    rw [hcur, show (512 : UInt64).toNat = 512 from by decide, Nat.mul_assoc, ←
      Nat.mul_mod_mod _ (512 * 169) 3329, show (512 * 169) % 3329 = 3303 % 3329 from by decide,
      Nat.mul_mod_mod] at hrE
    intro j hj
    simp only [Vector.getElem_set, List.length_append, List.length_singleton]
    split
    · rename_i hEq
      subst hEq
      rw [← hi]
      exact ⟨hrL, fun _ => hrE, fun h => by omega⟩
    · obtain ⟨hb, hl, hg⟩ := hinv j hj
      exact ⟨hb, fun h => hl (by omega), fun h => hg (by omega)⟩
  mp_case loop_exit =>
    simp only [scaleInv128.Post, length_range_nat] at *
    refine ⟨fun i hi => (hinv i hi).1, Vector.ext fun j hj => ?_⟩
    simp only [getElem_polyCoeffs _ j hj, Vector.getElem_map]
    exact (hinv j hj).2.1 hj

set_option mp.autoProve false in
-- Constant-time in-place inverse 256-point NTT of FIPS 203.
public mp def invNtt (f : &mut Poly ℓ) requires PolyBound f ensures
  PolyBound f' ∧ polyCoeffs f' = invNttSpec (polyCoeffs f) : Unit := do
  let zTab := zetasTab.make ()
  invLayer (&mut f) 2 64 (&zTab)
  invLayer (&mut f) 4 32 (&zTab)
  invLayer (&mut f) 8 16 (&zTab)
  invLayer (&mut f) 16 8 (&zTab)
  invLayer (&mut f) 32 4 (&zTab)
  invLayer (&mut f) 64 2 (&zTab)
  invLayer (&mut f) 128 1 (&zTab)
  scaleInv128 (&mut f)

mp prove invNtt by
  mp_vcgen
  mp_case
    pre =>
    try
      simp only [invNtt.Pre, zetasTab.make.Post, invLayer.Pre, invLayer.Post, scaleInv128.Pre] at *
    try mp_split_hyps
    first
    | trivial
    | assumption
    | refine ⟨⟨by decide, by decide, by decide, by assumption⟩, by assumption, by omega, by omega⟩
  all_goals
    try simp only [invNtt.Post, invLayer.Post, scaleInv128.Post] at *
    try mp_split_hyps
    refine ⟨by assumption, ?_⟩
    simp_all only [invNttSpec]

/-- Proof-only bound that all four polynomial inputs to a basecase multiplication are `< q`. -/
public structure BasecaseArgsBound (a0 a1 b0 b1 : Nat) : Prop where
  /-- first coefficient of the left linear factor is reduced modulo `q` -/
  ha0 : a0 < q
  /-- second coefficient of the left linear factor is reduced modulo `q` -/
  ha1 : a1 < q
  /-- first coefficient of the right linear factor is reduced modulo `q` -/
  hb0 : b0 < q
  /-- second coefficient of the right linear factor is reduced modulo `q` -/
  hb1 : b1 < q

set_option mp.autoProve false in
-- Constant term of basecase multiplication in `Z_q[X]/(X^2 + zeta)`.
public mp def inline basecaseC0Even (a0 a1 b0 b1 : Labeled ℓ UInt64) (zetaMont : UInt64) requires
  BasecaseArgsBound a0 a1 b0 b1 ∧ zetaMont < q ensures
  result < q ∧ result = (a0 * b0 + a1 * b1 * ((zetaMont * montRInv) % q)) % q : Labeled ℓ UInt64 :=
  addQ (barrettReduce (a0 *% b0)) (montMul (barrettReduce (a1 *% b1)) zetaMont)

mp prove basecaseC0Even by
  intro a0 a1 b0 b1 zetaMont
  vcgen [basecaseC0Even]
  all_goals
    simp only [basecaseC0Even.Pre, basecaseC0Even.Post, barrettReduce.Pre, barrettReduce.Post,
      montMul.Pre, montMul.Post, addQ.Pre, addQ.Post] at *
  all_goals
    try (
        have hbp := ‹BasecaseArgsBound a0.toNat a1.toNat b0.toNat b1.toNat ∧ zetaMont.toNat < q›
        have := hbp.1.ha0
        have := hbp.1.ha1
        have := hbp.1.hb0
        have := hbp.1.hb1
        have := hbp.2
        have ⟨h0lt, h0eq⟩ := mul_u64_lt_q2 (a := a0) (b := b0) (by omega) (by omega)
        have ⟨h1lt, h1eq⟩ := mul_u64_lt_q2 (a := a1) (b := b1) (by omega) (by omega))
  · omega
  · omega
  · omega
  · omega
  · rcases ‹_ < 3329 ∧ _ = (a0 * b0).toNat % 3329› with ⟨_, hp0⟩
    rcases ‹_ < 3329 ∧ _ = (a1 * b1).toNat % 3329› with ⟨_, hp1⟩
    rcases ‹_ < 3329 ∧ _ = _ * zetaMont.toNat * 169 % 3329› with ⟨_, hm⟩
    rcases ‹_ < 3329 ∧ _ = (_ + _) % 3329› with ⟨_, heq⟩
    rw [heq, hp0, hm, hp1, h0eq, h1eq]
    refine ⟨Nat.mod_lt _ (by decide), ?_⟩
    rw [Nat.mul_assoc (a1.toNat * b1.toNat % 3329) zetaMont.toNat 169,
      Nat.mod_mul_mod (a1.toNat * b1.toNat) (zetaMont.toNat * 169) 3329, ←
      Nat.mul_mod_mod (a1.toNat * b1.toNat) (zetaMont.toNat * 169) 3329, Nat.mod_add_mod,
      Nat.add_mod_mod]
  all_goals exfalso
  all_goals simp_all

set_option mp.autoProve false in
-- Constant term of basecase multiplication in `Z_q[X]/(X^2 - (q - zeta))`.
public mp def inline basecaseC0Odd (a0 a1 b0 b1 : Labeled ℓ UInt64) (zetaMont : UInt64) requires
  BasecaseArgsBound a0 a1 b0 b1 ∧ zetaMont < q ensures
  result < q ∧ result = (a0 * b0 + a1 * b1 * ((q - ((zetaMont * montRInv) % q)) % q)) % q :
  Labeled ℓ UInt64 := subQ (barrettReduce (a0 *% b0)) (montMul (barrettReduce (a1 *% b1)) zetaMont)

mp prove basecaseC0Odd by
  intro a0 a1 b0 b1 zetaMont
  vcgen [basecaseC0Odd]
  all_goals
    simp only [basecaseC0Odd.Pre, basecaseC0Odd.Post, barrettReduce.Pre, barrettReduce.Post,
      montMul.Pre, montMul.Post, subQ.Pre, subQ.Post] at *
  all_goals
    try (
        have hbp := ‹BasecaseArgsBound a0.toNat a1.toNat b0.toNat b1.toNat ∧ zetaMont.toNat < q›
        have := hbp.1.ha0
        have := hbp.1.ha1
        have := hbp.1.hb0
        have := hbp.1.hb1
        have := hbp.2
        have ⟨h0lt, h0eq⟩ := mul_u64_lt_q2 (a := a0) (b := b0) (by omega) (by omega)
        have ⟨h1lt, h1eq⟩ := mul_u64_lt_q2 (a := a1) (b := b1) (by omega) (by omega))
  · omega
  · omega
  · omega
  · omega
  · rcases ‹_ < 3329 ∧ _ = (a0 * b0).toNat % 3329› with ⟨_, hp0⟩
    rcases ‹_ < 3329 ∧ _ = (a1 * b1).toNat % 3329› with ⟨_, hp1⟩
    rcases ‹_ < 3329 ∧ _ = _ * zetaMont.toNat * 169 % 3329› with ⟨_, hm⟩
    rcases ‹_ < 3329 ∧ _ = (_ + 3329 - _) % 3329› with ⟨_, heq⟩
    rw [heq, hp0, hm, hp1, h0eq, h1eq]
    refine ⟨Nat.mod_lt _ (by decide), ?_⟩
    rw [Nat.mul_assoc (a1.toNat * b1.toNat % 3329) zetaMont.toNat 169,
      Nat.mod_mul_mod (a1.toNat * b1.toNat) (zetaMont.toNat * 169) 3329, ←
      Nat.mul_mod_mod (a1.toNat * b1.toNat) (zetaMont.toNat * 169) 3329, ←
      Nat.mod_mul_mod (a1.toNat * b1.toNat) (zetaMont.toNat * 169 % 3329) 3329]
    exact
      (toNat_basecaseC0 (a0.toNat * b0.toNat) (a1.toNat * b1.toNat) (zetaMont.toNat * 169 % 3329)
          (Nat.mod_lt _ (by decide))).2.2
  all_goals exfalso
  all_goals simp_all

set_option mp.autoProve false in
-- Linear term `(a0 * b1 + a1 * b0) mod 3329` of basecase multiplication.
public mp def inline basecaseC1 (a0 a1 b0 b1 : Labeled ℓ UInt64) requires
  a0 < q ∧ a1 < q ∧ b0 < q ∧ b1 < q ensures result < q ∧ result = (a0 * b1 + a1 * b0) % q :
  Labeled ℓ UInt64 := barrettReduce (a0 *% b1 +% a1 *% b0)

mp prove basecaseC1 by
  intro a0 a1 b0 b1
  vcgen [basecaseC1]
  all_goals
    simp only [basecaseC1.Pre, basecaseC1.Post, barrettReduce.Pre, barrettReduce.Post,
      UInt64.toNat_add] at *
  all_goals
    try (
        have ⟨h1lt, h1eq⟩ := mul_u64_lt_q2 (a := a0) (b := b1) (by omega) (by omega)
        have ⟨h2lt, h2eq⟩ := mul_u64_lt_q2 (a := a1) (b := b0) (by omega) (by omega))
  · rw [h1eq, h2eq,
      Nat.mod_eq_of_lt (show a0.toNat * b1.toNat + a1.toNat * b0.toNat < 2 ^ 64 by omega)]
    omega
  · simpa only [h1eq, h2eq,
      Nat.mod_eq_of_lt (show a0.toNat * b1.toNat + a1.toNat * b0.toNat < 2 ^ 64 by omega)] using
      ‹_ < 3329 ∧ _ = ((a0 * b1).toNat + (a1 * b0).toNat) % 2 ^ 64 % 3329›
  all_goals exfalso
  all_goals simp_all

/-- Four basecase outputs written at quad `k`, covering indices `4 * k` through `4 * k + 3` of
`mulNtts`. This is data carrying the input polynomials, accumulator polynomial, quad index, and four
computed values. -/
private structure MulQuad where
  /-- left input polynomial -/
  f : Vector UInt64 256
  /-- right input polynomial -/
  g : Vector UInt64 256
  /-- current output polynomial before writing quad `k` -/
  h : Vector UInt64 256
  /-- quad index in `0..63` -/
  k : Nat
  /-- output coefficient at `4 * k` -/
  c0 : UInt64
  /-- output coefficient at `4 * k + 1` -/
  c1 : UInt64
  /-- output coefficient at `4 * k + 2` -/
  c2 : UInt64
  /-- output coefficient at `4 * k + 3` -/
  c3 : UInt64

/-- Proof-only specification of the four basecase outputs and prior prefix invariant for quad `s.k`. -/
private structure MulQuadSpec (s : MulQuad) : Prop where
  /-- quad index is in `0..63` -/
  hk : s.k < 64
  /-- previous quads `0 .. 4 * k - 1` match `mulNttsSpec` -/
  hinv :
    ∀ i (hi : i < 256),
      i < 4 * s.k →
        s.h[i].toNat < q ∧ s.h[i].toNat = (mulNttsSpec (polyCoeffs s.f) (polyCoeffs s.g))[i]
  /-- coefficient `4 * k` matches `basecaseC0Even` -/
  hc0 :
    s.c0.toNat < 3329 ∧
      s.c0.toNat =
        ((s.f[4 * s.k]'(by omega)).toNat * (s.g[4 * s.k]'(by omega)).toNat +
            (s.f[4 * s.k + 1]'(by omega)).toNat * (s.g[4 * s.k + 1]'(by omega)).toNat *
              zetaNat (64 + s.k)) %
          3329
  /-- coefficient `4 * k + 1` matches `basecaseC1` -/
  hc1 :
    s.c1.toNat < 3329 ∧
      s.c1.toNat =
        ((s.f[4 * s.k]'(by omega)).toNat * (s.g[4 * s.k + 1]'(by omega)).toNat +
            (s.f[4 * s.k + 1]'(by omega)).toNat * (s.g[4 * s.k]'(by omega)).toNat) %
          3329
  /-- coefficient `4 * k + 2` matches `basecaseC0Odd` -/
  hc2 :
    s.c2.toNat < 3329 ∧
      s.c2.toNat =
        ((s.f[4 * s.k + 2]'(by omega)).toNat * (s.g[4 * s.k + 2]'(by omega)).toNat +
            (s.f[4 * s.k + 3]'(by omega)).toNat * (s.g[4 * s.k + 3]'(by omega)).toNat *
              ((3329 - zetaNat (64 + s.k)) % 3329)) %
          3329
  /-- coefficient `4 * k + 3` matches `basecaseC1` -/
  hc3 :
    s.c3.toNat < 3329 ∧
      s.c3.toNat =
        ((s.f[4 * s.k + 2]'(by omega)).toNat * (s.g[4 * s.k + 3]'(by omega)).toNat +
            (s.f[4 * s.k + 3]'(by omega)).toNat * (s.g[4 * s.k + 2]'(by omega)).toNat) %
          3329

/-- Writing one quad of four basecase outputs advances the `mulNtts` prefix invariant from `4 * s.k`
to `4 * (s.k + 1)`. -/
private theorem mulNtts_quad_step (s : MulQuad) (hs : MulQuadSpec s) :
    ∀ i (hi : i < 256),
      i < 4 * (s.k + 1) →
        ((((s.h.set (4 * s.k) s.c0
                              (by
                                have := hs.hk; omega)).set
                          (4 * s.k + 1) s.c1
                          (by
                            have := hs.hk; omega)).set
                      (4 * s.k + 2) s.c2
                      (by
                        have := hs.hk; omega)).set
                  (4 * s.k + 3) s.c3
                  (by
                    have := hs.hk; omega))[i].toNat <
            q ∧
          ((((s.h.set (4 * s.k) s.c0
                              (by
                                have := hs.hk; omega)).set
                          (4 * s.k + 1) s.c1
                          (by
                            have := hs.hk; omega)).set
                      (4 * s.k + 2) s.c2
                      (by
                        have := hs.hk; omega)).set
                  (4 * s.k + 3) s.c3
                  (by
                    have := hs.hk; omega))[i].toNat =
            (mulNttsSpec (polyCoeffs s.f) (polyCoeffs s.g))[i] := by
  have hk := hs.hk
  intro i hi hlt
  simp only [Vector.getElem_set]
  rcases
    (by omega :
      i < 4 * s.k ∨ i = 4 * s.k ∨ i = 4 * s.k + 1 ∨ i = 4 * s.k + 2 ∨ i = 4 * s.k + 3) with
    hlt0 | rfl | rfl | rfl | rfl
  · simp only [show ¬4 * s.k + 3 = i by omega, show ¬4 * s.k + 2 = i by omega,
      show ¬4 * s.k + 1 = i by omega, show ¬4 * s.k = i by omega, ↓reduceIte]
    exact hs.hinv i hi hlt0
  all_goals
    simp only [show ¬4 * s.k + 3 = 4 * s.k by omega, show ¬4 * s.k + 2 = 4 * s.k by omega,
      show ¬4 * s.k + 1 = 4 * s.k by omega, show ¬4 * s.k + 3 = 4 * s.k + 1 by omega,
      show ¬4 * s.k + 2 = 4 * s.k + 1 by omega, show ¬4 * s.k + 3 = 4 * s.k + 2 by omega,
      ↓reduceIte, mulNttsSpec, basecaseMulSpec, Vector.getElem_ofFn,
      show (4 * s.k) / 2 = 2 * s.k by omega, show (4 * s.k + 1) / 2 = 2 * s.k by omega,
      show (4 * s.k + 2) / 2 = 2 * s.k + 1 by omega, show (4 * s.k + 3) / 2 = 2 * s.k + 1 by omega,
      show (4 * s.k) % 2 = 0 by omega, show (4 * s.k + 1) % 2 = 1 by omega,
      show (4 * s.k + 2) % 2 = 0 by omega, show (4 * s.k + 3) % 2 = 1 by omega,
      show 2 * (2 * s.k) = 4 * s.k by omega, show 2 * (2 * s.k + 1) = 4 * s.k + 2 by omega,
      show 4 * s.k + 2 + 1 = 4 * s.k + 3 by omega, beq_self_eq_true,
      show ((1 : Nat) == 0) = false from rfl, Bool.false_eq_true, coeffN_polyCoeffs,
      gammaNat_even s.k hk, gammaNat_odd s.k hk, coeff_eq s.f (4 * s.k) (by omega),
      coeff_eq s.g (4 * s.k) (by omega), coeff_eq s.f (4 * s.k + 1) (by omega),
      coeff_eq s.g (4 * s.k + 1) (by omega), coeff_eq s.f (4 * s.k + 2) (by omega),
      coeff_eq s.g (4 * s.k + 2) (by omega), coeff_eq s.f (4 * s.k + 3) (by omega),
      coeff_eq s.g (4 * s.k + 3) (by omega), q]
    first
    | exact hs.hc0
    | exact hs.hc1
    | exact hs.hc2
    | exact hs.hc3

set_option mp.autoProve false in
-- Constant-time NTT-domain multiplication `h = f * g`.
public mp def mulNtts (f g : &Poly ℓ) (h : &mut Poly ℓ) requires PolyBound f ∧ PolyBound g ensures
  PolyBound h' ∧ polyCoeffs h' = mulNttsSpec (polyCoeffs f) (polyCoeffs g) : Unit := do
  let zTab := zetasTab.make ()
  for k in 0...<64
      invariant pref _ =>
      ∀ i (hi : i < 256),
        i < 4 * pref.length →
          h'[i].toNat < q ∧ h'[i].toNat = (mulNttsSpec (polyCoeffs f) (polyCoeffs g))[i] do
    let b : usize := 4 * k
    let zeta := zTab[64 + k]
    h[b] := basecaseC0Even f[b] f[b + 1] g[b] g[b + 1] zeta
    h[b + 1] := basecaseC1 f[b] f[b + 1] g[b] g[b + 1]
    h[b + 2] := basecaseC0Odd f[b + 2] f[b + 3] g[b + 2] g[b + 3] zeta
    h[b + 3] := basecaseC1 f[b + 2] f[b + 3] g[b + 2] g[b + 3]

mp prove mulNtts by
  mp_vcgen
  mp_case obligation =>
    exfalso
    try have := Range.split_usize ‹_ = _ ++ _ :: _›
    try simp only [mulNtts.Pre, Scalar.toNat_usize, Scalar.bound_usize, sizeMax] at *
    omega
  mp_case loop_entry.k =>
    exfalso
    simp at *
  mp_case pre =>
    try have := Range.split_usize ‹_ = _ ++ _ :: _›
    try simp only [mulNtts.Pre, basecaseC0Even.Pre, basecaseC0Odd.Pre, basecaseC1.Pre] at *
    first
    | trivial
    | omega
    | ( obtain ⟨hbf, hbg⟩ := ‹PolyBound f ∧ PolyBound g›
        try have hzt := ‹_ = zetasTab›
        try rw [hzt, zetasTab_toNat _ (by omega)]
        exact
          ⟨⟨hbf _ (by omega), hbf _ (by omega), hbg _ (by omega), hbg _ (by omega)⟩,
            zetaMontNat_lt _⟩)
    | ( obtain ⟨hbf, hbg⟩ := ‹PolyBound f ∧ PolyBound g›
        exact ⟨hbf _ (by omega), hbf _ (by omega), hbg _ (by omega), hbg _ (by omega)⟩)
  mp_case loop_step.k =>
    obtain ⟨hk, _⟩ := Range.split_usize ‹_ = _ ++ _ :: _›
    try
      simp only [basecaseC0Even.Post, basecaseC0Odd.Post, basecaseC1.Post, zetasTab.make.Post,
        Scalar.toNat_usize] at *
    have hzt := ‹_ = zetasTab›
    try simp only [hzt, zetasTab_toNat _ (by omega), zetaMont_mul_RInv] at *
    rw [← hk] at hinv
    have hstep :=
      mulNtts_quad_step { f := f, g := g, h := h', k := k, c0 := _, c1 := _, c2 := _, c3 := _ }
        ⟨show k < 64 by omega, hinv, ‹_ < 3329 ∧ _ = (f[4 * k].toNat * g[4 * k].toNat + _) % 3329›,
          ‹_ < 3329 ∧ _ = (f[4 * k].toNat * g[4 * k + 1].toNat + _) % 3329›,
          ‹_ < 3329 ∧ _ = (f[4 * k + 2].toNat * g[4 * k + 2].toNat + _) % 3329›,
          ‹_ < 3329 ∧ _ = (f[4 * k + 2].toNat * g[4 * k + 3].toNat + _) % 3329›⟩
    simpa only [List.length_append, List.length_singleton, ← hk] using hstep
  mp_case loop_exit =>
    simp only [mulNtts.Post, length_range_nat] at *
    exact
      ⟨fun i hi => (hinv i hi (by omega)).1,
        polyCoeffs_eq_of_pointwise _ _ fun i hi => (hinv i hi (by omega)).2⟩

set_option mp.autoProve false in
-- Constant-time polynomial addition modulo `3329`: `h = a + b`.
public mp def polyAdd (a b : &Poly ℓ) (h : &mut Poly ℓ) requires PolyBound a ∧ PolyBound b ensures
  PolyBound h' ∧ ∀ i (hi : i < 256), h'[i].toNat = (a[i].toNat + b[i].toNat) % q : Unit := do
  for i in 0...<256
      invariant pref _ =>
      ∀ j (hj : j < 256),
        j < pref.length → h'[j].toNat < q ∧ h'[j].toNat = (a[j].toNat + b[j].toNat) % q do
    h[i] := addQ a[i] b[i]

mp prove polyAdd by
  mp_vcgen
  mp_case obligation =>
    exfalso
    try have := Range.split_usize ‹_ = _ ++ _ :: _›
    try simp only [Scalar.toNat_usize, Scalar.bound_usize, sizeMax] at *
    omega
  mp_case loop_entry.i => simp at *
  mp_case pre =>
    have := Range.split_usize ‹_ = _ ++ _ :: _›
    try simp only [polyAdd.Pre, addQ.Pre] at *
    first
    | omega
    | exact ⟨h_pre.1 _ (by omega), h_pre.2 _ (by omega)⟩
  mp_case loop_step.i =>
    obtain ⟨hi, _⟩ := Range.split_usize ‹_ = _ ++ _ :: _›
    try simp only [addQ.Post] at *
    intro j hj hlt
    simp only [Vector.getElem_set, List.length_append, List.length_singleton] at hlt ⊢
    split
    · subst_vars
      exact ‹_ < 3329 ∧ _ = _ % 3329›
    · exact hinv j hj (by omega)
  mp_case loop_exit =>
    simp only [polyAdd.Post, length_range_nat] at *
    exact ⟨fun i hi => (hinv i hi hi).1, fun i hi => (hinv i hi hi).2⟩

set_option mp.autoProve false in
-- Constant-time polynomial subtraction modulo `3329`: `h = a - b`.
public mp def polySub (a b : &Poly ℓ) (h : &mut Poly ℓ) requires PolyBound a ∧ PolyBound b ensures
  PolyBound h' ∧ ∀ i (hi : i < 256), h'[i].toNat = (a[i].toNat + q - b[i].toNat) % q : Unit := do
  for i in 0...<256
      invariant pref _ =>
      ∀ j (hj : j < 256),
        j < pref.length → h'[j].toNat < q ∧ h'[j].toNat = (a[j].toNat + q - b[j].toNat) % q do
    h[i] := subQ a[i] b[i]

mp prove polySub by
  mp_vcgen
  mp_case obligation =>
    exfalso
    try have := Range.split_usize ‹_ = _ ++ _ :: _›
    try simp only [Scalar.toNat_usize, Scalar.bound_usize, sizeMax] at *
    omega
  mp_case loop_entry.i => simp at *
  mp_case pre =>
    have := Range.split_usize ‹_ = _ ++ _ :: _›
    try simp only [polySub.Pre, subQ.Pre] at *
    first
    | omega
    | exact ⟨h_pre.1 _ (by omega), h_pre.2 _ (by omega)⟩
  mp_case loop_step.i =>
    obtain ⟨hi, _⟩ := Range.split_usize ‹_ = _ ++ _ :: _›
    try simp only [subQ.Post] at *
    intro j hj hlt
    simp only [Vector.getElem_set, List.length_append, List.length_singleton] at hlt ⊢
    split
    · subst_vars
      exact ‹_ < 3329 ∧ _ = _ % 3329›
    · exact hinv j hj (by omega)
  mp_case loop_exit =>
    simp only [polySub.Post, length_range_nat] at *
    exact ⟨fun i hi => (hinv i hi hi).1, fun i hi => (hinv i hi hi).2⟩

/-! ### Algebraic NTT correctness (inverse identity and negacyclic convolution) -/

private theorem coe_3329 : ((3329 : Nat) : Int) = 3329 :=
  rfl

private theorem mod_eq_of_mul_3329 {a b : Int} (k : Int) (h : a = b + 3329 * k) :
    a % 3329 = b % 3329 := by rw [h, Int.add_mul_emod_self_left]

private theorem mod_add_congr {a1 a2 b1 b2 m : Int} (h1 : a1 % m = a2 % m) (h2 : b1 % m = b2 % m) :
    (a1 + b1) % m = (a2 + b2) % m := by rw [Int.add_emod, h1, h2, ← Int.add_emod]

private theorem mod_sub_congr {a1 a2 b1 b2 m : Int} (h1 : a1 % m = a2 % m) (h2 : b1 % m = b2 % m) :
    (a1 - b1) % m = (a2 - b2) % m := by rw [Int.sub_emod, h1, h2, ← Int.sub_emod]

private theorem mod_mul_congr {a1 a2 b1 b2 m : Int} (h1 : a1 % m = a2 % m) (h2 : b1 % m = b2 % m) :
    (a1 * b1) % m = (a2 * b2) % m := by rw [Int.mul_emod, h1, h2, ← Int.mul_emod]

private theorem nat_mod_eq_of_int {x y : Nat} (h : (x : Int) % 3329 = (y : Int) % 3329) :
    x % q = y % q := by
  have hx : ((x % 3329 : Nat) : Int) = (x : Int) % 3329 := Int.natCast_emod x 3329
  have hy : ((y % 3329 : Nat) : Int) = (y : Int) % 3329 := Int.natCast_emod y 3329
  exact Int.ofNat.inj (hx.trans (h.trans hy.symm))

private theorem int_sub_mod_3329 (a c : Nat) :
    ((a + 3329 - c % 3329 : Nat) : Int) % 3329 = ((a : Int) - c) % 3329 := by
  have hc : c % 3329 < 3329 := Nat.mod_lt c (by decide)
  have hcast :
    ((a + 3329 - c % 3329 : Nat) : Int) = (a : Int) + 3329 - ((c % 3329 : Nat) : Int) := by omega
  rw [hcast, Int.natCast_emod, coe_3329]
  exact
    (mod_sub_congr (rfl : ((a : Int) + 3329) % 3329 = ((a : Int) + 3329) % 3329)
          (Int.emod_emod (c : Int) 3329)).trans
      (mod_eq_of_mul_3329 1 (by omega))

private theorem int_sub_mod_3329_mod (a c : Nat) :
    (((a + 3329 - c % 3329) % 3329 : Nat) : Int) % 3329 = ((a : Int) - c) % 3329 := by
  rw [Int.natCast_emod, coe_3329, Int.emod_emod]
  exact int_sub_mod_3329 a c

private theorem zeta_inv_pair :
    ∀ blocks : Fin 65,
      ∀ b : Fin 64,
        (blocks.val = 1 ∨
            blocks.val = 2 ∨
            blocks.val = 4 ∨ blocks.val = 8 ∨ blocks.val = 16 ∨ blocks.val = 32 ∨ blocks.val = 64) →
          b.val < blocks.val →
          (zetaNat (blocks.val + b.val) * zetaNat (2 * blocks.val - 1 - b.val)) % q = q - 1 := by
  decide

private theorem inv_128_mul : (128 * inv128) % q = 1 := by decide

private abbrev ValidLayer (halfLen blocks : Nat) : Prop :=
  (halfLen = 128 ∧ blocks = 1) ∨
    (halfLen = 64 ∧ blocks = 2) ∨
    (halfLen = 32 ∧ blocks = 4) ∨
    (halfLen = 16 ∧ blocks = 8) ∨
    (halfLen = 8 ∧ blocks = 16) ∨ (halfLen = 4 ∧ blocks = 32) ∨ (halfLen = 2 ∧ blocks = 64)

/-- Proof-only arithmetic bounds implied by `ValidLayer halfLen blocks`. -/
private structure ValidLayerFacts (halfLen blocks : Nat) : Prop where
  /-- product of full block width and block count equals 256 -/
  hProd : 2 * halfLen * blocks = 256
  /-- block count is positive -/
  hBlocksPos : 1 ≤ blocks
  /-- block count is at most 64 -/
  hBlocksLe : blocks ≤ 64
  /-- full block width is positive -/
  hWidthPos : 0 < 2 * halfLen
  /-- half-block width is positive -/
  hHalfPos : 0 < halfLen
  /-- half-block width is even -/
  hHalfEven : 2 * (halfLen / 2) = halfLen

/-- Derive block-geometry bounds from `ValidLayer halfLen blocks`. -/
private theorem valid_layer_facts {halfLen blocks : Nat} (hl : ValidLayer halfLen blocks) :
    ValidLayerFacts halfLen blocks := by
  rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ <;>
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- Reduce a `Nat` remainder modulo `3329` after casting to `Int`. -/
private theorem int_cast_mod_3329 (n : Nat) :
    ((n % 3329 : Nat) : Int) % 3329 = (n : Int) % 3329 := by
  rw [Int.natCast_emod, coe_3329, Int.emod_emod]

/-- Cast a complementary twiddle pair `(zf * zi) % q = q - 1` into `Int` modulo `3329`. -/
private theorem zeta_pair_int {zf zi : Nat} (hz : (zf * zi) % q = q - 1) :
    (zf : Int) * (zi : Int) % 3329 = (-1 : Int) % 3329 := by
  have hz' : ((zf * zi % 3329 : Nat) : Int) = 3328 := by
    rw [hz]
    rfl
  rw [Int.natCast_emod, Int.natCast_mul, coe_3329] at hz'
  exact hz'.trans (by decide)

/-- Enumerate the valid block counts for a `ValidLayer`. -/
private theorem valid_layer_disj {halfLen blocks : Nat} (hl : ValidLayer halfLen blocks) :
    blocks = 1 ∨
      blocks = 2 ∨ blocks = 4 ∨ blocks = 8 ∨ blocks = 16 ∨ blocks = 32 ∨ blocks = 64 := by
  rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ <;>
    omega

private theorem zeta_pair_nat {halfLen blocks idx : Nat} (hl : ValidLayer halfLen blocks)
    (hidx : idx < 256) :
    (zetaNat (blocks + idx / (2 * halfLen)) * zetaNat (2 * blocks - 1 - idx / (2 * halfLen))) % q =
      q - 1 := by
  have hf := valid_layer_facts hl
  have hlt : idx < blocks * (2 * halfLen) := by
    rw [Nat.mul_comm, hf.hProd]
    exact hidx
  have hdiv : idx / (2 * halfLen) < blocks := (Nat.div_lt_iff_lt_mul hf.hWidthPos).mpr hlt
  have := hf.hBlocksLe
  exact zeta_inv_pair ⟨blocks, by omega⟩ ⟨idx / (2 * halfLen), by omega⟩ (valid_layer_disj hl) hdiv

private theorem layer_idx_lt {halfLen blocks idx : Nat} (hl : ValidLayer halfLen blocks)
    (hidx : idx < 256) (hpos : idx % (2 * halfLen) < halfLen) : idx + halfLen < 256 := by
  have hf := valid_layer_facts hl
  have hlt : idx < blocks * (2 * halfLen) := by
    rw [Nat.mul_comm, hf.hProd]
    exact hidx
  have hdiv : idx / (2 * halfLen) < blocks := (Nat.div_lt_iff_lt_mul hf.hWidthPos).mpr hlt
  have hd := Nat.div_add_mod' idx (2 * halfLen)
  have hbd := Nat.mul_le_mul_right (2 * halfLen) hdiv
  rw [Nat.succ_mul, Nat.mul_comm blocks, hf.hProd] at hbd
  omega

/-- Quotient and remainder of `n = d * q + r` with `r < d`. -/
private theorem div_mod_of_mul_add {d q r n : Nat} (hd : 0 < d) (hr : r < d) (h : d * q + r = n) :
    n / d = q ∧ n % d = r := by
  rw [← h, Nat.mul_add_div hd, Nat.div_eq_of_lt hr, Nat.add_zero, Nat.mul_add_mod,
    Nat.mod_eq_of_lt hr]
  exact ⟨rfl, rfl⟩

private theorem layer_div_add {halfLen idx : Nat} (h2 : 0 < 2 * halfLen)
    (hpos : idx % (2 * halfLen) < halfLen) :
    (idx + halfLen) / (2 * halfLen) = idx / (2 * halfLen) :=
  have := Nat.div_add_mod idx (2 * halfLen)
  (div_mod_of_mul_add (q := idx / (2 * halfLen)) (r := idx % (2 * halfLen) + halfLen) h2 (by omega)
      (by omega)).1

private theorem layer_mod_add {halfLen idx : Nat} (h2 : 0 < 2 * halfLen)
    (hpos : idx % (2 * halfLen) < halfLen) :
    (idx + halfLen) % (2 * halfLen) = idx % (2 * halfLen) + halfLen :=
  have := Nat.div_add_mod idx (2 * halfLen)
  (div_mod_of_mul_add (q := idx / (2 * halfLen)) (r := idx % (2 * halfLen) + halfLen) h2 (by omega)
      (by omega)).2

private theorem layer_div_sub {halfLen idx : Nat} (h2 : 0 < 2 * halfLen)
    (hpos : ¬idx % (2 * halfLen) < halfLen) :
    (idx - halfLen) / (2 * halfLen) = idx / (2 * halfLen) :=
  have := Nat.mod_lt idx h2
  have := Nat.div_add_mod idx (2 * halfLen)
  (div_mod_of_mul_add (q := idx / (2 * halfLen)) (r := idx % (2 * halfLen) - halfLen) h2 (by omega)
      (by omega)).1

private theorem layer_mod_sub {halfLen idx : Nat} (h2 : 0 < 2 * halfLen)
    (hpos : ¬idx % (2 * halfLen) < halfLen) :
    (idx - halfLen) % (2 * halfLen) = idx % (2 * halfLen) - halfLen :=
  have := Nat.mod_lt idx h2
  have := Nat.div_add_mod idx (2 * halfLen)
  (div_mod_of_mul_add (q := idx / (2 * halfLen)) (r := idx % (2 * halfLen) - halfLen) h2 (by omega)
      (by omega)).2

private theorem mod_add_sub_nat (a c : Nat) :
    ((a + c) % q + (a + q - c % q) % q) % q = (2 * a) % q := by
  unfold q
  apply nat_mod_eq_of_int
  rw [Int.natCast_add, Int.natCast_mul]
  have h1 : (((a + c) % 3329 : Nat) : Int) % 3329 = ((a : Int) + c) % 3329 := by
    rw [int_cast_mod_3329, Int.natCast_add]
  exact (mod_add_congr h1 (int_sub_mod_3329_mod a c)).trans (congrArg (· % 3329) (by omega))

private theorem mod_sub_add_nat (a b zf zi : Nat) (hz : (zf * zi) % q = q - 1) :
    (zi * (((a + q - zf * b % q) % q + q - (a + zf * b) % q % q) % q)) % q = (2 * b) % q := by
  have hzI : (zi : Int) * (zf : Int) % 3329 = (-1 : Int) % 3329 := by
    rw [Int.mul_comm]
    exact zeta_pair_int hz
  unfold q
  apply nat_mod_eq_of_int
  have h1 :
    (((a + 3329 - zf * b % 3329) % 3329 : Nat) : Int) % 3329 =
      ((a : Int) - (zf : Int) * (b : Int)) % 3329 := by
    simpa only [Int.natCast_mul] using int_sub_mod_3329_mod a (zf * b)
  have h2 :
    (((a + zf * b) % 3329 : Nat) : Int) % 3329 = ((a : Int) + (zf : Int) * (b : Int)) % 3329 := by
    rw [int_cast_mod_3329, Int.natCast_add, Int.natCast_mul]
  have hdiff :
    ((((a + 3329 - zf * b % 3329) % 3329 + 3329 - (a + zf * b) % 3329 % 3329) % 3329 : Nat) : Int) %
        3329 =
      ((-2 : Int) * ((zf : Int) * (b : Int))) % 3329 :=
    (int_sub_mod_3329_mod _ _).trans ((mod_sub_congr h1 h2).trans (congrArg (· % 3329) (by omega)))
  rw [Int.natCast_mul, Int.natCast_mul]
  refine (mod_mul_congr rfl hdiff).trans ?_
  rw [show
      (zi : Int) * ((-2 : Int) * ((zf : Int) * (b : Int))) =
        (-2 : Int) * (((zi : Int) * (zf : Int)) * (b : Int))
      by ac_rfl]
  exact (mod_mul_congr rfl (mod_mul_congr hzI rfl)).trans (congrArg (· % 3329) (by omega))

/-- Simplify the forward-times-inverse butterfly cross term in `Int` modulo `3329`. -/
private theorem mod_inv_term_int (a b zi zf : Nat) (hz : (zf * zi) % q = q - 1) :
    ((zf : Int) * ((zi * ((b + 3329 - a % 3329) % 3329) % 3329 : Nat) : Int)) % 3329 =
      ((-1 : Int) * ((b : Int) - (a : Int))) % 3329 := by
  have hm1 :
    ((zi * ((b + 3329 - a % 3329) % 3329) % 3329 : Nat) : Int) % 3329 =
      ((zi : Int) * ((b : Int) - (a : Int))) % 3329 := by
    rw [int_cast_mod_3329, Int.natCast_mul]
    exact mod_mul_congr rfl (int_sub_mod_3329_mod b a)
  refine (mod_mul_congr rfl hm1).trans ?_
  rw [← Int.mul_assoc]
  exact mod_mul_congr (zeta_pair_int hz) rfl

private theorem mod_fwd_inv_even (a b zi zf : Nat) (hz : (zf * zi) % q = q - 1) :
    ((a + b) % q + zf * (zi * ((b + q - a % q) % q) % q)) % q = (2 * a) % q := by
  have hm2 := mod_inv_term_int a b zi zf hz
  unfold q
  apply nat_mod_eq_of_int
  rw [Int.natCast_add, Int.natCast_mul, Int.natCast_mul]
  have h1 : (((a + b) % 3329 : Nat) : Int) % 3329 = ((a : Int) + (b : Int)) % 3329 := by
    rw [int_cast_mod_3329, Int.natCast_add]
  exact (mod_add_congr h1 hm2).trans (congrArg (· % 3329) (by omega))

private theorem mod_fwd_inv_odd (a b zi zf : Nat) (hz : (zf * zi) % q = q - 1) :
    ((a + b) % q + q - zf * (zi * ((b + q - a % q) % q) % q) % q) % q = (2 * b) % q := by
  have hm2 := mod_inv_term_int a b zi zf hz
  unfold q
  apply nat_mod_eq_of_int
  rw [Int.natCast_mul]
  refine (int_sub_mod_3329 _ _).trans ?_
  rw [Int.natCast_mul]
  have h1 : (((a + b) % 3329 : Nat) : Int) % 3329 = ((a : Int) + (b : Int)) % 3329 := by
    rw [int_cast_mod_3329, Int.natCast_add]
  exact (mod_sub_congr h1 hm2).trans (congrArg (· % 3329) (by omega))

/-- Cast a `Nat` modular product modulo `3329` into `Int` modulo `3329`. -/
private theorem int_cast_mul_mod (c a : Nat) :
    ((c * a % 3329 : Nat) : Int) % 3329 = ((c : Int) * (a : Int)) % 3329 := by
  rw [int_cast_mod_3329, Int.natCast_mul]

private theorem mod_scale_fwd_even (c z a b : Nat) :
    ((c * a % q) + z * (c * b % q)) % q = (c * ((a + z * b) % q)) % q := by
  unfold q
  apply nat_mod_eq_of_int
  rw [Int.natCast_add, Int.natCast_mul, Int.natCast_mul]
  have hab :
    (((a + z * b) % 3329 : Nat) : Int) % 3329 = ((a : Int) + (z : Int) * (b : Int)) % 3329 := by
    rw [int_cast_mod_3329, Int.natCast_add, Int.natCast_mul]
  refine
    (mod_add_congr (int_cast_mul_mod c a)
          (mod_mul_congr (a1 := (z : Int)) rfl (int_cast_mul_mod c b))).trans
      (Eq.trans (congrArg (· % 3329) ?_) (mod_mul_congr (a1 := (c : Int)) rfl hab).symm)
  rw [Int.mul_add, Int.mul_left_comm (z : Int)]

private theorem mod_scale_fwd_odd (c z a b : Nat) :
    (c * a % q + q - z * (c * b % q) % q) % q = (c * ((a + q - z * b % q) % q)) % q := by
  unfold q
  apply nat_mod_eq_of_int
  have hl :
    ((c * a % 3329 + 3329 - z * (c * b % 3329) % 3329 : Nat) : Int) % 3329 =
      ((c : Int) * (a : Int) - (z : Int) * ((c : Int) * (b : Int))) % 3329 := by
    refine (int_sub_mod_3329 _ _).trans ?_
    rw [Int.natCast_mul]
    exact mod_sub_congr (int_cast_mul_mod c a) (mod_mul_congr rfl (int_cast_mul_mod c b))
  have hr :
    ((c * ((a + 3329 - z * b % 3329) % 3329) : Nat) : Int) % 3329 =
      ((c : Int) * ((a : Int) - (z : Int) * (b : Int))) % 3329 := by
    rw [Int.natCast_mul]
    exact mod_mul_congr rfl (by simpa only [Int.natCast_mul] using int_sub_mod_3329_mod a (z * b))
  refine hl.trans (Eq.trans (congrArg (· % 3329) ?_) hr.symm)
  rw [Int.mul_sub, Int.mul_left_comm (z : Int)]

private theorem mod_scale_inv_even (c a b : Nat) :
    (c * a % q + c * b % q) % q = (c * ((a + b) % q)) % q := by
  unfold q
  apply nat_mod_eq_of_int
  rw [Int.natCast_add, Int.natCast_mul]
  have hab : (((a + b) % 3329 : Nat) : Int) % 3329 = ((a : Int) + (b : Int)) % 3329 := by
    rw [int_cast_mod_3329, Int.natCast_add]
  refine
    (mod_add_congr (int_cast_mul_mod c a) (int_cast_mul_mod c b)).trans
      (Eq.trans (congrArg (· % 3329) (Int.mul_add ..).symm)
        (mod_mul_congr (a1 := (c : Int)) rfl hab).symm)

private theorem mod_scale_inv_odd (c z a b : Nat) :
    (z * ((c * a % q + q - c * b % q % q) % q)) % q =
      (c * (z * ((a + q - b % q) % q) % q)) % q := by
  unfold q
  apply nat_mod_eq_of_int
  have hl :
    ((z * ((c * a % 3329 + 3329 - c * b % 3329 % 3329) % 3329) : Nat) : Int) % 3329 =
      ((z : Int) * ((c : Int) * (a : Int) - (c : Int) * (b : Int))) % 3329 := by
    rw [Int.natCast_mul]
    exact
      mod_mul_congr rfl
        ((int_sub_mod_3329_mod _ _).trans
          (mod_sub_congr (int_cast_mul_mod c a) (int_cast_mul_mod c b)))
  have hr :
    ((c * (z * ((a + 3329 - b % 3329) % 3329) % 3329) : Nat) : Int) % 3329 =
      ((c : Int) * ((z : Int) * ((a : Int) - (b : Int)))) % 3329 := by
    rw [Int.natCast_mul]
    exact
      mod_mul_congr rfl
        (by
          rw [int_cast_mod_3329, Int.natCast_mul]
          exact mod_mul_congr rfl (int_sub_mod_3329_mod a b))
  refine hl.trans (Eq.trans (congrArg (· % 3329) ?_) hr.symm)
  rw [Int.mul_sub (z : Int), Int.mul_sub (z : Int), Int.mul_sub (c : Int),
    Int.mul_left_comm (z : Int) (c : Int) (a : Int),
    Int.mul_left_comm (z : Int) (c : Int) (b : Int)]

private theorem getElem_fwdLayerSpec {halfLen blocks idx : Nat} (v : Vector Nat 256)
    (hidx : idx < 256) :
    (fwdLayerSpec halfLen blocks v)[idx] =
      if idx % (2 * halfLen) < halfLen then
        (coeffN v idx + zetaNat (blocks + idx / (2 * halfLen)) * coeffN v (idx + halfLen)) % q
      else
        (coeffN v (idx - halfLen) + q - zetaNat (blocks + idx / (2 * halfLen)) * coeffN v idx % q) %
          q := by
  unfold fwdLayerSpec
  rw [Vector.getElem_ofFn]

private theorem getElem_invLayerSpec {halfLen blocks idx : Nat} (v : Vector Nat 256)
    (hidx : idx < 256) :
    (invLayerSpec halfLen blocks v)[idx] =
      if idx % (2 * halfLen) < halfLen then (coeffN v idx + coeffN v (idx + halfLen)) % q
      else
        zetaNat (2 * blocks - 1 - idx / (2 * halfLen)) *
            ((coeffN v idx + q - coeffN v (idx - halfLen) % q) % q) %
          q := by
  unfold invLayerSpec
  rw [Vector.getElem_ofFn]

private theorem coeffN_map_lt {c idx : Nat} (v : Vector Nat 256) (hidx : idx < 256) :
    coeffN (Vector.map (fun x => (c * x) % q) v) idx = (c * v[idx]) % q := by
  simp only [coeffN, hidx, ↓reduceDIte, Vector.getElem_map]

private theorem coeffN_lt {idx : Nat} (v : Vector Nat 256) (hidx : idx < 256) :
    coeffN v idx = v[idx] := by simp only [coeffN, hidx, ↓reduceDIte]

private theorem fwdLayerSpec_scale {halfLen blocks : Nat} (c : Nat) (v : Vector Nat 256)
    (hl : ValidLayer halfLen blocks) :
    fwdLayerSpec halfLen blocks (Vector.map (fun x => (c * x) % q) v) =
      Vector.map (fun x => (c * x) % q) (fwdLayerSpec halfLen blocks v) := by
  apply Vector.ext
  intro idx hidx
  rw [Vector.getElem_map, getElem_fwdLayerSpec _ hidx, getElem_fwdLayerSpec _ hidx]
  split <;> rename_i hpos
  · have hlt := layer_idx_lt hl hidx hpos
    rw [coeffN_map_lt _ hidx, coeffN_map_lt _ hlt, coeffN_lt _ hidx, coeffN_lt _ hlt]
    exact mod_scale_fwd_even c _ v[idx] v[idx + halfLen]
  · rw [coeffN_map_lt _ hidx, coeffN_map_lt _ (by omega), coeffN_lt _ hidx, coeffN_lt _ (by omega)]
    exact mod_scale_fwd_odd c _ v[idx - halfLen] v[idx]

private theorem invLayerSpec_scale {halfLen blocks : Nat} (c : Nat) (v : Vector Nat 256)
    (hl : ValidLayer halfLen blocks) :
    invLayerSpec halfLen blocks (Vector.map (fun x => (c * x) % q) v) =
      Vector.map (fun x => (c * x) % q) (invLayerSpec halfLen blocks v) := by
  apply Vector.ext
  intro idx hidx
  rw [Vector.getElem_map, getElem_invLayerSpec _ hidx, getElem_invLayerSpec _ hidx]
  split <;> rename_i hpos
  · have hlt := layer_idx_lt hl hidx hpos
    rw [coeffN_map_lt _ hidx, coeffN_map_lt _ hlt, coeffN_lt _ hidx, coeffN_lt _ hlt]
    exact mod_scale_inv_even c v[idx] v[idx + halfLen]
  · rw [coeffN_map_lt _ hidx, coeffN_map_lt _ (by omega), coeffN_lt _ hidx, coeffN_lt _ (by omega)]
    exact mod_scale_inv_odd c _ v[idx] v[idx - halfLen]

private theorem invLayerSpec_fwdLayerSpec {halfLen blocks : Nat} (v : Vector Nat 256)
    (hl : ValidLayer halfLen blocks) :
    invLayerSpec halfLen blocks (fwdLayerSpec halfLen blocks v) =
      Vector.map (fun x => (2 * x) % q) v := by
  have h2 := (valid_layer_facts hl).hWidthPos
  apply Vector.ext
  intro idx hidx
  rw [Vector.getElem_map, getElem_invLayerSpec _ hidx]
  split <;> rename_i hpos
  · have hlt := layer_idx_lt hl hidx hpos
    rw [coeffN_lt _ hidx, coeffN_lt _ hlt, getElem_fwdLayerSpec _ hidx, getElem_fwdLayerSpec _ hlt,
      layer_div_add h2 hpos, layer_mod_add h2 hpos]
    simp only [hpos, ↓reduceIte, show ¬idx % (2 * halfLen) + halfLen < halfLen by omega,
      show idx + halfLen - halfLen = idx by omega, coeffN_lt _ hidx, coeffN_lt _ hlt]
    exact mod_add_sub_nat v[idx] (zetaNat (blocks + idx / (2 * halfLen)) * v[idx + halfLen])
  · have := Nat.mod_lt idx h2
    have := Nat.div_add_mod' idx (2 * halfLen)
    have hsublt : idx - halfLen < 256 := by omega
    rw [coeffN_lt _ hidx, coeffN_lt _ hsublt, getElem_fwdLayerSpec _ hidx,
      getElem_fwdLayerSpec _ hsublt, layer_div_sub h2 hpos, layer_mod_sub h2 hpos]
    simp only [hpos, ↓reduceIte, show idx % (2 * halfLen) - halfLen < halfLen by omega,
      show idx - halfLen + halfLen = idx by omega]
    rw [coeffN_lt _ hidx, coeffN_lt _ hsublt]
    exact mod_sub_add_nat v[idx - halfLen] v[idx] _ _ (zeta_pair_nat hl hidx)

private theorem fwdLayerSpec_invLayerSpec {halfLen blocks : Nat} (v : Vector Nat 256)
    (hl : ValidLayer halfLen blocks) :
    fwdLayerSpec halfLen blocks (invLayerSpec halfLen blocks v) =
      Vector.map (fun x => (2 * x) % q) v := by
  have h2 := (valid_layer_facts hl).hWidthPos
  apply Vector.ext
  intro idx hidx
  rw [Vector.getElem_map, getElem_fwdLayerSpec _ hidx]
  split <;> rename_i hpos
  · have hlt := layer_idx_lt hl hidx hpos
    rw [coeffN_lt _ hidx, coeffN_lt _ hlt, getElem_invLayerSpec _ hidx, getElem_invLayerSpec _ hlt,
      layer_div_add h2 hpos, layer_mod_add h2 hpos]
    simp only [hpos, ↓reduceIte, show ¬idx % (2 * halfLen) + halfLen < halfLen by omega,
      show idx + halfLen - halfLen = idx by omega]
    rw [coeffN_lt _ hidx, coeffN_lt _ hlt]
    exact mod_fwd_inv_even v[idx] v[idx + halfLen] _ _ (zeta_pair_nat hl hidx)
  · have := Nat.mod_lt idx h2
    have := Nat.div_add_mod' idx (2 * halfLen)
    have hsublt : idx - halfLen < 256 := by omega
    rw [coeffN_lt _ hidx, coeffN_lt _ hsublt, getElem_invLayerSpec _ hidx,
      getElem_invLayerSpec _ hsublt, layer_div_sub h2 hpos, layer_mod_sub h2 hpos]
    simp only [hpos, ↓reduceIte, show idx % (2 * halfLen) - halfLen < halfLen by omega,
      show idx - halfLen + halfLen = idx by omega]
    rw [coeffN_lt _ hidx, coeffN_lt _ hsublt]
    exact mod_fwd_inv_odd v[idx - halfLen] v[idx] _ _ (zeta_pair_nat hl hidx)

private theorem inv_pair_scaled {halfLen blocks c : Nat} (v : Vector Nat 256)
    (hl : ValidLayer halfLen blocks) :
    invLayerSpec halfLen blocks
        (Vector.map (fun x => (c * x) % q) (fwdLayerSpec halfLen blocks v)) =
      Vector.map (fun x => (2 * c * x) % q) v := by
  rw [invLayerSpec_scale c _ hl, invLayerSpec_fwdLayerSpec v hl, Vector.map_map]
  apply Vector.map_congr_left
  intro x _
  dsimp only [Function.comp_apply]
  rw [Nat.mul_mod c (2 * x % q) q, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_left_comm, Nat.mul_assoc]

private theorem fwd_pair_scaled {halfLen blocks c : Nat} (v : Vector Nat 256)
    (hl : ValidLayer halfLen blocks) :
    fwdLayerSpec halfLen blocks
        (Vector.map (fun x => (c * x) % q) (invLayerSpec halfLen blocks v)) =
      Vector.map (fun x => (2 * c * x) % q) v := by
  rw [fwdLayerSpec_scale c _ hl, fwdLayerSpec_invLayerSpec v hl, Vector.map_map]
  apply Vector.map_congr_left
  intro x _
  dsimp only [Function.comp_apply]
  rw [Nat.mul_mod c (2 * x % q) q, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_left_comm, Nat.mul_assoc]

-- Round-trip inverse of forward NTT modulo q.
public theorem invNttSpec_nttSpec (v : Vector Nat 256) :
    invNttSpec (nttSpec v) = Vector.map (· % q) v := by
  unfold invNttSpec nttSpec
  rw [invLayerSpec_fwdLayerSpec _ (by decide), inv_pair_scaled _ (by decide),
    inv_pair_scaled _ (by decide), inv_pair_scaled _ (by decide), inv_pair_scaled _ (by decide),
    inv_pair_scaled _ (by decide), inv_pair_scaled _ (by decide), Vector.map_map]
  refine Vector.map_congr_left fun x _ => ?_
  dsimp only [Function.comp_apply]
  rw [show 2 * (2 * (2 * (2 * (2 * (2 * 2))))) = 128 from rfl, Nat.mul_mod (128 * x % q) inv128 q,
    Nat.mod_mod, ← Nat.mul_mod, Nat.mul_right_comm, Nat.mul_mod (128 * inv128) x q, inv_128_mul,
    Nat.one_mul, Nat.mod_mod]

-- Round-trip forward of inverse NTT modulo q.
public theorem nttSpec_invNttSpec (v : Vector Nat 256) :
    nttSpec (invNttSpec v) = Vector.map (· % q) v := by
  unfold nttSpec invNttSpec
  have hcomm :
    ∀ w : Vector Nat 256, w.map (fun x => x * inv128 % q) = w.map (fun x => inv128 * x % q) :=
    fun _ => Vector.map_congr_left fun _ _ => by rw [Nat.mul_comm]
  rw [hcomm, fwd_pair_scaled _ (by decide), fwd_pair_scaled _ (by decide),
    fwd_pair_scaled _ (by decide), fwd_pair_scaled _ (by decide), fwd_pair_scaled _ (by decide),
    fwd_pair_scaled _ (by decide), fwd_pair_scaled _ (by decide)]
  refine Vector.map_congr_left fun x _ => ?_
  rw [show 2 * (2 * (2 * (2 * (2 * (2 * (2 * inv128)))))) = 128 * inv128 from rfl,
    Nat.mul_mod (128 * inv128) x q, inv_128_mul, Nat.one_mul, Nat.mod_mod]

private def sumRangeZ : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumRangeZ n f + f n

private theorem sumRangeZ_zero (f : Nat → Int) : sumRangeZ 0 f = 0 :=
  rfl

private theorem sumRangeZ_succ (n : Nat) (f : Nat → Int) :
    sumRangeZ (n + 1) f = sumRangeZ n f + f n :=
  rfl

private theorem sumRangeZ_const_zero : ∀ n, sumRangeZ n (fun _ => (0 : Int)) = 0
  | 0 => rfl
  | k + 1 => by
    rw [sumRangeZ_succ, sumRangeZ_const_zero k]
    omega

private theorem sumRangeZ_add :
    ∀ n (f g : Nat → Int), sumRangeZ n (fun i => f i + g i) = sumRangeZ n f + sumRangeZ n g
  | 0, _, _ => rfl
  | k + 1, f, g => by
    rw [sumRangeZ_succ, sumRangeZ_succ, sumRangeZ_succ, sumRangeZ_add k f g]
    omega

private theorem sumRangeZ_mul_left :
    ∀ n (c : Int) (f : Nat → Int), sumRangeZ n (fun i => c * f i) = c * sumRangeZ n f
  | 0, _, _ => by simp [sumRangeZ_zero]
  | k + 1, c, f => by rw [sumRangeZ_succ, sumRangeZ_succ, sumRangeZ_mul_left k c f, Int.mul_add]

private theorem sumRangeZ_split_add (a : Nat) :
    ∀ b (f : Nat → Int), sumRangeZ (a + b) f = sumRangeZ a f + sumRangeZ b (fun i => f (a + i))
  | 0, _ => by rw [Nat.add_zero, sumRangeZ_zero, Int.add_zero]
  | k + 1, f => by
    rw [show a + (k + 1) = (a + k) + 1 by omega, sumRangeZ_succ, sumRangeZ_succ,
      sumRangeZ_split_add a k f]
    omega

private theorem sumRangeZ_congr {n : Nat} {f g : Nat → Int} (h : ∀ i, i < n → f i = g i) :
    sumRangeZ n f = sumRangeZ n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [sumRangeZ_succ, sumRangeZ_succ, ih (fun i hi => h i (by omega)), h k (by omega)]

private theorem sumRangeZ_congr_mod {n : Nat} {f g : Nat → Int}
    (h : ∀ i, i < n → f i % 3329 = g i % 3329) : sumRangeZ n f % 3329 = sumRangeZ n g % 3329 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [sumRangeZ_succ, sumRangeZ_succ]
    exact mod_add_congr (ih (fun i hi => h i (by omega))) (h k (by omega))

private theorem sumRangeZ_nonneg (n : Nat) (f : Nat → Int) (h : ∀ i, 0 ≤ f i) :
    0 ≤ sumRangeZ n f := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ k ih =>
    have := h k
    rw [sumRangeZ_succ]
    omega

private theorem foldl_range_add (n acc : Nat) (f : Nat → Nat) :
    (List.range n).foldl (fun a i => a + f i) acc =
      acc + (sumRangeZ n (fun i => (f i : Int))).toNat := by
  induction n generalizing acc with
  | zero => simp [sumRangeZ_zero]
  | succ k ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [ih, sumRangeZ_succ]
    rw [Int.toNat_add (sumRangeZ_nonneg k _ (fun i => Int.natCast_nonneg _)) (Int.natCast_nonneg _),
      Int.toNat_natCast, Nat.add_assoc]

private theorem foldl_range_ite_eq (n : Nat) (P : Nat → Prop) [DecidablePred P] (f : Nat → Nat) :
    (List.range n).foldl (fun acc i => if P i then acc + f i else acc) 0 =
      (sumRangeZ n (fun i => if P i then (f i : Int) else 0)).toNat := by
  have hrew :
    (fun acc i => if P i then acc + f i else acc) =
      (fun acc i => acc + if P i then f i else 0) := by
    funext acc i
    split <;> rfl
  rw [hrew, foldl_range_add]
  have hcast :
    (fun i => ((if P i then f i else 0 : Nat) : Int)) =
      (fun i => if P i then (f i : Int) else 0) := by
    funext i
    split <;> rfl
  rw [hcast, Nat.zero_add]

private def layerRoot (blocks b : Nat) : Nat :=
  if blocks = 128 then gammaNat b else (zetaNat (blocks + b) * zetaNat (blocks + b)) % q

private theorem layerRoot_1_0 : layerRoot 1 0 = q - 1 := by decide

private theorem layerRoot_even :
    ∀ blocks : Fin 65,
      ∀ b : Fin 64,
        (blocks.val = 1 ∨
            blocks.val = 2 ∨
            blocks.val = 4 ∨ blocks.val = 8 ∨ blocks.val = 16 ∨ blocks.val = 32 ∨ blocks.val = 64) →
          b.val < blocks.val →
          layerRoot (2 * blocks.val) (2 * b.val) = zetaNat (blocks.val + b.val) := by
  decide

private theorem layerRoot_odd :
    ∀ blocks : Fin 65,
      ∀ b : Fin 64,
        (blocks.val = 1 ∨
            blocks.val = 2 ∨
            blocks.val = 4 ∨ blocks.val = 8 ∨ blocks.val = 16 ∨ blocks.val = 32 ∨ blocks.val = 64) →
          b.val < blocks.val →
          layerRoot (2 * blocks.val) (2 * b.val + 1) = (q - zetaNat (blocks.val + b.val)) % q := by
  decide

private theorem layerRoot_even_nat {halfLen blocks b : Nat} (hl : ValidLayer halfLen blocks)
    (hb : b < blocks) : layerRoot (2 * blocks) (2 * b) = zetaNat (blocks + b) := by
  have := (valid_layer_facts hl).hBlocksLe
  exact layerRoot_even ⟨blocks, by omega⟩ ⟨b, by omega⟩ (valid_layer_disj hl) hb

private theorem layerRoot_odd_nat {halfLen blocks b : Nat} (hl : ValidLayer halfLen blocks)
    (hb : b < blocks) : layerRoot (2 * blocks) (2 * b + 1) = (q - zetaNat (blocks + b)) % q := by
  have := (valid_layer_facts hl).hBlocksLe
  exact layerRoot_odd ⟨blocks, by omega⟩ ⟨b, by omega⟩ (valid_layer_disj hl) hb

private theorem layerRoot_self_int {halfLen blocks b : Nat} (hl : ValidLayer halfLen blocks) :
    (layerRoot blocks b : Int) % 3329 =
      ((zetaNat (blocks + b) : Int) * zetaNat (blocks + b)) % 3329 := by
  have hb64 := (valid_layer_facts hl).hBlocksLe
  unfold layerRoot
  simp only [show blocks ≠ 128 by omega, ↓reduceIte]
  unfold q
  rw [Int.natCast_emod, coe_3329, Int.natCast_mul, Int.emod_emod]

private def polyConvZ (f g : Vector Nat 256) (base L : Nat) (root : Int) (r : Nat) : Int :=
  (sumRangeZ L
        (fun i => if i ≤ r then (coeffN f (base + i) : Int) * coeffN g (base + r - i) else 0) +
      root *
        sumRangeZ L
          (fun i =>
            if r < i then (coeffN f (base + i) : Int) * coeffN g (base + r + L - i) else 0)) %
    3329

private def blockConvSpec (halfLen blocks : Nat) (f g : Vector Nat 256) : Vector Nat 256 :=
  Vector.ofFn fun idx =>
    let L := 2 * halfLen
    let b := idx.val / L
    let r := idx.val % L
    (polyConvZ f g (b * L) L (layerRoot blocks b : Int) r).toNat

private theorem getElem_blockConvSpec {halfLen blocks idx : Nat} (f g : Vector Nat 256)
    (hidx : idx < 256) :
    (blockConvSpec halfLen blocks f g)[idx] =
      (polyConvZ f g (idx / (2 * halfLen) * (2 * halfLen)) (2 * halfLen)
          (layerRoot blocks (idx / (2 * halfLen)) : Int) (idx % (2 * halfLen))).toNat := by
  unfold blockConvSpec
  rw [Vector.getElem_ofFn]

private theorem polyConvZ_toNat_int (f g : Vector Nat 256) (base L : Nat) (root : Int) (r : Nat) :
    ((polyConvZ f g base L root r).toNat : Int) = polyConvZ f g base L root r := by
  unfold polyConvZ
  exact Int.toNat_of_nonneg (by omega)

private theorem sub_eq_add_3328_mod (P N : Int) : (P - N) % 3329 = (P + 3328 * N) % 3329 := by
  rw [show P - N = P + 3328 * N + 3329 * (-N) by omega, Int.add_mul_emod_self_left]

private theorem negacyclicConv_eq_blockConv (f g : Vector Nat 256) :
    negacyclicConv f g = blockConvSpec 128 1 f g := by
  apply Vector.ext
  intro idx hidx
  rw [negacyclicConv, Vector.getElem_ofFn, getElem_blockConvSpec _ _ hidx]
  dsimp only [negacyclicAt, polyConvZ]
  rw [Nat.div_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.zero_mul, foldl_range_ite_eq,
    foldl_range_ite_eq, layerRoot_1_0]
  unfold q
  have hcast :
    ∀ (P : Nat → Prop) [DecidablePred P] (h : Nat → Nat),
      ((sumRangeZ 256 fun i => if P i then ((h i : Nat) : Int) else 0).toNat : Int) =
        sumRangeZ 256 fun i => if P i then ((h i : Nat) : Int) else 0 :=
    fun P _ h => Int.toNat_of_nonneg (sumRangeZ_nonneg 256 _ fun i => by split <;> omega)
  rw [hcast, hcast, coe_3329, sub_eq_add_3328_mod, show ((3329 - 1 : Nat) : Int) = 3328 from rfl,
    show 2 * 128 = 256 from rfl]
  exact
    congrArg Int.toNat
      (congrArg (· % 3329)
        (congr (congrArg (· + ·) (sumRangeZ_congr fun i _ => by split <;> simp [Int.natCast_mul]))
          (congrArg (3328 * ·) (sumRangeZ_congr fun i _ => by split <;> simp [Int.natCast_mul]))))

private theorem blockConv_128_eq_mulNttsSpec (f g : Vector Nat 256) :
    blockConvSpec 1 128 f g = mulNttsSpec f g := by
  refine Vector.ext fun idx hidx => ?_
  rw [getElem_blockConvSpec _ _ hidx, mulNttsSpec, Vector.getElem_ofFn]
  dsimp only [basecaseMulSpec]
  rw [show layerRoot 128 (idx / 2) = gammaNat (idx / 2) from rfl]
  simp only [Nat.mul_one]
  have htoNat : ∀ (n : Nat) (z : Int), (n : Int) % 3329 = z % 3329 → (z % 3329).toNat = n % q :=
    fun n _ h => by rw [← h, ← coe_3329, ← Int.natCast_emod, Int.toNat_natCast]
  rcases (by omega : idx % 2 = 0 ∨ idx % 2 = 1) with hm | hm
  · simp only [hm, beq_self_eq_true, ↓reduceIte, polyConvZ, sumRangeZ_succ, sumRangeZ_zero,
      Nat.mul_comm (idx / 2) 2, show (0 : Nat) ≤ 0 by omega, show ¬1 ≤ (0 : Nat) by omega,
      show ¬(0 : Nat) < 0 by omega, show (0 : Nat) < 1 by omega, Nat.add_zero, Nat.sub_zero,
      Int.zero_add, Int.add_zero, show 2 * (idx / 2) + 2 - 1 = 2 * (idx / 2) + 1 by omega]
    refine htoNat _ _ (congrArg (· % 3329) ?_)
    simp only [Int.natCast_add, Int.natCast_mul]
    ac_rfl
  · simp only [hm, show (1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte, polyConvZ,
      sumRangeZ_succ, sumRangeZ_zero, Nat.mul_comm (idx / 2) 2, show (0 : Nat) ≤ 1 by omega,
      show (1 : Nat) ≤ 1 by omega, show ¬1 < (0 : Nat) by omega, show ¬1 < (1 : Nat) by omega,
      Nat.add_zero, Nat.add_sub_cancel, Nat.sub_zero, Int.zero_add, Int.add_zero, Int.mul_zero]
    exact htoNat _ _ (congrArg (· % 3329) (by simp only [Int.natCast_add, Int.natCast_mul]))

/-- Add two `sumRangeZ` sums gated by the same decidable predicate `P`. -/
private theorem sumRangeZ_ite_add (m : Nat) (P : Nat → Prop) [DecidablePred P] (a b : Nat → Int) :
    sumRangeZ m (fun i => if P i then a i else 0) + sumRangeZ m (fun i => if P i then b i else 0) =
      sumRangeZ m (fun i => if P i then a i + b i else 0) := by
  rw [← sumRangeZ_add]
  exact sumRangeZ_congr fun i _ => by split <;> omega

private theorem polyConvZ_split_lo (f g : Vector Nat 256) (base m r : Nat) (z : Int) (hr : r < m) :
    polyConvZ f g base (2 * m) (z * z) r =
      (sumRangeZ m
            (fun i => if i ≤ r then (coeffN f (base + i) : Int) * coeffN g (base + r - i) else 0) +
          z * z *
            (sumRangeZ m
                (fun i =>
                  if i ≤ r then (coeffN f (base + m + i) : Int) * coeffN g (base + m + r - i)
                  else 0) +
              sumRangeZ m
                (fun i =>
                  if r < i then
                    (coeffN f (base + i) : Int) * coeffN g (base + m + r + m - i) +
                      (coeffN f (base + m + i) : Int) * coeffN g (base + r + m - i)
                  else 0))) %
        3329 := by
  unfold polyConvZ
  rw [show 2 * m = m + m by omega, sumRangeZ_split_add, sumRangeZ_split_add]
  congr 1
  have h1 :
    sumRangeZ m
        (fun i =>
          if m + i ≤ r then (coeffN f (base + (m + i)) : Int) * coeffN g (base + r - (m + i))
          else 0) =
      0 :=
    (sumRangeZ_congr fun i _ => by simp only [show ¬m + i ≤ r by omega, ↓reduceIte]).trans
      (sumRangeZ_const_zero m)
  have h2 :
    sumRangeZ m
        (fun i =>
          if r < i then (coeffN f (base + i) : Int) * coeffN g (base + r + (m + m) - i) else 0) =
      sumRangeZ m
        (fun i =>
          if r < i then (coeffN f (base + i) : Int) * coeffN g (base + m + r + m - i) else 0) :=
    sumRangeZ_congr fun i _ => by
      split <;>
        first
        | rw [show base + r + (m + m) - i = base + m + r + m - i by omega]
        | rfl
  have h3 :
    sumRangeZ m
        (fun i =>
          if r < m + i then
            (coeffN f (base + (m + i)) : Int) * coeffN g (base + r + (m + m) - (m + i))
          else 0) =
      sumRangeZ m
          (fun i =>
            if i ≤ r then (coeffN f (base + m + i) : Int) * coeffN g (base + m + r - i) else 0) +
        sumRangeZ m
          (fun i =>
            if r < i then (coeffN f (base + m + i) : Int) * coeffN g (base + r + m - i)
            else 0) := by
    rw [← sumRangeZ_add]
    refine sumRangeZ_congr fun i _ => ?_
    by_cases hir : i ≤ r
    · simp only [show r < m + i by omega, hir, show ¬r < i by omega, ↓reduceIte, Int.add_zero,
        show base + (m + i) = base + m + i by omega,
        show base + r + (m + m) - (m + i) = base + m + r - i by omega]
    · simp only [show r < m + i by omega, hir, show r < i by omega, ↓reduceIte, Int.zero_add,
        show base + (m + i) = base + m + i by omega,
        show base + r + (m + m) - (m + i) = base + r + m - i by omega]
  rw [h1, h2, h3, Int.add_zero, Int.add_left_comm, sumRangeZ_ite_add,
    Int.add_comm (sumRangeZ m fun i => if i ≤ r then _ else 0)]

private theorem polyConvZ_split_hi (f g : Vector Nat 256) (base m r : Nat) (z : Int) (hr : r < m) :
    polyConvZ f g base (2 * m) (z * z) (r + m) =
      (sumRangeZ m
            (fun i =>
              if i ≤ r then
                (coeffN f (base + i) : Int) * coeffN g (base + m + r - i) +
                  (coeffN f (base + m + i) : Int) * coeffN g (base + r - i)
              else 0) +
          sumRangeZ m
            (fun i =>
              if r < i then (coeffN f (base + i) : Int) * coeffN g (base + r + m - i) else 0) +
          z * z *
            sumRangeZ m
              (fun i =>
                if r < i then (coeffN f (base + m + i) : Int) * coeffN g (base + m + r + m - i)
                else 0)) %
        3329 := by
  unfold polyConvZ
  rw [show 2 * m = m + m by omega, sumRangeZ_split_add, sumRangeZ_split_add]
  congr 1
  have h1 :
    sumRangeZ m
        (fun i =>
          if i ≤ r + m then (coeffN f (base + i) : Int) * coeffN g (base + (r + m) - i) else 0) =
      sumRangeZ m
          (fun i =>
            if i ≤ r then (coeffN f (base + i) : Int) * coeffN g (base + m + r - i) else 0) +
        sumRangeZ m
          (fun i =>
            if r < i then (coeffN f (base + i) : Int) * coeffN g (base + r + m - i) else 0) := by
    rw [← sumRangeZ_add]
    refine sumRangeZ_congr fun i hi => ?_
    by_cases hir : i ≤ r
    · simp only [show i ≤ r + m by omega, hir, show ¬r < i by omega, ↓reduceIte, Int.add_zero,
        show base + (r + m) - i = base + m + r - i by omega]
    · simp only [show i ≤ r + m by omega, hir, show r < i by omega, ↓reduceIte, Int.zero_add,
        show base + (r + m) - i = base + r + m - i by omega]
  have h2 :
    sumRangeZ m
        (fun i =>
          if m + i ≤ r + m then
            (coeffN f (base + (m + i)) : Int) * coeffN g (base + (r + m) - (m + i))
          else 0) =
      sumRangeZ m
        (fun i => if i ≤ r then (coeffN f (base + m + i) : Int) * coeffN g (base + r - i) else 0) :=
    sumRangeZ_congr fun i _ => by
      by_cases hir : i ≤ r <;>
        simp only [show (m + i ≤ r + m) ↔ (i ≤ r) by omega, hir, ↓reduceIte,
          show base + (m + i) = base + m + i by omega,
          show base + (r + m) - (m + i) = base + r - i by omega]
  have h3 :
    sumRangeZ m
        (fun i =>
          if r + m < i then (coeffN f (base + i) : Int) * coeffN g (base + (r + m) + (m + m) - i)
          else 0) =
      0 :=
    (sumRangeZ_congr fun i hi => by simp only [show ¬r + m < i by omega, ↓reduceIte]).trans
      (sumRangeZ_const_zero m)
  have h4 :
    sumRangeZ m
        (fun i =>
          if r + m < m + i then
            (coeffN f (base + (m + i)) : Int) * coeffN g (base + (r + m) + (m + m) - (m + i))
          else 0) =
      sumRangeZ m
        (fun i =>
          if r < i then (coeffN f (base + m + i) : Int) * coeffN g (base + m + r + m - i) else 0) :=
    sumRangeZ_congr fun i _ => by
      by_cases hir : r < i <;>
        simp only [show (r + m < m + i) ↔ (r < i) by omega, hir, ↓reduceIte,
          show base + (m + i) = base + m + i by omega,
          show base + (r + m) + (m + m) - (m + i) = base + m + r + m - i by omega]
  rw [h1, h2, h3, h4, Int.zero_add,
    Int.add_right_comm _ (sumRangeZ m fun i => if r < i then _ else _), sumRangeZ_ite_add]

/-- Expand the bilinear sum of `(a1 i + c * a2 i) * (b1 i + c * b2 i)` over predicate `P`. -/
private theorem sumRangeZ_lin_expand (m : Nat) (P : Nat → Prop) [DecidablePred P] (c : Int)
    (a1 a2 b1 b2 : Nat → Int) :
    sumRangeZ m (fun i => if P i then (a1 i + c * a2 i) * (b1 i + c * b2 i) else 0) =
      sumRangeZ m (fun i => if P i then a1 i * b1 i else 0) +
        c * sumRangeZ m (fun i => if P i then a1 i * b2 i + a2 i * b1 i else 0) +
        c * c * sumRangeZ m (fun i => if P i then a2 i * b2 i else 0) := by
  rw [← sumRangeZ_mul_left, ← sumRangeZ_mul_left, ← sumRangeZ_add, ← sumRangeZ_add]
  apply sumRangeZ_congr
  intro i _
  by_cases h : P i
  · simp only [h, ↓reduceIte, Int.add_mul, Int.mul_add]
    rw [show a1 i * (c * b2 i) = c * (a1 i * b2 i) by ac_rfl,
      show c * a2 i * b1 i = c * (a2 i * b1 i) by ac_rfl,
      show c * a2 i * (c * b2 i) = c * c * (a2 i * b2 i) by ac_rfl]
    ac_rfl
  · simp [h]

private theorem polyConvZ_crt_alg (f g : Vector Nat 256) (base m r : Nat) (s z : Int)
    (hs : s * s = 1) :
    (sumRangeZ m
            (fun i => if i ≤ r then (coeffN f (base + i) : Int) * coeffN g (base + r - i) else 0) +
          z * z *
            (sumRangeZ m
                (fun i =>
                  if i ≤ r then (coeffN f (base + m + i) : Int) * coeffN g (base + m + r - i)
                  else 0) +
              sumRangeZ m
                (fun i =>
                  if r < i then
                    (coeffN f (base + i) : Int) * coeffN g (base + m + r + m - i) +
                      (coeffN f (base + m + i) : Int) * coeffN g (base + r + m - i)
                  else 0))) +
        (s * z) *
          (sumRangeZ m
              (fun i =>
                if i ≤ r then
                  (coeffN f (base + i) : Int) * coeffN g (base + m + r - i) +
                    (coeffN f (base + m + i) : Int) * coeffN g (base + r - i)
                else 0) +
            sumRangeZ m
              (fun i =>
                if r < i then (coeffN f (base + i) : Int) * coeffN g (base + r + m - i) else 0) +
            z * z *
              sumRangeZ m
                (fun i =>
                  if r < i then (coeffN f (base + m + i) : Int) * coeffN g (base + m + r + m - i)
                  else 0)) =
      sumRangeZ m
          (fun i =>
            if i ≤ r then
              ((coeffN f (base + i) : Int) + (s * z) * coeffN f (base + m + i)) *
                ((coeffN g (base + r - i) : Int) + (s * z) * coeffN g (base + m + r - i))
            else 0) +
        (s * z) *
          sumRangeZ m
            (fun i =>
              if r < i then
                ((coeffN f (base + i) : Int) + (s * z) * coeffN f (base + m + i)) *
                  ((coeffN g (base + r + m - i) : Int) + (s * z) * coeffN g (base + m + r + m - i))
              else 0) := by
  have hsq : (s * z) * (s * z) = z * z := by
    rw [show (s * z) * (s * z) = (s * s) * (z * z) by ac_rfl, hs, Int.one_mul]
  rw [sumRangeZ_lin_expand m (· ≤ r) (s * z), sumRangeZ_lin_expand m (r < ·) (s * z), hsq]
  repeat rw [Int.mul_add]
  rw [← Int.mul_assoc (s * z) (s * z), hsq, ← Int.mul_assoc (s * z) (z * z),
    show (s * z) * (z * z) = z * z * (s * z) by ac_rfl]
  omega

/-- Proof-only index bound and block division/remainder for `b * (2 * halfLen) + r`. -/
private structure LayerBlockDivMod (halfLen b r : Nat) : Prop where
  /-- flat index lies below 256 -/
  hLt : b * (2 * halfLen) + r < 256
  /-- quotient by full block width recovers `b` -/
  hDiv : (b * (2 * halfLen) + r) / (2 * halfLen) = b
  /-- remainder by full block width recovers `r` -/
  hMod : (b * (2 * halfLen) + r) % (2 * halfLen) = r

/-- Block-offset bounds and div/mod identities for an index `b * (2 * halfLen) + r` within a layer. -/
private theorem layer_block_div_mod {halfLen blocks b r : Nat} (hl : ValidLayer halfLen blocks)
    (hb : b < blocks) (hr : r < 2 * halfLen) : LayerBlockDivMod halfLen b r := by
  have hf := valid_layer_facts hl
  have hbd : (b + 1) * (2 * halfLen) ≤ blocks * (2 * halfLen) := Nat.mul_le_mul_right _ hb
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm blocks] at hbd
  have := hf.hProd
  refine ⟨by omega, ?_, ?_⟩
  · rw [Nat.mul_comm b, Nat.mul_add_div hf.hWidthPos, Nat.div_eq_of_lt hr, Nat.add_zero]
  · rw [Nat.mul_comm b, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]

private theorem fwdLayerSpec_coeffN_even {halfLen blocks b i : Nat} (v : Vector Nat 256)
    (hl : ValidLayer halfLen blocks) (hb : b < blocks) (hi : i < halfLen) :
    (coeffN (fwdLayerSpec halfLen blocks v) (b * (2 * halfLen) + i) : Int) % 3329 =
      ((coeffN v (b * (2 * halfLen) + i) : Int) +
          (zetaNat (blocks + b) : Int) * coeffN v (b * (2 * halfLen) + halfLen + i)) %
        3329 := by
  have hd := layer_block_div_mod hl hb (show i < 2 * halfLen by omega)
  rw [coeffN_lt _ hd.hLt, getElem_fwdLayerSpec _ hd.hLt, hd.hDiv, hd.hMod]
  simp only [hi, ↓reduceIte,
    show b * (2 * halfLen) + i + halfLen = b * (2 * halfLen) + halfLen + i by omega, q]
  rw [int_cast_mod_3329, Int.natCast_add, Int.natCast_mul]

private theorem fwdLayerSpec_coeffN_odd {halfLen blocks b i : Nat} (v : Vector Nat 256)
    (hl : ValidLayer halfLen blocks) (hb : b < blocks) (hi : i < halfLen) :
    (coeffN (fwdLayerSpec halfLen blocks v) (b * (2 * halfLen) + halfLen + i) : Int) % 3329 =
      ((coeffN v (b * (2 * halfLen) + i) : Int) +
          ((-1 : Int) * zetaNat (blocks + b)) * coeffN v (b * (2 * halfLen) + halfLen + i)) %
        3329 := by
  have hd := layer_block_div_mod hl hb (show halfLen + i < 2 * halfLen by omega)
  have hlt : b * (2 * halfLen) + halfLen + i < 256 := by simpa only [Nat.add_assoc] using hd.hLt
  have hdiv : (b * (2 * halfLen) + halfLen + i) / (2 * halfLen) = b := by
    simpa only [Nat.add_assoc] using hd.hDiv
  have hmod : (b * (2 * halfLen) + halfLen + i) % (2 * halfLen) = halfLen + i := by
    simpa only [Nat.add_assoc] using hd.hMod
  rw [coeffN_lt _ hlt, getElem_fwdLayerSpec _ hlt, hdiv, hmod]
  simp only [show ¬halfLen + i < halfLen by omega, ↓reduceIte,
    show b * (2 * halfLen) + halfLen + i - halfLen = b * (2 * halfLen) + i by omega, q]
  have hsub :=
    int_sub_mod_3329_mod (coeffN v (b * (2 * halfLen) + i))
      (zetaNat (blocks + b) * coeffN v (b * (2 * halfLen) + halfLen + i))
  rw [Int.natCast_mul] at hsub
  refine hsub.trans (congrArg (· % 3329) ?_)
  rw [Int.mul_assoc, Int.neg_mul, Int.one_mul]
  omega

/-- Block geometry and twiddle parameters for one CRT splitting step. This is data holding the
parent block origin, child width, target offset, branch sign, and square-root twiddle factor. -/
private structure CrtHalf where
  /-- starting index of the parent block of width `2 * m` -/
  base : Nat
  /-- width of each child block after splitting -/
  m : Nat
  /-- coefficient offset within the child block -/
  r : Nat
  /-- branch sign, equal to `1` for the even half and `-1` for the odd half -/
  s : Int
  /-- twiddle factor whose square is the parent block root -/
  z : Int

/-- Proof-only evidence that child polynomials `f'` and `g'` at `outBase` match the signed
butterfly combinations of `f` and `g` on parent block `h.base`. -/
private structure CrtStepHyp (f g f' g' : Vector Nat 256) (h : CrtHalf) (outBase : Nat) : Prop where
  /-- branch sign squares to `1` -/
  hs : h.s * h.s = 1
  /-- target index lies inside the child block -/
  hr : h.r < h.m
  /-- child `f'` matches the signed butterfly combination of `f` modulo `3329` -/
  hf' :
    ∀ i,
      i < h.m →
        (coeffN f' (outBase + i) : Int) % 3329 =
          ((coeffN f (h.base + i) : Int) + (h.s * h.z) * coeffN f (h.base + h.m + i)) % 3329
  /-- child `g'` matches the signed butterfly combination of `g` modulo `3329` -/
  hg' :
    ∀ i,
      i < h.m →
        (coeffN g' (outBase + i) : Int) % 3329 =
          ((coeffN g (h.base + i) : Int) + (h.s * h.z) * coeffN g (h.base + h.m + i)) % 3329

/-- Combining the lower and upper halves of a parent convolution by `h.s * h.z` splits it into a
CRT sum over child-block linear combinations modulo `3329`. -/
private theorem polyConvZ_step_mod (f g : Vector Nat 256) (h : CrtHalf) (hs : h.s * h.s = 1)
    (hr : h.r < h.m) :
    (polyConvZ f g h.base (2 * h.m) (h.z * h.z) h.r +
          (h.s * h.z) * polyConvZ f g h.base (2 * h.m) (h.z * h.z) (h.r + h.m)) %
        3329 =
      (sumRangeZ h.m
            (fun i =>
              if i ≤ h.r then
                ((coeffN f (h.base + i) : Int) + (h.s * h.z) * coeffN f (h.base + h.m + i)) *
                  ((coeffN g (h.base + h.r - i) : Int) +
                    (h.s * h.z) * coeffN g (h.base + h.m + h.r - i))
              else 0) +
          (h.s * h.z) *
            sumRangeZ h.m
              (fun i =>
                if h.r < i then
                  ((coeffN f (h.base + i) : Int) + (h.s * h.z) * coeffN f (h.base + h.m + i)) *
                    ((coeffN g (h.base + h.r + h.m - i) : Int) +
                      (h.s * h.z) * coeffN g (h.base + h.m + h.r + h.m - i))
                else 0)) %
        3329 := by
  rw [polyConvZ_split_lo f g h.base h.m h.r h.z hr, polyConvZ_split_hi f g h.base h.m h.r h.z hr]
  rw [Int.add_emod, Int.mul_emod (h.s * h.z), Int.emod_emod, Int.emod_emod, ← Int.mul_emod, ←
    Int.add_emod]
  exact congrArg (· % 3329) (polyConvZ_crt_alg f g h.base h.m h.r h.s h.z hs)

/-- One signed CRT step maps the linear combination of parent convolutions at `h.r` and `h.r + h.m`
to the child convolution `polyConvZ f' g' outBase h.m (h.s * h.z) h.r`. -/
private theorem polyConvZ_crt_step {f g f' g' : Vector Nat 256} (h : CrtHalf) (outBase : Nat)
    (hyp : CrtStepHyp f g f' g' h outBase) :
    (polyConvZ f g h.base (2 * h.m) (h.z * h.z) h.r +
          (h.s * h.z) * polyConvZ f g h.base (2 * h.m) (h.z * h.z) (h.r + h.m)) %
        3329 =
      polyConvZ f' g' outBase h.m (h.s * h.z) h.r := by
  have hr := hyp.hr
  refine (polyConvZ_step_mod f g h hyp.hs hr).trans ?_
  unfold polyConvZ
  apply mod_add_congr
  · apply sumRangeZ_congr_mod
    intro i hi
    by_cases hir : i ≤ h.r
    · simp only [hir, ↓reduceIte]
      have hf := (hyp.hf' i hi).symm
      have hg := (hyp.hg' (h.r - i) (by omega)).symm
      rw [show outBase + (h.r - i) = outBase + h.r - i by omega,
        show h.base + (h.r - i) = h.base + h.r - i by omega,
        show h.base + h.m + (h.r - i) = h.base + h.m + h.r - i by omega] at hg
      exact mod_mul_congr hf hg
    · simp [hir]
  · apply mod_mul_congr rfl
    apply sumRangeZ_congr_mod
    intro i hi
    by_cases hir : h.r < i
    · simp only [hir, ↓reduceIte]
      have hf := (hyp.hf' i hi).symm
      have hg := (hyp.hg' (h.r + h.m - i) (by omega)).symm
      rw [show outBase + (h.r + h.m - i) = outBase + h.r + h.m - i by omega,
        show h.base + (h.r + h.m - i) = h.base + h.r + h.m - i by omega,
        show h.base + h.m + (h.r + h.m - i) = h.base + h.m + h.r + h.m - i by omega] at hg
      exact mod_mul_congr hf hg
    · simp [hir]

/-- Replacing `polyConvZ`'s root with a congruent root modulo `3329` preserves the convolution value. -/
private theorem polyConvZ_root_congr {f g : Vector Nat 256} {base L r : Nat} {root1 root2 : Int}
    (hroot : root1 % 3329 = root2 % 3329) :
    polyConvZ f g base L root1 r = polyConvZ f g base L root2 r := by
  unfold polyConvZ
  exact mod_add_congr rfl (mod_mul_congr hroot rfl)

/-- Even-half CRT equality for `fwdLayerSpec_blockConvSpec` when `idx % (2 * halfLen) < halfLen`. -/
private theorem fwdLayerSpec_blockConvSpec_even {halfLen blocks idx : Nat} {f g : Vector Nat 256}
    (hl : ValidLayer halfLen blocks) (hidx : idx < 256) (hpos : idx % (2 * halfLen) < halfLen) :
    (coeffN (blockConvSpec halfLen blocks f g) idx +
          zetaNat (blocks + idx / (2 * halfLen)) *
            coeffN (blockConvSpec halfLen blocks f g) (idx + halfLen)) %
        q =
      (polyConvZ (fwdLayerSpec halfLen blocks f) (fwdLayerSpec halfLen blocks g)
          (idx / halfLen * halfLen) halfLen (layerRoot (2 * blocks) (idx / halfLen) : Int)
          (idx % halfLen)).toNat := by
  have hf := valid_layer_facts hl
  have hb : idx / (2 * halfLen) < blocks :=
    (Nat.div_lt_iff_lt_mul hf.hWidthPos).mpr
      (Nat.lt_of_lt_of_eq hidx (by rw [← hf.hProd, Nat.mul_comm]))
  have hd := Nat.div_add_mod' idx (2 * halfLen)
  have hlt2 := layer_idx_lt hl hidx hpos
  rw [coeffN_lt _ hidx, coeffN_lt _ hlt2, getElem_blockConvSpec f g hidx,
    getElem_blockConvSpec f g hlt2, layer_div_add hf.hWidthPos hpos,
    layer_mod_add hf.hWidthPos hpos]
  have hbase : (2 * (idx / (2 * halfLen))) * halfLen = idx / (2 * halfLen) * (2 * halfLen) := by
    rw [Nat.mul_comm 2, Nat.mul_assoc _ 2 halfLen]
  have hidx_rew : halfLen * (2 * (idx / (2 * halfLen))) + idx % (2 * halfLen) = idx := by
    rw [Nat.mul_comm halfLen, hbase]
    exact hd
  have ⟨hdiv_hl, hmod_hl⟩ := div_mod_of_mul_add hf.hHalfPos hpos hidx_rew
  rw [hdiv_hl, hmod_hl, hbase, layerRoot_even_nat hl hb]
  apply Int.ofNat.inj
  simp only [Int.ofNat_eq_natCast, q]
  rw [polyConvZ_toNat_int, Int.natCast_emod, coe_3329, Int.natCast_add, Int.natCast_mul,
    polyConvZ_toNat_int, polyConvZ_toNat_int, polyConvZ_root_congr (layerRoot_self_int hl),
    polyConvZ_root_congr (layerRoot_self_int hl)]
  have hstep :=
    polyConvZ_crt_step (f := f) (g := g) (f' := fwdLayerSpec halfLen blocks f) (g' :=
      fwdLayerSpec halfLen blocks g)
      ⟨idx / (2 * halfLen) * (2 * halfLen), halfLen, idx % (2 * halfLen), 1,
        (zetaNat (blocks + idx / (2 * halfLen)) : Int)⟩
      (idx / (2 * halfLen) * (2 * halfLen))
      ⟨rfl, hpos, fun i hi => by simpa only [Int.one_mul] using fwdLayerSpec_coeffN_even f hl hb hi,
        fun i hi => by simpa only [Int.one_mul] using fwdLayerSpec_coeffN_even g hl hb hi⟩
  simpa only [Int.one_mul] using hstep

/-- Cast `(q - z) % q` to `(-1) * z` modulo `3329` for `z < 3329`. -/
private theorem neg_zeta_int_mod {z : Nat} (hz : z < 3329) :
    (((q - z) % q : Nat) : Int) % 3329 = ((-1 : Int) * (z : Int)) % 3329 := by
  unfold q
  rw [int_cast_mod_3329, show ((3329 - z : Nat) : Int) = 3329 - (z : Int) by omega]
  exact mod_eq_of_mul_3329 1 (by omega)

/-- Cast the odd-half `Nat` modular butterfly subtraction into an `Int` linear combination mod `3329`. -/
private theorem odd_butterfly_sub_cast (lo hi : Int) (z : Nat) (hlo : (lo.toNat : Int) = lo)
    (hhi : (hi.toNat : Int) = hi) :
    (((lo.toNat + q - z * hi.toNat % q) % q : Nat) : Int) =
      (lo + ((-1 : Int) * (z : Int)) * hi) % 3329 := by
  unfold q
  rw [Int.natCast_emod, coe_3329]
  have hlhs := int_sub_mod_3329 lo.toNat (z * hi.toNat)
  rw [hlo, Int.natCast_mul, hhi] at hlhs
  refine hlhs.trans (congrArg (· % 3329) ?_)
  rw [Int.mul_assoc, Int.neg_mul, Int.one_mul]
  omega

/-- Odd-half CRT equality for `fwdLayerSpec_blockConvSpec` when `halfLen ≤ idx % (2 * halfLen)`. -/
private theorem fwdLayerSpec_blockConvSpec_odd {halfLen blocks idx : Nat} {f g : Vector Nat 256}
    (hl : ValidLayer halfLen blocks) (hidx : idx < 256) (hpos : ¬idx % (2 * halfLen) < halfLen) :
    (coeffN (blockConvSpec halfLen blocks f g) (idx - halfLen) + q -
          zetaNat (blocks + idx / (2 * halfLen)) * coeffN (blockConvSpec halfLen blocks f g) idx %
            q) %
        q =
      (polyConvZ (fwdLayerSpec halfLen blocks f) (fwdLayerSpec halfLen blocks g)
          (idx / halfLen * halfLen) halfLen (layerRoot (2 * blocks) (idx / halfLen) : Int)
          (idx % halfLen)).toNat := by
  have hf := valid_layer_facts hl
  have hb : idx / (2 * halfLen) < blocks :=
    (Nat.div_lt_iff_lt_mul hf.hWidthPos).mpr
      (Nat.lt_of_lt_of_eq hidx (by rw [← hf.hProd, Nat.mul_comm]))
  have hm := Nat.mod_lt idx hf.hWidthPos
  have hd := Nat.div_add_mod' idx (2 * halfLen)
  have hr : idx % (2 * halfLen) - halfLen < halfLen := by omega
  rw [coeffN_lt _ hidx, coeffN_lt _ (by omega), getElem_blockConvSpec f g hidx,
    getElem_blockConvSpec f g (by omega), layer_div_sub hf.hWidthPos hpos,
    layer_mod_sub hf.hWidthPos hpos]
  have hbase :
    (2 * (idx / (2 * halfLen)) + 1) * halfLen = idx / (2 * halfLen) * (2 * halfLen) + halfLen := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm 2, Nat.mul_assoc _ 2 halfLen]
  have hidx_rew :
    halfLen * (2 * (idx / (2 * halfLen)) + 1) + (idx % (2 * halfLen) - halfLen) = idx := by
    rw [Nat.mul_comm halfLen, hbase]
    omega
  have ⟨hdiv_hl, hmod_hl⟩ := div_mod_of_mul_add hf.hHalfPos hr hidx_rew
  rw [hdiv_hl, hmod_hl, hbase, layerRoot_odd_nat hl hb]
  apply Int.ofNat.inj
  simp only [Int.ofNat_eq_natCast]
  rw [polyConvZ_toNat_int, polyConvZ_root_congr (neg_zeta_int_mod (zetaNat_lt _)),
    odd_butterfly_sub_cast _ _ _ (polyConvZ_toNat_int ..) (polyConvZ_toNat_int ..),
    show idx % (2 * halfLen) = (idx % (2 * halfLen) - halfLen) + halfLen by omega,
    Nat.add_sub_cancel, polyConvZ_root_congr (layerRoot_self_int hl),
    polyConvZ_root_congr (layerRoot_self_int hl)]
  exact
    polyConvZ_crt_step (f := f) (g := g) (f' := fwdLayerSpec halfLen blocks f) (g' :=
      fwdLayerSpec halfLen blocks g)
      ⟨idx / (2 * halfLen) * (2 * halfLen), halfLen, idx % (2 * halfLen) - halfLen, -1,
        (zetaNat (blocks + idx / (2 * halfLen)) : Int)⟩
      (idx / (2 * halfLen) * (2 * halfLen) + halfLen)
      ⟨rfl, hr, fun i hi => fwdLayerSpec_coeffN_odd f hl hb hi, fun i hi =>
        fwdLayerSpec_coeffN_odd g hl hb hi⟩

/-- Applying one forward NTT layer to a block-wise convolution equals the next-layer block-wise
convolution of the transformed operands. -/
private theorem fwdLayerSpec_blockConvSpec {halfLen blocks : Nat} (f g : Vector Nat 256)
    (hl : ValidLayer halfLen blocks) :
    fwdLayerSpec halfLen blocks (blockConvSpec halfLen blocks f g) =
      blockConvSpec (halfLen / 2) (2 * blocks) (fwdLayerSpec halfLen blocks f)
        (fwdLayerSpec halfLen blocks g) := by
  apply Vector.ext
  intro idx hidx
  rw [getElem_fwdLayerSpec _ hidx, getElem_blockConvSpec _ _ hidx, (valid_layer_facts hl).hHalfEven]
  split <;> rename_i hpos
  · exact fwdLayerSpec_blockConvSpec_even hl hidx hpos
  · exact fwdLayerSpec_blockConvSpec_odd hl hidx hpos

-- Convolution theorem: forward NTT maps negacyclic product mod X^256 + 1 to basecase multiplication.
public theorem nttSpec_negacyclicConv (f g : Vector Nat 256) :
    nttSpec (negacyclicConv f g) = mulNttsSpec (nttSpec f) (nttSpec g) := by
  unfold nttSpec
  rw [negacyclicConv_eq_blockConv, fwdLayerSpec_blockConvSpec f g (by decide),
    fwdLayerSpec_blockConvSpec _ _ (by decide), fwdLayerSpec_blockConvSpec _ _ (by decide),
    fwdLayerSpec_blockConvSpec _ _ (by decide), fwdLayerSpec_blockConvSpec _ _ (by decide),
    fwdLayerSpec_blockConvSpec _ _ (by decide), fwdLayerSpec_blockConvSpec _ _ (by decide)]
  exact blockConv_128_eq_mulNttsSpec _ _

-- Inverse NTT of basecase NTT product recovers negacyclic convolution mod X^256 + 1.
public theorem invNttSpec_mulNttsSpec (f g : Vector Nat 256) :
    invNttSpec (mulNttsSpec (nttSpec f) (nttSpec g)) = negacyclicConv f g := by
  rw [← nttSpec_negacyclicConv f g, invNttSpec_nttSpec]
  refine Vector.ext fun i hi => ?_
  rw [Vector.getElem_map, negacyclicConv, Vector.getElem_ofFn]
  apply Nat.mod_eq_of_lt
  unfold negacyclicAt q
  dsimp only
  omega

end Millipede.Lib.Crypto.MlKem

mp unit

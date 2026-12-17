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
public abbrev q : Nat := 3329

/-- The modulus as a 64-bit word. -/
public abbrev qU64 : UInt64 := 3329

/-- The polynomial degree `n = 256`. -/
public abbrev nPoly : Nat := 256

/-- The Montgomery radix `R = 2^16`. -/
public abbrev montR : Nat := 65536

/-- `-q^(-1) mod 2^16`, satisfying `3329 * 3327 ≡ -1 (mod 2^16)`. -/
public abbrev montQInv : UInt64 := 3327

/-- `R^(-1) mod 3329`. -/
public abbrev montRInv : Nat := 169

/-- `R^2 mod 3329`, used to enter the Montgomery domain. -/
public abbrev montR2 : UInt64 := 1353

/-- `floor(2^35 / 3329)` for constant-time Barrett reduction. -/
public abbrev barrettMul : UInt64 := 10321339

/-- Right shift for Barrett reduction. -/
public abbrev barrettShift : UInt64 := 35

/-- `128^(-1) mod 3329` for inverse NTT scaling. -/
public abbrev inv128 : Nat := 3303

/-- `(128^(-1) * 2^16) mod 3329` for Montgomery inverse NTT scaling. -/
public abbrev inv128Mont : UInt64 := 512

/-- A 256-coefficient polynomial with secrecy label `ℓ`. -/
public abbrev Poly (ℓ : Secrecy) := Arr (Labeled ℓ UInt64) 256

/-- A 256-coefficient polynomial whose entries are all canonical modulo 3329. -/
@[expose] public def PolyBound (f : Vector UInt64 256) : Prop :=
  ∀ i (hi : i < 256), f[i].toNat < q

/-- The coefficient list of a polynomial as a 256-element `Vector Nat`. -/
@[expose] public def polyCoeffs (f : Vector UInt64 256) : Vector Nat 256 :=
  f.map UInt64.toNat

/-- Coefficient `i` of a `Vector Nat 256`, or 0 past the end. -/
@[expose] public def coeffN (v : Vector Nat 256) (i : Nat) : Nat :=
  if h : i < 256 then v[i] else 0

/-- Coefficient `i` of a `Vector UInt64 256` as a natural number, or 0 past the end. -/
@[expose] public def coeff (v : Vector UInt64 256) (i : Nat) : Nat :=
  if h : i < 256 then v[i].toNat else 0

@[simp] public theorem coeffN_eq (v : Vector Nat 256) (i : Nat) (hi : i < 256) :
    coeffN v i = v[i] := by
  simp [coeffN, hi]

@[simp] public theorem coeff_eq (v : Vector UInt64 256) (i : Nat) (hi : i < 256) :
    coeff v i = v[i].toNat := by
  simp [coeff, hi]

@[simp] public theorem getElem_polyCoeffs (f : Vector UInt64 256) (i : Nat) (hi : i < 256) :
    (polyCoeffs f)[i] = f[i].toNat := by
  simp [polyCoeffs]

@[simp] public theorem coeffN_polyCoeffs (f : Vector UInt64 256) (i : Nat) :
    coeffN (polyCoeffs f) i = coeff f i := by
  by_cases hi : i < 256
  · simp [hi]
  · simp [coeffN, coeff, hi]

/-! ## Twiddle factor table -/

/-- Reverse the low 7 bits of `r`. -/
@[expose] public def bitRev7 (r : Nat) : Nat :=
  (r % 2) * 64 + (r / 2 % 2) * 32 + (r / 4 % 2) * 16 + (r / 8 % 2) * 8 +
    (r / 16 % 2) * 4 + (r / 32 % 2) * 2 + (r / 64 % 2)

/-- The `i`-th FIPS 203 twiddle factor `17^(bitRev7 i) mod 3329`. -/
@[expose] public def zetaNat (i : Nat) : Nat := (17 ^ bitRev7 i) % q

/-- The `i`-th twiddle factor in Montgomery form `(zetaNat i * 2^16) mod 3329`. -/
@[expose] public def zetaMontNat (i : Nat) : Nat := (zetaNat i * montR) % q

/-- The basecase multiplication root `17^(2 * bitRev7 i + 1) mod 3329`. -/
@[expose] public def gammaNat (i : Nat) : Nat := (17 ^ (2 * bitRev7 i + 1)) % q

/-- The 128 precomputed Montgomery twiddle factors of FIPS 203. -/
mp table zetasTab : Arr UInt64 128 :=
  Arr.ofFn fun i => (zetaMontNat i).toUInt64

public theorem zetasTab_toNat (i : Nat) (hi : i < 128) :
    zetasTab[i].toNat = zetaMontNat i := by
  rw [zetasTab.get i hi]
  have hlt : zetaMontNat i < q := Nat.mod_lt _ (by decide)
  exact UInt64.toNat_ofNat_of_lt' (Nat.lt_trans hlt (by decide))

public theorem zetaNat_lt (i : Nat) : zetaNat i < q := Nat.mod_lt _ (by decide)

public theorem zetaMontNat_lt (i : Nat) : zetaMontNat i < q := Nat.mod_lt _ (by decide)

public theorem gammaNat_lt (i : Nat) : gammaNat i < q := Nat.mod_lt _ (by decide)

public theorem zetaMont_mul_RInv (i : Nat) :
    (zetaMontNat i * montRInv) % q = zetaNat i := by
  have hlt := zetaNat_lt i
  rw [zetaMontNat, Nat.mod_mul_mod, Nat.mul_assoc,
    ← Nat.mul_mod_mod (zetaNat i) (montR * montRInv) q,
    show (montR * montRInv) % q = 1 from by decide, Nat.mul_one, Nat.mod_eq_of_lt hlt]

/-! ## Pure arithmetic lemmas -/

/-- Branchless conditional subtraction of `3329` from `u < 2 * 3329`. -/
public theorem toNat_condSubQ (u : UInt64) (hu : u.toNat < 2 * 3329) :
    ((u - (3329 : UInt64)) + ((3329 : UInt64) &&& ((0 : UInt64) - ((u - (3329 : UInt64)) >>> (63 : UInt64))))).toNat < 3329 ∧
      ((u - (3329 : UInt64)) + ((3329 : UInt64) &&& ((0 : UInt64) - ((u - (3329 : UInt64)) >>> (63 : UInt64))))).toNat = u.toNat % 3329 := by
  let d : UInt64 := u - (3329 : UInt64)
  let mask : UInt64 := (0 : UInt64) - (d >>> (63 : UInt64))
  change (d + ((3329 : UInt64) &&& mask)).toNat < 3329 ∧ (d + ((3329 : UInt64) &&& mask)).toNat = u.toNat % 3329
  have h3329 : (3329 : UInt64).toNat = 3329 := by decide
  have h63 : (63 : UInt64).toNat % 64 = 63 := by decide
  by_cases hge : 3329 ≤ u.toNat
  · have hd : d.toNat = u.toNat - 3329 := by
      dsimp only [d]
      rw [UInt64.toNat_sub_of_le u 3329 (by rw [UInt64.le_iff_toNat_le, h3329]; exact hge), h3329]
    have hshr : (d >>> (63 : UInt64)).toNat = 0 := by
      rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow, h63, hd]
      exact Nat.div_eq_of_lt (by omega)
    have hmask : mask = 0 := UInt64.toNat_inj.mp (by
      dsimp only [mask]
      rw [UInt64.toNat_sub_of_le 0 _ (by rw [UInt64.le_iff_toNat_le, hshr]; decide), hshr]
      decide)
    have hand : ((3329 : UInt64) &&& mask).toNat = 0 := by simp [hmask]
    have hsum : (d + ((3329 : UInt64) &&& mask)).toNat = u.toNat - 3329 := by
      rw [UInt64.toNat_add, hd, hand, Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
    rw [hsum]
    refine ⟨by omega, ?_⟩
    rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
  · have hd : d.toNat = 2 ^ 64 - 3329 + u.toNat := by
      dsimp only [d]
      rw [UInt64.toNat_sub, h3329, Nat.mod_eq_of_lt (by omega)]
    have hshr : (d >>> (63 : UInt64)).toNat = 1 := by
      rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow, h63, hd]; omega
    have hmask : mask.toNat = 2 ^ 64 - 1 := by
      dsimp only [mask]
      rw [UInt64.toNat_sub, hshr, show (0 : UInt64).toNat = 0 from by decide,
        Nat.mod_eq_of_lt (by decide)]
    have hand : ((3329 : UInt64) &&& mask).toNat = 3329 := by
      rw [UInt64.toNat_and, h3329, hmask, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by decide)]
    have hsum : d.toNat + ((3329 : UInt64) &&& mask).toNat = 2 ^ 64 + u.toNat := by omega
    have hadd : (d + ((3329 : UInt64) &&& mask)).toNat = u.toNat := by
      rw [UInt64.toNat_add, hsum, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [hadd]
    exact ⟨by omega, (Nat.mod_eq_of_lt (by omega)).symm⟩

/-- Branchless modular subtraction `a - b mod 3329` for `a, b < 3329`. -/
public theorem toNat_subQ (a b : UInt64) (ha : a.toNat < 3329) (hb : b.toNat < 3329) :
    ((a - b) + ((3329 : UInt64) &&& ((0 : UInt64) - ((a - b) >>> (63 : UInt64))))).toNat < 3329 ∧
      ((a - b) + ((3329 : UInt64) &&& ((0 : UInt64) - ((a - b) >>> (63 : UInt64))))).toNat = (a.toNat + 3329 - b.toNat) % 3329 := by
  let d : UInt64 := a - b
  let mask : UInt64 := (0 : UInt64) - (d >>> (63 : UInt64))
  change (d + ((3329 : UInt64) &&& mask)).toNat < 3329 ∧
    (d + ((3329 : UInt64) &&& mask)).toNat = (a.toNat + 3329 - b.toNat) % 3329
  have h3329 : (3329 : UInt64).toNat = 3329 := by decide
  have h63 : (63 : UInt64).toNat % 64 = 63 := by decide
  by_cases hge : b.toNat ≤ a.toNat
  · have hd : d.toNat = a.toNat - b.toNat :=
      UInt64.toNat_sub_of_le a b (UInt64.le_iff_toNat_le.mpr hge)
    have hshr : (d >>> (63 : UInt64)).toNat = 0 := by
      rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow, h63, hd]
      exact Nat.div_eq_of_lt (by omega)
    have hmask : mask = 0 := UInt64.toNat_inj.mp (by
      dsimp only [mask]
      rw [UInt64.toNat_sub_of_le 0 _ (by rw [UInt64.le_iff_toNat_le, hshr]; decide), hshr]
      decide)
    have hand : ((3329 : UInt64) &&& mask).toNat = 0 := by simp [hmask]
    have hadd : (d + ((3329 : UInt64) &&& mask)).toNat = a.toNat - b.toNat := by
      rw [UInt64.toNat_add, hd, hand, Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
    rw [hadd]
    refine ⟨by omega, ?_⟩
    rw [show a.toNat + 3329 - b.toNat = 3329 + (a.toNat - b.toNat) from by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  · have hd : d.toNat = 2 ^ 64 - b.toNat + a.toNat := by
      dsimp only [d]
      rw [UInt64.toNat_sub, Nat.mod_eq_of_lt (by omega)]
    have hshr : (d >>> (63 : UInt64)).toNat = 1 := by
      rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow, h63, hd]; omega
    have hmask : mask.toNat = 2 ^ 64 - 1 := by
      dsimp only [mask]
      rw [UInt64.toNat_sub, hshr, show (0 : UInt64).toNat = 0 from by decide,
        Nat.mod_eq_of_lt (by decide)]
    have hand : ((3329 : UInt64) &&& mask).toNat = 3329 := by
      rw [UInt64.toNat_and, h3329, hmask, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by decide)]
    have hsum : d.toNat + ((3329 : UInt64) &&& mask).toNat = 2 ^ 64 + (a.toNat + 3329 - b.toNat) := by
      omega
    have hadd : (d + ((3329 : UInt64) &&& mask)).toNat = a.toNat + 3329 - b.toNat := by
      rw [UInt64.toNat_add, hsum, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [hadd]
    exact ⟨by omega, (Nat.mod_eq_of_lt (by omega)).symm⟩

/-- Barrett reduction of `x < 2^32` produces `r < 2 * 3329` congruent to `x mod 3329`. -/
public theorem toNat_barrettPre (x : UInt64) (hx : x.toNat < 2 ^ 32) :
    (x - ((x * (10321339 : UInt64)) >>> (35 : UInt64)) * (3329 : UInt64)).toNat < 2 * 3329 ∧
      (x - ((x * (10321339 : UInt64)) >>> (35 : UInt64)) * (3329 : UInt64)).toNat % 3329 = x.toNat % 3329 := by
  let t : UInt64 := (x * (10321339 : UInt64)) >>> (35 : UInt64)
  let r : UInt64 := x - t * (3329 : UInt64)
  change r.toNat < 2 * 3329 ∧ r.toNat % 3329 = x.toNat % 3329
  have hbm : (10321339 : UInt64).toNat = 10321339 := by decide
  have h35 : (35 : UInt64).toNat % 64 = 35 := by decide
  have h3329 : (3329 : UInt64).toNat = 3329 := by decide
  have hmul : (x * (10321339 : UInt64)).toNat = x.toNat * 10321339 := by
    rw [UInt64.toNat_mul, hbm, Nat.mod_eq_of_lt (by omega)]
  have ht : t.toNat = x.toNat * 10321339 / 2 ^ 35 := by
    dsimp only [t]
    rw [UInt64.toNat_shiftRight, hmul, Nat.shiftRight_eq_div_pow, h35]
  have hlo : t.toNat * 3329 ≤ x.toNat := by
    have h1 : t.toNat * 2 ^ 35 ≤ x.toNat * 10321339 := by rw [ht]; exact Nat.div_mul_le_self _ _
    have h2 : t.toNat * 3329 * 2 ^ 35 ≤ x.toNat * (10321339 * 3329) := by
      calc t.toNat * 3329 * 2 ^ 35 = (t.toNat * 2 ^ 35) * 3329 := by ac_rfl
        _ ≤ (x.toNat * 10321339) * 3329 := Nat.mul_le_mul_right 3329 h1
        _ = x.toNat * (10321339 * 3329) := by ac_rfl
    have h3 : 10321339 * 3329 ≤ 2 ^ 35 := by decide
    exact Nat.le_of_mul_le_mul_right (Nat.le_trans h2 (Nat.mul_le_mul_left _ h3)) (by decide)
  have hhi : x.toNat < (t.toNat + 2) * 3329 := by
    have h1 : x.toNat * 10321339 < (t.toNat + 1) * 2 ^ 35 := by
      rw [ht, Nat.mul_comm _ (2 ^ 35)]
      exact Nat.lt_mul_div_succ (x.toNat * 10321339) (by decide)
    have h2 : x.toNat * (10321339 * 3329) < (t.toNat + 1) * 3329 * 2 ^ 35 := by
      calc x.toNat * (10321339 * 3329) = (x.toNat * 10321339) * 3329 := by ac_rfl
        _ < (t.toNat + 1) * 2 ^ 35 * 3329 := Nat.mul_lt_mul_of_pos_right h1 (by decide)
        _ = (t.toNat + 1) * 3329 * 2 ^ 35 := by ac_rfl
    have h4 : x.toNat * 837 < 3329 * 2 ^ 35 :=
      Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hx (by decide)) (by decide)
    have hp : (2 ^ 35 : Nat) = 10321339 * 3329 + 837 := by decide
    have hsum : (t.toNat + 1) * 3329 + 3329 = (t.toNat + 2) * 3329 := by omega
    have h5 : x.toNat * 2 ^ 35 < ((t.toNat + 2) * 3329) * 2 ^ 35 := by
      calc x.toNat * 2 ^ 35 = x.toNat * (10321339 * 3329 + 837) := by rw [hp]
        _ = x.toNat * (10321339 * 3329) + x.toNat * 837 := Nat.mul_add _ _ _
        _ < (t.toNat + 1) * 3329 * 2 ^ 35 + 3329 * 2 ^ 35 := Nat.add_lt_add h2 h4
        _ = ((t.toNat + 1) * 3329 + 3329) * 2 ^ 35 := (Nat.add_mul _ _ _).symm
        _ = (t.toNat + 2) * 3329 * 2 ^ 35 := by rw [hsum]
    exact Nat.lt_of_mul_lt_mul_right h5
  have htq : (t * (3329 : UInt64)).toNat = t.toNat * 3329 := by
    rw [UInt64.toNat_mul, h3329, Nat.mod_eq_of_lt (by omega)]
  have hr : r.toNat = x.toNat - t.toNat * 3329 := by
    dsimp only [r]
    rw [UInt64.toNat_sub_of_le x (t * 3329) (UInt64.le_iff_toNat_le.mpr (by rw [htq]; exact hlo)), htq]
  rw [hr]
  refine ⟨by omega, ?_⟩
  have heq : x.toNat = (x.toNat - t.toNat * 3329) + 3329 * t.toNat := by omega
  exact (Nat.add_mul_mod_self_left (x.toNat - t.toNat * 3329) 3329 t.toNat).symm.trans
    (congrArg (· % 3329) heq.symm)

/-- Montgomery pre-reduction of `a < 3329 * 2^16` produces `u < 2 * 3329` with `u ≡ a * 169 (mod 3329)`. -/
public theorem toNat_montPre (a : UInt64) (ha : a.toNat < 3329 * 65536) :
    ((a + (((a &&& (65535 : UInt64)) * (3327 : UInt64)) &&& (65535 : UInt64)) * (3329 : UInt64)) >>> (16 : UInt64)).toNat < 2 * 3329 ∧
      ((a + (((a &&& (65535 : UInt64)) * (3327 : UInt64)) &&& (65535 : UInt64)) * (3329 : UInt64)) >>> (16 : UInt64)).toNat % 3329 = (a.toNat * 169) % 3329 := by
  let t : UInt64 := ((a &&& (65535 : UInt64)) * (3327 : UInt64)) &&& (65535 : UInt64)
  let u : UInt64 := (a + t * (3329 : UInt64)) >>> (16 : UInt64)
  change u.toNat < 2 * 3329 ∧ u.toNat % 3329 = (a.toNat * 169) % 3329
  have h65535 : (65535 : UInt64).toNat = 2 ^ 16 - 1 := by decide
  have h3329 : (3329 : UInt64).toNat = 3329 := by decide
  have h3327 : (3327 : UInt64).toNat = 3327 := by decide
  have h16 : (16 : UInt64).toNat % 64 = 16 := by decide
  have hlow : (a &&& (65535 : UInt64)).toNat = a.toNat % 65536 := by
    rw [UInt64.toNat_and, h65535, Nat.and_two_pow_sub_one_eq_mod]
  have ha_mod : a.toNat % 65536 < 65536 := Nat.mod_lt _ (by decide)
  have ht_eq : t.toNat = ((a.toNat % 65536) * 3327) % 65536 := by
    have hmul : ((a &&& (65535 : UInt64)) * (3327 : UInt64)).toNat = (a.toNat % 65536) * 3327 := by
      rw [UInt64.toNat_mul, hlow, h3327, Nat.mod_eq_of_lt (by omega)]
    dsimp only [t]
    rw [UInt64.toNat_and, hmul, h65535, Nat.and_two_pow_sub_one_eq_mod]
  have ht_lt : t.toNat < 65536 := by rw [ht_eq]; exact Nat.mod_lt _ (by decide)
  have hsum : (a + t * (3329 : UInt64)).toNat = a.toNat + t.toNat * 3329 := by
    have htq : (t * (3329 : UInt64)).toNat = t.toNat * 3329 := by
      rw [UInt64.toNat_mul, h3329, Nat.mod_eq_of_lt (by omega)]
    rw [UInt64.toNat_add, htq, Nat.mod_eq_of_lt (by omega)]
  have hdiv : (a.toNat + t.toNat * 3329) % 65536 = 0 := by
    have h1 : (a.toNat + t.toNat * 3329) % 65536 =
        (a.toNat + a.toNat % 65536 * 3327 * 3329) % 65536 := by
      rw [Nat.add_mod, ht_eq, Nat.mod_mul_mod, ← Nat.add_mod]
    have h2 : (a.toNat % 65536 + a.toNat % 65536 * 3327 * 3329) % 65536 = 0 := by
      have hfac : a.toNat % 65536 + a.toNat % 65536 * 3327 * 3329 =
          (a.toNat % 65536 * 169) * 65536 := by omega
      rw [hfac, Nat.mul_mod_left]
    rw [h1, ← Nat.mod_add_mod, h2]
  have hu : u.toNat = (a.toNat + t.toNat * 3329) / 65536 := by
    dsimp only [u]
    rw [UInt64.toNat_shiftRight, hsum, Nat.shiftRight_eq_div_pow, h16]
  have hu_mul : u.toNat * 65536 = a.toNat + t.toNat * 3329 := by
    rw [hu]; exact Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hdiv)
  have hu_lt : u.toNat < 2 * 3329 := by omega
  refine ⟨hu_lt, ?_⟩
  have hmod1 : (u.toNat * (65536 * 169)) % 3329 = u.toNat % 3329 := by
    have hk : 65536 * 169 = 1 + 3327 * 3329 := by decide
    rw [hk, Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.add_mul_mod_self_right]
  have hmod2 : ((a.toNat + t.toNat * 3329) * 169) % 3329 = (a.toNat * 169) % 3329 := by
    rw [Nat.add_mul, Nat.mul_assoc t.toNat 3329 169, Nat.mul_comm 3329 169,
      ← Nat.mul_assoc t.toNat 169 3329, Nat.add_mul_mod_self_right]
  rw [← hmod1, ← Nat.mul_assoc, hu_mul, hmod2]

/-! ## Constant-time modular arithmetic -/

set_option mp.autoProve false in
-- Branchless reduction of `u < 2 * q` modulo `q = 3329`.
public mp def inline condSubQ (u : Labeled ℓ UInt64)
    requires u < 2 * q
    ensures result < q ∧ result = u % q : Labeled ℓ UInt64 := do
  let d := u -% qU64
  let mask := (0 : UInt64) -% (d >>> 63)
  d +% (qU64 &&& mask)

mp prove condSubQ by
  intro u
  vcgen [condSubQ]
  · simp only [condSubQ.Pre, condSubQ.Post, Scalar.toNat] at *
    exact toNat_condSubQ u (by omega)
  all_goals exfalso; simp_all [Scalar.toNat]

set_option mp.autoProve false in
-- Constant-time addition modulo `3329`.
public mp def inline addQ (a b : Labeled ℓ UInt64)
    requires a < q ∧ b < q
    ensures result < q ∧ result = (a + b) % q : Labeled ℓ UInt64 :=
  condSubQ (a +% b)

mp prove addQ by
  intro a b
  vcgen [addQ]
  all_goals simp only [addQ.Pre, addQ.Post, condSubQ.Pre, condSubQ.Post,
    UInt64.toNat_add] at *
  · omega
  · rw [Nat.mod_eq_of_lt (show a.toNat + b.toNat < 2 ^ 64 by omega)] at *
    exact ‹_ < 3329 ∧ _ = (a.toNat + b.toNat) % 3329›
  all_goals exfalso; simp_all

set_option mp.autoProve false in
-- Constant-time subtraction modulo `3329`.
public mp def inline subQ (a b : Labeled ℓ UInt64)
    requires a < q ∧ b < q
    ensures result < q ∧ result = (a + q - b) % q : Labeled ℓ UInt64 := do
  let d := a -% b
  let mask := (0 : UInt64) -% (d >>> 63)
  d +% (qU64 &&& mask)

mp prove subQ by
  intro a b
  vcgen [subQ]
  · simp only [subQ.Pre, subQ.Post, Scalar.toNat] at *
    exact toNat_subQ a b (by omega) (by omega)
  all_goals exfalso; simp_all [Scalar.toNat]

set_option mp.autoProve false in
-- Constant-time Barrett reduction modulo `3329` for `x < 2^32`.
public mp def inline barrettReduce (x : Labeled ℓ UInt64)
    requires x < 2 ^ 32
    ensures result < q ∧ result = x % q : Labeled ℓ UInt64 := do
  let t := (x *% barrettMul) >>> barrettShift
  let r := x -% t *% qU64
  condSubQ r

mp prove barrettReduce by
  intro x
  vcgen [barrettReduce]
  all_goals simp only [barrettReduce.Pre, barrettReduce.Post, condSubQ.Pre, condSubQ.Post,
    Scalar.toNat] at *
  · exact (toNat_barrettPre x (by omega)).1
  · rcases ‹_ < 3329 ∧ _ = _ % 3329› with ⟨hlt, heq⟩
    exact ⟨hlt, heq.trans (toNat_barrettPre x (by omega)).2⟩
  all_goals exfalso; simp_all

set_option mp.autoProve false in
-- Constant-time Montgomery reduction modulo `3329` for `a < 3329 * 2^16`.
public mp def inline montReduce (a : Labeled ℓ UInt64)
    requires a < q * montR
    ensures result < q ∧ result = (a * montRInv) % q : Labeled ℓ UInt64 := do
  let t := ((a &&& 65535) *% montQInv) &&& 65535
  let u := (a +% t *% qU64) >>> 16
  condSubQ u

mp prove montReduce by
  intro a
  vcgen [montReduce]
  all_goals simp only [montReduce.Pre, montReduce.Post, condSubQ.Pre, condSubQ.Post,
    Scalar.toNat] at *
  · exact (toNat_montPre a (by omega)).1
  · rcases ‹_ < 3329 ∧ _ = _ % 3329› with ⟨hlt, heq⟩
    exact ⟨hlt, heq.trans (toNat_montPre a (by omega)).2⟩
  all_goals exfalso; simp_all

set_option mp.autoProve false in
-- Constant-time Montgomery multiplication `(a * b * 2^(-16)) mod 3329`.
public mp def inline montMul (a b : Labeled ℓ UInt64)
    requires a < q ∧ b < q
    ensures result < q ∧ result = (a * b * montRInv) % q : Labeled ℓ UInt64 :=
  montReduce (a *% b)

mp prove montMul by
  intro a b
  vcgen [montMul]
  all_goals simp only [montMul.Pre, montMul.Post, montReduce.Pre, montReduce.Post,
    UInt64.toNat_mul] at *
  · have ha : a.toNat < 3329 := by omega
    have hb : b.toNat < 3329 := by omega
    have hprod : a.toNat * b.toNat < 3329 * 65536 :=
      Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le ha (Nat.le_of_lt hb) (by decide)) (by decide)
    rw [Nat.mod_eq_of_lt (Nat.lt_trans hprod (by decide))]
    exact hprod
  · have ha : a.toNat < 3329 := by omega
    have hb : b.toNat < 3329 := by omega
    rw [Nat.mod_eq_of_lt (Nat.lt_trans
      (Nat.mul_lt_mul_of_lt_of_le ha (Nat.le_of_lt hb) (by decide)) (by decide))] at *
    exact ‹_ < 3329 ∧ _ = (a.toNat * b.toNat * 169) % 3329›
  all_goals exfalso; simp_all

set_option mp.autoProve false in
-- Convert `a < 3329` to Montgomery form `(a * 2^16) mod 3329`.
public mp def inline toMont (a : Labeled ℓ UInt64)
    requires a < q
    ensures result < q ∧ result = (a * montR) % q : Labeled ℓ UInt64 :=
  montMul a montR2

mp prove toMont by
  intro a
  vcgen [toMont]
  all_goals simp only [toMont.Pre, toMont.Post, montMul.Pre, montMul.Post] at *
  · exact ⟨by omega, by decide⟩
  · rcases ‹_ < 3329 ∧ _ = _ % 3329› with ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rw [h2, show (1353 : UInt64).toNat = 1353 from by decide, Nat.mul_assoc,
      ← Nat.mul_mod_mod a.toNat (1353 * 169) 3329,
      show (1353 * 169) % 3329 = 65536 % 3329 from by decide, Nat.mul_mod_mod]
  all_goals exfalso; simp_all

-- Convert from Montgomery form back to canonical `[0, 3329)`.
public mp def inline fromMont (a : Labeled ℓ UInt64)
    requires a < q
    ensures result < q ∧ result = (a * montRInv) % q : Labeled ℓ UInt64 :=
  montReduce a

/-- Converting into and out of Montgomery form is the identity modulo 3329. -/
public theorem fromMont_toMont (a : Nat) : ((a * montR) % q * montRInv) % q = a % q := by
  rw [Nat.mod_mul_mod, Nat.mul_assoc, ← Nat.mul_mod_mod a (montR * montRInv) q,
    show (montR * montRInv) % q = 1 from by decide, Nat.mul_one]

/-! ## Pure specifications of NTT, InvNTT, and polynomial multiplication -/

/-- One layer of the forward NTT on a 256-element vector, with `blocks * halfLen = 128`. -/
@[expose] public def fwdLayerSpec (halfLen blocks : Nat) (v : Vector Nat 256) : Vector Nat 256 :=
  Vector.ofFn fun idx =>
    let b := idx.1 / (2 * halfLen)
    let pos := idx.1 % (2 * halfLen)
    let z := zetaNat (blocks + b)
    if pos < halfLen then
      (coeffN v idx.1 + z * coeffN v (idx.1 + halfLen)) % q
    else
      (coeffN v (idx.1 - halfLen) + q - (z * coeffN v idx.1) % q) % q

/-- One layer of the inverse NTT on a 256-element vector, with `blocks * halfLen = 128`. -/
@[expose] public def invLayerSpec (halfLen blocks : Nat) (v : Vector Nat 256) : Vector Nat 256 :=
  Vector.ofFn fun idx =>
    let b := idx.1 / (2 * halfLen)
    let pos := idx.1 % (2 * halfLen)
    let z := zetaNat (2 * blocks - 1 - b)
    if pos < halfLen then
      (coeffN v idx.1 + coeffN v (idx.1 + halfLen)) % q
    else
      (z * ((coeffN v idx.1 + q - coeffN v (idx.1 - halfLen) % q) % q)) % q

/-- Pure FIPS 203 forward 256-point NTT over `Z_3329`. -/
@[expose] public def nttSpec (v : Vector Nat 256) : Vector Nat 256 :=
  fwdLayerSpec 2 64 <|
    fwdLayerSpec 4 32 <|
      fwdLayerSpec 8 16 <|
        fwdLayerSpec 16 8 <|
          fwdLayerSpec 32 4 <|
            fwdLayerSpec 64 2 <|
              fwdLayerSpec 128 1 v

/-- Pure FIPS 203 inverse 256-point NTT over `Z_3329`. -/
@[expose] public def invNttSpec (v : Vector Nat 256) : Vector Nat 256 :=
  let w :=
    invLayerSpec 128 1 <|
      invLayerSpec 64 2 <|
        invLayerSpec 32 4 <|
          invLayerSpec 16 8 <|
            invLayerSpec 8 16 <|
              invLayerSpec 4 32 <|
                invLayerSpec 2 64 v
  w.map fun x => (x * inv128) % q

/-- Pure FIPS 203 basecase multiplication in `Z_q[X]/(X^2 - gamma)`. -/
@[expose] public def basecaseMulSpec (a0 a1 b0 b1 gamma : Nat) : Nat × Nat :=
  ((a0 * b0 + a1 * b1 * gamma) % q, (a0 * b1 + a1 * b0) % q)

/-- Pure FIPS 203 NTT-domain pointwise polynomial multiplication. -/
@[expose] public def mulNttsSpec (f g : Vector Nat 256) : Vector Nat 256 :=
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
@[expose] public def negacyclicAt (f g : Vector Nat 256) (r : Nat) : Nat :=
  let pos := (List.range 256).foldl
    (fun acc i => if i ≤ r then acc + coeffN f i * coeffN g (r - i) else acc) 0
  let neg := (List.range 256).foldl
    (fun acc i => if r < i then acc + coeffN f i * coeffN g (r + 256 - i) else acc) 0
  (((pos : Int) - neg) % q).toNat

/-- Negacyclic polynomial product in `Z_3329[X]/(X^256 + 1)`. -/
@[expose] public def negacyclicConv (f g : Vector Nat 256) : Vector Nat 256 :=
  Vector.ofFn fun r => negacyclicAt f g r.1

/-! ## Pure loop helpers for NTT and basecase multiplication -/

/-- Partial forward-butterfly block update after `step` iterations on `[start, start + halfLen)`. -/
@[expose] public def nttBlockAt (start halfLen z step : Nat) (v : Vector UInt64 256)
    (i : Nat) : Nat :=
  if start ≤ i ∧ i < start + step then
    (coeff v i + z * coeff v (i + halfLen)) % q
  else if start + halfLen ≤ i ∧ i < start + halfLen + step then
    (coeff v (i - halfLen) + q - (z * coeff v i) % q) % q
  else coeff v i

/-- Partial inverse-butterfly block update after `step` iterations on `[start, start + halfLen)`. -/
@[expose] public def invBlockAt (start halfLen z step : Nat) (v : Vector UInt64 256)
    (i : Nat) : Nat :=
  if start ≤ i ∧ i < start + step then
    (coeff v i + coeff v (i + halfLen)) % q
  else if start + halfLen ≤ i ∧ i < start + halfLen + step then
    (z * ((coeff v i + q - coeff v (i - halfLen) % q) % q)) % q
  else coeff v i

/-- Prefix of `fwdLayerSpec` after completing `step` blocks of width `2 * halfLen`. -/
@[expose] public def fwdLayerPrefix (halfLen blocks step : Nat) (v : Vector Nat 256)
    (i : Nat) : Nat :=
  if i < step * (2 * halfLen) then coeffN (fwdLayerSpec halfLen blocks v) i else coeffN v i

/-- Prefix of `invLayerSpec` after completing `step` blocks of width `2 * halfLen`. -/
@[expose] public def invLayerPrefix (halfLen blocks step : Nat) (v : Vector Nat 256)
    (i : Nat) : Nat :=
  if i < step * (2 * halfLen) then coeffN (invLayerSpec halfLen blocks v) i else coeffN v i

public theorem nttBlock_bounds (k halfLen blocks : Nat)
    (hprod : halfLen * blocks = 128) (hk : k < blocks) :
    k * (2 * halfLen) + 2 * halfLen ≤ 256 := by
  have h1 : (k + 1) * (2 * halfLen) ≤ blocks * (2 * halfLen) :=
    Nat.mul_le_mul_right (2 * halfLen) hk
  have h2 : blocks * (2 * halfLen) = 256 := by
    calc blocks * (2 * halfLen) = 2 * (halfLen * blocks) := by ac_rfl
      _ = 256 := by rw [hprod]
  rw [Nat.add_mul, Nat.one_mul] at h1
  exact Nat.le_trans h1 (Nat.le_of_eq h2)

public theorem polyCoeffs_eq_of_pointwise (f : Vector UInt64 256) (spec : Vector Nat 256)
    (h : ∀ i (hi : i < 256), f[i].toNat = spec[i]) : polyCoeffs f = spec := by
  apply Vector.ext
  intro i hi
  simp only [getElem_polyCoeffs]
  exact h i hi

public theorem nttBlockAt_step (fCurr fInit : Vector UInt64 256) (start halfLen z j : Nat)
    {r0 r1 : UInt64} (hj : j < halfLen) (hbd : start + 2 * halfLen ≤ 256)
    (hCurr : ∀ i (hi : i < 256), fCurr[i].toNat = nttBlockAt start halfLen z j fInit i)
    (hBound : PolyBound fCurr)
    (hr0Lt : r0.toNat < q)
    (hr0Eq : r0.toNat = (fCurr[start + j].toNat + (fCurr[start + j + halfLen].toNat * z) % q) % q)
    (hr1Lt : r1.toNat < q)
    (hr1Eq : r1.toNat = (fCurr[start + j].toNat + q - (fCurr[start + j + halfLen].toNat * z) % q) % q) :
    let fNext := (fCurr.set (start + j) r0 (by omega)).set (start + j + halfLen) r1 (by omega)
    PolyBound fNext ∧
      ∀ i (hi : i < 256), fNext[i].toNat = nttBlockAt start halfLen z (j + 1) fInit i := by
  intro fNext
  have hi0 : start + j < 256 := by omega
  have hi1 : start + j + halfLen < 256 := by omega
  have hi0_init : fCurr[start + j].toNat = fInit[start + j].toNat := by
    have h := hCurr (start + j) hi0
    have c1 : ¬(start ≤ start + j ∧ start + j < start + j) := by omega
    have c2 : ¬(start + halfLen ≤ start + j ∧ start + j < start + halfLen + j) := by omega
    simpa only [nttBlockAt, coeff_eq _ (start + j) hi0, c1, c2, ↓reduceIte] using h
  have hi1_init : fCurr[start + j + halfLen].toNat = fInit[start + j + halfLen].toNat := by
    have h := hCurr (start + j + halfLen) hi1
    have c1 : ¬(start ≤ start + j + halfLen ∧ start + j + halfLen < start + j) := by omega
    have c2 : ¬(start + halfLen ≤ start + j + halfLen ∧ start + j + halfLen < start + halfLen + j) := by omega
    simpa only [nttBlockAt, coeff_eq _ (start + j + halfLen) hi1, c1, c2, ↓reduceIte] using h
  refine ⟨?_, ?_⟩
  · intro i hi
    simp only [fNext, Vector.getElem_set]
    split
    · exact hr1Lt
    · split
      · exact hr0Lt
      · exact hBound i hi
  · intro i hi
    simp only [fNext, Vector.getElem_set]
    split
    · rename_i h1
      subst h1
      rw [hr1Eq, hi0_init, hi1_init]
      simp only [nttBlockAt]
      split
      · omega
      · split
        · have hsub : start + j + halfLen - halfLen = start + j := by omega
          rw [hsub, coeff_eq _ (start + j) hi0, coeff_eq _ (start + j + halfLen) hi1, Nat.mul_comm z]
        · omega
    · split
      · rename_i h1 h2
        subst h2
        rw [hr0Eq, hi0_init, hi1_init]
        simp only [nttBlockAt]
        split
        · rw [coeff_eq _ (start + j) hi0, coeff_eq _ (start + j + halfLen) hi1,
            Nat.add_mod_mod, Nat.mul_comm z]
        · omega
      · rename_i h1 h2
        have hprev := hCurr i hi
        simp only [nttBlockAt] at hprev ⊢
        split
        · split at hprev
          · exact hprev
          · split at hprev <;> omega
        · split
          · split at hprev
            · omega
            · split at hprev
              · exact hprev
              · omega
          · split at hprev
            · omega
            · split at hprev <;> first | omega | exact hprev

public theorem invBlockAt_step (fCurr fInit : Vector UInt64 256) (start halfLen z j : Nat)
    {r0 r1 : UInt64} (hj : j < halfLen) (hbd : start + 2 * halfLen ≤ 256)
    (hCurr : ∀ i (hi : i < 256), fCurr[i].toNat = invBlockAt start halfLen z j fInit i)
    (hBound : PolyBound fCurr)
    (hr0Lt : r0.toNat < q)
    (hr0Eq : r0.toNat = (fCurr[start + j].toNat + fCurr[start + j + halfLen].toNat) % q)
    (hr1Lt : r1.toNat < q)
    (hr1Eq : r1.toNat = (fCurr[start + j + halfLen].toNat + q - fCurr[start + j].toNat) % q * z % q) :
    let fNext := (fCurr.set (start + j) r0 (by omega)).set (start + j + halfLen) r1 (by omega)
    PolyBound fNext ∧
      ∀ i (hi : i < 256), fNext[i].toNat = invBlockAt start halfLen z (j + 1) fInit i := by
  intro fNext
  have hi0 : start + j < 256 := by omega
  have hi1 : start + j + halfLen < 256 := by omega
  have hi0_init : fCurr[start + j].toNat = fInit[start + j].toNat := by
    have h := hCurr (start + j) hi0
    have c1 : ¬(start ≤ start + j ∧ start + j < start + j) := by omega
    have c2 : ¬(start + halfLen ≤ start + j ∧ start + j < start + halfLen + j) := by omega
    simpa only [invBlockAt, coeff_eq _ (start + j) hi0, c1, c2, ↓reduceIte] using h
  have hi1_init : fCurr[start + j + halfLen].toNat = fInit[start + j + halfLen].toNat := by
    have h := hCurr (start + j + halfLen) hi1
    have c1 : ¬(start ≤ start + j + halfLen ∧ start + j + halfLen < start + j) := by omega
    have c2 : ¬(start + halfLen ≤ start + j + halfLen ∧ start + j + halfLen < start + halfLen + j) := by omega
    simpa only [invBlockAt, coeff_eq _ (start + j + halfLen) hi1, c1, c2, ↓reduceIte] using h
  have hi0_lt : fInit[start + j].toNat < 3329 := by
    rw [← hi0_init]; exact hBound (start + j) hi0
  refine ⟨?_, ?_⟩
  · intro i hi
    simp only [fNext, Vector.getElem_set]
    split
    · exact hr1Lt
    · split
      · exact hr0Lt
      · exact hBound i hi
  · intro i hi
    simp only [fNext, Vector.getElem_set]
    split
    · rename_i h1
      subst h1
      rw [hr1Eq, hi0_init, hi1_init]
      simp only [invBlockAt]
      split
      · omega
      · split
        · have hsub : start + j + halfLen - halfLen = start + j := by omega
          rw [hsub, coeff_eq _ (start + j) hi0, coeff_eq _ (start + j + halfLen) hi1,
            Nat.mod_eq_of_lt hi0_lt, Nat.mul_comm z]
        · omega
    · split
      · rename_i h1 h2
        subst h2
        rw [hr0Eq, hi0_init, hi1_init]
        simp only [invBlockAt]
        split
        · rw [coeff_eq _ (start + j) hi0, coeff_eq _ (start + j + halfLen) hi1]
        · omega
      · rename_i h1 h2
        have hprev := hCurr i hi
        simp only [invBlockAt] at hprev ⊢
        split
        · split at hprev
          · exact hprev
          · split at hprev <;> omega
        · split
          · split at hprev
            · omega
            · split at hprev
              · exact hprev
              · omega
          · split at hprev
            · omega
            · split at hprev <;> first | omega | exact hprev

public theorem fwdLayerPrefix_step (fCurr : Vector UInt64 256) (vInit : Vector Nat 256)
    (halfLen blocks k : Nat) (hprod : halfLen * blocks = 128) (hk : k < blocks)
    (hCurr : ∀ i (hi : i < 256), fCurr[i].toNat = fwdLayerPrefix halfLen blocks k vInit i)
    (fNext : Vector UInt64 256)
    (hStep : ∀ i (hi : i < 256),
      fNext[i].toNat = nttBlockAt (k * (2 * halfLen)) halfLen (zetaNat (blocks + k)) halfLen fCurr i) :
    ∀ i (hi : i < 256),
      fNext[i].toNat = fwdLayerPrefix halfLen blocks (k + 1) vInit i := by
  intro i hi
  have hcur_eq := hStep i hi
  have hbd := nttBlock_bounds k halfLen blocks hprod hk
  by_cases c1 : k * (2 * halfLen) ≤ i ∧ i < k * (2 * halfLen) + halfLen
  · have hi1 : i + halfLen < 256 := by omega
    have hlt : i < (k + 1) * (2 * halfLen) := by rw [Nat.add_mul, Nat.one_mul]; omega
    have hdiv : i / (2 * halfLen) = k := Nat.div_eq_of_lt_le (by omega) (by omega)
    have hmod : i % (2 * halfLen) < halfLen := by rw [Nat.mod_eq_sub_div_mul, hdiv]; omega
    have hv1 : fCurr[i].toNat = coeffN vInit i := by
      have hc := hCurr i hi
      have hn : ¬(i < k * (2 * halfLen)) := by omega
      simpa only [fwdLayerPrefix, hn, ↓reduceIte] using hc
    have hv2 : fCurr[i + halfLen].toNat = coeffN vInit (i + halfLen) := by
      have hc := hCurr (i + halfLen) hi1
      have hn : ¬(i + halfLen < k * (2 * halfLen)) := by omega
      simpa only [fwdLayerPrefix, hn, ↓reduceIte] using hc
    simp only [nttBlockAt, c1.1, c1.2, and_self, ↓reduceIte] at hcur_eq
    rw [coeff_eq _ i hi, coeff_eq _ (i + halfLen) hi1, hv1, hv2] at hcur_eq
    simp only [fwdLayerPrefix, hlt, ↓reduceIte, hcur_eq]
    dsimp only [coeffN, fwdLayerSpec]
    simp only [hi, ↓reduceDIte, Vector.getElem_ofFn, hdiv, hmod, ↓reduceIte]
  · by_cases c2 : k * (2 * halfLen) + halfLen ≤ i ∧ i < k * (2 * halfLen) + halfLen + halfLen
    · have hi0 : i - halfLen < 256 := by omega
      have hlt : i < (k + 1) * (2 * halfLen) := by rw [Nat.add_mul, Nat.one_mul]; omega
      have hdiv : i / (2 * halfLen) = k := Nat.div_eq_of_lt_le (by omega) (by omega)
      have hmod : ¬ (i % (2 * halfLen) < halfLen) := by rw [Nat.mod_eq_sub_div_mul, hdiv]; omega
      have hv1 : fCurr[i - halfLen].toNat = coeffN vInit (i - halfLen) := by
        have hc := hCurr (i - halfLen) hi0
        have hn : ¬(i - halfLen < k * (2 * halfLen)) := by omega
        simpa only [fwdLayerPrefix, hn, ↓reduceIte] using hc
      have hv2 : fCurr[i].toNat = coeffN vInit i := by
        have hc := hCurr i hi
        have hn : ¬(i < k * (2 * halfLen)) := by omega
        simpa only [fwdLayerPrefix, hn, ↓reduceIte] using hc
      simp only [nttBlockAt, c1, c2.1, c2.2, and_self, ↓reduceIte] at hcur_eq
      rw [coeff_eq _ (i - halfLen) hi0, coeff_eq _ i hi, hv1, hv2] at hcur_eq
      simp only [fwdLayerPrefix, hlt, ↓reduceIte, hcur_eq]
      dsimp only [coeffN, fwdLayerSpec]
      simp only [hi, ↓reduceDIte, Vector.getElem_ofFn, hdiv, hmod, ↓reduceIte]
    · have hc := hCurr i hi
      simp only [nttBlockAt, c1, c2, ↓reduceIte] at hcur_eq
      rw [coeff_eq _ i hi] at hcur_eq
      rw [hcur_eq, hc]
      simp only [fwdLayerPrefix]
      by_cases hlt : i < k * (2 * halfLen)
      · have hlt1 : i < (k + 1) * (2 * halfLen) := by rw [Nat.add_mul, Nat.one_mul]; omega
        simp only [hlt, hlt1, ↓reduceIte]
      · have hge1 : ¬(i < (k + 1) * (2 * halfLen)) := by rw [Nat.add_mul, Nat.one_mul]; omega
        simp only [hlt, hge1, ↓reduceIte]

public theorem invLayerPrefix_step (fCurr : Vector UInt64 256) (vInit : Vector Nat 256)
    (halfLen blocks k : Nat) (hprod : halfLen * blocks = 128) (hk : k < blocks)
    (hCurr : ∀ i (hi : i < 256), fCurr[i].toNat = invLayerPrefix halfLen blocks k vInit i)
    (fNext : Vector UInt64 256)
    (hStep : ∀ i (hi : i < 256),
      fNext[i].toNat =
        invBlockAt (k * (2 * halfLen)) halfLen (zetaNat (2 * blocks - 1 - k)) halfLen fCurr i) :
    ∀ i (hi : i < 256),
      fNext[i].toNat = invLayerPrefix halfLen blocks (k + 1) vInit i := by
  intro i hi
  have hcur_eq := hStep i hi
  have hbd := nttBlock_bounds k halfLen blocks hprod hk
  by_cases c1 : k * (2 * halfLen) ≤ i ∧ i < k * (2 * halfLen) + halfLen
  · have hi1 : i + halfLen < 256 := by omega
    have hlt : i < (k + 1) * (2 * halfLen) := by rw [Nat.add_mul, Nat.one_mul]; omega
    have hdiv : i / (2 * halfLen) = k := Nat.div_eq_of_lt_le (by omega) (by omega)
    have hmod : i % (2 * halfLen) < halfLen := by rw [Nat.mod_eq_sub_div_mul, hdiv]; omega
    have hv1 : fCurr[i].toNat = coeffN vInit i := by
      have hc := hCurr i hi
      have hn : ¬(i < k * (2 * halfLen)) := by omega
      simpa only [invLayerPrefix, hn, ↓reduceIte] using hc
    have hv2 : fCurr[i + halfLen].toNat = coeffN vInit (i + halfLen) := by
      have hc := hCurr (i + halfLen) hi1
      have hn : ¬(i + halfLen < k * (2 * halfLen)) := by omega
      simpa only [invLayerPrefix, hn, ↓reduceIte] using hc
    simp only [invBlockAt, c1.1, c1.2, and_self, ↓reduceIte] at hcur_eq
    rw [coeff_eq _ i hi, coeff_eq _ (i + halfLen) hi1, hv1, hv2] at hcur_eq
    simp only [invLayerPrefix, hlt, ↓reduceIte, hcur_eq]
    dsimp only [coeffN, invLayerSpec]
    simp only [hi, ↓reduceDIte, Vector.getElem_ofFn, hmod, ↓reduceIte]
  · by_cases c2 : k * (2 * halfLen) + halfLen ≤ i ∧ i < k * (2 * halfLen) + halfLen + halfLen
    · have hi0 : i - halfLen < 256 := by omega
      have hlt : i < (k + 1) * (2 * halfLen) := by rw [Nat.add_mul, Nat.one_mul]; omega
      have hdiv : i / (2 * halfLen) = k := Nat.div_eq_of_lt_le (by omega) (by omega)
      have hmod : ¬ (i % (2 * halfLen) < halfLen) := by rw [Nat.mod_eq_sub_div_mul, hdiv]; omega
      have hv1 : fCurr[i].toNat = coeffN vInit i := by
        have hc := hCurr i hi
        have hn : ¬(i < k * (2 * halfLen)) := by omega
        simpa only [invLayerPrefix, hn, ↓reduceIte] using hc
      have hv2 : fCurr[i - halfLen].toNat = coeffN vInit (i - halfLen) := by
        have hc := hCurr (i - halfLen) hi0
        have hn : ¬(i - halfLen < k * (2 * halfLen)) := by omega
        simpa only [invLayerPrefix, hn, ↓reduceIte] using hc
      simp only [invBlockAt, c1, c2.1, c2.2, and_self, ↓reduceIte] at hcur_eq
      rw [coeff_eq _ i hi, coeff_eq _ (i - halfLen) hi0, hv1, hv2] at hcur_eq
      simp only [invLayerPrefix, hlt, ↓reduceIte, hcur_eq]
      dsimp only [coeffN, invLayerSpec]
      simp only [hi, ↓reduceDIte, Vector.getElem_ofFn, hdiv, hmod, ↓reduceIte]
    · have hc := hCurr i hi
      simp only [invBlockAt, c1, c2, ↓reduceIte] at hcur_eq
      rw [coeff_eq _ i hi] at hcur_eq
      rw [hcur_eq, hc]
      simp only [invLayerPrefix]
      by_cases hlt : i < k * (2 * halfLen)
      · have hlt1 : i < (k + 1) * (2 * halfLen) := by rw [Nat.add_mul, Nat.one_mul]; omega
        simp only [hlt, hlt1, ↓reduceIte]
      · have hge1 : ¬(i < (k + 1) * (2 * halfLen)) := by rw [Nat.add_mul, Nat.one_mul]; omega
        simp only [hlt, hge1, ↓reduceIte]

public theorem gammaNat_even (k : Nat) (hk : k < 64) :
    gammaNat (2 * k) = zetaNat (64 + k) := by
  have hbr : ∀ j : Fin 64, 2 * bitRev7 (2 * j.1) + 1 = bitRev7 (64 + j.1) := by decide
  simp only [gammaNat, zetaNat, hbr ⟨k, hk⟩]

public theorem gammaNat_odd (k : Nat) (hk : k < 64) :
    gammaNat (2 * k + 1) = (q - zetaNat (64 + k)) % q := by
  have hbr : ∀ j : Fin 64, 2 * bitRev7 (2 * j.1 + 1) + 1 = 128 + bitRev7 (64 + j.1) := by decide
  have h128 : 17 ^ 128 % 3329 = 3328 := by decide
  have hpow : 17 ^ (128 + bitRev7 (64 + k)) % 3329 =
      (3328 * (17 ^ bitRev7 (64 + k) % 3329)) % 3329 := by
    rw [Nat.pow_add, Nat.mul_mod, h128]
  simp only [gammaNat, zetaNat, hbr ⟨k, hk⟩]
  rw [hpow]
  let x := 17 ^ bitRev7 (64 + k) % 3329
  have hx : x < 3329 := Nat.mod_lt _ (by decide)
  by_cases hz : x = 0
  · change (3328 * x) % 3329 = (3329 - x) % 3329
    rw [hz]
  · have heq : 3328 * x = (3329 - x) + 3329 * (x - 1) := by
      cases hxval : x with
      | zero => exact False.elim (hz hxval)
      | succ n => change 3328 * (n + 1) = (3329 - (n + 1)) + 3329 * n; omega
    change (3328 * x) % 3329 = (3329 - x) % 3329
    rw [heq, Nat.add_mul_mod_self_left]

public theorem toNat_basecaseC0 (a b z : Nat) (hz : z < q) :
    (a % q + q - (b % q * z) % q) % q = (a + q - (b * z) % q) % q ∧
      ((a % q + (b % q * z) % q) % q = (a + b * z) % q) ∧
      ((a % q + q - (b % q * z) % q) % q = (a + b * ((q - z) % q)) % q) := by
  dsimp only [q] at hz ⊢
  have hbm : (b % 3329 * z) % 3329 = (b * z) % 3329 := by rw [Nat.mod_mul_mod]
  have hsub : (a % 3329 + 3329 - (b * z) % 3329) % 3329 = (a + 3329 - (b * z) % 3329) % 3329 := by
    have hlt : (b * z) % 3329 < 3329 := Nat.mod_lt _ (by decide)
    have h1 : a = 3329 * (a / 3329) + a % 3329 := (Nat.div_add_mod a 3329).symm
    have h2 : a + 3329 - (b * z) % 3329 = (a % 3329 + 3329 - (b * z) % 3329) + 3329 * (a / 3329) := by
      have : a % 3329 < 3329 := Nat.mod_lt _ (by decide)
      omega
    rw [h2, Nat.add_mul_mod_self_left]
  refine ⟨by rw [hbm]; exact hsub, ?_, ?_⟩
  · rw [hbm, ← Nat.add_mod a (b * z) 3329]
  · rw [hbm, hsub]
    have hlt : (b * z) % 3329 < 3329 := Nat.mod_lt _ (by decide)
    by_cases hz0 : z = 0
    · simp [hz0]
    · have hqz : (3329 - z) % 3329 = 3329 - z := Nat.mod_eq_of_lt (by omega)
      rw [hqz]
      by_cases hb0 : b = 0
      · simp [hb0]
      · have hprod : b * (3329 - z) + b * z = b * 3329 := by
          rw [← Nat.mul_add, Nat.sub_add_cancel (Nat.le_of_lt hz)]
        have hbz : b * z = 3329 * (b * z / 3329) + (b * z) % 3329 := (Nat.div_add_mod _ _).symm
        have hle1 : b * z / 3329 < b := by
          rw [Nat.div_lt_iff_lt_mul (by decide)]
          exact Nat.mul_lt_mul_of_pos_left hz (by omega)
        have hdiff : (a + 3329 - (b * z) % 3329) + 3329 * (b - b * z / 3329 - 1) = a + b * (3329 - z) := by
          omega
        rw [← hdiff, Nat.add_mul_mod_self_left]

public theorem length_range_nat (n : Nat) : ({ lo := 0, hi := n } : Range Nat).toList.length = n := by
  simp [Range.toList]

/-! ## Constant-time NTT, InvNTT, and polynomial operations -/

set_option mp.autoProve false in
-- Butterfly step over one contiguous block `[start, start + 2 * halfLen)`.
public mp def nttBlock (f : &mut Poly ℓ) (start halfLen : usize) (zetaMont : UInt64)
    requires start + 2 * halfLen ≤ 256 ∧ 1 ≤ halfLen ∧ halfLen ≤ 128 ∧ zetaMont < q ∧ PolyBound f
    ensures PolyBound f' ∧
      ∀ i (hi : i < 256),
        f'[i].toNat = nttBlockAt start halfLen ((zetaMont * montRInv) % q) halfLen f i :
    Unit := do
  for j in 0...<min halfLen 128 invariant pref _ =>
      PolyBound f' ∧
        ∀ i (hi : i < 256),
          f'[i].toNat = nttBlockAt start halfLen ((zetaMont.toNat * montRInv) % q) (min pref.length halfLen) f i do
    let i0 := start + j
    let i1 := i0 + halfLen
    let u := f[i0]
    let v := montMul f[i1] zetaMont
    f[i0] := addQ u v
    f[i1] := subQ u v

mp prove nttBlock by
  mp_vcgen
  try mp_case obligation =>
    exfalso
    try have := Range.split_usize ‹_ = _ ++ _ :: _›
    try simp only [nttBlock.Pre, decide_eq_true_eq, Scalar.toNat_usize, Scalar.bound_usize, sizeMax] at *
    omega
  mp_case loop_entry.j =>
    simp only [nttBlock.Pre] at *
    refine ⟨h_pre.2.2.2.2.1, fun i hi => ?_⟩
    simp only [nttBlockAt, List.length_nil, Nat.zero_min, Nat.add_zero, coeff_eq _ i hi]
    split
    · omega
    · split <;> first | omega | rfl
  mp_case pre =>
    have := Range.split_usize ‹_ = _ ++ _ :: _›
    simp only [nttBlock.Pre, montMul.Pre, addQ.Pre, subQ.Pre, decide_eq_true_eq, Scalar.toNat_usize,
      Scalar.bound_usize, sizeMax] at *
    first
      | omega
      | exact ⟨hinv.1 _ (by omega), by omega⟩
      | exact ⟨‹montMul.Post _ _ _›.1, hinv.1 _ (by omega)⟩
      | exact ⟨hinv.1 _ (by omega), ‹montMul.Post _ _ _›.1⟩
  mp_case loop_step.j.then =>
    obtain ⟨hj, _⟩ := Range.split_usize ‹_ = _ ++ _ :: _›
    simp only [nttBlock.Pre, length_range_nat, decide_eq_true_eq] at *
    rw [Nat.min_eq_right (by omega)] at hinv ⊢
    exact hinv
  mp_case loop_step.j.else =>
    obtain ⟨hj, _⟩ := Range.split_usize ‹_ = _ ++ _ :: _›
    simp only [nttBlock.Pre, decide_eq_true_eq] at *
    rcases ‹_ < 3329 ∧ _ = (_ * _ * 169) % 3329› with ⟨_, hv⟩
    rcases ‹_ < 3329 ∧ _ = (_ + _) % 3329› with ⟨hr0L, hr0E⟩
    rcases ‹_ < 3329 ∧ _ = (_ + 3329 - _) % 3329› with ⟨hr1L, hr1E⟩
    rw [Nat.mul_assoc _ zetaMont.toNat 169,
      ← Nat.mul_mod_mod (f'[start + j + halfLen].toNat) (zetaMont.toNat * 169) 3329] at hv
    rw [hv] at hr0E hr1E
    rw [← hj, Nat.min_eq_left (by omega)] at hinv
    have hstep := nttBlockAt_step f' f start halfLen ((zetaMont.toNat * 169) % 3329) j (by omega)
      (by omega) hinv.2 hinv.1 hr0L hr0E hr1L hr1E
    simpa [List.length_append, List.length_singleton, ← hj, Nat.min_eq_left (show j + 1 ≤ halfLen by omega)] using hstep
  mp_case loop_exit =>
    simp only [nttBlock.Pre, nttBlock.Post, length_range_nat] at *
    rw [Nat.min_eq_right (by omega)] at hinv
    exact hinv
  all_goals exfalso
  all_goals first
    | (have := Range.split_usize ‹_ = _ ++ _ :: _›; try simp only [nttBlock.Pre, Scalar.toNat_usize, Scalar.bound_usize, sizeMax] at *; omega)
    | omega

set_option mp.autoProve false in
-- One forward NTT layer with `blocks * halfLen = 128`, updating 256 coefficients in place.
public mp def nttLayer (f : &mut Poly ℓ) (halfLen blocks : usize) (zTab : &Arr UInt64 128)
    requires halfLen * blocks = 128 ∧ 1 ≤ blocks ∧ blocks ≤ 64 ∧ zTab = zetasTab ∧ PolyBound f
    ensures PolyBound f' ∧ polyCoeffs f' = fwdLayerSpec halfLen blocks (polyCoeffs f) : Unit := do
  let stride : usize := 2 * halfLen
  for k in 0...<min blocks 64 invariant pref _ =>
      PolyBound f' ∧
        ∀ i (hi : i < 256),
          f'[i].toNat = fwdLayerPrefix halfLen blocks (min pref.length blocks) (polyCoeffs f) i do
    let start : usize := k * stride
    nttBlock (&mut f) start halfLen zTab[blocks + k]

mp prove nttLayer by
  mp_vcgen
  try mp_case obligation =>
    try
      exfalso
      try have := Range.split_usize ‹_ = _ ++ _ :: _›
      try simp only [nttLayer.Pre, decide_eq_true_eq, Scalar.toNat_usize, Scalar.bound_usize, sizeMax] at *
      try have := nttBlock_bounds k halfLen blocks h_pre.1 (by omega)
      omega
  mp_case loop_entry.k =>
    simp only [nttLayer.Pre] at *
    refine ⟨h_pre.2.2.2.2.1, fun i hi => ?_⟩
    simp [fwdLayerPrefix, coeffN_polyCoeffs, coeff_eq _ i hi]
  mp_case pre =>
    try have := Range.split_usize ‹_ = _ ++ _ :: _›
    try simp only [nttLayer.Pre, nttBlock.Pre, decide_eq_true_eq, Scalar.toNat_usize,
      Scalar.bound_usize, sizeMax] at *
    have hhl_ub : halfLen ≤ 128 := by
      have := Nat.mul_le_mul_left halfLen h_pre.2.1
      rw [h_pre.1, Nat.mul_one] at this; exact this
    first
      | omega
      | (have hk : k < blocks := by omega
         have hbd := nttBlock_bounds k halfLen blocks h_pre.1 hk
         have hhl : 1 ≤ halfLen ∧ halfLen ≤ 128 := by
           have hdiv : halfLen = 128 / blocks := by rw [← h_pre.1, Nat.mul_div_cancel _ (by omega)]
           rw [hdiv]; exact ⟨Nat.div_pos (by omega) (by omega), Nat.div_le_self _ _⟩
         have hz : zTab[blocks + k].toNat < 3329 := by
           rw [h_pre.2.2.2.1, zetasTab_toNat _ (by omega)]; exact zetaMontNat_lt _
         first | exact ⟨hbd, hhl.1, hhl.2, hz, hinv.1, by omega, by omega⟩ | omega)
  mp_case loop_step.k.then =>
    obtain ⟨hk, _⟩ := Range.split_usize ‹_ = _ ++ _ :: _›
    simp only [nttLayer.Pre, length_range_nat, decide_eq_true_eq] at *
    repeat rw [Nat.min_eq_right (by omega)] at hinv ⊢
    exact hinv
  mp_case loop_step.k.else =>
    obtain ⟨hk, _⟩ := Range.split_usize ‹_ = _ ++ _ :: _›
    simp only [nttLayer.Pre, nttBlock.Post, decide_eq_true_eq, Scalar.toNat_usize] at *
    obtain ⟨hb', hstep⟩ := ‹PolyBound _ ∧ _›
    have hz : (zTab[blocks + k].toNat * 169) % 3329 = zetaNat (blocks + k) := by
      rw [h_pre.2.2.2.1, zetasTab_toNat _ (by omega), zetaMont_mul_RInv]
    rw [hz] at hstep
    rw [← hk, Nat.min_eq_left (by omega)] at hinv
    refine ⟨hb', ?_⟩
    simpa [List.length_append, List.length_singleton, ← hk, Nat.min_eq_left (show k + 1 ≤ blocks by omega)] using
      fwdLayerPrefix_step _ (polyCoeffs f) halfLen blocks k h_pre.1 (by omega) hinv.2 _ hstep
  mp_case loop_exit =>
    simp only [nttLayer.Pre, nttLayer.Post, length_range_nat] at *
    rw [Nat.min_eq_right (by omega)] at hinv
    refine ⟨hinv.1, polyCoeffs_eq_of_pointwise _ _ fun i hi => ?_⟩
    have h := hinv.2 i hi
    have htot : blocks * (2 * halfLen) = 256 := by
      calc blocks * (2 * halfLen) = 2 * (halfLen * blocks) := by ac_rfl
        _ = 256 := by rw [h_pre.1]
    simp only [fwdLayerPrefix, htot, hi, ↓reduceIte, coeffN_eq _ i hi] at h
    exact h
  all_goals exfalso
  all_goals first
    | (have := Range.split_usize ‹_ = _ ++ _ :: _›; try simp only [nttLayer.Pre, Scalar.toNat_usize, Scalar.bound_usize, sizeMax] at *; omega)
    | (try simp only [nttLayer.Pre, Scalar.toNat_usize, Scalar.bound_usize, sizeMax] at *;
       try (have hhl_ub := Nat.mul_le_mul_left halfLen h_pre.2.1; rw [h_pre.1, Nat.mul_one] at hhl_ub);
       omega)

set_option mp.autoProve false in
-- Constant-time in-place forward 256-point NTT of FIPS 203.
public mp def ntt (f : &mut Poly ℓ)
    requires PolyBound f
    ensures PolyBound f' ∧ polyCoeffs f' = nttSpec (polyCoeffs f) : Unit := do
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
      | refine ⟨by decide, by decide, by decide, by assumption, by assumption, by omega, by omega⟩
  all_goals
    try simp only [ntt.Post, nttLayer.Post] at *
    try mp_split_hyps
    refine ⟨by assumption, ?_⟩
    simp_all only [nttSpec]

set_option mp.autoProve false in
-- Inverse-butterfly step over one contiguous block `[start, start + 2 * halfLen)`.
public mp def invBlock (f : &mut Poly ℓ) (start halfLen : usize) (zetaMont : UInt64)
    requires start + 2 * halfLen ≤ 256 ∧ 1 ≤ halfLen ∧ halfLen ≤ 128 ∧ zetaMont < q ∧ PolyBound f
    ensures PolyBound f' ∧
      ∀ i (hi : i < 256),
        f'[i].toNat = invBlockAt start halfLen ((zetaMont * montRInv) % q) halfLen f i :
    Unit := do
  for j in 0...<min halfLen 128 invariant pref _ =>
      PolyBound f' ∧
        ∀ i (hi : i < 256),
          f'[i].toNat = invBlockAt start halfLen ((zetaMont.toNat * montRInv) % q) (min pref.length halfLen) f i do
    let i0 := start + j
    let i1 := i0 + halfLen
    let t := f[i0]
    let u := f[i1]
    f[i0] := addQ t u
    f[i1] := montMul (subQ u t) zetaMont

mp prove invBlock by
  mp_vcgen
  try mp_case obligation =>
    exfalso
    try have := Range.split_usize ‹_ = _ ++ _ :: _›
    try simp only [invBlock.Pre, decide_eq_true_eq, Scalar.toNat_usize, Scalar.bound_usize, sizeMax] at *
    omega
  mp_case loop_entry.j =>
    simp only [invBlock.Pre] at *
    refine ⟨h_pre.2.2.2.2.1, fun i hi => ?_⟩
    simp only [invBlockAt, List.length_nil, Nat.zero_min, Nat.add_zero, coeff_eq _ i hi]
    split
    · omega
    · split <;> first | omega | rfl
  mp_case pre =>
    have := Range.split_usize ‹_ = _ ++ _ :: _›
    simp only [invBlock.Pre, addQ.Pre, subQ.Pre, montMul.Pre, decide_eq_true_eq, Scalar.toNat_usize,
      Scalar.bound_usize, sizeMax] at *
    first
      | omega
      | exact ⟨hinv.1 _ (by omega), hinv.1 _ (by omega)⟩
      | exact ⟨‹subQ.Post _ _ _›.1, by omega⟩
  mp_case loop_step.j.then =>
    obtain ⟨hj, _⟩ := Range.split_usize ‹_ = _ ++ _ :: _›
    simp only [invBlock.Pre, length_range_nat, decide_eq_true_eq] at *
    rw [Nat.min_eq_right (by omega)] at hinv ⊢
    exact hinv
  mp_case loop_step.j.else =>
    obtain ⟨hj, _⟩ := Range.split_usize ‹_ = _ ++ _ :: _›
    simp only [invBlock.Pre, addQ.Post, subQ.Post, montMul.Post, decide_eq_true_eq] at *
    rcases ‹_ < 3329 ∧ _ = (f'[start + j].toNat + f'[start + j + halfLen].toNat) % 3329› with ⟨hr0L, hr0E⟩
    rcases ‹_ < 3329 ∧ _ = (f'[start + j + halfLen].toNat + 3329 - f'[start + j].toNat) % 3329› with ⟨_, hsub⟩
    rcases ‹_ < 3329 ∧ _ = _ * zetaMont.toNat * 169 % 3329› with ⟨hr1L, hr1E⟩
    rw [hsub, Nat.mul_assoc _ zetaMont.toNat 169,
      ← Nat.mul_mod_mod ((f'[start + j + halfLen].toNat + 3329 - f'[start + j].toNat) % 3329) (zetaMont.toNat * 169) 3329] at hr1E
    rw [← hj, Nat.min_eq_left (by omega)] at hinv
    have hstep := invBlockAt_step f' f start halfLen ((zetaMont.toNat * 169) % 3329) j (by omega)
      (by omega) hinv.2 hinv.1 hr0L hr0E hr1L hr1E
    simpa [List.length_append, List.length_singleton, ← hj, Nat.min_eq_left (show j + 1 ≤ halfLen by omega)] using hstep
  mp_case loop_exit =>
    simp only [invBlock.Pre, invBlock.Post, length_range_nat] at *
    rw [Nat.min_eq_right (by omega)] at hinv
    exact hinv
  all_goals exfalso
  all_goals first
    | (have := Range.split_usize ‹_ = _ ++ _ :: _›; try simp only [invBlock.Pre, Scalar.toNat_usize, Scalar.bound_usize, sizeMax] at *; omega)
    | omega

set_option mp.autoProve false in
-- One inverse NTT layer with `blocks * halfLen = 128`, updating 256 coefficients in place.
public mp def invLayer (f : &mut Poly ℓ) (halfLen blocks : usize) (zTab : &Arr UInt64 128)
    requires halfLen * blocks = 128 ∧ 1 ≤ blocks ∧ blocks ≤ 64 ∧ zTab = zetasTab ∧ PolyBound f
    ensures PolyBound f' ∧ polyCoeffs f' = invLayerSpec halfLen blocks (polyCoeffs f) : Unit := do
  let stride : usize := 2 * halfLen
  for k in 0...<min blocks 64 invariant pref _ =>
      PolyBound f' ∧
        ∀ i (hi : i < 256),
          f'[i].toNat = invLayerPrefix halfLen blocks (min pref.length blocks) (polyCoeffs f) i do
    let start : usize := k * stride
    invBlock (&mut f) start halfLen zTab[2 * blocks - 1 - k]

mp prove invLayer by
  mp_vcgen
  try mp_case obligation =>
    try
      exfalso
      try have := Range.split_usize ‹_ = _ ++ _ :: _›
      try simp only [invLayer.Pre, decide_eq_true_eq, Scalar.toNat_usize, Scalar.bound_usize, sizeMax] at *
      try have := nttBlock_bounds k halfLen blocks h_pre.1 (by omega)
      omega
  mp_case loop_entry.k =>
    simp only [invLayer.Pre] at *
    refine ⟨h_pre.2.2.2.2.1, fun i hi => ?_⟩
    simp [invLayerPrefix, coeffN_polyCoeffs, coeff_eq _ i hi]
  mp_case pre =>
    try have := Range.split_usize ‹_ = _ ++ _ :: _›
    try simp only [invLayer.Pre, invBlock.Pre, decide_eq_true_eq, Scalar.toNat_usize,
      Scalar.bound_usize, sizeMax] at *
    have hhl_ub : halfLen ≤ 128 := by
      have := Nat.mul_le_mul_left halfLen h_pre.2.1
      rw [h_pre.1, Nat.mul_one] at this; exact this
    first
      | omega
      | (have hk : k < blocks := by omega
         have hbd := nttBlock_bounds k halfLen blocks h_pre.1 hk
         have hhl : 1 ≤ halfLen ∧ halfLen ≤ 128 := by
           have hdiv : halfLen = 128 / blocks := by rw [← h_pre.1, Nat.mul_div_cancel _ (by omega)]
           rw [hdiv]; exact ⟨Nat.div_pos (by omega) (by omega), Nat.div_le_self _ _⟩
         have hz : zTab[2 * blocks - 1 - k].toNat < 3329 := by
           rw [h_pre.2.2.2.1, zetasTab_toNat _ (by omega)]; exact zetaMontNat_lt _
         first | exact ⟨hbd, hhl.1, hhl.2, hz, hinv.1, by omega, by omega⟩ | omega)
  mp_case loop_step.k.then =>
    obtain ⟨hk, _⟩ := Range.split_usize ‹_ = _ ++ _ :: _›
    simp only [invLayer.Pre, length_range_nat, decide_eq_true_eq] at *
    repeat rw [Nat.min_eq_right (by omega)] at hinv ⊢
    exact hinv
  mp_case loop_step.k.else =>
    obtain ⟨hk, _⟩ := Range.split_usize ‹_ = _ ++ _ :: _›
    simp only [invLayer.Pre, invBlock.Post, decide_eq_true_eq, Scalar.toNat_usize] at *
    obtain ⟨hb', hstep⟩ := ‹PolyBound _ ∧ _›
    have hz : (zTab[2 * blocks - 1 - k].toNat * 169) % 3329 = zetaNat (2 * blocks - 1 - k) := by
      rw [h_pre.2.2.2.1, zetasTab_toNat _ (by omega), zetaMont_mul_RInv]
    rw [hz] at hstep
    rw [← hk, Nat.min_eq_left (by omega)] at hinv
    refine ⟨hb', ?_⟩
    simpa [List.length_append, List.length_singleton, ← hk, Nat.min_eq_left (show k + 1 ≤ blocks by omega)] using
      invLayerPrefix_step _ (polyCoeffs f) halfLen blocks k h_pre.1 (by omega) hinv.2 _ hstep
  mp_case loop_exit =>
    simp only [invLayer.Pre, invLayer.Post, length_range_nat] at *
    rw [Nat.min_eq_right (by omega)] at hinv
    refine ⟨hinv.1, polyCoeffs_eq_of_pointwise _ _ fun i hi => ?_⟩
    have h := hinv.2 i hi
    have htot : blocks * (2 * halfLen) = 256 := by
      calc blocks * (2 * halfLen) = 2 * (halfLen * blocks) := by ac_rfl
        _ = 256 := by rw [h_pre.1]
    simp only [invLayerPrefix, htot, hi, ↓reduceIte, coeffN_eq _ i hi] at h
    exact h
  all_goals exfalso
  all_goals first
    | (have := Range.split_usize ‹_ = _ ++ _ :: _›; try simp only [invLayer.Pre, Scalar.toNat_usize, Scalar.bound_usize, sizeMax] at *; omega)
    | (try simp only [invLayer.Pre, Scalar.toNat_usize, Scalar.bound_usize, sizeMax] at *;
       try (have hhl_ub := Nat.mul_le_mul_left halfLen h_pre.2.1; rw [h_pre.1, Nat.mul_one] at hhl_ub);
       omega)

set_option mp.autoProve false in
-- Multiply each coefficient by `inv128 = 3303 mod 3329`.
public mp def scaleInv128 (f : &mut Poly ℓ)
    requires PolyBound f
    ensures PolyBound f' ∧ polyCoeffs f' = (polyCoeffs f).map (fun x => (x * inv128) % q) : Unit := do
  for i in 0...<256 invariant pref _ =>
      ∀ j (hj : j < 256),
        f'[j].toNat < q ∧
          (j < pref.length → f'[j].toNat = (f[j].toNat * inv128) % q) ∧
          (pref.length ≤ j → f'[j].toNat = f[j].toNat) do
    f[i] := montMul f[i] inv128Mont

mp prove scaleInv128 by
  mp_vcgen
  try mp_case obligation =>
    exfalso
    try have := Range.split_usize ‹_ = _ ++ _ :: _›
    try simp only [Scalar.toNat_usize, Scalar.bound_usize, sizeMax] at *
    omega
  mp_case loop_entry.i =>
    exact ⟨‹scaleInv128.Pre _› ‹_› ‹_›, fun h => by simp at h, fun _ => rfl⟩
  mp_case pre =>
    have := Range.split_usize ‹_ = _ ++ _ :: _›
    simp only [montMul.Pre] at *
    first | exact ⟨(hinv _ (by omega)).1, by decide⟩ | omega
  mp_case loop_step.i =>
    obtain ⟨hi, _⟩ := Range.split_usize ‹_ = _ ++ _ :: _›
    try simp only [montMul.Post] at *
    rcases ‹_ < 3329 ∧ _ = (_ * _ * 169) % 3329› with ⟨hrL, hrE⟩
    have hcur : f'[i].toNat = f[i].toNat := (hinv i (by omega)).2.2 (by omega)
    rw [hcur, show (512 : UInt64).toNat = 512 from by decide, Nat.mul_assoc,
      ← Nat.mul_mod_mod _ (512 * 169) 3329, show (512 * 169) % 3329 = 3303 % 3329 from by decide,
      Nat.mul_mod_mod] at hrE
    intro j hj
    simp only [Vector.getElem_set, List.length_append, List.length_singleton]
    split
    · rename_i hEq; subst hEq; rw [← hi]; exact ⟨hrL, fun _ => hrE, fun h => by omega⟩
    · obtain ⟨hb, hl, hg⟩ := hinv j hj
      exact ⟨hb, fun h => hl (by omega), fun h => hg (by omega)⟩
  mp_case loop_exit =>
    simp only [scaleInv128.Post, length_range_nat] at *
    refine ⟨fun i hi => (hinv i hi).1, Vector.ext fun j hj => ?_⟩
    simp only [getElem_polyCoeffs _ j hj, Vector.getElem_map]
    exact (hinv j hj).2.1 hj
  all_goals exfalso
  all_goals first
    | (have := Range.split_usize ‹_ = _ ++ _ :: _›; try simp only [Scalar.toNat_usize, Scalar.bound_usize, sizeMax] at *; omega)
    | omega

set_option mp.autoProve false in
-- Constant-time in-place inverse 256-point NTT of FIPS 203.
public mp def invNtt (f : &mut Poly ℓ)
    requires PolyBound f
    ensures PolyBound f' ∧ polyCoeffs f' = invNttSpec (polyCoeffs f) : Unit := do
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
  mp_case pre =>
    try simp only [invNtt.Pre, zetasTab.make.Post, invLayer.Pre, invLayer.Post, scaleInv128.Pre] at *
    try mp_split_hyps
    first
      | trivial
      | assumption
      | refine ⟨by decide, by decide, by decide, by assumption, by assumption, by omega, by omega⟩
  all_goals
    try simp only [invNtt.Post, invLayer.Post, scaleInv128.Post] at *
    try mp_split_hyps
    refine ⟨by assumption, ?_⟩
    simp_all only [invNttSpec]

set_option mp.autoProve false in
-- Constant term of basecase multiplication in `Z_q[X]/(X^2 + zeta)`.
public mp def inline basecaseC0Even (a0 a1 b0 b1 : Labeled ℓ UInt64) (zetaMont : UInt64)
    requires a0 < q ∧ a1 < q ∧ b0 < q ∧ b1 < q ∧ zetaMont < q
    ensures result < q ∧
      result = (a0 * b0 + a1 * b1 * ((zetaMont * montRInv) % q)) % q : Labeled ℓ UInt64 :=
  addQ (barrettReduce (a0 *% b0)) (montMul (barrettReduce (a1 *% b1)) zetaMont)

mp prove basecaseC0Even by
  intro a0 a1 b0 b1 zetaMont
  vcgen [basecaseC0Even]
  all_goals simp only [basecaseC0Even.Pre, basecaseC0Even.Post, barrettReduce.Pre, barrettReduce.Post,
    montMul.Pre, montMul.Post, addQ.Pre, addQ.Post, UInt64.toNat_mul] at *
  all_goals try (have ha0 : a0.toNat < 3329 := by omega
                 have ha1 : a1.toNat < 3329 := by omega
                 have hb0 : b0.toNat < 3329 := by omega
                 have hb1 : b1.toNat < 3329 := by omega
                 have hz : zetaMont.toNat < 3329 := by omega
                 have h0 : a0.toNat * b0.toNat < 2 ^ 32 :=
                   Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le ha0 (Nat.le_of_lt hb0) (by decide)) (by decide)
                 have h1 : a1.toNat * b1.toNat < 2 ^ 32 :=
                   Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le ha1 (Nat.le_of_lt hb1) (by decide)) (by decide)
                 have hm0 : a0.toNat * b0.toNat < 2 ^ 64 := Nat.lt_trans h0 (by decide)
                 have hm1 : a1.toNat * b1.toNat < 2 ^ 64 := Nat.lt_trans h1 (by decide))
  · rw [Nat.mod_eq_of_lt hm0]; exact h0
  · rw [Nat.mod_eq_of_lt hm1]; exact h1
  · omega
  · omega
  · rcases ‹_ < 3329 ∧ _ = a0.toNat * b0.toNat % 2 ^ 64 % 3329› with ⟨_, hp0⟩
    rcases ‹_ < 3329 ∧ _ = a1.toNat * b1.toNat % 2 ^ 64 % 3329› with ⟨_, hp1⟩
    rcases ‹_ < 3329 ∧ _ = _ * zetaMont.toNat * 169 % 3329› with ⟨_, hm⟩
    rcases ‹_ < 3329 ∧ _ = (_ + _) % 3329› with ⟨hlt, heq⟩
    rw [Nat.mod_eq_of_lt hm0] at hp0
    rw [Nat.mod_eq_of_lt hm1] at hp1
    rw [heq, hp0, hm, hp1]
    refine ⟨Nat.mod_lt _ (by decide), ?_⟩
    rw [Nat.mul_assoc (a1.toNat * b1.toNat % 3329) zetaMont.toNat 169,
      Nat.mod_mul_mod (a1.toNat * b1.toNat) (zetaMont.toNat * 169) 3329,
      ← Nat.mul_mod_mod (a1.toNat * b1.toNat) (zetaMont.toNat * 169) 3329,
      Nat.mod_add_mod, Nat.add_mod_mod]
  all_goals exfalso; simp_all

set_option mp.autoProve false in
-- Constant term of basecase multiplication in `Z_q[X]/(X^2 - (q - zeta))`.
public mp def inline basecaseC0Odd (a0 a1 b0 b1 : Labeled ℓ UInt64) (zetaMont : UInt64)
    requires a0 < q ∧ a1 < q ∧ b0 < q ∧ b1 < q ∧ zetaMont < q
    ensures result < q ∧
      result = (a0 * b0 + a1 * b1 * ((q - ((zetaMont * montRInv) % q)) % q)) % q : Labeled ℓ UInt64 :=
  subQ (barrettReduce (a0 *% b0)) (montMul (barrettReduce (a1 *% b1)) zetaMont)

mp prove basecaseC0Odd by
  intro a0 a1 b0 b1 zetaMont
  vcgen [basecaseC0Odd]
  all_goals simp only [basecaseC0Odd.Pre, basecaseC0Odd.Post, barrettReduce.Pre, barrettReduce.Post,
    montMul.Pre, montMul.Post, subQ.Pre, subQ.Post, UInt64.toNat_mul] at *
  all_goals try (have ha0 : a0.toNat < 3329 := by omega
                 have ha1 : a1.toNat < 3329 := by omega
                 have hb0 : b0.toNat < 3329 := by omega
                 have hb1 : b1.toNat < 3329 := by omega
                 have hz : zetaMont.toNat < 3329 := by omega
                 have h0 : a0.toNat * b0.toNat < 2 ^ 32 :=
                   Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le ha0 (Nat.le_of_lt hb0) (by decide)) (by decide)
                 have h1 : a1.toNat * b1.toNat < 2 ^ 32 :=
                   Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le ha1 (Nat.le_of_lt hb1) (by decide)) (by decide)
                 have hm0 : a0.toNat * b0.toNat < 2 ^ 64 := Nat.lt_trans h0 (by decide)
                 have hm1 : a1.toNat * b1.toNat < 2 ^ 64 := Nat.lt_trans h1 (by decide))
  · rw [Nat.mod_eq_of_lt hm0]; exact h0
  · rw [Nat.mod_eq_of_lt hm1]; exact h1
  · omega
  · omega
  · rcases ‹_ < 3329 ∧ _ = a0.toNat * b0.toNat % 2 ^ 64 % 3329› with ⟨_, hp0⟩
    rcases ‹_ < 3329 ∧ _ = a1.toNat * b1.toNat % 2 ^ 64 % 3329› with ⟨_, hp1⟩
    rcases ‹_ < 3329 ∧ _ = _ * zetaMont.toNat * 169 % 3329› with ⟨_, hm⟩
    rcases ‹_ < 3329 ∧ _ = (_ + 3329 - _) % 3329› with ⟨hlt, heq⟩
    rw [Nat.mod_eq_of_lt hm0] at hp0
    rw [Nat.mod_eq_of_lt hm1] at hp1
    rw [heq, hp0, hm, hp1]
    refine ⟨Nat.mod_lt _ (by decide), ?_⟩
    rw [Nat.mul_assoc (a1.toNat * b1.toNat % 3329) zetaMont.toNat 169,
      Nat.mod_mul_mod (a1.toNat * b1.toNat) (zetaMont.toNat * 169) 3329,
      ← Nat.mul_mod_mod (a1.toNat * b1.toNat) (zetaMont.toNat * 169) 3329,
      ← Nat.mod_mul_mod (a1.toNat * b1.toNat) (zetaMont.toNat * 169 % 3329) 3329]
    exact (toNat_basecaseC0 (a0.toNat * b0.toNat) (a1.toNat * b1.toNat)
      (zetaMont.toNat * 169 % 3329) (Nat.mod_lt _ (by decide))).2.2
  all_goals exfalso; simp_all

set_option mp.autoProve false in
-- Linear term `(a0 * b1 + a1 * b0) mod 3329` of basecase multiplication.
public mp def inline basecaseC1 (a0 a1 b0 b1 : Labeled ℓ UInt64)
    requires a0 < q ∧ a1 < q ∧ b0 < q ∧ b1 < q
    ensures result < q ∧ result = (a0 * b1 + a1 * b0) % q : Labeled ℓ UInt64 :=
  barrettReduce (a0 *% b1 +% a1 *% b0)

mp prove basecaseC1 by
  intro a0 a1 b0 b1
  vcgen [basecaseC1]
  all_goals simp only [basecaseC1.Pre, basecaseC1.Post, barrettReduce.Pre, barrettReduce.Post,
    UInt64.toNat_add, UInt64.toNat_mul] at *
  · have ha0 : a0.toNat < 3329 := by omega
    have ha1 : a1.toNat < 3329 := by omega
    have hb0 : b0.toNat < 3329 := by omega
    have hb1 : b1.toNat < 3329 := by omega
    have h1 : a0.toNat * b1.toNat < 2 ^ 31 :=
      Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le ha0 (Nat.le_of_lt hb1) (by decide)) (by decide)
    have h2 : a1.toNat * b0.toNat < 2 ^ 31 :=
      Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le ha1 (Nat.le_of_lt hb0) (by decide)) (by decide)
    rw [Nat.mod_eq_of_lt (Nat.lt_trans h1 (by decide)),
      Nat.mod_eq_of_lt (Nat.lt_trans h2 (by decide)),
      Nat.mod_eq_of_lt (show a0.toNat * b1.toNat + a1.toNat * b0.toNat < 2 ^ 64 by omega)]
    omega
  · have ha0 : a0.toNat < 3329 := by omega
    have ha1 : a1.toNat < 3329 := by omega
    have hb0 : b0.toNat < 3329 := by omega
    have hb1 : b1.toNat < 3329 := by omega
    have h1 : a0.toNat * b1.toNat < 2 ^ 31 :=
      Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le ha0 (Nat.le_of_lt hb1) (by decide)) (by decide)
    have h2 : a1.toNat * b0.toNat < 2 ^ 31 :=
      Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le ha1 (Nat.le_of_lt hb0) (by decide)) (by decide)
    rw [Nat.mod_eq_of_lt (Nat.lt_trans h1 (by decide)),
      Nat.mod_eq_of_lt (Nat.lt_trans h2 (by decide)),
      Nat.mod_eq_of_lt (show a0.toNat * b1.toNat + a1.toNat * b0.toNat < 2 ^ 64 by omega)] at *
    exact ‹_ < 3329 ∧ _ = (a0.toNat * b1.toNat + a1.toNat * b0.toNat) % 3329›
  all_goals exfalso; simp_all

set_option mp.autoProve false in
-- Constant-time NTT-domain multiplication `h = f * g`.
public mp def mulNtts (f g : &Poly ℓ) (h : &mut Poly ℓ)
    requires PolyBound f ∧ PolyBound g
    ensures PolyBound h' ∧ polyCoeffs h' = mulNttsSpec (polyCoeffs f) (polyCoeffs g) : Unit := do
  let zTab := zetasTab.make ()
  for k in 0...<64 invariant pref _ =>
      ∀ i (hi : i < 256), i < 4 * pref.length →
        h'[i].toNat < q ∧ h'[i].toNat = (mulNttsSpec (polyCoeffs f) (polyCoeffs g))[i] do
    let b : usize := 4 * k
    let zeta := zTab[64 + k]
    h[b] := basecaseC0Even f[b] f[b + 1] g[b] g[b + 1] zeta
    h[b + 1] := basecaseC1 f[b] f[b + 1] g[b] g[b + 1]
    h[b + 2] := basecaseC0Odd f[b + 2] f[b + 3] g[b + 2] g[b + 3] zeta
    h[b + 3] := basecaseC1 f[b + 2] f[b + 3] g[b + 2] g[b + 3]

mp prove mulNtts by
  mp_vcgen
  try mp_case obligation =>
    exfalso
    try have := Range.split_usize ‹_ = _ ++ _ :: _›
    try simp only [mulNtts.Pre, Scalar.toNat_usize, Scalar.bound_usize, sizeMax] at *
    omega
  mp_case loop_entry.k => exfalso; simp at *
  mp_case pre =>
    try have := Range.split_usize ‹_ = _ ++ _ :: _›
    try simp only [mulNtts.Pre, basecaseC0Even.Pre, basecaseC0Odd.Pre, basecaseC1.Pre] at *
    first
      | trivial
      | omega
      | (obtain ⟨hbf, hbg⟩ := ‹PolyBound f ∧ PolyBound g›
         try have hzt := ‹_ = zetasTab›
         try rw [hzt, zetasTab_toNat _ (by omega)]
         exact ⟨hbf _ (by omega), hbf _ (by omega), hbg _ (by omega), hbg _ (by omega), zetaMontNat_lt _⟩)
      | (obtain ⟨hbf, hbg⟩ := ‹PolyBound f ∧ PolyBound g›
         exact ⟨hbf _ (by omega), hbf _ (by omega), hbg _ (by omega), hbg _ (by omega)⟩)
  mp_case loop_step.k =>
    obtain ⟨hk, _⟩ := Range.split_usize ‹_ = _ ++ _ :: _›
    try simp only [basecaseC0Even.Post, basecaseC0Odd.Post, basecaseC1.Post, zetasTab.make.Post,
      Scalar.toNat_usize] at *
    have hzt := ‹_ = zetasTab›
    try simp only [hzt, zetasTab_toNat _ (by omega), zetaMont_mul_RInv] at *
    intro i hi hlt
    simp only [Vector.getElem_set, List.length_append, List.length_singleton, ← hk] at hlt ⊢
    by_cases h3 : 4 * k + 3 = i
    · subst h3
      rcases ‹_ < 3329 ∧ _ = (f[4 * k + 2].toNat * g[4 * k + 3].toNat + _) % 3329› with ⟨hl, he⟩
      simp only [↓reduceIte, mulNttsSpec, basecaseMulSpec, Vector.getElem_ofFn,
        show (4 * k + 3) / 2 = 2 * k + 1 from by omega, show (4 * k + 3) % 2 = 1 from by omega,
        show 2 * (2 * k + 1) = 4 * k + 2 from by omega, show 4 * k + 2 + 1 = 4 * k + 3 from by omega,
        show (1 == 0) = false from by decide, Bool.false_eq_true, coeffN_polyCoeffs,
        coeff_eq f (4 * k + 2) (by omega), coeff_eq g (4 * k + 2) (by omega),
        coeff_eq f (4 * k + 3) (by omega), coeff_eq g (4 * k + 3) (by omega), q]
      exact ⟨hl, he⟩
    · by_cases h2 : 4 * k + 2 = i
      · subst h2
        rcases ‹_ < 3329 ∧ _ = (f[4 * k + 2].toNat * g[4 * k + 2].toNat + _) % 3329› with ⟨hl, he⟩
        simp only [h3, ↓reduceIte, mulNttsSpec, basecaseMulSpec, Vector.getElem_ofFn,
          show (4 * k + 2) / 2 = 2 * k + 1 from by omega, show (4 * k + 2) % 2 = 0 from by omega,
          show 2 * (2 * k + 1) = 4 * k + 2 from by omega, show 4 * k + 2 + 1 = 4 * k + 3 from by omega,
          show (0 == 0) = true from by decide, coeffN_polyCoeffs, gammaNat_odd k (by omega),
          coeff_eq f (4 * k + 2) (by omega), coeff_eq g (4 * k + 2) (by omega),
          coeff_eq f (4 * k + 3) (by omega), coeff_eq g (4 * k + 3) (by omega), q]
        exact ⟨hl, he⟩
      · by_cases h1 : 4 * k + 1 = i
        · subst h1
          rcases ‹_ < 3329 ∧ _ = (f[4 * k].toNat * g[4 * k + 1].toNat + _) % 3329› with ⟨hl, he⟩
          simp only [h3, h2, ↓reduceIte, mulNttsSpec, basecaseMulSpec, Vector.getElem_ofFn,
            show (4 * k + 1) / 2 = 2 * k from by omega, show (4 * k + 1) % 2 = 1 from by omega,
            show 2 * (2 * k) = 4 * k from by omega, show (1 == 0) = false from by decide,
            Bool.false_eq_true, coeffN_polyCoeffs,
            coeff_eq f (4 * k) (by omega), coeff_eq g (4 * k) (by omega),
            coeff_eq f (4 * k + 1) (by omega), coeff_eq g (4 * k + 1) (by omega), q]
          exact ⟨hl, he⟩
        · by_cases h0 : 4 * k = i
          · subst h0
            rcases ‹_ < 3329 ∧ _ = (f[4 * k].toNat * g[4 * k].toNat + _) % 3329› with ⟨hl, he⟩
            simp only [h3, h2, h1, ↓reduceIte, mulNttsSpec, basecaseMulSpec, Vector.getElem_ofFn,
              show (4 * k) / 2 = 2 * k from by omega, show (4 * k) % 2 = 0 from by omega,
              show 2 * (2 * k) = 4 * k from by omega, show (0 == 0) = true from by decide,
              coeffN_polyCoeffs, gammaNat_even k (by omega),
              coeff_eq f (4 * k) (by omega), coeff_eq g (4 * k) (by omega),
              coeff_eq f (4 * k + 1) (by omega), coeff_eq g (4 * k + 1) (by omega), q]
            exact ⟨hl, he⟩
          · simp only [h3, h2, h1, h0, ↓reduceIte]
            exact hinv i hi (by omega)
  mp_case loop_exit =>
    simp only [mulNtts.Post, length_range_nat] at *
    exact ⟨fun i hi => (hinv i hi (by omega)).1,
      polyCoeffs_eq_of_pointwise _ _ fun i hi => (hinv i hi (by omega)).2⟩
  all_goals exfalso
  all_goals first
    | (have := Range.split_usize ‹_ = _ ++ _ :: _›; try simp only [Scalar.toNat_usize, Scalar.bound_usize, sizeMax] at *; omega)
    | omega

set_option mp.autoProve false in
-- Constant-time polynomial addition modulo `3329`: `h = a + b`.
public mp def polyAdd (a b : &Poly ℓ) (h : &mut Poly ℓ)
    requires PolyBound a ∧ PolyBound b
    ensures PolyBound h' ∧
      ∀ i (hi : i < 256), h'[i].toNat = (a[i].toNat + b[i].toNat) % q : Unit := do
  for i in 0...<256 invariant pref _ =>
      ∀ j (hj : j < 256), j < pref.length →
        h'[j].toNat < q ∧ h'[j].toNat = (a[j].toNat + b[j].toNat) % q do
    h[i] := addQ a[i] b[i]

mp prove polyAdd by
  mp_vcgen
  try mp_case obligation =>
    exfalso
    try have := Range.split_usize ‹_ = _ ++ _ :: _›
    try simp only [Scalar.toNat_usize, Scalar.bound_usize, sizeMax] at *
    omega
  mp_case loop_entry.i => exfalso; simp at *
  mp_case pre =>
    have := Range.split_usize ‹_ = _ ++ _ :: _›
    try simp only [polyAdd.Pre, addQ.Pre] at *
    first | omega | (obtain ⟨hba, hbb⟩ := ‹PolyBound a ∧ PolyBound b›; exact ⟨hba _ (by omega), hbb _ (by omega)⟩)
  mp_case loop_step.i =>
    obtain ⟨hi, _⟩ := Range.split_usize ‹_ = _ ++ _ :: _›
    try simp only [addQ.Post] at *
    intro j hj hlt
    simp only [Vector.getElem_set, List.length_append, List.length_singleton] at hlt ⊢
    split
    · rename_i hEq; subst hEq; exact ‹_ < 3329 ∧ _ = _ % 3329›
    · exact hinv j hj (by omega)
  mp_case loop_exit =>
    simp only [polyAdd.Post, length_range_nat] at *
    exact ⟨fun i hi => (hinv i hi hi).1, fun i hi => (hinv i hi hi).2⟩
  all_goals exfalso
  all_goals first
    | (have := Range.split_usize ‹_ = _ ++ _ :: _›; try simp only [Scalar.toNat_usize, Scalar.bound_usize, sizeMax] at *; omega)
    | omega

set_option mp.autoProve false in
-- Constant-time polynomial subtraction modulo `3329`: `h = a - b`.
public mp def polySub (a b : &Poly ℓ) (h : &mut Poly ℓ)
    requires PolyBound a ∧ PolyBound b
    ensures PolyBound h' ∧
      ∀ i (hi : i < 256), h'[i].toNat = (a[i].toNat + q - b[i].toNat) % q : Unit := do
  for i in 0...<256 invariant pref _ =>
      ∀ j (hj : j < 256), j < pref.length →
        h'[j].toNat < q ∧ h'[j].toNat = (a[j].toNat + q - b[j].toNat) % q do
    h[i] := subQ a[i] b[i]

mp prove polySub by
  mp_vcgen
  try mp_case obligation =>
    exfalso
    try have := Range.split_usize ‹_ = _ ++ _ :: _›
    try simp only [Scalar.toNat_usize, Scalar.bound_usize, sizeMax] at *
    omega
  mp_case loop_entry.i => exfalso; simp at *
  mp_case pre =>
    have := Range.split_usize ‹_ = _ ++ _ :: _›
    try simp only [polySub.Pre, subQ.Pre] at *
    first | omega | (obtain ⟨hba, hbb⟩ := ‹PolyBound a ∧ PolyBound b›; exact ⟨hba _ (by omega), hbb _ (by omega)⟩)
  mp_case loop_step.i =>
    obtain ⟨hi, _⟩ := Range.split_usize ‹_ = _ ++ _ :: _›
    try simp only [subQ.Post] at *
    intro j hj hlt
    simp only [Vector.getElem_set, List.length_append, List.length_singleton] at hlt ⊢
    split
    · rename_i hEq; subst hEq; exact ‹_ < 3329 ∧ _ = _ % 3329›
    · exact hinv j hj (by omega)
  mp_case loop_exit =>
    simp only [polySub.Post, length_range_nat] at *
    exact ⟨fun i hi => (hinv i hi hi).1, fun i hi => (hinv i hi hi).2⟩
  all_goals exfalso
  all_goals first
    | (have := Range.split_usize ‹_ = _ ++ _ :: _›; try simp only [Scalar.toNat_usize, Scalar.bound_usize, sizeMax] at *; omega)
    | omega

/-! ### Algebraic NTT correctness (inverse identity and negacyclic convolution) -/

private theorem coe_3329 : ((3329 : Nat) : Int) = 3329 := rfl

private theorem mod_eq_of_mul_3329 {a b : Int} (k : Int) (h : a = b + 3329 * k) :
    a % 3329 = b % 3329 := by
  rw [h, Int.add_mul_emod_self_left]

private theorem mod_add_congr {a1 a2 b1 b2 m : Int} (h1 : a1 % m = a2 % m) (h2 : b1 % m = b2 % m) :
    (a1 + b1) % m = (a2 + b2) % m := by
  rw [Int.add_emod, h1, h2, ← Int.add_emod]

private theorem mod_sub_congr {a1 a2 b1 b2 m : Int} (h1 : a1 % m = a2 % m) (h2 : b1 % m = b2 % m) :
    (a1 - b1) % m = (a2 - b2) % m := by
  rw [Int.sub_emod, h1, h2, ← Int.sub_emod]

private theorem mod_mul_congr {a1 a2 b1 b2 m : Int} (h1 : a1 % m = a2 % m) (h2 : b1 % m = b2 % m) :
    (a1 * b1) % m = (a2 * b2) % m := by
  rw [Int.mul_emod, h1, h2, ← Int.mul_emod]

private theorem nat_mod_eq_of_int {x y : Nat} (h : (x : Int) % 3329 = (y : Int) % 3329) :
    x % q = y % q := by
  have hx : ((x % 3329 : Nat) : Int) = (x : Int) % 3329 := Int.natCast_emod x 3329
  have hy : ((y % 3329 : Nat) : Int) = (y : Int) % 3329 := Int.natCast_emod y 3329
  exact Int.ofNat.inj (hx.trans (h.trans hy.symm))

private theorem int_sub_mod_3329 (a c : Nat) :
    ((a + 3329 - c % 3329 : Nat) : Int) % 3329 = ((a : Int) - c) % 3329 := by
  have hc : c % 3329 < 3329 := Nat.mod_lt c (by decide)
  have hcast : ((a + 3329 - c % 3329 : Nat) : Int) = (a : Int) + 3329 - ((c % 3329 : Nat) : Int) := by omega
  rw [hcast, Int.natCast_emod, coe_3329]
  exact (mod_sub_congr (rfl : ((a : Int) + 3329) % 3329 = ((a : Int) + 3329) % 3329)
    (Int.emod_emod (c : Int) 3329)).trans (mod_eq_of_mul_3329 1 (by omega))

private theorem int_sub_mod_3329_mod (a c : Nat) :
    (((a + 3329 - c % 3329) % 3329 : Nat) : Int) % 3329 = ((a : Int) - c) % 3329 := by
  rw [Int.natCast_emod, coe_3329, Int.emod_emod]
  exact int_sub_mod_3329 a c

private theorem zeta_inv_pair :
    ∀ blocks : Fin 65, ∀ b : Fin 64,
      (blocks.val = 1 ∨ blocks.val = 2 ∨ blocks.val = 4 ∨ blocks.val = 8 ∨
       blocks.val = 16 ∨ blocks.val = 32 ∨ blocks.val = 64) → b.val < blocks.val →
      (zetaNat (blocks.val + b.val) * zetaNat (2 * blocks.val - 1 - b.val)) % q = q - 1 := by
  decide

private theorem inv_128_mul : (128 * inv128) % q = 1 := by decide

private abbrev ValidLayer (halfLen blocks : Nat) : Prop :=
  (halfLen = 128 ∧ blocks = 1) ∨ (halfLen = 64 ∧ blocks = 2) ∨ (halfLen = 32 ∧ blocks = 4) ∨
  (halfLen = 16 ∧ blocks = 8) ∨ (halfLen = 8 ∧ blocks = 16) ∨ (halfLen = 4 ∧ blocks = 32) ∨
  (halfLen = 2 ∧ blocks = 64)

private theorem valid_layer_facts {halfLen blocks : Nat} (hl : ValidLayer halfLen blocks) :
    2 * halfLen * blocks = 256 ∧ 1 ≤ blocks ∧ blocks ≤ 64 ∧ 0 < 2 * halfLen ∧ 0 < halfLen ∧ 2 * (halfLen / 2) = halfLen := by
  rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

private theorem zeta_pair_nat {halfLen blocks idx : Nat} (hl : ValidLayer halfLen blocks)
    (hidx : idx < 256) :
    (zetaNat (blocks + idx / (2 * halfLen)) * zetaNat (2 * blocks - 1 - idx / (2 * halfLen))) % q = q - 1 := by
  have ⟨hprod, _, _, h2, _, _⟩ := valid_layer_facts hl
  have hlt : idx < blocks * (2 * halfLen) := by rw [Nat.mul_comm, hprod]; exact hidx
  have hdiv : idx / (2 * halfLen) < blocks := (Nat.div_lt_iff_lt_mul h2).mpr hlt
  have hdisj : blocks = 1 ∨ blocks = 2 ∨ blocks = 4 ∨ blocks = 8 ∨ blocks = 16 ∨ blocks = 32 ∨ blocks = 64 := by
    rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  exact zeta_inv_pair ⟨blocks, by omega⟩ ⟨idx / (2 * halfLen), by omega⟩ hdisj hdiv

private theorem layer_idx_lt {halfLen blocks idx : Nat} (hl : ValidLayer halfLen blocks)
    (hidx : idx < 256) (hpos : idx % (2 * halfLen) < halfLen) :
    idx + halfLen < 256 := by
  have ⟨hprod, _, _, h2, _, _⟩ := valid_layer_facts hl
  have hlt : idx < blocks * (2 * halfLen) := by rw [Nat.mul_comm, hprod]; exact hidx
  have hdiv : idx / (2 * halfLen) < blocks := (Nat.div_lt_iff_lt_mul h2).mpr hlt
  have hd : idx / (2 * halfLen) * (2 * halfLen) + idx % (2 * halfLen) = idx := Nat.div_add_mod' idx (2 * halfLen)
  have hbd : (idx / (2 * halfLen) + 1) * (2 * halfLen) ≤ blocks * (2 * halfLen) :=
    Nat.mul_le_mul_right (2 * halfLen) hdiv
  rw [Nat.add_mul, Nat.one_mul] at hbd
  have hbm : blocks * (2 * halfLen) = 256 := by rw [Nat.mul_comm, hprod]
  omega

private theorem layer_div_add {halfLen idx : Nat} (h2 : 0 < 2 * halfLen)
    (hpos : idx % (2 * halfLen) < halfLen) :
    (idx + halfLen) / (2 * halfLen) = idx / (2 * halfLen) := by
  have hm := Nat.mod_lt idx h2
  have hd : (2 * halfLen) * (idx / (2 * halfLen)) + idx % (2 * halfLen) = idx := Nat.div_add_mod idx (2 * halfLen)
  have hrew : idx + halfLen = (2 * halfLen) * (idx / (2 * halfLen)) + (idx % (2 * halfLen) + halfLen) := by omega
  have h0 : (idx % (2 * halfLen) + halfLen) / (2 * halfLen) = 0 := Nat.div_eq_of_lt (by omega)
  rw [hrew, Nat.mul_add_div h2, h0]; omega

private theorem layer_mod_add {halfLen idx : Nat} (h2 : 0 < 2 * halfLen)
    (hpos : idx % (2 * halfLen) < halfLen) :
    (idx + halfLen) % (2 * halfLen) = idx % (2 * halfLen) + halfLen := by
  have hm := Nat.mod_lt idx h2
  have hd : (2 * halfLen) * (idx / (2 * halfLen)) + idx % (2 * halfLen) = idx := Nat.div_add_mod idx (2 * halfLen)
  have hrew : idx + halfLen = (2 * halfLen) * (idx / (2 * halfLen)) + (idx % (2 * halfLen) + halfLen) := by omega
  rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]

private theorem layer_div_sub {halfLen idx : Nat} (h2 : 0 < 2 * halfLen)
    (hpos : ¬ idx % (2 * halfLen) < halfLen) :
    (idx - halfLen) / (2 * halfLen) = idx / (2 * halfLen) := by
  have hm := Nat.mod_lt idx h2
  have hd : (2 * halfLen) * (idx / (2 * halfLen)) + idx % (2 * halfLen) = idx := Nat.div_add_mod idx (2 * halfLen)
  have hrew : idx - halfLen = (2 * halfLen) * (idx / (2 * halfLen)) + (idx % (2 * halfLen) - halfLen) := by omega
  have h0 : (idx % (2 * halfLen) - halfLen) / (2 * halfLen) = 0 := Nat.div_eq_of_lt (by omega)
  rw [hrew, Nat.mul_add_div h2, h0]; omega

private theorem layer_mod_sub {halfLen idx : Nat} (h2 : 0 < 2 * halfLen)
    (hpos : ¬ idx % (2 * halfLen) < halfLen) :
    (idx - halfLen) % (2 * halfLen) = idx % (2 * halfLen) - halfLen := by
  have hm := Nat.mod_lt idx h2
  have hd : (2 * halfLen) * (idx / (2 * halfLen)) + idx % (2 * halfLen) = idx := Nat.div_add_mod idx (2 * halfLen)
  have hrew : idx - halfLen = (2 * halfLen) * (idx / (2 * halfLen)) + (idx % (2 * halfLen) - halfLen) := by omega
  rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]

private theorem mod_add_sub_nat (a c : Nat) :
    ((a + c) % q + (a + q - c % q) % q) % q = (2 * a) % q := by
  unfold q; apply nat_mod_eq_of_int
  rw [Int.natCast_add, Int.natCast_mul]
  have h1 : (((a + c) % 3329 : Nat) : Int) % 3329 = ((a : Int) + c) % 3329 := by
    rw [Int.natCast_emod, coe_3329, Int.emod_emod, Int.natCast_add]
  exact (mod_add_congr h1 (int_sub_mod_3329_mod a c)).trans (congrArg (· % 3329) (by omega))

private theorem mod_sub_add_nat (a b zf zi : Nat) (hz : (zf * zi) % q = q - 1) :
    (zi * (((a + q - zf * b % q) % q + q - (a + zf * b) % q % q) % q)) % q = (2 * b) % q := by
  unfold q at hz ⊢; apply nat_mod_eq_of_int
  have hc2 : (a + zf * b) % 3329 % 3329 < 3329 := Nat.mod_lt _ (by decide)
  have hzI : (zi : Int) * (zf : Int) % 3329 = (-1 : Int) % 3329 := by
    have hz' : ((zf * zi % 3329 : Nat) : Int) = 3328 := by rw [hz]; rfl
    rw [Int.natCast_emod, Int.natCast_mul, coe_3329, Int.mul_comm] at hz'
    exact hz'.trans (by decide)
  have h1 : (((a + 3329 - zf * b % 3329) % 3329 : Nat) : Int) % 3329 = ((a : Int) - (zf : Int) * (b : Int)) % 3329 := by
    simpa only [Int.natCast_mul] using int_sub_mod_3329_mod a (zf * b)
  have h2 : (((a + zf * b) % 3329 % 3329 : Nat) : Int) % 3329 = ((a : Int) + (zf : Int) * (b : Int)) % 3329 := by
    rw [Nat.mod_mod, Int.natCast_emod, coe_3329, Int.emod_emod, Int.natCast_add, Int.natCast_mul]
  have hcast : (((a + 3329 - zf * b % 3329) % 3329 + 3329 - (a + zf * b) % 3329 % 3329 : Nat) : Int) =
      (((a + 3329 - zf * b % 3329) % 3329 : Nat) : Int) + 3329 - (((a + zf * b) % 3329 % 3329 : Nat) : Int) := by omega
  have hdiff : ((((a + 3329 - zf * b % 3329) % 3329 + 3329 - (a + zf * b) % 3329 % 3329) % 3329 : Nat) : Int) % 3329 =
      ((-2 : Int) * ((zf : Int) * (b : Int))) % 3329 := by
    rw [Int.natCast_emod, coe_3329, Int.emod_emod, hcast]
    exact (mod_sub_congr (mod_add_congr h1 (rfl : (3329 : Int) % 3329 = (3329 : Int) % 3329)) h2).trans
      (mod_eq_of_mul_3329 1 (by omega))
  rw [Int.natCast_mul, Int.natCast_mul]
  refine (mod_mul_congr (rfl : (zi : Int) % 3329 = (zi : Int) % 3329) hdiff).trans ?_
  rw [show (zi : Int) * ((-2 : Int) * ((zf : Int) * (b : Int))) = (-2 : Int) * (((zi : Int) * (zf : Int)) * (b : Int)) by ac_rfl]
  exact (mod_mul_congr (rfl : (-2 : Int) % 3329 = (-2 : Int) % 3329)
    (mod_mul_congr hzI (rfl : (b : Int) % 3329 = (b : Int) % 3329))).trans (congrArg (· % 3329) (by omega))

private theorem mod_fwd_inv_even (a b zi zf : Nat) (hz : (zf * zi) % q = q - 1) :
    ((a + b) % q + zf * (zi * ((b + q - a % q) % q) % q)) % q = (2 * a) % q := by
  unfold q at hz ⊢; apply nat_mod_eq_of_int
  have hzI : (zf : Int) * (zi : Int) % 3329 = (-1 : Int) % 3329 := by
    have hz' : ((zf * zi % 3329 : Nat) : Int) = 3328 := by rw [hz]; rfl
    rw [Int.natCast_emod, Int.natCast_mul, coe_3329] at hz'
    exact hz'.trans (by decide)
  have hm1 : (((zi * ((b + 3329 - a % 3329) % 3329) % 3329 : Nat) : Int) % 3329) =
      ((zi : Int) * ((b : Int) - (a : Int))) % 3329 := by
    rw [Int.natCast_emod, coe_3329, Int.emod_emod, Int.natCast_mul]
    exact mod_mul_congr rfl (int_sub_mod_3329_mod b a)
  have hm2 : ((zf : Int) * (((zi * ((b + 3329 - a % 3329) % 3329) % 3329 : Nat) : Int))) % 3329 =
      ((-1 : Int) * ((b : Int) - (a : Int))) % 3329 := by
    refine (mod_mul_congr rfl hm1).trans ?_
    rw [← Int.mul_assoc]; exact mod_mul_congr hzI rfl
  have h1 : (((a + b) % 3329 : Nat) : Int) % 3329 = ((a : Int) + (b : Int)) % 3329 := by
    rw [Int.natCast_emod, coe_3329, Int.emod_emod, Int.natCast_add]
  rw [Int.natCast_add, Int.natCast_mul, Int.natCast_mul]
  exact (mod_add_congr h1 hm2).trans (congrArg (· % 3329) (by omega))

private theorem mod_fwd_inv_odd (a b zi zf : Nat) (hz : (zf * zi) % q = q - 1) :
    ((a + b) % q + q - zf * (zi * ((b + q - a % q) % q) % q) % q) % q = (2 * b) % q := by
  unfold q at hz ⊢; apply nat_mod_eq_of_int
  have hc2 : zf * (zi * ((b + 3329 - a % 3329) % 3329) % 3329) % 3329 < 3329 := Nat.mod_lt _ (by decide)
  have hzI : (zf : Int) * (zi : Int) % 3329 = (-1 : Int) % 3329 := by
    have hz' : ((zf * zi % 3329 : Nat) : Int) = 3328 := by rw [hz]; rfl
    rw [Int.natCast_emod, Int.natCast_mul, coe_3329] at hz'
    exact hz'.trans (by decide)
  have hm1 : (((zi * ((b + 3329 - a % 3329) % 3329) % 3329 : Nat) : Int) % 3329) =
      ((zi : Int) * ((b : Int) - (a : Int))) % 3329 := by
    rw [Int.natCast_emod, coe_3329, Int.emod_emod, Int.natCast_mul]
    exact mod_mul_congr rfl (int_sub_mod_3329_mod b a)
  have hm2 : (((zf * (zi * ((b + 3329 - a % 3329) % 3329) % 3329) % 3329 : Nat) : Int) % 3329) =
      ((-1 : Int) * ((b : Int) - (a : Int))) % 3329 := by
    rw [Int.natCast_emod, coe_3329, Int.emod_emod, Int.natCast_mul]
    refine (mod_mul_congr rfl hm1).trans ?_
    rw [← Int.mul_assoc]; exact mod_mul_congr hzI rfl
  have h1 : (((a + b) % 3329 : Nat) : Int) % 3329 = ((a : Int) + (b : Int)) % 3329 := by
    rw [Int.natCast_emod, coe_3329, Int.emod_emod, Int.natCast_add]
  have hsubCast : (((a + b) % 3329 + 3329 - zf * (zi * ((b + 3329 - a % 3329) % 3329) % 3329) % 3329 : Nat) : Int) =
      (((a + b) % 3329 : Nat) : Int) + 3329 - ((zf * (zi * ((b + 3329 - a % 3329) % 3329) % 3329) % 3329 : Nat) : Int) := by
    omega
  rw [Int.natCast_mul, hsubCast]
  exact (mod_sub_congr (mod_add_congr h1 rfl) hm2).trans (mod_eq_of_mul_3329 1 (by omega))

private theorem mod_scale_fwd_even (c z a b : Nat) :
    ((c * a % q) + z * (c * b % q)) % q = (c * ((a + z * b) % q)) % q := by
  unfold q; apply nat_mod_eq_of_int
  rw [Int.natCast_add, Int.natCast_mul, Int.natCast_mul, Int.natCast_emod, coe_3329,
    Int.natCast_emod, coe_3329, Int.natCast_emod, coe_3329, Int.natCast_add, Int.natCast_mul, Int.natCast_mul]
  have hlhs := mod_add_congr (Int.emod_emod ((c : Int) * (a : Int)) 3329)
    (mod_mul_congr (rfl : (z : Int) % 3329 = (z : Int) % 3329) (Int.emod_emod ((c : Int) * (b : Int)) 3329))
  have hrhs := mod_mul_congr (rfl : (c : Int) % 3329 = (c : Int) % 3329)
    (Int.emod_emod ((a : Int) + (z : Int) * (b : Int)) 3329)
  refine hlhs.trans (Eq.trans (congrArg (· % 3329) ?_) hrhs.symm)
  rw [Int.mul_add, Int.mul_left_comm (z : Int) (c : Int) (b : Int)]

private theorem mod_scale_fwd_odd (c z a b : Nat) :
    (c * a % q + q - z * (c * b % q) % q) % q = (c * ((a + q - z * b % q) % q)) % q := by
  unfold q; apply nat_mod_eq_of_int
  have h1lt : (z * (c * b % 3329)) % 3329 < 3329 := Nat.mod_lt _ (by decide)
  have hl : (((c * a % 3329 + 3329 - z * (c * b % 3329) % 3329 : Nat) : Int) % 3329) =
      ((c : Int) * (a : Int) - (z : Int) * ((c : Int) * (b : Int))) % 3329 := by
    have hcast : ((c * a % 3329 + 3329 - z * (c * b % 3329) % 3329 : Nat) : Int) =
        ((c * a % 3329 : Nat) : Int) + 3329 - ((z * (c * b % 3329) % 3329 : Nat) : Int) := by omega
    rw [hcast, Int.natCast_emod, coe_3329, Int.natCast_emod, coe_3329, Int.natCast_mul, Int.natCast_mul,
      Int.natCast_emod, coe_3329]
    have h1 := Int.emod_emod ((c : Int) * (a : Int)) 3329
    have h2 := (Int.emod_emod _ 3329).trans (mod_mul_congr (rfl : (z : Int) % 3329 = (z : Int) % 3329)
      (Int.emod_emod ((c : Int) * (b : Int)) 3329))
    exact (mod_sub_congr (mod_add_congr h1 (rfl : (3329 : Int) % 3329 = (3329 : Int) % 3329)) h2).trans
      (mod_eq_of_mul_3329 1 (by omega))
  have hr : (((c * ((a + 3329 - z * b % 3329) % 3329) : Nat) : Int) % 3329) =
      ((c : Int) * ((a : Int) - (z : Int) * (b : Int))) % 3329 := by
    rw [Int.natCast_mul]
    have hsub := int_sub_mod_3329_mod a (z * b)
    rw [Int.natCast_mul] at hsub
    exact mod_mul_congr (rfl : (c : Int) % 3329 = (c : Int) % 3329) hsub
  refine hl.trans (Eq.trans (congrArg (· % 3329) ?_) hr.symm)
  rw [Int.mul_sub, Int.mul_left_comm (z : Int) (c : Int) (b : Int)]

private theorem mod_scale_inv_even (c a b : Nat) :
    (c * a % q + c * b % q) % q = (c * ((a + b) % q)) % q := by
  unfold q; apply nat_mod_eq_of_int
  rw [Int.natCast_add, Int.natCast_mul, Int.natCast_emod, coe_3329,
    Int.natCast_emod, coe_3329, Int.natCast_emod, coe_3329, Int.natCast_add, Int.natCast_mul, Int.natCast_mul]
  have hlhs := mod_add_congr (Int.emod_emod ((c : Int) * (a : Int)) 3329) (Int.emod_emod ((c : Int) * (b : Int)) 3329)
  have hrhs := mod_mul_congr (rfl : (c : Int) % 3329 = (c : Int) % 3329) (Int.emod_emod ((a : Int) + (b : Int)) 3329)
  refine hlhs.trans (Eq.trans (congrArg (· % 3329) ?_) hrhs.symm)
  rw [Int.mul_add]

private theorem mod_scale_inv_odd (c z a b : Nat) :
    (z * ((c * a % q + q - c * b % q % q) % q)) % q = (c * (z * ((a + q - b % q) % q) % q)) % q := by
  unfold q; apply nat_mod_eq_of_int
  have h1lt : (c * b % 3329) % 3329 < 3329 := Nat.mod_lt _ (by decide)
  have hl : (((z * ((c * a % 3329 + 3329 - c * b % 3329 % 3329) % 3329) : Nat) : Int) % 3329) =
      ((z : Int) * ((c : Int) * (a : Int) - (c : Int) * (b : Int))) % 3329 := by
    rw [Int.natCast_mul, Int.natCast_emod, coe_3329]
    have hcast : ((c * a % 3329 + 3329 - c * b % 3329 % 3329 : Nat) : Int) =
        ((c * a % 3329 : Nat) : Int) + 3329 - ((c * b % 3329 % 3329 : Nat) : Int) := by omega
    rw [hcast]
    simp only [Int.natCast_emod, coe_3329, Int.natCast_mul]
    have hsub : (((((c : Int) * (a : Int)) % 3329 + 3329 - ((c : Int) * (b : Int)) % 3329 % 3329) % 3329) % 3329) =
        ((c : Int) * (a : Int) - (c : Int) * (b : Int)) % 3329 := by
      rw [Int.emod_emod]
      exact (mod_sub_congr (mod_add_congr (Int.emod_emod _ 3329) (rfl : (3329 : Int) % 3329 = (3329 : Int) % 3329))
        ((Int.emod_emod _ 3329).trans (Int.emod_emod _ 3329))).trans (mod_eq_of_mul_3329 1 (by omega))
    exact mod_mul_congr (rfl : (z : Int) % 3329 = (z : Int) % 3329) hsub
  have hr : (((c * (z * ((a + 3329 - b % 3329) % 3329) % 3329) : Nat) : Int) % 3329) =
      ((c : Int) * ((z : Int) * ((a : Int) - (b : Int)))) % 3329 := by
    rw [Int.natCast_mul, Int.natCast_emod, coe_3329, Int.natCast_mul]
    exact mod_mul_congr (rfl : (c : Int) % 3329 = (c : Int) % 3329)
      ((Int.emod_emod _ 3329).trans (mod_mul_congr (rfl : (z : Int) % 3329 = (z : Int) % 3329) (int_sub_mod_3329_mod a b)))
  refine hl.trans (Eq.trans (congrArg (· % 3329) ?_) hr.symm)
  rw [Int.mul_sub (z : Int), Int.mul_sub (z : Int), Int.mul_sub (c : Int),
    Int.mul_left_comm (z : Int) (c : Int) (a : Int), Int.mul_left_comm (z : Int) (c : Int) (b : Int)]

private theorem getElem_fwdLayerSpec {halfLen blocks idx : Nat} (v : Vector Nat 256) (hidx : idx < 256) :
    (fwdLayerSpec halfLen blocks v)[idx] =
      if idx % (2 * halfLen) < halfLen then
        (coeffN v idx + zetaNat (blocks + idx / (2 * halfLen)) * coeffN v (idx + halfLen)) % q
      else
        (coeffN v (idx - halfLen) + q - zetaNat (blocks + idx / (2 * halfLen)) * coeffN v idx % q) % q := by
  unfold fwdLayerSpec; rw [Vector.getElem_ofFn]

private theorem getElem_invLayerSpec {halfLen blocks idx : Nat} (v : Vector Nat 256) (hidx : idx < 256) :
    (invLayerSpec halfLen blocks v)[idx] =
      if idx % (2 * halfLen) < halfLen then
        (coeffN v idx + coeffN v (idx + halfLen)) % q
      else
        zetaNat (2 * blocks - 1 - idx / (2 * halfLen)) *
          ((coeffN v idx + q - coeffN v (idx - halfLen) % q) % q) % q := by
  unfold invLayerSpec; rw [Vector.getElem_ofFn]

private theorem coeffN_map_lt {c idx : Nat} (v : Vector Nat 256) (hidx : idx < 256) :
    coeffN (Vector.map (fun x => (c * x) % q) v) idx = (c * v[idx]) % q := by
  simp only [coeffN, hidx, ↓reduceDIte, Vector.getElem_map]

private theorem coeffN_lt {idx : Nat} (v : Vector Nat 256) (hidx : idx < 256) :
    coeffN v idx = v[idx] := by
  simp only [coeffN, hidx, ↓reduceDIte]

private theorem fwdLayerSpec_scale {halfLen blocks : Nat} (c : Nat) (v : Vector Nat 256)
    (hl : ValidLayer halfLen blocks) :
    fwdLayerSpec halfLen blocks (Vector.map (fun x => (c * x) % q) v) =
      Vector.map (fun x => (c * x) % q) (fwdLayerSpec halfLen blocks v) := by
  have ⟨_, _, _, h2, _, _⟩ := valid_layer_facts hl
  apply Vector.ext; intro idx hidx
  rw [Vector.getElem_map, getElem_fwdLayerSpec _ hidx, getElem_fwdLayerSpec _ hidx]
  split <;> rename_i hpos
  · have hlt := layer_idx_lt hl hidx hpos
    rw [coeffN_map_lt _ hidx, coeffN_map_lt _ hlt, coeffN_lt _ hidx, coeffN_lt _ hlt]
    exact mod_scale_fwd_even c _ v[idx] v[idx + halfLen]
  · have hd : idx / (2 * halfLen) * (2 * halfLen) + idx % (2 * halfLen) = idx := Nat.div_add_mod' idx (2 * halfLen)
    have hsublt : idx - halfLen < 256 := by omega
    rw [coeffN_map_lt _ hidx, coeffN_map_lt _ hsublt, coeffN_lt _ hidx, coeffN_lt _ hsublt]
    exact mod_scale_fwd_odd c _ v[idx - halfLen] v[idx]

private theorem invLayerSpec_scale {halfLen blocks : Nat} (c : Nat) (v : Vector Nat 256)
    (hl : ValidLayer halfLen blocks) :
    invLayerSpec halfLen blocks (Vector.map (fun x => (c * x) % q) v) =
      Vector.map (fun x => (c * x) % q) (invLayerSpec halfLen blocks v) := by
  have ⟨_, _, _, h2, _, _⟩ := valid_layer_facts hl
  apply Vector.ext; intro idx hidx
  rw [Vector.getElem_map, getElem_invLayerSpec _ hidx, getElem_invLayerSpec _ hidx]
  split <;> rename_i hpos
  · have hlt := layer_idx_lt hl hidx hpos
    rw [coeffN_map_lt _ hidx, coeffN_map_lt _ hlt, coeffN_lt _ hidx, coeffN_lt _ hlt]
    exact mod_scale_inv_even c v[idx] v[idx + halfLen]
  · have hd : idx / (2 * halfLen) * (2 * halfLen) + idx % (2 * halfLen) = idx := Nat.div_add_mod' idx (2 * halfLen)
    have hsublt : idx - halfLen < 256 := by omega
    rw [coeffN_map_lt _ hidx, coeffN_map_lt _ hsublt, coeffN_lt _ hidx, coeffN_lt _ hsublt]
    exact mod_scale_inv_odd c _ v[idx] v[idx - halfLen]

private theorem invLayerSpec_fwdLayerSpec {halfLen blocks : Nat} (v : Vector Nat 256)
    (hl : ValidLayer halfLen blocks) :
    invLayerSpec halfLen blocks (fwdLayerSpec halfLen blocks v) =
      Vector.map (fun x => (2 * x) % q) v := by
  have ⟨_, _, _, h2, _, _⟩ := valid_layer_facts hl
  apply Vector.ext; intro idx hidx
  rw [Vector.getElem_map, getElem_invLayerSpec _ hidx]
  split <;> rename_i hpos
  · have hlt := layer_idx_lt hl hidx hpos
    rw [coeffN_lt _ hidx, coeffN_lt _ hlt, getElem_fwdLayerSpec _ hidx, getElem_fwdLayerSpec _ hlt]
    rw [layer_div_add h2 hpos, layer_mod_add h2 hpos]
    simp only [hpos, ↓reduceIte, show ¬ idx % (2 * halfLen) + halfLen < halfLen by omega,
      show idx + halfLen - halfLen = idx by omega]
    rw [coeffN_lt _ hidx, coeffN_lt _ hlt]
    exact mod_add_sub_nat v[idx] (zetaNat (blocks + idx / (2 * halfLen)) * v[idx + halfLen])
  · have hm := Nat.mod_lt idx h2
    have hd : idx / (2 * halfLen) * (2 * halfLen) + idx % (2 * halfLen) = idx := Nat.div_add_mod' idx (2 * halfLen)
    have hsublt : idx - halfLen < 256 := by omega
    rw [coeffN_lt _ hidx, coeffN_lt _ hsublt, getElem_fwdLayerSpec _ hidx, getElem_fwdLayerSpec _ hsublt]
    rw [layer_div_sub h2 hpos, layer_mod_sub h2 hpos]
    simp only [hpos, ↓reduceIte, show idx % (2 * halfLen) - halfLen < halfLen by omega,
      show idx - halfLen + halfLen = idx by omega]
    rw [coeffN_lt _ hidx, coeffN_lt _ hsublt]
    exact mod_sub_add_nat v[idx - halfLen] v[idx]
      (zetaNat (blocks + idx / (2 * halfLen))) (zetaNat (2 * blocks - 1 - idx / (2 * halfLen)))
      (zeta_pair_nat hl hidx)

private theorem fwdLayerSpec_invLayerSpec {halfLen blocks : Nat} (v : Vector Nat 256)
    (hl : ValidLayer halfLen blocks) :
    fwdLayerSpec halfLen blocks (invLayerSpec halfLen blocks v) =
      Vector.map (fun x => (2 * x) % q) v := by
  have ⟨_, _, _, h2, _, _⟩ := valid_layer_facts hl
  apply Vector.ext; intro idx hidx
  rw [Vector.getElem_map, getElem_fwdLayerSpec _ hidx]
  split <;> rename_i hpos
  · have hlt := layer_idx_lt hl hidx hpos
    rw [coeffN_lt _ hidx, coeffN_lt _ hlt, getElem_invLayerSpec _ hidx, getElem_invLayerSpec _ hlt]
    rw [layer_div_add h2 hpos, layer_mod_add h2 hpos]
    simp only [hpos, ↓reduceIte, show ¬ idx % (2 * halfLen) + halfLen < halfLen by omega,
      show idx + halfLen - halfLen = idx by omega]
    rw [coeffN_lt _ hidx, coeffN_lt _ hlt]
    exact mod_fwd_inv_even v[idx] v[idx + halfLen]
      (zetaNat (2 * blocks - 1 - idx / (2 * halfLen))) (zetaNat (blocks + idx / (2 * halfLen)))
      (zeta_pair_nat hl hidx)
  · have hm := Nat.mod_lt idx h2
    have hd : idx / (2 * halfLen) * (2 * halfLen) + idx % (2 * halfLen) = idx := Nat.div_add_mod' idx (2 * halfLen)
    have hsublt : idx - halfLen < 256 := by omega
    rw [coeffN_lt _ hidx, coeffN_lt _ hsublt, getElem_invLayerSpec _ hidx, getElem_invLayerSpec _ hsublt]
    rw [layer_div_sub h2 hpos, layer_mod_sub h2 hpos]
    simp only [hpos, ↓reduceIte, show idx % (2 * halfLen) - halfLen < halfLen by omega,
      show idx - halfLen + halfLen = idx by omega]
    rw [coeffN_lt _ hidx, coeffN_lt _ hsublt]
    exact mod_fwd_inv_odd v[idx - halfLen] v[idx]
      (zetaNat (2 * blocks - 1 - idx / (2 * halfLen))) (zetaNat (blocks + idx / (2 * halfLen)))
      (zeta_pair_nat hl hidx)

private theorem inv_pair_scaled {halfLen blocks c : Nat} (v : Vector Nat 256)
    (hl : ValidLayer halfLen blocks) :
    invLayerSpec halfLen blocks (Vector.map (fun x => (c * x) % q) (fwdLayerSpec halfLen blocks v)) =
      Vector.map (fun x => (2 * c * x) % q) v := by
  rw [invLayerSpec_scale c _ hl, invLayerSpec_fwdLayerSpec v hl, Vector.map_map]
  apply Vector.map_congr_left; intro x _; dsimp only [Function.comp_apply]
  rw [Nat.mul_mod c (2 * x % q) q, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_left_comm, Nat.mul_assoc]

private theorem fwd_pair_scaled {halfLen blocks c : Nat} (v : Vector Nat 256)
    (hl : ValidLayer halfLen blocks) :
    fwdLayerSpec halfLen blocks (Vector.map (fun x => (c * x) % q) (invLayerSpec halfLen blocks v)) =
      Vector.map (fun x => (2 * c * x) % q) v := by
  rw [fwdLayerSpec_scale c _ hl, fwdLayerSpec_invLayerSpec v hl, Vector.map_map]
  apply Vector.map_congr_left; intro x _; dsimp only [Function.comp_apply]
  rw [Nat.mul_mod c (2 * x % q) q, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_left_comm, Nat.mul_assoc]

-- Round-trip inverse of forward NTT modulo q.
public theorem invNttSpec_nttSpec (v : Vector Nat 256) :
    invNttSpec (nttSpec v) = Vector.map (· % q) v := by
  unfold invNttSpec nttSpec
  rw [invLayerSpec_fwdLayerSpec _ (by decide)]
  rw [inv_pair_scaled _ (by decide), inv_pair_scaled _ (by decide), inv_pair_scaled _ (by decide),
      inv_pair_scaled _ (by decide), inv_pair_scaled _ (by decide), inv_pair_scaled _ (by decide)]
  rw [Vector.map_map]
  apply Vector.map_congr_left; intro x _; dsimp only [Function.comp_apply]
  have hnorm : 2 * (2 * (2 * (2 * (2 * (2 * 2))))) = 128 := by decide
  rw [hnorm, Nat.mul_mod (128 * x % q) inv128 q, Nat.mod_mod, ← Nat.mul_mod,
      Nat.mul_assoc 128 x inv128, Nat.mul_comm x inv128, ← Nat.mul_assoc,
      Nat.mul_mod (128 * inv128) x q, inv_128_mul, Nat.one_mul, Nat.mod_mod]

-- Round-trip forward of inverse NTT modulo q.
public theorem nttSpec_invNttSpec (v : Vector Nat 256) :
    nttSpec (invNttSpec v) = Vector.map (· % q) v := by
  unfold nttSpec invNttSpec
  have hcomm : Vector.map (fun x => x * inv128 % q)
      (invLayerSpec 128 1 (invLayerSpec 64 2 (invLayerSpec 32 4 (invLayerSpec 16 8 (invLayerSpec 8 16 (invLayerSpec 4 32 (invLayerSpec 2 64 v))))))) =
      Vector.map (fun x => inv128 * x % q)
        (invLayerSpec 128 1 (invLayerSpec 64 2 (invLayerSpec 32 4 (invLayerSpec 16 8 (invLayerSpec 8 16 (invLayerSpec 4 32 (invLayerSpec 2 64 v))))))) := by
    apply Vector.map_congr_left; intro x _; rw [Nat.mul_comm]
  rw [hcomm]
  rw [fwd_pair_scaled _ (by decide), fwd_pair_scaled _ (by decide), fwd_pair_scaled _ (by decide),
      fwd_pair_scaled _ (by decide), fwd_pair_scaled _ (by decide), fwd_pair_scaled _ (by decide),
      fwd_pair_scaled _ (by decide)]
  apply Vector.map_congr_left; intro x _
  have hnorm : 2 * (2 * (2 * (2 * (2 * (2 * (2 * inv128)))))) = 128 * inv128 := by decide
  rw [hnorm, Nat.mul_mod (128 * inv128) x q, inv_128_mul, Nat.one_mul, Nat.mod_mod]

private def sumRangeZ : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumRangeZ n f + f n

private theorem sumRangeZ_zero (f : Nat → Int) : sumRangeZ 0 f = 0 := rfl

private theorem sumRangeZ_succ (n : Nat) (f : Nat → Int) :
    sumRangeZ (n + 1) f = sumRangeZ n f + f n := rfl

private theorem sumRangeZ_const_zero (n : Nat) : sumRangeZ n (fun _ => (0 : Int)) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => rw [sumRangeZ_succ, ih]; omega

private theorem sumRangeZ_add (n : Nat) (f g : Nat → Int) :
    sumRangeZ n (fun i => f i + g i) = sumRangeZ n f + sumRangeZ n g := by
  induction n with
  | zero => rfl
  | succ k ih => rw [sumRangeZ_succ, sumRangeZ_succ, sumRangeZ_succ, ih]; omega

private theorem sumRangeZ_mul_left (n : Nat) (c : Int) (f : Nat → Int) :
    sumRangeZ n (fun i => c * f i) = c * sumRangeZ n f := by
  induction n with
  | zero => simp [sumRangeZ_zero]
  | succ k ih => rw [sumRangeZ_succ, sumRangeZ_succ, ih, Int.mul_add]

private theorem sumRangeZ_split_add (a b : Nat) (f : Nat → Int) :
    sumRangeZ (a + b) f = sumRangeZ a f + sumRangeZ b (fun i => f (a + i)) := by
  induction b with
  | zero => rw [Nat.add_zero, sumRangeZ_zero, Int.add_zero]
  | succ k ih =>
    rw [show a + (k + 1) = (a + k) + 1 by omega, sumRangeZ_succ, sumRangeZ_succ, ih]; omega

private theorem sumRangeZ_congr {n : Nat} {f g : Nat → Int} (h : ∀ i, i < n → f i = g i) :
    sumRangeZ n f = sumRangeZ n g := by
  induction n with
  | zero => rfl
  | succ k ih => rw [sumRangeZ_succ, sumRangeZ_succ, ih (fun i hi => h i (by omega)), h k (by omega)]

private theorem sumRangeZ_congr_mod {n : Nat} {f g : Nat → Int}
    (h : ∀ i, i < n → f i % 3329 = g i % 3329) :
    sumRangeZ n f % 3329 = sumRangeZ n g % 3329 := by
  induction n with
  | zero => rfl
  | succ k ih => rw [sumRangeZ_succ, sumRangeZ_succ]; exact mod_add_congr (ih (fun i hi => h i (by omega))) (h k (by omega))

private theorem sumRangeZ_nonneg (n : Nat) (f : Nat → Int) (h : ∀ i, 0 ≤ f i) :
    0 ≤ sumRangeZ n f := by
  induction n with
  | zero => simp [sumRangeZ_zero]
  | succ k ih => rw [sumRangeZ_succ]; have := h k; omega

private theorem foldl_range_add (n acc : Nat) (f : Nat → Nat) :
    (List.range n).foldl (fun a i => a + f i) acc = acc + (sumRangeZ n (fun i => (f i : Int))).toNat := by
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
  have hrew : (fun acc i => if P i then acc + f i else acc) = (fun acc i => acc + if P i then f i else 0) := by
    funext acc i; split <;> rfl
  rw [hrew, foldl_range_add]
  have hcast : (fun i => ((if P i then f i else 0 : Nat) : Int)) = (fun i => if P i then (f i : Int) else 0) := by
    funext i; split <;> rfl
  rw [hcast, Nat.zero_add]

private def layerRoot (blocks b : Nat) : Nat :=
  if blocks = 128 then gammaNat b else (zetaNat (blocks + b) * zetaNat (blocks + b)) % q

private theorem layerRoot_1_0 : layerRoot 1 0 = q - 1 := by decide

private theorem layerRoot_even :
    ∀ blocks : Fin 65, ∀ b : Fin 64,
      (blocks.val = 1 ∨ blocks.val = 2 ∨ blocks.val = 4 ∨ blocks.val = 8 ∨
       blocks.val = 16 ∨ blocks.val = 32 ∨ blocks.val = 64) → b.val < blocks.val →
      layerRoot (2 * blocks.val) (2 * b.val) = zetaNat (blocks.val + b.val) := by
  decide

private theorem layerRoot_odd :
    ∀ blocks : Fin 65, ∀ b : Fin 64,
      (blocks.val = 1 ∨ blocks.val = 2 ∨ blocks.val = 4 ∨ blocks.val = 8 ∨
       blocks.val = 16 ∨ blocks.val = 32 ∨ blocks.val = 64) → b.val < blocks.val →
      layerRoot (2 * blocks.val) (2 * b.val + 1) = (q - zetaNat (blocks.val + b.val)) % q := by
  decide

private theorem layerRoot_even_nat {halfLen blocks b : Nat} (hl : ValidLayer halfLen blocks)
    (hb : b < blocks) :
    layerRoot (2 * blocks) (2 * b) = zetaNat (blocks + b) := by
  have ⟨_, _, _, _, _, _⟩ := valid_layer_facts hl
  have hdisj : blocks = 1 ∨ blocks = 2 ∨ blocks = 4 ∨ blocks = 8 ∨ blocks = 16 ∨ blocks = 32 ∨ blocks = 64 := by
    rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  exact layerRoot_even ⟨blocks, by omega⟩ ⟨b, by omega⟩ hdisj hb

private theorem layerRoot_odd_nat {halfLen blocks b : Nat} (hl : ValidLayer halfLen blocks)
    (hb : b < blocks) :
    layerRoot (2 * blocks) (2 * b + 1) = (q - zetaNat (blocks + b)) % q := by
  have ⟨_, _, _, _, _, _⟩ := valid_layer_facts hl
  have hdisj : blocks = 1 ∨ blocks = 2 ∨ blocks = 4 ∨ blocks = 8 ∨ blocks = 16 ∨ blocks = 32 ∨ blocks = 64 := by
    rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  exact layerRoot_odd ⟨blocks, by omega⟩ ⟨b, by omega⟩ hdisj hb

private theorem layerRoot_self_int {halfLen blocks b : Nat} (hl : ValidLayer halfLen blocks) :
    (layerRoot blocks b : Int) % 3329 = ((zetaNat (blocks + b) : Int) * zetaNat (blocks + b)) % 3329 := by
  have ⟨_, _, hb64, _, _, _⟩ := valid_layer_facts hl
  unfold layerRoot
  simp only [show blocks ≠ 128 by omega, ↓reduceIte]
  unfold q; rw [Int.natCast_emod, coe_3329, Int.natCast_mul, Int.emod_emod]

private def polyConvZ (f g : Vector Nat 256) (base L : Nat) (root : Int) (r : Nat) : Int :=
  (sumRangeZ L (fun i => if i ≤ r then (coeffN f (base + i) : Int) * coeffN g (base + r - i) else 0) +
   root * sumRangeZ L (fun i => if r < i then (coeffN f (base + i) : Int) * coeffN g (base + r + L - i) else 0)) % 3329

private def blockConvSpec (halfLen blocks : Nat) (f g : Vector Nat 256) : Vector Nat 256 :=
  Vector.ofFn fun idx =>
    let L := 2 * halfLen
    let b := idx.val / L
    let r := idx.val % L
    (polyConvZ f g (b * L) L (layerRoot blocks b : Int) r).toNat

private theorem getElem_blockConvSpec {halfLen blocks idx : Nat} (f g : Vector Nat 256) (hidx : idx < 256) :
    (blockConvSpec halfLen blocks f g)[idx] =
      (polyConvZ f g (idx / (2 * halfLen) * (2 * halfLen)) (2 * halfLen)
        (layerRoot blocks (idx / (2 * halfLen)) : Int) (idx % (2 * halfLen))).toNat := by
  unfold blockConvSpec; rw [Vector.getElem_ofFn]

private theorem polyConvZ_toNat_int (f g : Vector Nat 256) (base L : Nat) (root : Int) (r : Nat) :
    ((polyConvZ f g base L root r).toNat : Int) = polyConvZ f g base L root r := by
  unfold polyConvZ; exact Int.toNat_of_nonneg (by omega)

private theorem sub_eq_add_3328_mod (P N : Int) : (P - N) % 3329 = (P + 3328 * N) % 3329 := by
  rw [show P - N = P + 3328 * N + 3329 * (-N) by omega, Int.add_mul_emod_self_left]

private theorem negacyclicConv_eq_blockConv (f g : Vector Nat 256) :
    negacyclicConv f g = blockConvSpec 128 1 f g := by
  apply Vector.ext; intro idx hidx
  unfold negacyclicConv; rw [Vector.getElem_ofFn, getElem_blockConvSpec _ _ hidx]
  dsimp only [negacyclicAt, polyConvZ]
  rw [Nat.div_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.zero_mul]
  rw [foldl_range_ite_eq, foldl_range_ite_eq, layerRoot_1_0]
  unfold q
  have h256 : (2 * 128 : Nat) = 256 := rfl
  have h3328 : ((3329 - 1 : Nat) : Int) = 3328 := rfl
  rw [h256, h3328]
  have hf1 : (fun i => if i ≤ idx then ((coeffN f i * coeffN g (idx - i) : Nat) : Int) else 0) =
      (fun i => if i ≤ idx then (coeffN f (0 + i) : Int) * coeffN g (0 + idx - i) else 0) := by
    funext i; split
    · rw [Int.natCast_mul, Nat.zero_add, Nat.zero_add]
    · rfl
  have hf2 : (fun i => if idx < i then ((coeffN f i * coeffN g (idx + 256 - i) : Nat) : Int) else 0) =
      (fun i => if idx < i then (coeffN f (0 + i) : Int) * coeffN g (0 + idx + 256 - i) else 0) := by
    funext i; split
    · rw [Int.natCast_mul, Nat.zero_add, Nat.zero_add]
    · rfl
  rw [hf1, hf2]
  have hpos_nn := sumRangeZ_nonneg 256 (fun i => if i ≤ idx then (coeffN f (0 + i) : Int) * coeffN g (0 + idx - i) else 0)
    (fun i => by split; exact Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _); exact Int.le_refl 0)
  have hneg_nn := sumRangeZ_nonneg 256 (fun i => if idx < i then (coeffN f (0 + i) : Int) * coeffN g (0 + idx + 256 - i) else 0)
    (fun i => by split; exact Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _); exact Int.le_refl 0)
  rw [Int.toNat_of_nonneg hpos_nn, Int.toNat_of_nonneg hneg_nn]
  exact congrArg Int.toNat (sub_eq_add_3328_mod _ _)

private theorem blockConv_128_eq_mulNttsSpec (f g : Vector Nat 256) :
    blockConvSpec 1 128 f g = mulNttsSpec f g := by
  apply Vector.ext; intro idx hidx
  rw [getElem_blockConvSpec _ _ hidx]
  unfold mulNttsSpec; rw [Vector.getElem_ofFn]; dsimp only [basecaseMulSpec]
  rw [show layerRoot 128 (idx / 2) = gammaNat (idx / 2) from rfl]
  simp only [Nat.mul_one]
  have hd : idx / 2 * 2 + idx % 2 = idx := Nat.div_add_mod' idx 2
  have hmod : idx % 2 = 0 ∨ idx % 2 = 1 := by omega
  rcases hmod with hm | hm
  · have hif : (if (idx % 2 == 0) = true then
        (coeffN f (2 * (idx / 2)) * coeffN g (2 * (idx / 2)) +
          coeffN f (2 * (idx / 2) + 1) * coeffN g (2 * (idx / 2) + 1) * gammaNat (idx / 2)) % q
        else (coeffN f (2 * (idx / 2)) * coeffN g (2 * (idx / 2) + 1) +
          coeffN f (2 * (idx / 2) + 1) * coeffN g (2 * (idx / 2))) % q) =
        (coeffN f (2 * (idx / 2)) * coeffN g (2 * (idx / 2)) +
          coeffN f (2 * (idx / 2) + 1) * coeffN g (2 * (idx / 2) + 1) * gammaNat (idx / 2)) % q := by
      rw [hm]; rfl
    rw [hif, hm]
    unfold polyConvZ
    rw [sumRangeZ_succ, sumRangeZ_succ, sumRangeZ_zero, sumRangeZ_succ, sumRangeZ_succ, sumRangeZ_zero]
    simp only [Nat.mul_comm (idx / 2) 2, show (0 : Nat) ≤ 0 by omega, show ¬ 1 ≤ (0 : Nat) by omega,
      show ¬ (0 : Nat) < 0 by omega, show (0 : Nat) < 1 by omega, ↓reduceIte,
      Nat.add_zero, Nat.sub_zero, Int.zero_add, Int.add_zero,
      show 2 * (idx / 2) + 2 - 1 = 2 * (idx / 2) + 1 by omega]
    have hl : ((((coeffN f (2 * (idx / 2)) * coeffN g (2 * (idx / 2)) +
        coeffN f (2 * (idx / 2) + 1) * coeffN g (2 * (idx / 2) + 1) * gammaNat (idx / 2) : Nat) : Int)) % 3329) =
      (((coeffN f (2 * (idx / 2)) : Int) * coeffN g (2 * (idx / 2)) +
        (gammaNat (idx / 2) : Int) * ((coeffN f (2 * (idx / 2) + 1) : Int) * coeffN g (2 * (idx / 2) + 1))) % 3329) := by
      congr 1; simp only [Int.natCast_add, Int.natCast_mul]; ac_rfl
    have heq := congrArg Int.toNat hl
    unfold q
    rw [← coe_3329, ← Int.natCast_emod _ 3329, Int.toNat_natCast] at heq
    exact heq.symm
  · have hif : (if (idx % 2 == 0) = true then
        (coeffN f (2 * (idx / 2)) * coeffN g (2 * (idx / 2)) +
          coeffN f (2 * (idx / 2) + 1) * coeffN g (2 * (idx / 2) + 1) * gammaNat (idx / 2)) % q
        else (coeffN f (2 * (idx / 2)) * coeffN g (2 * (idx / 2) + 1) +
          coeffN f (2 * (idx / 2) + 1) * coeffN g (2 * (idx / 2))) % q) =
        (coeffN f (2 * (idx / 2)) * coeffN g (2 * (idx / 2) + 1) +
          coeffN f (2 * (idx / 2) + 1) * coeffN g (2 * (idx / 2))) % q := by
      rw [hm]; rfl
    rw [hif, hm]
    unfold polyConvZ
    rw [sumRangeZ_succ, sumRangeZ_succ, sumRangeZ_zero, sumRangeZ_succ, sumRangeZ_succ, sumRangeZ_zero]
    simp only [Nat.mul_comm (idx / 2) 2, show (0 : Nat) ≤ 1 by omega, show (1 : Nat) ≤ 1 by omega,
      show ¬ 1 < (0 : Nat) by omega, show ¬ 1 < (1 : Nat) by omega, ↓reduceIte,
      Nat.add_zero, Nat.add_sub_cancel, Nat.sub_zero, Int.zero_add, Int.add_zero, Int.mul_zero]
    have hl : ((((coeffN f (2 * (idx / 2)) * coeffN g (2 * (idx / 2) + 1) +
        coeffN f (2 * (idx / 2) + 1) * coeffN g (2 * (idx / 2)) : Nat) : Int)) % 3329) =
      (((coeffN f (2 * (idx / 2)) : Int) * coeffN g (2 * (idx / 2) + 1) +
        (coeffN f (2 * (idx / 2) + 1) : Int) * coeffN g (2 * (idx / 2))) % 3329) := by
      simp only [Int.natCast_add, Int.natCast_mul]
    have heq := congrArg Int.toNat hl
    unfold q
    rw [← coe_3329, ← Int.natCast_emod _ 3329, Int.toNat_natCast] at heq
    exact heq.symm

private theorem polyConvZ_split_lo (f g : Vector Nat 256) (base m r : Nat) (z : Int) (hr : r < m) :
    polyConvZ f g base (2 * m) (z * z) r =
      (sumRangeZ m (fun i => if i ≤ r then (coeffN f (base + i) : Int) * coeffN g (base + r - i) else 0) +
       z * z * (sumRangeZ m (fun i => if i ≤ r then (coeffN f (base + m + i) : Int) * coeffN g (base + m + r - i) else 0) +
         sumRangeZ m (fun i => if r < i then
           (coeffN f (base + i) : Int) * coeffN g (base + m + r + m - i) +
           (coeffN f (base + m + i) : Int) * coeffN g (base + r + m - i) else 0))) % 3329 := by
  unfold polyConvZ
  rw [show 2 * m = m + m by omega, sumRangeZ_split_add, sumRangeZ_split_add]
  congr 1
  have h1 : sumRangeZ m (fun i => if m + i ≤ r then (coeffN f (base + (m + i)) : Int) * coeffN g (base + r - (m + i)) else 0) = 0 :=
    (sumRangeZ_congr (fun i _ => by simp only [show ¬ m + i ≤ r by omega, ↓reduceIte])).trans (sumRangeZ_const_zero m)
  have h2 : sumRangeZ m (fun i => if r < i then (coeffN f (base + i) : Int) * coeffN g (base + r + (m + m) - i) else 0) =
      sumRangeZ m (fun i => if r < i then (coeffN f (base + i) : Int) * coeffN g (base + m + r + m - i) else 0) := by
    apply sumRangeZ_congr; intro i _; split
    · congr 1; rw [show base + r + (m + m) - i = base + m + r + m - i by omega]
    · rfl
  have h3 : sumRangeZ m (fun i => if r < m + i then (coeffN f (base + (m + i)) : Int) * coeffN g (base + r + (m + m) - (m + i)) else 0) =
      sumRangeZ m (fun i => if i ≤ r then (coeffN f (base + m + i) : Int) * coeffN g (base + m + r - i) else 0) +
      sumRangeZ m (fun i => if r < i then (coeffN f (base + m + i) : Int) * coeffN g (base + r + m - i) else 0) := by
    rw [← sumRangeZ_add]; apply sumRangeZ_congr; intro i _
    simp only [show r < m + i by omega, ↓reduceIte]
    by_cases hir : i ≤ r
    · simp only [hir, show ¬ r < i by omega, ↓reduceIte, Int.add_zero,
        show base + (m + i) = base + m + i by omega,
        show base + r + (m + m) - (m + i) = base + m + r - i by omega]
    · simp only [hir, show r < i by omega, ↓reduceIte, Int.zero_add,
        show base + (m + i) = base + m + i by omega,
        show base + r + (m + m) - (m + i) = base + r + m - i by omega]
  have hcomb : sumRangeZ m (fun i =>
      (if r < i then (coeffN f (base + i) : Int) * coeffN g (base + m + r + m - i) else 0) +
      (if r < i then (coeffN f (base + m + i) : Int) * coeffN g (base + r + m - i) else 0)) =
      sumRangeZ m (fun i => if r < i then
        (coeffN f (base + i) : Int) * coeffN g (base + m + r + m - i) +
        (coeffN f (base + m + i) : Int) * coeffN g (base + r + m - i) else 0) := by
    apply sumRangeZ_congr; intro i _; split <;> omega
  rw [h1, h2, h3, Int.add_zero, Int.add_left_comm, ← sumRangeZ_add, hcomb,
    Int.add_comm (sumRangeZ m fun i => if i ≤ r then _ else 0)]

private theorem polyConvZ_split_hi (f g : Vector Nat 256) (base m r : Nat) (z : Int) (hr : r < m) :
    polyConvZ f g base (2 * m) (z * z) (r + m) =
      (sumRangeZ m (fun i => if i ≤ r then
         (coeffN f (base + i) : Int) * coeffN g (base + m + r - i) +
         (coeffN f (base + m + i) : Int) * coeffN g (base + r - i) else 0) +
       sumRangeZ m (fun i => if r < i then (coeffN f (base + i) : Int) * coeffN g (base + r + m - i) else 0) +
       z * z * sumRangeZ m (fun i => if r < i then (coeffN f (base + m + i) : Int) * coeffN g (base + m + r + m - i) else 0)) % 3329 := by
  unfold polyConvZ
  rw [show 2 * m = m + m by omega, sumRangeZ_split_add, sumRangeZ_split_add]
  congr 1
  have h1 : sumRangeZ m (fun i => if i ≤ r + m then (coeffN f (base + i) : Int) * coeffN g (base + (r + m) - i) else 0) =
      sumRangeZ m (fun i => if i ≤ r then (coeffN f (base + i) : Int) * coeffN g (base + m + r - i) else 0) +
      sumRangeZ m (fun i => if r < i then (coeffN f (base + i) : Int) * coeffN g (base + r + m - i) else 0) := by
    rw [← sumRangeZ_add]; apply sumRangeZ_congr; intro i hi
    simp only [show i ≤ r + m by omega, ↓reduceIte]
    by_cases hir : i ≤ r
    · simp only [hir, show ¬ r < i by omega, ↓reduceIte, Int.add_zero,
        show base + (r + m) - i = base + m + r - i by omega]
    · simp only [hir, show r < i by omega, ↓reduceIte, Int.zero_add,
        show base + (r + m) - i = base + r + m - i by omega]
  have h2 : sumRangeZ m (fun i => if m + i ≤ r + m then (coeffN f (base + (m + i)) : Int) * coeffN g (base + (r + m) - (m + i)) else 0) =
      sumRangeZ m (fun i => if i ≤ r then (coeffN f (base + m + i) : Int) * coeffN g (base + r - i) else 0) := by
    apply sumRangeZ_congr; intro i _
    by_cases hir : i ≤ r
    · simp only [show m + i ≤ r + m by omega, hir, ↓reduceIte,
        show base + (m + i) = base + m + i by omega, show base + (r + m) - (m + i) = base + r - i by omega]
    · simp only [show ¬ m + i ≤ r + m by omega, hir, ↓reduceIte]
  have h3 : sumRangeZ m (fun i => if r + m < i then (coeffN f (base + i) : Int) * coeffN g (base + (r + m) + (m + m) - i) else 0) = 0 :=
    (sumRangeZ_congr (fun i hi => by simp only [show ¬ r + m < i by omega, ↓reduceIte])).trans (sumRangeZ_const_zero m)
  have h4 : sumRangeZ m (fun i => if r + m < m + i then (coeffN f (base + (m + i)) : Int) * coeffN g (base + (r + m) + (m + m) - (m + i)) else 0) =
      sumRangeZ m (fun i => if r < i then (coeffN f (base + m + i) : Int) * coeffN g (base + m + r + m - i) else 0) := by
    apply sumRangeZ_congr; intro i _
    by_cases hir : r < i
    · simp only [show r + m < m + i by omega, hir, ↓reduceIte,
        show base + (m + i) = base + m + i by omega, show base + (r + m) + (m + m) - (m + i) = base + m + r + m - i by omega]
    · simp only [show ¬ r + m < m + i by omega, hir, ↓reduceIte]
  have hcomb : sumRangeZ m (fun i =>
      (if i ≤ r then (coeffN f (base + i) : Int) * coeffN g (base + m + r - i) else 0) +
      (if i ≤ r then (coeffN f (base + m + i) : Int) * coeffN g (base + r - i) else 0)) =
      sumRangeZ m (fun i => if i ≤ r then
        (coeffN f (base + i) : Int) * coeffN g (base + m + r - i) +
        (coeffN f (base + m + i) : Int) * coeffN g (base + r - i) else 0) := by
    apply sumRangeZ_congr; intro i _; split <;> omega
  rw [h1, h2, h3, h4, Int.zero_add, Int.add_right_comm _ (sumRangeZ m fun i => if r < i then _ else _), ← sumRangeZ_add, hcomb]

private theorem polyConvZ_crt_alg (f g : Vector Nat 256) (base m r : Nat) (s z : Int)
    (hs : s * s = 1) :
    (sumRangeZ m (fun i => if i ≤ r then (coeffN f (base + i) : Int) * coeffN g (base + r - i) else 0) +
     z * z * (sumRangeZ m (fun i => if i ≤ r then (coeffN f (base + m + i) : Int) * coeffN g (base + m + r - i) else 0) +
       sumRangeZ m (fun i => if r < i then
         (coeffN f (base + i) : Int) * coeffN g (base + m + r + m - i) +
         (coeffN f (base + m + i) : Int) * coeffN g (base + r + m - i) else 0))) +
    (s * z) * (sumRangeZ m (fun i => if i ≤ r then
       (coeffN f (base + i) : Int) * coeffN g (base + m + r - i) +
       (coeffN f (base + m + i) : Int) * coeffN g (base + r - i) else 0) +
     sumRangeZ m (fun i => if r < i then (coeffN f (base + i) : Int) * coeffN g (base + r + m - i) else 0) +
     z * z * sumRangeZ m (fun i => if r < i then (coeffN f (base + m + i) : Int) * coeffN g (base + m + r + m - i) else 0)) =
    sumRangeZ m (fun i => if i ≤ r then
      ((coeffN f (base + i) : Int) + (s * z) * coeffN f (base + m + i)) *
      ((coeffN g (base + r - i) : Int) + (s * z) * coeffN g (base + m + r - i)) else 0) +
    (s * z) * sumRangeZ m (fun i => if r < i then
      ((coeffN f (base + i) : Int) + (s * z) * coeffN f (base + m + i)) *
      ((coeffN g (base + r + m - i) : Int) + (s * z) * coeffN g (base + m + r + m - i)) else 0) := by
  have hlin1 : sumRangeZ m (fun i => if i ≤ r then
      ((coeffN f (base + i) : Int) + (s * z) * coeffN f (base + m + i)) *
      ((coeffN g (base + r - i) : Int) + (s * z) * coeffN g (base + m + r - i)) else 0) =
      sumRangeZ m (fun i => if i ≤ r then (coeffN f (base + i) : Int) * coeffN g (base + r - i) else 0) +
      (s * z) * sumRangeZ m (fun i => if i ≤ r then
        (coeffN f (base + i) : Int) * coeffN g (base + m + r - i) +
        (coeffN f (base + m + i) : Int) * coeffN g (base + r - i) else 0) +
      (s * z) * (s * z) * sumRangeZ m (fun i => if i ≤ r then (coeffN f (base + m + i) : Int) * coeffN g (base + m + r - i) else 0) := by
    rw [← sumRangeZ_mul_left, ← sumRangeZ_mul_left, ← sumRangeZ_add, ← sumRangeZ_add]
    apply sumRangeZ_congr; intro i _
    by_cases h : i ≤ r
    · simp only [h, ↓reduceIte, Int.add_mul, Int.mul_add]
      have ha1 : (coeffN f (base + i) : Int) * (s * z * coeffN g (base + m + r - i)) =
          s * z * ((coeffN f (base + i) : Int) * coeffN g (base + m + r - i)) := by ac_rfl
      have ha2 : s * z * (coeffN f (base + m + i) : Int) * coeffN g (base + r - i) =
          s * z * ((coeffN f (base + m + i) : Int) * coeffN g (base + r - i)) := by ac_rfl
      have ha3 : s * z * (coeffN f (base + m + i) : Int) * (s * z * coeffN g (base + m + r - i)) =
          s * z * (s * z) * ((coeffN f (base + m + i) : Int) * coeffN g (base + m + r - i)) := by ac_rfl
      rw [ha1, ha2, ha3]; ac_rfl
    · simp [h]
  have hlin2 : sumRangeZ m (fun i => if r < i then
      ((coeffN f (base + i) : Int) + (s * z) * coeffN f (base + m + i)) *
      ((coeffN g (base + r + m - i) : Int) + (s * z) * coeffN g (base + m + r + m - i)) else 0) =
      sumRangeZ m (fun i => if r < i then (coeffN f (base + i) : Int) * coeffN g (base + r + m - i) else 0) +
      (s * z) * sumRangeZ m (fun i => if r < i then
        (coeffN f (base + i) : Int) * coeffN g (base + m + r + m - i) +
        (coeffN f (base + m + i) : Int) * coeffN g (base + r + m - i) else 0) +
      (s * z) * (s * z) * sumRangeZ m (fun i => if r < i then (coeffN f (base + m + i) : Int) * coeffN g (base + m + r + m - i) else 0) := by
    rw [← sumRangeZ_mul_left, ← sumRangeZ_mul_left, ← sumRangeZ_add, ← sumRangeZ_add]
    apply sumRangeZ_congr; intro i _
    by_cases h : r < i
    · simp only [h, ↓reduceIte, Int.add_mul, Int.mul_add]
      have ha1 : (coeffN f (base + i) : Int) * (s * z * coeffN g (base + m + r + m - i)) =
          s * z * ((coeffN f (base + i) : Int) * coeffN g (base + m + r + m - i)) := by ac_rfl
      have ha2 : s * z * (coeffN f (base + m + i) : Int) * coeffN g (base + r + m - i) =
          s * z * ((coeffN f (base + m + i) : Int) * coeffN g (base + r + m - i)) := by ac_rfl
      have ha3 : s * z * (coeffN f (base + m + i) : Int) * (s * z * coeffN g (base + m + r + m - i)) =
          s * z * (s * z) * ((coeffN f (base + m + i) : Int) * coeffN g (base + m + r + m - i)) := by ac_rfl
      rw [ha1, ha2, ha3]; ac_rfl
    · simp [h]
  have hsq : (s * z) * (s * z) = z * z := by
    rw [show (s * z) * (s * z) = (s * s) * (z * z) by ac_rfl, hs, Int.one_mul]
  rw [hlin1, hlin2, hsq]
  repeat rw [Int.mul_add]
  rw [← Int.mul_assoc (s * z) (s * z), hsq, ← Int.mul_assoc (s * z) (z * z),
    show (s * z) * (z * z) = z * z * (s * z) by ac_rfl]
  omega

private theorem fwdLayerSpec_coeffN_even {halfLen blocks b i : Nat} (v : Vector Nat 256)
    (hl : ValidLayer halfLen blocks) (hb : b < blocks) (hi : i < halfLen) :
    (coeffN (fwdLayerSpec halfLen blocks v) (b * (2 * halfLen) + i) : Int) % 3329 =
      ((coeffN v (b * (2 * halfLen) + i) : Int) +
        (zetaNat (blocks + b) : Int) * coeffN v (b * (2 * halfLen) + halfLen + i)) % 3329 := by
  have ⟨hprod, _, _, h2, _, _⟩ := valid_layer_facts hl
  have hlt : b * (2 * halfLen) + i < 256 := by
    have hbd : (b + 1) * (2 * halfLen) ≤ blocks * (2 * halfLen) := Nat.mul_le_mul_right _ hb
    rw [Nat.add_mul, Nat.one_mul] at hbd; rw [Nat.mul_comm blocks] at hbd; omega
  rw [coeffN_lt _ hlt, getElem_fwdLayerSpec _ hlt]
  have hdiv : (b * (2 * halfLen) + i) / (2 * halfLen) = b := by
    rw [Nat.mul_comm b, Nat.mul_add_div h2, Nat.div_eq_of_lt (by omega), Nat.add_zero]
  have hmod : (b * (2 * halfLen) + i) % (2 * halfLen) = i := by
    rw [Nat.mul_comm b, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  rw [hdiv, hmod]; simp only [hi, ↓reduceIte]
  rw [show b * (2 * halfLen) + i + halfLen = b * (2 * halfLen) + halfLen + i by omega]
  unfold q; rw [Int.natCast_emod, coe_3329, Int.natCast_add, Int.natCast_mul, Int.emod_emod]

private theorem fwdLayerSpec_coeffN_odd {halfLen blocks b i : Nat} (v : Vector Nat 256)
    (hl : ValidLayer halfLen blocks) (hb : b < blocks) (hi : i < halfLen) :
    (coeffN (fwdLayerSpec halfLen blocks v) (b * (2 * halfLen) + halfLen + i) : Int) % 3329 =
      ((coeffN v (b * (2 * halfLen) + i) : Int) +
        ((-1 : Int) * zetaNat (blocks + b)) * coeffN v (b * (2 * halfLen) + halfLen + i)) % 3329 := by
  have ⟨hprod, _, _, h2, _, _⟩ := valid_layer_facts hl
  have hlt : b * (2 * halfLen) + halfLen + i < 256 := by
    have hbd : (b + 1) * (2 * halfLen) ≤ blocks * (2 * halfLen) := Nat.mul_le_mul_right _ hb
    rw [Nat.add_mul, Nat.one_mul] at hbd; rw [Nat.mul_comm blocks] at hbd; omega
  rw [coeffN_lt _ hlt, getElem_fwdLayerSpec _ hlt]
  have hrew : b * (2 * halfLen) + halfLen + i = (2 * halfLen) * b + (halfLen + i) := by
    rw [Nat.mul_comm b]; omega
  have hdiv : (b * (2 * halfLen) + halfLen + i) / (2 * halfLen) = b := by
    rw [hrew, Nat.mul_add_div h2, Nat.div_eq_of_lt (by omega), Nat.add_zero]
  have hmod : (b * (2 * halfLen) + halfLen + i) % (2 * halfLen) = halfLen + i := by
    rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  rw [hdiv, hmod]; simp only [show ¬ halfLen + i < halfLen by omega, ↓reduceIte]
  rw [show b * (2 * halfLen) + halfLen + i - halfLen = b * (2 * halfLen) + i by omega]
  unfold q
  have hsub := int_sub_mod_3329_mod (coeffN v (b * (2 * halfLen) + i))
    (zetaNat (blocks + b) * coeffN v (b * (2 * halfLen) + halfLen + i))
  rw [Int.natCast_mul] at hsub
  refine hsub.trans (congrArg (· % 3329) ?_)
  rw [Int.mul_assoc, Int.neg_mul, Int.one_mul]
  omega

private theorem polyConvZ_step_mod (f g : Vector Nat 256) (base m r : Nat) (s z : Int)
    (hs : s * s = 1) (hr : r < m) :
    (polyConvZ f g base (2 * m) (z * z) r + (s * z) * polyConvZ f g base (2 * m) (z * z) (r + m)) % 3329 =
      (sumRangeZ m (fun i => if i ≤ r then
         ((coeffN f (base + i) : Int) + (s * z) * coeffN f (base + m + i)) *
         ((coeffN g (base + r - i) : Int) + (s * z) * coeffN g (base + m + r - i)) else 0) +
       (s * z) * sumRangeZ m (fun i => if r < i then
         ((coeffN f (base + i) : Int) + (s * z) * coeffN f (base + m + i)) *
         ((coeffN g (base + r + m - i) : Int) + (s * z) * coeffN g (base + m + r + m - i)) else 0)) % 3329 := by
  rw [polyConvZ_split_lo f g base m r z hr, polyConvZ_split_hi f g base m r z hr]
  rw [Int.add_emod, Int.mul_emod (s * z), Int.emod_emod, Int.emod_emod, ← Int.mul_emod, ← Int.add_emod]
  exact congrArg (· % 3329) (polyConvZ_crt_alg f g base m r s z hs)

private theorem fwdLayerSpec_blockConvSpec {halfLen blocks : Nat} (f g : Vector Nat 256)
    (hl : ValidLayer halfLen blocks) :
    fwdLayerSpec halfLen blocks (blockConvSpec halfLen blocks f g) =
      blockConvSpec (halfLen / 2) (2 * blocks) (fwdLayerSpec halfLen blocks f) (fwdLayerSpec halfLen blocks g) := by
  have ⟨hprod, _, _, h2, hm0, hhalf⟩ := valid_layer_facts hl
  apply Vector.ext; intro idx hidx
  have hlt : idx < blocks * (2 * halfLen) := by rw [Nat.mul_comm, hprod]; exact hidx
  have hb : idx / (2 * halfLen) < blocks := (Nat.div_lt_iff_lt_mul h2).mpr hlt
  have hm := Nat.mod_lt idx h2
  have hd : idx / (2 * halfLen) * (2 * halfLen) + idx % (2 * halfLen) = idx := Nat.div_add_mod' idx (2 * halfLen)
  rw [getElem_fwdLayerSpec _ hidx, getElem_blockConvSpec _ _ hidx, hhalf]
  have hroot_sq : (layerRoot blocks (idx / (2 * halfLen)) : Int) % 3329 =
      ((zetaNat (blocks + idx / (2 * halfLen)) : Int) * zetaNat (blocks + idx / (2 * halfLen))) % 3329 :=
    layerRoot_self_int hl
  have hconv_sq : ∀ r, polyConvZ f g (idx / (2 * halfLen) * (2 * halfLen)) (2 * halfLen)
        (layerRoot blocks (idx / (2 * halfLen)) : Int) r =
      polyConvZ f g (idx / (2 * halfLen) * (2 * halfLen)) (2 * halfLen)
        ((zetaNat (blocks + idx / (2 * halfLen)) : Int) * zetaNat (blocks + idx / (2 * halfLen))) r := by
    intro r; unfold polyConvZ
    exact mod_add_congr rfl (mod_mul_congr hroot_sq rfl)
  split <;> rename_i hpos
  · have hlt2 := layer_idx_lt hl hidx hpos
    rw [coeffN_lt _ hidx, coeffN_lt _ hlt2, getElem_blockConvSpec _ _ hidx, getElem_blockConvSpec _ _ hlt2]
    rw [layer_div_add h2 hpos, layer_mod_add h2 hpos]
    have hbase : (2 * (idx / (2 * halfLen))) * halfLen = idx / (2 * halfLen) * (2 * halfLen) := by
      rw [Nat.mul_comm 2, Nat.mul_assoc _ 2 halfLen]
    have hidx_rew : halfLen * (2 * (idx / (2 * halfLen))) + idx % (2 * halfLen) = idx := by
      rw [Nat.mul_comm halfLen, hbase]; exact hd
    have hdiv_hl : idx / halfLen = 2 * (idx / (2 * halfLen)) := by
      calc idx / halfLen
          = (halfLen * (2 * (idx / (2 * halfLen))) + idx % (2 * halfLen)) / halfLen := by rw [hidx_rew]
        _ = 2 * (idx / (2 * halfLen)) + (idx % (2 * halfLen)) / halfLen := Nat.mul_add_div hm0 _ _
        _ = 2 * (idx / (2 * halfLen)) := by rw [Nat.div_eq_of_lt hpos, Nat.add_zero]
    have hmod_hl : idx % halfLen = idx % (2 * halfLen) := by
      calc idx % halfLen
          = (halfLen * (2 * (idx / (2 * halfLen))) + idx % (2 * halfLen)) % halfLen := by rw [hidx_rew]
        _ = (idx % (2 * halfLen)) % halfLen := Nat.mul_add_mod _ _ _
        _ = idx % (2 * halfLen) := Nat.mod_eq_of_lt hpos
    rw [hdiv_hl, hmod_hl, hbase, layerRoot_even_nat hl hb]
    suffices hint :
        ((((polyConvZ f g (idx / (2 * halfLen) * (2 * halfLen)) (2 * halfLen)
              (layerRoot blocks (idx / (2 * halfLen)) : Int) (idx % (2 * halfLen))).toNat +
            zetaNat (blocks + idx / (2 * halfLen)) *
              (polyConvZ f g (idx / (2 * halfLen) * (2 * halfLen)) (2 * halfLen)
                (layerRoot blocks (idx / (2 * halfLen)) : Int) (idx % (2 * halfLen) + halfLen)).toNat) % q : Nat) : Int) =
        ((polyConvZ (fwdLayerSpec halfLen blocks f) (fwdLayerSpec halfLen blocks g)
            (idx / (2 * halfLen) * (2 * halfLen)) halfLen
            (zetaNat (blocks + idx / (2 * halfLen)) : Int) (idx % (2 * halfLen))).toNat : Int) from
      Int.ofNat.inj hint
    rw [polyConvZ_toNat_int]
    unfold q; rw [Int.natCast_emod, coe_3329, Int.natCast_add, Int.natCast_mul]
    rw [polyConvZ_toNat_int, polyConvZ_toNat_int, hconv_sq (idx % (2 * halfLen)), hconv_sq (idx % (2 * halfLen) + halfLen)]
    have hstep := polyConvZ_step_mod f g (idx / (2 * halfLen) * (2 * halfLen)) halfLen
      (idx % (2 * halfLen)) 1 (zetaNat (blocks + idx / (2 * halfLen)) : Int) rfl hpos
    rw [Int.one_mul] at hstep
    refine hstep.trans ?_
    unfold polyConvZ
    apply mod_add_congr
    · apply sumRangeZ_congr_mod; intro i hi
      by_cases hir : i ≤ idx % (2 * halfLen)
      · simp only [hir, ↓reduceIte]
        have hf := (fwdLayerSpec_coeffN_even f hl hb hi).symm
        have hg := (fwdLayerSpec_coeffN_even g hl hb (show idx % (2 * halfLen) - i < halfLen by omega)).symm
        rw [show idx / (2 * halfLen) * (2 * halfLen) + (idx % (2 * halfLen) - i) =
            idx / (2 * halfLen) * (2 * halfLen) + idx % (2 * halfLen) - i by omega,
          show idx / (2 * halfLen) * (2 * halfLen) + halfLen + (idx % (2 * halfLen) - i) =
            idx / (2 * halfLen) * (2 * halfLen) + halfLen + idx % (2 * halfLen) - i by omega] at hg
        exact mod_mul_congr hf hg
      · simp [hir]
    · apply mod_mul_congr rfl
      apply sumRangeZ_congr_mod; intro i hi
      by_cases hir : idx % (2 * halfLen) < i
      · simp only [hir, ↓reduceIte]
        have hf := (fwdLayerSpec_coeffN_even f hl hb hi).symm
        have hg := (fwdLayerSpec_coeffN_even g hl hb (show idx % (2 * halfLen) + halfLen - i < halfLen by omega)).symm
        rw [show idx / (2 * halfLen) * (2 * halfLen) + (idx % (2 * halfLen) + halfLen - i) =
            idx / (2 * halfLen) * (2 * halfLen) + idx % (2 * halfLen) + halfLen - i by omega,
          show idx / (2 * halfLen) * (2 * halfLen) + halfLen + (idx % (2 * halfLen) + halfLen - i) =
            idx / (2 * halfLen) * (2 * halfLen) + halfLen + idx % (2 * halfLen) + halfLen - i by omega] at hg
        exact mod_mul_congr hf hg
      · simp [hir]
  · have hge : halfLen ≤ idx := by omega
    have hsublt : idx - halfLen < 256 := by omega
    rw [coeffN_lt _ hidx, coeffN_lt _ hsublt, getElem_blockConvSpec _ _ hidx, getElem_blockConvSpec _ _ hsublt]
    rw [layer_div_sub h2 hpos, layer_mod_sub h2 hpos]
    have hr : idx % (2 * halfLen) - halfLen < halfLen := by omega
    have hbase : (2 * (idx / (2 * halfLen)) + 1) * halfLen = idx / (2 * halfLen) * (2 * halfLen) + halfLen := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm 2, Nat.mul_assoc _ 2 halfLen]
    have hidx_rew : halfLen * (2 * (idx / (2 * halfLen)) + 1) + (idx % (2 * halfLen) - halfLen) = idx := by
      rw [Nat.mul_comm halfLen, hbase]; omega
    have hdiv_hl : idx / halfLen = 2 * (idx / (2 * halfLen)) + 1 := by
      calc idx / halfLen
          = (halfLen * (2 * (idx / (2 * halfLen)) + 1) + (idx % (2 * halfLen) - halfLen)) / halfLen := by rw [hidx_rew]
        _ = (2 * (idx / (2 * halfLen)) + 1) + (idx % (2 * halfLen) - halfLen) / halfLen := Nat.mul_add_div hm0 _ _
        _ = 2 * (idx / (2 * halfLen)) + 1 := by rw [Nat.div_eq_of_lt hr, Nat.add_zero]
    have hmod_hl : idx % halfLen = idx % (2 * halfLen) - halfLen := by
      calc idx % halfLen
          = (halfLen * (2 * (idx / (2 * halfLen)) + 1) + (idx % (2 * halfLen) - halfLen)) % halfLen := by rw [hidx_rew]
        _ = (idx % (2 * halfLen) - halfLen) % halfLen := Nat.mul_add_mod _ _ _
        _ = idx % (2 * halfLen) - halfLen := Nat.mod_eq_of_lt hr
    rw [hdiv_hl, hmod_hl, hbase, layerRoot_odd_nat hl hb]
    suffices hint :
        ((((polyConvZ f g (idx / (2 * halfLen) * (2 * halfLen)) (2 * halfLen)
              (layerRoot blocks (idx / (2 * halfLen)) : Int) (idx % (2 * halfLen) - halfLen)).toNat + q -
            zetaNat (blocks + idx / (2 * halfLen)) *
              (polyConvZ f g (idx / (2 * halfLen) * (2 * halfLen)) (2 * halfLen)
                (layerRoot blocks (idx / (2 * halfLen)) : Int) (idx % (2 * halfLen))).toNat % q) % q : Nat) : Int) =
        ((polyConvZ (fwdLayerSpec halfLen blocks f) (fwdLayerSpec halfLen blocks g)
            (idx / (2 * halfLen) * (2 * halfLen) + halfLen) halfLen
            ((q - zetaNat (blocks + idx / (2 * halfLen))) % q : Nat) (idx % (2 * halfLen) - halfLen)).toNat : Int) from
      Int.ofNat.inj hint
    rw [polyConvZ_toNat_int]
    have hroot_neg : (((q - zetaNat (blocks + idx / (2 * halfLen))) % q : Nat) : Int) % 3329 =
        (-(zetaNat (blocks + idx / (2 * halfLen)) : Int)) % 3329 := by
      have hzlt : zetaNat (blocks + idx / (2 * halfLen)) < 3329 := zetaNat_lt _
      unfold q; rw [Int.natCast_emod, coe_3329, Int.emod_emod]
      have hcast : ((3329 - zetaNat (blocks + idx / (2 * halfLen)) : Nat) : Int) =
          3329 - (zetaNat (blocks + idx / (2 * halfLen)) : Int) := by omega
      rw [hcast]; exact mod_eq_of_mul_3329 1 (by omega)
    have hrhs_root : polyConvZ (fwdLayerSpec halfLen blocks f) (fwdLayerSpec halfLen blocks g)
        (idx / (2 * halfLen) * (2 * halfLen) + halfLen) halfLen
        (((q - zetaNat (blocks + idx / (2 * halfLen))) % q : Nat) : Int) (idx % (2 * halfLen) - halfLen) =
        polyConvZ (fwdLayerSpec halfLen blocks f) (fwdLayerSpec halfLen blocks g)
          (idx / (2 * halfLen) * (2 * halfLen) + halfLen) halfLen
          (-(zetaNat (blocks + idx / (2 * halfLen)) : Int)) (idx % (2 * halfLen) - halfLen) := by
      unfold polyConvZ; exact mod_add_congr rfl (mod_mul_congr hroot_neg rfl)
    rw [hrhs_root]
    have hpos_add : idx % (2 * halfLen) = (idx % (2 * halfLen) - halfLen) + halfLen := by omega
    have hsub_cast :
        ((((polyConvZ f g (idx / (2 * halfLen) * (2 * halfLen)) (2 * halfLen)
              (layerRoot blocks (idx / (2 * halfLen)) : Int) (idx % (2 * halfLen) - halfLen)).toNat + q -
            zetaNat (blocks + idx / (2 * halfLen)) *
              (polyConvZ f g (idx / (2 * halfLen) * (2 * halfLen)) (2 * halfLen)
                (layerRoot blocks (idx / (2 * halfLen)) : Int) (idx % (2 * halfLen))).toNat % q) % q : Nat) : Int) =
        ((polyConvZ f g (idx / (2 * halfLen) * (2 * halfLen)) (2 * halfLen)
            (layerRoot blocks (idx / (2 * halfLen)) : Int) (idx % (2 * halfLen) - halfLen) +
          ((-1 : Int) * (zetaNat (blocks + idx / (2 * halfLen)) : Int)) *
            polyConvZ f g (idx / (2 * halfLen) * (2 * halfLen)) (2 * halfLen)
              (layerRoot blocks (idx / (2 * halfLen)) : Int) ((idx % (2 * halfLen) - halfLen) + halfLen)) % 3329) := by
      unfold q; rw [Int.natCast_emod, coe_3329]
      have hlhs := int_sub_mod_3329
        (polyConvZ f g (idx / (2 * halfLen) * (2 * halfLen)) (2 * halfLen)
          (layerRoot blocks (idx / (2 * halfLen)) : Int) (idx % (2 * halfLen) - halfLen)).toNat
        (zetaNat (blocks + idx / (2 * halfLen)) *
          (polyConvZ f g (idx / (2 * halfLen) * (2 * halfLen)) (2 * halfLen)
            (layerRoot blocks (idx / (2 * halfLen)) : Int) (idx % (2 * halfLen))).toNat)
      rw [polyConvZ_toNat_int, Int.natCast_mul, polyConvZ_toNat_int] at hlhs
      refine hlhs.trans (congrArg (· % 3329) ?_)
      rw [← hpos_add, Int.mul_assoc, Int.neg_mul, Int.one_mul]; omega
    rw [hsub_cast, hconv_sq (idx % (2 * halfLen) - halfLen), hconv_sq ((idx % (2 * halfLen) - halfLen) + halfLen)]
    have hstep := polyConvZ_step_mod f g (idx / (2 * halfLen) * (2 * halfLen)) halfLen
      (idx % (2 * halfLen) - halfLen) (-1) (zetaNat (blocks + idx / (2 * halfLen)) : Int) rfl hr
    refine hstep.trans ?_
    unfold polyConvZ
    rw [show ((-1 : Int) * (zetaNat (blocks + idx / (2 * halfLen)) : Int)) =
        -(zetaNat (blocks + idx / (2 * halfLen)) : Int) by omega]
    apply mod_add_congr
    · apply sumRangeZ_congr_mod; intro i hi
      by_cases hir : i ≤ idx % (2 * halfLen) - halfLen
      · simp only [hir, ↓reduceIte]
        have hf := (fwdLayerSpec_coeffN_odd f hl hb hi).symm
        have hg := (fwdLayerSpec_coeffN_odd g hl hb (show idx % (2 * halfLen) - halfLen - i < halfLen by omega)).symm
        rw [show idx / (2 * halfLen) * (2 * halfLen) + (idx % (2 * halfLen) - halfLen - i) =
            idx / (2 * halfLen) * (2 * halfLen) + (idx % (2 * halfLen) - halfLen) - i by omega,
          show idx / (2 * halfLen) * (2 * halfLen) + halfLen + (idx % (2 * halfLen) - halfLen - i) =
            idx / (2 * halfLen) * (2 * halfLen) + halfLen + (idx % (2 * halfLen) - halfLen) - i by omega,
          show ((-1 : Int) * (zetaNat (blocks + idx / (2 * halfLen)) : Int)) =
            -(zetaNat (blocks + idx / (2 * halfLen)) : Int) by omega] at hg
        rw [show ((-1 : Int) * (zetaNat (blocks + idx / (2 * halfLen)) : Int)) =
            -(zetaNat (blocks + idx / (2 * halfLen)) : Int) by omega] at hf
        exact mod_mul_congr hf hg
      · simp [hir]
    · apply mod_mul_congr rfl
      apply sumRangeZ_congr_mod; intro i hi
      by_cases hir : idx % (2 * halfLen) - halfLen < i
      · simp only [hir, ↓reduceIte]
        have hf := (fwdLayerSpec_coeffN_odd f hl hb hi).symm
        have hg := (fwdLayerSpec_coeffN_odd g hl hb (show idx % (2 * halfLen) - halfLen + halfLen - i < halfLen by omega)).symm
        rw [show idx / (2 * halfLen) * (2 * halfLen) + (idx % (2 * halfLen) - halfLen + halfLen - i) =
            idx / (2 * halfLen) * (2 * halfLen) + (idx % (2 * halfLen) - halfLen) + halfLen - i by omega,
          show idx / (2 * halfLen) * (2 * halfLen) + halfLen + (idx % (2 * halfLen) - halfLen + halfLen - i) =
            idx / (2 * halfLen) * (2 * halfLen) + halfLen + (idx % (2 * halfLen) - halfLen) + halfLen - i by omega,
          show ((-1 : Int) * (zetaNat (blocks + idx / (2 * halfLen)) : Int)) =
            -(zetaNat (blocks + idx / (2 * halfLen)) : Int) by omega] at hg
        rw [show ((-1 : Int) * (zetaNat (blocks + idx / (2 * halfLen)) : Int)) =
            -(zetaNat (blocks + idx / (2 * halfLen)) : Int) by omega] at hf
        exact mod_mul_congr hf hg
      · simp [hir]

-- Convolution theorem: forward NTT maps negacyclic product mod X^256 + 1 to basecase multiplication.
public theorem nttSpec_negacyclicConv (f g : Vector Nat 256) :
    nttSpec (negacyclicConv f g) = mulNttsSpec (nttSpec f) (nttSpec g) := by
  unfold nttSpec
  rw [negacyclicConv_eq_blockConv]
  rw [fwdLayerSpec_blockConvSpec f g (by decide)]
  rw [fwdLayerSpec_blockConvSpec _ _ (by decide)]
  rw [fwdLayerSpec_blockConvSpec _ _ (by decide)]
  rw [fwdLayerSpec_blockConvSpec _ _ (by decide)]
  rw [fwdLayerSpec_blockConvSpec _ _ (by decide)]
  rw [fwdLayerSpec_blockConvSpec _ _ (by decide)]
  rw [fwdLayerSpec_blockConvSpec _ _ (by decide)]
  exact blockConv_128_eq_mulNttsSpec _ _

private theorem negacyclicAt_lt_q (f g : Vector Nat 256) (r : Nat) :
    negacyclicAt f g r < q := by
  unfold negacyclicAt q; dsimp only; omega

-- Inverse NTT of basecase NTT product recovers negacyclic convolution mod X^256 + 1.
public theorem invNttSpec_mulNttsSpec (f g : Vector Nat 256) :
    invNttSpec (mulNttsSpec (nttSpec f) (nttSpec g)) = negacyclicConv f g := by
  rw [← nttSpec_negacyclicConv f g, invNttSpec_nttSpec]
  apply Vector.ext; intro i hi
  unfold negacyclicConv
  rw [Vector.getElem_map, Vector.getElem_ofFn]
  exact Nat.mod_eq_of_lt (negacyclicAt_lt_q f g i)

end Millipede.Lib.Crypto.MlKem

mp unit

module

public import Millipede.Meta

/-!
# Constant-time FIPS 204 ML-DSA primitives and verification

This module implements constant-time arithmetic modulo `q = 8380417`, 256-point forward and
inverse NTTs, coefficient rounding and hint operations (`Power2Round`, `Decompose`, `HighBits`,
`LowBits`, `MakeHint`, `UseHint`), variable-width bit packing and unpacking, a local Keccak and
SHAKE128/SHAKE256 sponge, and FIPS 204 ML-DSA verification for ML-DSA-44, ML-DSA-65 and ML-DSA-87.

Every Millipede function is checked with `set_option mp.constantTime true` and is generic over a
secrecy label `ℓ` where it operates on secret or public coefficients, so secrets never reach a
branch, an array index, a slice bound, or a variable-latency operation.

The proofs establish overflow freedom and constant-time label soundness for every exported function,
Montgomery and Barrett reduction correctness (`montgomeryReduce_correct`, `barrettReduce_correct`),
the `Power2Round` and `Decompose` bounds and constant-time formulas (`power2Round_correct`,
`decompose_correct`), hint recovery (`useHint_makeHint`), and the NTT round trip
(`invNttSpec_nttSpec`).
-/

set_option experimental.vcgen true
set_option mp.constantTime true
set_option mp.autoProve false

namespace Millipede.Lib.Crypto.MlDsa

open Millipede

/-! ## Constants and parameter sets -/

/-- The ML-DSA prime modulus `2^23 - 2^13 + 1`. -/
public abbrev q : UInt64 := 8380417

/-- The ML-DSA prime modulus as a natural number. -/
public abbrev qNat : Nat := 8380417

/-- Half of `q - 1`, the centered bound for representatives modulo `q`. -/
public abbrev qHalf : UInt64 := 4190208

/-- Negative modular inverse `(-q)⁻¹ mod 2^32`, used by unsigned Montgomery reduction. -/
public abbrev qPrime : UInt64 := 4236238847

/-- Barrett multiplier `⌊2^64 / q⌋` for 64-bit unsigned reduction. -/
public abbrev barrettMu : UInt64 := 2201172575745

/-- Montgomery constant `2^32 mod q`. -/
public abbrev rModQ : UInt64 := 4193792

/-- Montgomery square `2^64 mod q`. -/
public abbrev r2ModQ : UInt64 := 2365951

/-- Inverse of `256` in Montgomery domain, `256⁻¹ * 2^32 mod q`. -/
public abbrev inv256Mont : UInt64 := 16382

/-- The primitive 512th root of unity modulo `q`. -/
public abbrev nttZeta : Nat := 1753

/-- Dropped bits `d = 13` in `Power2Round`. -/
public abbrev dropBits : Nat := 13

/-- Low-order rounding parameter `γ₂ = (q - 1) / 88` for ML-DSA-44. -/
public abbrev gamma2Low : UInt64 := 95232

/-- Low-order rounding parameter `γ₂ = (q - 1) / 32` for ML-DSA-65 and ML-DSA-87. -/
public abbrev gamma2High : UInt64 := 261888

/-- An ML-DSA parameter set descriptor. This is data. -/
public structure Params where
  /-- number of rows `k` in matrix `A` -/
  k : Nat
  /-- number of columns `l` in matrix `A` -/
  l : Nat
  /-- Hamming weight `τ` of the challenge polynomial `c` -/
  tau : Nat
  /-- byte length of the commitment hash `c̃` -/
  cTildeBytes : Nat
  /-- bit width `log₂(2γ₁)` of packed `z` coefficients -/
  zBits : Nat
  /-- parameter `γ₁ = 2^(zBits - 1)` -/
  gamma1 : Nat
  /-- low-order rounding bound `γ₂` -/
  gamma2 : Nat
  /-- secret coefficient bound `η` -/
  eta : Nat
  /-- challenge norm bound `β = τ * η` -/
  beta : Nat
  /-- maximum number of hint ones `ω` -/
  omega : Nat
  deriving DecidableEq, Repr

/-- FIPS 204 parameter set ML-DSA-44. -/
@[expose] public def params44 : Params :=
  { k := 4, l := 4, tau := 39, cTildeBytes := 32, zBits := 18, gamma1 := 131072,
    gamma2 := 95232, eta := 2, beta := 78, omega := 80 }

/-- FIPS 204 parameter set ML-DSA-65. -/
@[expose] public def params65 : Params :=
  { k := 6, l := 5, tau := 49, cTildeBytes := 48, zBits := 20, gamma1 := 524288,
    gamma2 := 261888, eta := 4, beta := 196, omega := 55 }

/-- FIPS 204 parameter set ML-DSA-87. -/
@[expose] public def params87 : Params :=
  { k := 8, l := 7, tau := 60, cTildeBytes := 64, zBits := 20, gamma1 := 524288,
    gamma2 := 261888, eta := 2, beta := 120, omega := 75 }

/-- High and centered low parts returned by `power2Round` and `decompose`. This is data. -/
public structure SplitCoeff where
  /-- high-order quotient or rounded value -/
  high : UInt64
  /-- centered low-order remainder -/
  low : Int64
  deriving Data

/-- Pure specification record for coefficient splitting. This is data. -/
public structure SplitSpec where
  /-- high-order natural number part -/
  high : Nat
  /-- centered low-order integer part -/
  low : Int
  deriving DecidableEq, Repr

/-! ## Pure mathematical specifications -/

/-- Centered remainder `r mod± alpha` in `(-alpha / 2, alpha / 2]` for positive even `alpha`. -/
@[expose] public def modSym (r alpha : Nat) : Int :=
  let m := r % alpha
  if 2 * m ≤ alpha then (m : Int) else (m : Int) - (alpha : Int)

/-- Conditional subtraction of `q` on a number below `2 * q`. -/
@[expose] public def condSubQSpec (r : Nat) : Nat :=
  if r < qNat then r else r - qNat

/-- Pure specification of unsigned Montgomery reduction modulo `q` with `R = 2^32`. -/
@[expose] public def montgomeryReduceSpec (a : Nat) : Nat :=
  let m := ((a % 2 ^ 32) * qPrime.toNat) % 2 ^ 32
  condSubQSpec ((a + m * qNat) / 2 ^ 32)

/-- Pure specification of Barrett reduction modulo `q` over 64-bit unsigned inputs. -/
@[expose] public def barrettReduceSpec (a : Nat) : Nat :=
  let t := (a * barrettMu.toNat) / 2 ^ 64
  condSubQSpec (a - t * qNat)

/-- Pure specification of FIPS 204 `Power2Round(r)`. -/
@[expose] public def power2RoundSpec (r : Nat) : SplitSpec :=
  let rMod := r % qNat
  let r0 := modSym rMod 8192
  ⟨((rMod : Int) - r0).toNat / 8192, r0⟩

/-- Pure specification of FIPS 204 `Decompose(r, γ₂)`. -/
@[expose] public def decomposeSpec (r gamma2 : Nat) : SplitSpec :=
  let rMod := r % qNat
  let twoG := 2 * gamma2
  let r0 := modSym rMod twoG
  if (rMod : Int) - r0 = (qNat : Int) - 1 then ⟨0, r0 - 1⟩
  else ⟨((rMod : Int) - r0).toNat / twoG, r0⟩

/-- High bits of `r` relative to `γ₂`. -/
@[expose] public def highBitsSpec (r gamma2 : Nat) : Nat :=
  (decomposeSpec r gamma2).high

/-- Low bits of `r` relative to `γ₂`. -/
@[expose] public def lowBitsSpec (r gamma2 : Nat) : Int :=
  (decomposeSpec r gamma2).low

/-- Pure specification of FIPS 204 `MakeHint(z, r, γ₂)`. -/
@[expose] public def makeHintSpec (z : Int) (r gamma2 : Nat) : Nat :=
  let r1 := highBitsSpec r gamma2
  let rz := (((r % qNat : Int) + z).emod qNat).toNat
  let v1 := highBitsSpec rz gamma2
  if r1 != v1 then 1 else 0

/-- Pure specification of FIPS 204 `UseHint(h, r, γ₂)`. -/
@[expose] public def useHintSpec (h r gamma2 : Nat) : Nat :=
  let m := (qNat - 1) / (2 * gamma2)
  let d := decomposeSpec r gamma2
  if h == 1 then
    if 0 < d.low then (d.high + 1) % m else (d.high + m - 1) % m
  else d.high

/-! ## Algebraic correctness theorems -/

/-- `q * qPrime + 1` is divisible by `2^32`, the key identity for Montgomery reduction. -/
public theorem q_mul_qPrime_mod : (qNat * qPrime.toNat + 1) % 2 ^ 32 = 0 := by decide

/-- `2^64 = barrettMu * q + r2ModQ` with remainder below `q`. -/
public theorem two_pow_64_barrett :
    2 ^ 64 = barrettMu.toNat * qNat + r2ModQ.toNat ∧ r2ModQ.toNat < qNat := by
  decide

/-- Montgomery reduction of `a < q * 2^32` returns a canonical value `< q` satisfying
`r * 2^32 ≡ a (mod q)`. -/
public theorem montgomeryReduce_correct (a : Nat) (ha : a < qNat * 2 ^ 32) :
    montgomeryReduceSpec a < qNat ∧ (montgomeryReduceSpec a * 2 ^ 32) % qNat = a % qNat := by
  unfold montgomeryReduceSpec condSubQSpec qNat at *
  dsimp only
  let m := ((a % 2 ^ 32) * qPrime.toNat) % 2 ^ 32
  have hmLt : m < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hdiv : (a + m * 8380417) % 2 ^ 32 = 0 := by
    have h0 : (qPrime.toNat * 8380417 + 1) % 2 ^ 32 = 0 := by
      unfold qPrime
      decide
    have hmEq : m * 8380417 % 2 ^ 32 = a * qPrime.toNat * 8380417 % 2 ^ 32 := by
      dsimp only [m]
      rw [Nat.mul_mod _ 8380417, Nat.mod_mod, Nat.mul_mod (a % 2 ^ 32), Nat.mod_mod,
        ← Nat.mul_mod a qPrime.toNat, ← Nat.mul_mod]
    rw [Nat.add_mod, hmEq, ← Nat.add_mod,
      show a + a * qPrime.toNat * 8380417 = a * (qPrime.toNat * 8380417 + 1) by
        rw [Nat.mul_add, Nat.mul_one, Nat.add_comm, Nat.mul_assoc],
      Nat.mul_mod, h0, Nat.mul_zero, Nat.zero_mod]
  have hrLt : (a + m * 8380417) / 2 ^ 32 < 2 * 8380417 := by
    have hsum : a + m * 8380417 < 2 * 8380417 * 2 ^ 32 := by
      have := Nat.add_lt_add_of_lt_of_le ha (Nat.mul_le_mul_right 8380417 (Nat.le_of_lt hmLt))
      omega
    exact Nat.div_lt_of_lt_mul (by omega)
  have hCong : ((a + m * 8380417) / 2 ^ 32 * 2 ^ 32) % 8380417 = a % 8380417 := by
    rw [show (a + m * 8380417) / 2 ^ 32 * 2 ^ 32 = a + m * 8380417 by omega,
      Nat.add_mul_mod_self_right]
  split
  · exact ⟨‹_›, hCong⟩
  · refine ⟨by omega, ?_⟩
    rw [← Nat.add_mul_mod_self_right _ (2 ^ 32) 8380417,
      show ((a + m * 8380417) / 2 ^ 32 - 8380417) * 2 ^ 32 + 2 ^ 32 * 8380417 =
        (a + m * 8380417) / 2 ^ 32 * 2 ^ 32 by
          rw [Nat.mul_comm (2 ^ 32), ← Nat.add_mul]
          omega,
      hCong]

/-- Barrett reduction of any 64-bit value `a < 2^64` produces `a % q`. -/
public theorem barrettReduce_correct (a : Nat) (ha : a < 2 ^ 64) :
    barrettReduceSpec a < qNat ∧ barrettReduceSpec a = a % qNat := by
  unfold barrettReduceSpec condSubQSpec qNat
  obtain ⟨h264, hr2⟩ := two_pow_64_barrett
  unfold qNat at h264 hr2
  let mu := barrettMu.toNat
  let t := (a * mu) / 2 ^ 64
  have htEq : a * mu = t * 2 ^ 64 + (a * mu) % 2 ^ 64 := by
    have := (Nat.div_add_mod (a * mu) (2 ^ 64)).symm
    rwa [Nat.mul_comm (2 ^ 64)] at this
  have hProdLe : t * 8380417 ≤ a := by
    have hmuEq : 2 ^ 64 - r2ModQ.toNat = mu * 8380417 := by
      dsimp only [mu]
      omega
    have hmul : a * (2 ^ 64 - r2ModQ.toNat) = a * mu * 8380417 := by
      rw [hmuEq, Nat.mul_assoc]
    have h1 : t * 8380417 * 2 ^ 64 ≤ a * 2 ^ 64 := by
      calc t * 8380417 * 2 ^ 64 = t * 2 ^ 64 * 8380417 := Nat.mul_right_comm t 8380417 (2 ^ 64)
        _ ≤ a * mu * 8380417 := Nat.mul_le_mul_right _ (by
          dsimp only [t]
          exact Nat.mul_le_of_le_div _ _ _ (Nat.le_refl _))
        _ = a * (2 ^ 64 - r2ModQ.toNat) := hmul.symm
        _ ≤ a * 2 ^ 64 := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    exact Nat.le_of_mul_le_mul_right h1 (by decide)
  have hDiffLt : a - t * 8380417 < 2 * 8380417 := by
    have h1 : (a - t * 8380417) * 2 ^ 64 = a * r2ModQ.toNat + ((a * mu) % 2 ^ 64) * 8380417 := by
      have h2a : a * 2 ^ 64 =
          t * 2 ^ 64 * 8380417 + ((a * mu) % 2 ^ 64) * 8380417 + a * r2ModQ.toNat := by
        calc a * 2 ^ 64 = a * (mu * 8380417 + r2ModQ.toNat) := by rw [← h264]
          _ = a * mu * 8380417 + a * r2ModQ.toNat := by rw [Nat.mul_add, Nat.mul_assoc]
          _ = (t * 2 ^ 64 + (a * mu) % 2 ^ 64) * 8380417 + a * r2ModQ.toNat := by rw [← htEq]
          _ = _ := by rw [Nat.add_mul]
      rw [Nat.sub_mul, Nat.mul_right_comm t 8380417 (2 ^ 64), h2a]
      omega
    have h2 : a * r2ModQ.toNat + ((a * mu) % 2 ^ 64) * 8380417 < 2 * 8380417 * 2 ^ 64 := by
      have := Nat.add_lt_add (Nat.mul_lt_mul'' ha hr2)
        (Nat.mul_lt_mul_of_pos_right (Nat.mod_lt (a * mu) (by decide : 0 < 2 ^ 64))
          (by decide : 0 < 8380417))
      omega
    exact Nat.lt_of_mul_lt_mul_right (by
      rw [h1]
      exact h2)
  have hMod : (a - t * 8380417) % 8380417 = a % 8380417 := by
    rw [← Nat.add_mul_mod_self_right (a - t * 8380417) t 8380417, Nat.sub_add_cancel hProdLe]
  dsimp only
  split
  · next hlt => exact ⟨hlt, by rw [← hMod, Nat.mod_eq_of_lt hlt]⟩
  · next hnlt =>
    have hlt2 : a - t * 8380417 - 8380417 < 8380417 := by
      revert hDiffLt hnlt
      generalize a - t * 8380417 = x
      intros
      omega
    have hMod2 : (a - t * 8380417 - 8380417) % 8380417 = a % 8380417 := by
      rw [← Nat.add_mul_mod_self_right _ 1 8380417,
        show a - t * 8380417 - 8380417 + 1 * 8380417 = a - t * 8380417 by
        revert hDiffLt hnlt
        generalize a - t * 8380417 = x
        intros
        omega, hMod]
    exact ⟨hlt2, by rw [← hMod2, Nat.mod_eq_of_lt hlt2]⟩

/-- Bounds and exact reconstruction identity for `power2RoundSpec`. -/
public theorem power2Round_correct (r : Nat) (hr : r < qNat) :
    let s := power2RoundSpec r
    s.high < 1024 ∧ -4095 ≤ s.low ∧ s.low ≤ 4096 ∧
      (s.high : Int) * 8192 + s.low = (r : Int) := by
  unfold qNat at hr
  simp only [power2RoundSpec, modSym, qNat, Nat.mod_eq_of_lt hr]
  have hm := Nat.mod_lt r (by decide : 0 < 8192)
  have hdiv := Nat.div_add_mod r 8192
  split
  · have : ((r : Int) - ↑(r % 8192)).toNat / 8192 = r / 8192 := by omega
    rw [this]
    exact ⟨by omega, by omega, by omega, by omega⟩
  · have : ((r : Int) - (↑(r % 8192) - ↑(8192 : Nat))).toNat / 8192 = r / 8192 + 1 := by omega
    rw [this]
    exact ⟨by omega, by omega, by omega, by omega⟩

/-- Constant-time shift-and-mask computation agrees with `power2RoundSpec`. -/
public theorem power2Round_ct_eq (r : Nat) (hr : r < qNat) :
    let s := power2RoundSpec r
    (r + 4095) / 8192 = s.high ∧ (r : Int) - ((r + 4095) / 8192 : Nat) * 8192 = s.low := by
  unfold qNat at hr
  simp only [power2RoundSpec, modSym, qNat, Nat.mod_eq_of_lt hr]
  have hm := Nat.mod_lt r (by decide : 0 < 8192)
  have hdiv := Nat.div_add_mod r 8192
  split <;> omega

/-- Bounds and congruence for `decomposeSpec` on both FIPS 204 `γ₂` values. -/
public theorem decompose_correct (r gamma2 : Nat) (hr : r < qNat)
    (hg : gamma2 = 95232 ∨ gamma2 = 261888) :
    let s := decomposeSpec r gamma2
    let m := (qNat - 1) / (2 * gamma2)
    s.high < m ∧ -(gamma2 : Int) ≤ s.low ∧ s.low ≤ (gamma2 : Int) ∧
      ((s.high : Int) * (2 * gamma2 : Int) + s.low) % (qNat : Int) = (r : Int) := by
  unfold qNat at *
  have hneg : ∀ x : Int, -↑(8380417 : Nat) ≤ x → x < 0 →
      x % ↑(8380417 : Nat) = x + ↑(8380417 : Nat) := by
    intro x hlo hhi
    change x % (8380417 : Int) = x + (8380417 : Int)
    rw [← Int.add_mul_emod_self_right x 1 8380417, Int.one_mul,
      Int.emod_eq_of_lt (by omega) (by omega)]
  have hz0 : ∀ b x : Int, ((0 : Nat) : Int) * b + x = x := fun _ _ => by simp
  have hpos : 0 < 2 * gamma2 := by rcases hg with rfl | rfl <;> decide
  have hm := Nat.mod_lt r hpos
  have hdiv := Nat.div_add_mod r (2 * gamma2)
  rcases hg with rfl | rfl <;> (
    simp only [decomposeSpec, modSym, qNat, Nat.mod_eq_of_lt hr]
    split <;> split <;> dsimp only
    · refine ⟨by decide, by omega, by omega, ?_⟩
      rw [hz0, hneg _ (by omega) (by omega)]
      omega
    · refine ⟨by omega, by omega, by omega, ?_⟩
      rw [Int.emod_eq_of_lt (by omega) (by omega)]
      omega
    · refine ⟨by decide, by omega, by omega, ?_⟩
      rw [hz0, hneg _ (by omega) (by omega)]
      omega
    · refine ⟨by omega, by omega, by omega, ?_⟩
      rw [Int.emod_eq_of_lt (by omega) (by omega)]
      omega)

private theorem div_sub_mod_eq (r g2 : Nat) (hg : 0 < g2) :
    ((r : Int) - if 2 * (r % (2 * g2)) ≤ 2 * g2 then ((r % (2 * g2) : Nat) : Int)
      else ((r % (2 * g2) : Nat) : Int) - ((2 * g2 : Nat) : Int)).toNat / (2 * g2) =
      if r % (2 * g2) ≤ g2 then r / (2 * g2) else r / (2 * g2) + 1 := by
  have hpos : 0 < 2 * g2 := by omega
  have hdiv := Nat.div_add_mod r (2 * g2)
  have hlt := Nat.mod_lt r hpos
  by_cases hle : r % (2 * g2) ≤ g2
  · have hm2 : 2 * (r % (2 * g2)) ≤ 2 * g2 := by omega
    simp only [hle, hm2, ↓reduceIte]
    have hsub : ((r : Int) - ((r % (2 * g2) : Nat) : Int)).toNat = (2 * g2) * (r / (2 * g2)) := by
      omega
    rw [hsub, Nat.mul_div_right _ hpos]
  · have hm2 : ¬ 2 * (r % (2 * g2)) ≤ 2 * g2 := by omega
    simp only [hle, hm2, ↓reduceIte]
    have hsub : ((r : Int) - (((r % (2 * g2) : Nat) : Int) - ((2 * g2 : Nat) : Int))).toNat =
        (2 * g2) * (r / (2 * g2) + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      omega
    rw [hsub, Nat.mul_div_right _ hpos]

private theorem decompose_ct_body (r g2 q0 a1 : Nat) (hr : r < qNat)
    (hg : g2 = 95232 ∨ g2 = 261888)
    (hq0 : q0 = if r % (2 * g2) ≤ g2 then r / (2 * g2) else r / (2 * g2) + 1)
    (ha1 : a1 = if q0 < (qNat - 1) / (2 * g2) then q0 else 0) :
    let raw : Int := (r : Int) - (a1 : Int) * (2 * g2)
    let a0 : Int := if 4190208 < raw then raw - (qNat : Int) else raw
    a1 = (decomposeSpec r g2).high ∧ a0 = (decomposeSpec r g2).low := by
  unfold qNat at *
  dsimp only
  simp only [decomposeSpec, modSym, qNat, Nat.mod_eq_of_lt hr, ha1, hq0]
  have hpos : 0 < 2 * g2 := by rcases hg with rfl | rfl <;> decide
  have hlt := Nat.mod_lt r hpos
  have hdiv := Nat.div_add_mod r (2 * g2)
  have hdv := div_sub_mod_eq r g2 (by rcases hg with rfl | rfl <;> decide)
  have hm2 : (2 * (r % (2 * g2)) ≤ 2 * g2) ↔ (r % (2 * g2) ≤ g2) := by omega
  by_cases hle : r % (2 * g2) ≤ g2
  · have h2 : 2 * (r % (2 * g2)) ≤ 2 * g2 := hm2.mpr hle
    simp only [hle, h2, ↓reduceIte] at hdv ⊢
    rcases hg with rfl | rfl <;> (
      rw [hdv]
      refine ⟨?_, ?_⟩
      · split <;> split <;> dsimp only <;> omega
      · split <;> split <;> (try split) <;> dsimp only <;> omega)
  · have h2 : ¬ 2 * (r % (2 * g2)) ≤ 2 * g2 := by omega
    simp only [hle, h2, ↓reduceIte] at hdv ⊢
    rcases hg with rfl | rfl <;> (
      rw [hdv]
      refine ⟨?_, ?_⟩
      · split <;> split <;> dsimp only <;> omega
      · split <;> split <;> (try split) <;> dsimp only <;> omega)

private theorem mul_shift_round (r twoG step mul sh dHi1 dLo2 dHi2 eps kMax1 kMax2 : Nat)
    (hg : 0 < twoG) (hst : twoG = 128 * step) (hsh : 0 < 2 ^ sh)
    (heps : step * mul + eps = 2 ^ sh)
    (hk1 : r / twoG ≤ kMax1)
    (hk2 : twoG / 2 < r % twoG → r / twoG ≤ kMax2)
    (hd1 : ∀ u, u ≤ twoG / 2 → (u + 127) / 128 ≤ dHi1)
    (hd2 : ∀ u, twoG / 2 < u → u < twoG → dLo2 ≤ (u + 127) / 128 ∧ (u + 127) / 128 ≤ dHi2)
    (hb1 : eps * kMax1 ≤ 2 ^ (sh - 1))
    (hb2 : dHi1 * mul + 2 ^ (sh - 1) < 2 ^ sh)
    (hb3 : 2 ^ sh + eps * kMax2 ≤ dLo2 * mul + 2 ^ (sh - 1))
    (hb4 : dHi2 * mul + 2 ^ (sh - 1) < 2 * 2 ^ sh) :
    ((r + 127) / 128 * mul + 2 ^ (sh - 1)) / 2 ^ sh =
      if r % twoG ≤ twoG / 2 then r / twoG else r / twoG + 1 := by
  have hk := Nat.div_add_mod r twoG
  have hu := Nat.mod_lt r hg
  have h128 : (r + 127) / 128 = (r / twoG) * step + (r % twoG + 127) / 128 := by
    have hst' : 128 * ((r / twoG) * step) + (r % twoG + 127) = r + 127 := by
      rw [← Nat.mul_assoc, Nat.mul_comm 128, Nat.mul_assoc, ← hst, Nat.mul_comm (r / twoG),
        ← Nat.add_assoc, hk]
    rw [← hst', Nat.mul_add_div (by decide)]
  rw [h128]
  let k := r / twoG
  let d := (r % twoG + 127) / 128
  let x := (k * step + d) * mul + 2 ^ (sh - 1)
  have hxEq : x + k * eps = k * 2 ^ sh + (d * mul + 2 ^ (sh - 1)) := by
    calc x + k * eps = k * (step * mul) + d * mul + 2 ^ (sh - 1) + k * eps := by
          dsimp only [x]
          rw [Nat.add_mul, Nat.mul_assoc]
      _ = k * (step * mul + eps) + (d * mul + 2 ^ (sh - 1)) := by
        rw [Nat.mul_add]
        ac_rfl
      _ = k * 2 ^ sh + (d * mul + 2 ^ (sh - 1)) := by rw [heps]
  have hxb1 : (x / 2 ^ sh) * 2 ^ sh ≤ x := Nat.div_mul_le_self x (2 ^ sh)
  have hxb2 : x < (x / 2 ^ sh + 1) * 2 ^ sh := by
    have hdiv := Nat.div_add_mod x (2 ^ sh)
    have hmod := Nat.mod_lt x hsh
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (x / 2 ^ sh)]
    omega
  have div_between : ∀ q, q * 2 ^ sh ≤ x → x < (q + 1) * 2 ^ sh → x / 2 ^ sh = q := by
    intro q hq1 hq2
    have hltA : x / 2 ^ sh < q + 1 := Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt hxb1 hq2)
    have hltB : q < x / 2 ^ sh + 1 := Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt hq1 hxb2)
    omega
  split
  · next hle =>
    have hdB := Nat.mul_le_mul_right mul (hd1 (r % twoG) hle)
    have hek : k * eps ≤ eps * kMax1 := by
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul_left eps hk1
    have hlo : k * 2 ^ sh ≤ x := by
      apply Nat.le_of_add_le_add_right (b := k * eps)
      rw [hxEq]
      have h1 : k * eps ≤ d * mul + 2 ^ (sh - 1) :=
        Nat.le_trans (Nat.le_trans hek hb1) (Nat.le_add_left _ _)
      exact Nat.add_le_add_left h1 _
    have hhi : x < (k + 1) * 2 ^ sh := by
      have hsum : d * mul + 2 ^ (sh - 1) < 2 ^ sh :=
        Nat.lt_of_le_of_lt (Nat.add_le_add_right hdB _) hb2
      have hxlt : x ≤ x + k * eps := Nat.le_add_right _ _
      rw [hxEq] at hxlt
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.lt_of_le_of_lt hxlt (Nat.add_lt_add_left hsum _)
    exact div_between k hlo hhi
  · next hgt =>
    have hlt1 := Nat.lt_of_not_le hgt
    have hdB := hd2 (r % twoG) hlt1 hu
    have hkB := hk2 hlt1
    have hdLo := Nat.mul_le_mul_right mul hdB.1
    have hdHi := Nat.mul_le_mul_right mul hdB.2
    have hek : k * eps ≤ eps * kMax2 := by
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul_left eps hkB
    have hlo : (k + 1) * 2 ^ sh ≤ x := by
      apply Nat.le_of_add_le_add_right (b := k * eps)
      rw [hxEq, Nat.add_mul, Nat.one_mul, Nat.add_assoc]
      have h1 : 2 ^ sh + k * eps ≤ d * mul + 2 ^ (sh - 1) :=
        Nat.le_trans (Nat.add_le_add_left hek _) (Nat.le_trans hb3 (Nat.add_le_add_right hdLo _))
      exact Nat.add_le_add_left h1 _
    have hhi : x < (k + 2) * 2 ^ sh := by
      have hsum : d * mul + 2 ^ (sh - 1) < 2 * 2 ^ sh :=
        Nat.lt_of_le_of_lt (Nat.add_le_add_right hdHi _) hb4
      have hxlt : x ≤ x + k * eps := Nat.le_add_right _ _
      rw [hxEq] at hxlt
      rw [Nat.add_mul]
      exact Nat.lt_of_le_of_lt hxlt (Nat.add_lt_add_left hsum _)
    exact div_between (k + 1) hlo hhi

/-- Constant-time `decompose` formula for `γ₂ = 261888` agrees with `decomposeSpec`. -/
public theorem decompose_ct_261888_eq (r : Nat) (hr : r < qNat) :
    let a1 : Nat := ((r + 127) / 128 * 1025 + 2 ^ 21) / 2 ^ 22 &&& 15
    let raw : Int := (r : Int) - (a1 : Int) * (2 * 261888)
    let a0 : Int := if 4190208 < raw then raw - (qNat : Int) else raw
    a1 = (decomposeSpec r 261888).high ∧ a0 = (decomposeSpec r 261888).low := by
  unfold qNat at *
  have hk1 : r / 523776 ≤ 16 :=
    Nat.le_trans (Nat.div_le_div_right (Nat.le_pred_of_lt hr)) (by decide)
  have hk2 : 523776 / 2 < r % 523776 → r / 523776 ≤ 15 := fun hm => by
    have hdiv := Nat.div_add_mod r 523776
    by_cases h15 : r / 523776 ≤ 15
    · exact h15
    · have hge : 16 * 523776 ≤ 523776 * (r / 523776) := by
        rw [Nat.mul_comm 523776]
        exact Nat.mul_le_mul_right 523776 (by omega)
      omega
  have hq0 := mul_shift_round r 523776 4092 1025 22 2046 2047 4092 4 16 15
    (by decide) (by decide) (by decide) (by decide) hk1 hk2
    (fun u hu => by omega) (fun u h1 h2 => by omega)
    (by decide) (by decide) (by decide) (by decide)
  let q0 := ((r + 127) / 128 * 1025 + 2 ^ 21) / 2 ^ 22
  have hq0Le : q0 ≤ 16 := by
    dsimp only [q0]
    rw [hq0]
    split <;> omega
  have ha1 : q0 &&& 15 = if q0 < 16 then q0 else 0 := by
    rw [show (15 : Nat) = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    split
    · next h => exact Nat.mod_eq_of_lt h
    · have : q0 = 16 := by omega
      rw [this]
  exact decompose_ct_body r 261888 q0 (q0 &&& 15) hr (Or.inr rfl) hq0 ha1

/-- Constant-time `decompose` formula for `γ₂ = 95232` agrees with `decomposeSpec`. -/
public theorem decompose_ct_95232_eq (r : Nat) (hr : r < qNat) :
    let q0 : Nat := ((r + 127) / 128 * 11275 + 2 ^ 23) / 2 ^ 24
    let a1 : Nat := if q0 < 44 then q0 else 0
    let raw : Int := (r : Int) - (a1 : Int) * (2 * 95232)
    let a0 : Int := if 4190208 < raw then raw - (qNat : Int) else raw
    a1 = (decomposeSpec r 95232).high ∧ a0 = (decomposeSpec r 95232).low := by
  unfold qNat at *
  have hk1 : r / 190464 ≤ 44 :=
    Nat.le_trans (Nat.div_le_div_right (Nat.le_pred_of_lt hr)) (by decide)
  have hk2 : 190464 / 2 < r % 190464 → r / 190464 ≤ 43 := fun hm => by
    have hdiv := Nat.div_add_mod r 190464
    by_cases h43 : r / 190464 ≤ 43
    · exact h43
    · have hge : 44 * 190464 ≤ 190464 * (r / 190464) := by
        rw [Nat.mul_comm 190464]
        exact Nat.mul_le_mul_right 190464 (by omega)
      omega
  have hq0 := mul_shift_round r 190464 1488 11275 24 744 745 1488 16 44 43
    (by decide) (by decide) (by decide) (by decide) hk1 hk2
    (fun u hu => by omega) (fun u h1 h2 => by omega)
    (by decide) (by decide) (by decide) (by decide)
  exact decompose_ct_body r 95232 _ _ hr (Or.inl rfl) hq0 rfl

private theorem decompose_low_strict (r gamma2 : Nat) (hr : r < qNat)
    (hg : gamma2 = 95232 ∨ gamma2 = 261888) :
    -(gamma2 : Int) < (decomposeSpec r gamma2).low ∨ (decomposeSpec r gamma2).high = 0 := by
  unfold decomposeSpec modSym qNat at *
  have hpos : 0 < 2 * gamma2 := by rcases hg with rfl | rfl <;> decide
  have hm := Nat.mod_lt r hpos
  rcases hg with rfl | rfl <;> (
    simp only [Nat.mod_eq_of_lt hr]
    split <;> split <;> (
      dsimp
      omega))

private theorem useHint_arith (gamma2 dr dv : Nat) (hg : gamma2 = 95232 ∨ gamma2 = 261888)
    (dl vl z kd : Int)
    (hr1 : dr < (qNat - 1) / (2 * gamma2)) (hr2 : -(gamma2 : Int) ≤ dl) (hr3 : dl ≤ gamma2)
    (hv1 : dv < (qNat - 1) / (2 * gamma2)) (hv2 : -(gamma2 : Int) ≤ vl) (hv3 : vl ≤ gamma2)
    (_hrs : -(gamma2 : Int) < dl ∨ dr = 0) (_hvs : -(gamma2 : Int) < vl ∨ dv = 0)
    (hz : -(gamma2 : Int) ≤ z ∧ z ≤ gamma2)
    (hkd : (dv : Int) * (2 * gamma2) + vl - ((dr : Int) * (2 * gamma2) + dl + z) = kd * qNat)
    (hk : kd = -1 ∨ kd = 0 ∨ kd = 1) (hne : dr ≠ dv) :
    let m := (qNat - 1) / (2 * gamma2)
    (if 0 < dl then (dr + 1) % m else (dr + m - 1) % m) = dv := by
  unfold qNat at *
  rcases hg with rfl | rfl <;> rcases hk with rfl | rfl | rfl <;> split <;> omega

/-- Key FIPS 204 hint theorem: for `r < q`, `γ₂ ∈ {95232, 261888}`, and `|z| ≤ γ₂`,
`UseHint(MakeHint(z, r, γ₂), r, γ₂) = HighBits((r + z) mod q, γ₂)`. -/
public theorem useHint_makeHint (z : Int) (r gamma2 : Nat) (hr : r < qNat)
    (hg : gamma2 = 95232 ∨ gamma2 = 261888) (hz : -(gamma2 : Int) ≤ z ∧ z ≤ (gamma2 : Int)) :
    useHintSpec (makeHintSpec z r gamma2) r gamma2 =
      highBitsSpec (((r : Int) + z).emod qNat).toNat gamma2 := by
  unfold qNat at *
  have hzlt : (((r : Int) + z) % (8380417 : Int)).toNat < 8380417 := by
    have := Int.emod_nonneg ((r : Int) + z) (by decide : (8380417 : Int) ≠ 0)
    have := Int.emod_lt_of_pos ((r : Int) + z) (by decide : (0 : Int) < 8380417)
    omega
  have hr_dec := decompose_correct r gamma2 hr hg
  have hv_dec := decompose_correct (((r : Int) + z) % (8380417 : Int)).toNat gamma2 hzlt hg
  have hrs := decompose_low_strict r gamma2 hr hg
  have hvs := decompose_low_strict (((r : Int) + z) % (8380417 : Int)).toNat gamma2 hzlt hg
  unfold qNat at hr_dec hv_dec
  have hmodEq : (((decomposeSpec (((r : Int) + z) % (8380417 : Int)).toNat gamma2).high : Int) *
      (2 * gamma2) + (decomposeSpec (((r : Int) + z) % (8380417 : Int)).toNat gamma2).low -
      (((decomposeSpec r gamma2).high : Int) * (2 * gamma2) +
        (decomposeSpec r gamma2).low + z)) % (8380417 : Int) = 0 := by
    have he1 : (((decomposeSpec (((r : Int) + z) % (8380417 : Int)).toNat gamma2).high : Int) *
        (2 * gamma2) +
        (decomposeSpec (((r : Int) + z) % (8380417 : Int)).toNat gamma2).low) % (8380417 : Int) =
        ((r : Int) + z) % 8380417 := by
      have hnn : 0 ≤ ((r : Int) + z) % 8380417 := Int.emod_nonneg _ (by decide)
      have hto : (((((r : Int) + z) % 8380417).toNat : Nat) : Int) = ((r : Int) + z) % 8380417 :=
        Int.toNat_of_nonneg hnn
      have hdv : (((decomposeSpec (((r : Int) + z) % 8380417).toNat gamma2).high : Int) *
          (2 * gamma2) + (decomposeSpec (((r : Int) + z) % 8380417).toNat gamma2).low) % ↑(8380417
              : Nat) =
          ↑(((r : Int) + z) % 8380417).toNat := hv_dec.2.2.2
      exact hdv.trans hto
    have he2 : (((decomposeSpec r gamma2).high : Int) * (2 * gamma2) +
        (decomposeSpec r gamma2).low + z) % (8380417 : Int) = ((r : Int) + z) % 8380417 := by
      have hdr : (((decomposeSpec r gamma2).high : Int) * (2 * gamma2) +
          (decomposeSpec r gamma2).low) % (8380417 : Int) = (r : Int) := hr_dec.2.2.2
      rw [Int.add_emod _ z, hdr, Int.add_emod (r : Int) z 8380417,
        Int.emod_eq_of_lt (Int.natCast_nonneg r) (by omega : (r : Int) < 8380417)]
    rw [Int.sub_emod, he1, he2, Int.sub_self, Int.zero_emod]
  obtain ⟨kd, hkd⟩ : ∃ k : Int,
      ((decomposeSpec (((r : Int) + z) % (8380417 : Int)).toNat gamma2).high : Int) * (2 * gamma2) +
        (decomposeSpec (((r : Int) + z) % (8380417 : Int)).toNat gamma2).low -
        (((decomposeSpec r gamma2).high : Int) * (2 * gamma2) +
          (decomposeSpec r gamma2).low + z) = k * 8380417 :=
    ⟨_, (Int.ediv_mul_cancel (Int.dvd_of_emod_eq_zero hmodEq)).symm⟩
  have hk_cases : kd = -1 ∨ kd = 0 ∨ kd = 1 := by rcases hg with rfl | rfl <;> omega
  unfold useHintSpec makeHintSpec highBitsSpec qNat
  rw [show ((r : Int) % ↑(8380417 : Nat)) = (r : Int) from
    Int.emod_eq_of_lt (Int.natCast_nonneg r) (by omega)]
  by_cases heq : (decomposeSpec r gamma2).high =
      (decomposeSpec ((↑r + z).emod ↑(8380417 : Nat)).toNat gamma2).high
  · simp [heq]
  · simp only [bne_iff_ne.mpr heq, ↓reduceIte, beq_self_eq_true]
    exact useHint_arith gamma2 _ _ hg _ _ z kd hr_dec.1 hr_dec.2.1 hr_dec.2.2.1
      hv_dec.1 hv_dec.2.1 hv_dec.2.2.1 hrs hvs hz hkd hk_cases heq

/-! ## Constant-time scalar modular arithmetic and rounding helpers -/

private theorem bitsToInt64_toInt_eq (x : UInt64) :
    (bitsToInt64 x).toInt =
      if x.toNat < 2 ^ 63 then (x.toNat : Int) else (x.toNat : Int) - 2 ^ 64 := by
  change BitVec.toInt x.toBitVec = _
  rw [BitVec.toInt, show x.toBitVec.toNat = x.toNat from rfl]
  split <;> omega

private theorem bitsToUInt64_toNat_eq (x : Int64) :
    (bitsToUInt64 x).toNat = if 0 ≤ x.toInt then x.toInt.toNat else (x.toInt + 2 ^ 64).toNat := by
  have hx : x.toInt = x.toBitVec.toInt := rfl
  rw [hx, BitVec.toInt]
  change x.toBitVec.toNat = _
  split
  · simp only [Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast]
  · rw [show ((2 ^ 64 : Nat) : Int) = 2 ^ 64 from rfl]
    have hlt : (x.toBitVec.toNat : Int) - 2 ^ 64 < 0 := by
      have := x.toBitVec.isLt
      omega
    have hnot : ¬ 0 ≤ (x.toBitVec.toNat : Int) - 2 ^ 64 := by omega
    simp only [hnot, ↓reduceIte]
    rw [show (x.toBitVec.toNat : Int) - 2 ^ 64 + 2 ^ 64 = (x.toBitVec.toNat : Int) by omega,
      Int.toNat_natCast]

private theorem u64_and_mask (b : UInt64) (hb : b.toNat = 0 ∨ b.toNat = 1) (x : UInt64) :
    (x &&& ((0 : UInt64) - b)).toNat = if b.toNat = 1 then x.toNat else 0 := by
  rcases hb with h0 | h1
  · obtain rfl : b = 0 := UInt64.toNat_inj.mp h0
    rw [show (0 : UInt64) - 0 = 0 from rfl, UInt64.and_zero, show (0 : UInt64).toNat = 0 from rfl]
    simp
  · obtain rfl : b = 1 := UInt64.toNat_inj.mp h1
    rw [show ((0 : UInt64) - 1) = UInt64.ofNat (2 ^ 64 - 1) from by decide, UInt64.toNat_and,
      show (UInt64.ofNat (2 ^ 64 - 1)).toNat = 2 ^ 64 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt x.toNat_lt,
          show (1 : UInt64).toNat = 1 from rfl]
    simp

private theorem u64_and_not_mask (b : UInt64) (hb : b.toNat = 0 ∨ b.toNat = 1) (x : UInt64) :
    (x &&& ~~~((0 : UInt64) - b)).toNat = if b.toNat = 1 then 0 else x.toNat := by
  rcases hb with h0 | h1
  · obtain rfl : b = 0 := UInt64.toNat_inj.mp h0
    rw [show (~~~((0 : UInt64) - 0)) = UInt64.ofNat (2 ^ 64 - 1) from by decide, UInt64.toNat_and,
      show (UInt64.ofNat (2 ^ 64 - 1)).toNat = 2 ^ 64 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt x.toNat_lt,
          show (0 : UInt64).toNat = 0 from rfl]
    simp
  · obtain rfl : b = 1 := UInt64.toNat_inj.mp h1
    rw [show ~~~((0 : UInt64) - 1) = 0 from by decide, UInt64.and_zero,
      show (1 : UInt64).toNat = 1 from rfl]
    simp

private theorem u64_mux (b x y : UInt64) (hb : b.toNat = 0 ∨ b.toNat = 1) :
    ((x &&& ((0 : UInt64) - b)) ||| (y &&& ~~~((0 : UInt64) - b))).toNat =
      if b.toNat = 1 then x.toNat else y.toNat := by
  rw [UInt64.toNat_or, u64_and_mask b hb, u64_and_not_mask b hb]
  rcases hb with h0 | h1 <;> simp [*]

private theorem ctWrapAdd_u64 (w c : UInt64) (z : Int) (hz : -2 ^ 62 ≤ z ∧ z < 2 ^ 62)
    (hc : c.toNat < 2 ^ 62) (hw : (bitsToInt64 w).toInt = z) (hsum : z < 0 → 0 ≤ z + c.toNat) :
    (w + (c &&& ((0 : UInt64) - (w >>> (63 : UInt64))))).toNat =
      if z < 0 then (z + c.toNat).toNat else z.toNat := by
  rw [bitsToInt64_toInt_eq] at hw
  have hw_lt := w.toNat_lt
  have hbit : (w >>> (63 : UInt64)).toNat = if z < 0 then 1 else 0 := by
    rw [UInt64.toNat_shiftRight, show (63 : UInt64).toNat % 64 = 63 by decide,
      Nat.shiftRight_eq_div_pow]
    split at hw <;> split <;> omega
  have hm := u64_and_mask (w >>> (63 : UInt64)) (by
    rw [hbit]
    split <;> simp) c
  rw [hbit] at hm
  rw [UInt64.toNat_add, hm]
  by_cases hzneg : z < 0
  · have hns := hsum hzneg
    simp only [hzneg, ↓reduceIte]
    have hwrap : w.toNat + c.toNat = (z + c.toNat).toNat + 1 * 2 ^ 64 := by split at hw <;> omega
    rw [hwrap, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  · simp only [hzneg, ↓reduceIte, Nat.zero_ne_one]
    rw [Nat.add_zero, Nat.mod_eq_of_lt (by split at hw <;> omega)]
    split at hw <;> omega

private theorem ctSubWrap_u64 (a b c : UInt64) (ha : a.toNat < 2 ^ 62) (hb : b.toNat < 2 ^ 62)
    (hc : c.toNat < 2 ^ 62) (hleSum : a.toNat < b.toNat → b.toNat ≤ a.toNat + c.toNat) :
    (a - b + (c &&& ((0 : UInt64) - (a - b) >>> (63 : UInt64)))).toNat =
      if a.toNat < b.toNat then a.toNat + c.toNat - b.toNat else a.toNat - b.toNat := by
  have hbi : (bitsToInt64 (a - b)).toInt = (a.toNat : Int) - b.toNat := by
    rw [bitsToInt64_toInt_eq, UInt64.toNat_sub]
    by_cases hle : b.toNat ≤ a.toNat
    · have : (2 ^ 64 - b.toNat + a.toNat) % 2 ^ 64 = a.toNat - b.toNat := by
        rw [show 2 ^ 64 - b.toNat + a.toNat = a.toNat - b.toNat + 1 * 2 ^ 64 by omega,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      rw [this]
      split <;> omega
    · rw [Nat.mod_eq_of_lt (by omega)]
      split <;> omega
  have h := ctWrapAdd_u64 (a - b) c ((a.toNat : Int) - b.toNat) (by omega) hc hbi (fun hlt => by
    have := hleSum (by omega)
    omega)
  rw [h]
  split <;> split <;> omega

private theorem xorZeroTest_eq (x y : UInt64) :
    (((x ^^^ y) ||| ((0 : UInt64) - (x ^^^ y))) >>> 63).toNat = (if x != y then 1 else 0) := by
  rw [UInt64.toNat_shiftRight, show (63 : UInt64).toNat % 64 = 63 by decide,
    Nat.shiftRight_eq_div_pow]
  by_cases hxy : x = y
  · subst hxy
    simp [UInt64.xor_self]
  · have hne : (x ^^^ y).toNat ≠ 0 := fun h0 =>
      hxy (UInt64.eq_of_toBitVec_eq (BitVec.xor_eq_zero_iff.mp (BitVec.eq_of_toNat_eq h0)))
    have hge : 2 ^ 63 ≤ ((x ^^^ y) ||| ((0 : UInt64) - (x ^^^ y))).toNat := by
      rw [UInt64.toNat_or]
      by_cases hs : (x ^^^ y).toNat < 2 ^ 63
      · have : ((0 : UInt64) - (x ^^^ y)).toNat = 2 ^ 64 - (x ^^^ y).toNat := by
          rw [UInt64.toNat_sub, show (0 : UInt64).toNat = 0 from rfl, Nat.add_zero,
            Nat.mod_eq_of_lt (by omega)]
        exact Nat.le_trans (by omega) Nat.right_le_or
      · exact Nat.le_trans (by omega) Nat.left_le_or
    have htop := ((x ^^^ y) ||| ((0 : UInt64) - (x ^^^ y))).toNat_lt
    simp only [bne_iff_ne.mpr hxy, ↓reduceIte]
    omega

private theorem ctCondSubQ_u64 (r : UInt64) (hr : r.toNat < 2 * qNat) :
    (r - q + (q &&& ((0 : UInt64) - (r - q) >>> 63))).toNat = condSubQSpec r.toNat ∧
      (r - q + (q &&& ((0 : UInt64) - (r - q) >>> 63))).toNat < qNat := by
  unfold condSubQSpec q qNat at *
  have h := ctSubWrap_u64 r 8380417 8380417 (by omega) (by decide) (by decide) (by omega)
  rw [h]
  simp only [show (8380417 : UInt64).toNat = 8380417 from rfl]
  split <;> omega

private theorem modAdd_u64 (a b res : UInt64) (ha : a.toNat < qNat) (hb : b.toNat < qNat)
    (hres : res.toNat = condSubQSpec (a + b).toNat ∧ res.toNat < qNat) :
    res.toNat = (a.toNat + b.toNat) % qNat ∧ res.toNat < qNat := by
  unfold condSubQSpec qNat at *
  rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)] at hres
  by_cases hc : a.toNat + b.toNat < 8380417
  · rw [Nat.mod_eq_of_lt hc]
    simp only [hc, ↓reduceIte] at hres
    exact hres
  · simp only [hc, ↓reduceIte] at hres
    have hlt : a.toNat + b.toNat - 8380417 < 8380417 := by omega
    rw [← Nat.mod_eq_of_lt hlt, ← Nat.add_mul_mod_self_right _ 1 8380417,
      show a.toNat + b.toNat - 8380417 + 1 * 8380417 = a.toNat + b.toNat by omega] at hres
    exact hres

private theorem modSub_u64 (a b : UInt64) (h : a.toNat < qNat ∧ b.toNat < qNat) :
    (a - b + (q &&& ((0 : UInt64) - (a - b) >>> 63))).toNat = (a.toNat + qNat - b.toNat) % qNat ∧
      (a - b + (q &&& ((0 : UInt64) - (a - b) >>> 63))).toNat < qNat := by
  unfold q qNat at *
  have h1 := ctSubWrap_u64 a b 8380417 (by omega) (by omega) (by decide)
    (fun _ => by
      rw [show (8380417 : UInt64).toNat = 8380417 from rfl]
      omega)
  rw [h1]
  simp only [show (8380417 : UInt64).toNat = 8380417 from rfl]
  split
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · have hmod : (a.toNat + 8380417 - b.toNat) % 8380417 = a.toNat - b.toNat := by
      rw [show a.toNat + 8380417 - b.toNat = (a.toNat - b.toNat) + 1 * 8380417 by omega,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    omega

private theorem montgomeryReduce_u64 (a : UInt64) (ha : a.toNat < qNat * 2 ^ 32) :
    let m := ((a &&& 4294967295) * qPrime) &&& 4294967295
    let t := (a + m * q) >>> 32
    t.toNat < 2 * qNat ∧
        t.toNat = (a.toNat + ((a.toNat % 2 ^ 32) * qPrime.toNat) % 2 ^ 32 * qNat) / 2 ^ 32 := by
  unfold q qNat qPrime at *
  dsimp only
  have hmEq : (((a &&& 4294967295) * 4236238847) &&& 4294967295).toNat =
      ((a.toNat % 2 ^ 32) * 4236238847) % 2 ^ 32 := by
    rw [UInt64.toNat_and, UInt64.toNat_mul, UInt64.toNat_and,
      show (4294967295 : UInt64).toNat = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      Nat.and_two_pow_sub_one_eq_mod, show (4236238847 : UInt64).toNat = 4236238847 from rfl,
      Nat.mod_mod_of_dvd _ (by decide)]
  have hmLt : ((a.toNat % 2 ^ 32) * 4236238847) % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hmqLt : (((a.toNat % 2 ^ 32) * 4236238847) % 2 ^ 32) * 8380417 < 2 ^ 32 * 8380417 :=
    Nat.mul_lt_mul_of_pos_right hmLt (by decide)
  have h1 : (((a.toNat % 2 ^ 32) * 4236238847) % 2 ^ 32) * 8380417 < 2 ^ 64 :=
    Nat.lt_trans hmqLt (by decide)
  have hsum : a.toNat +
      (((a.toNat % 2 ^ 32) * 4236238847) % 2 ^ 32) * 8380417 < 2 * 8380417 * 2 ^ 32 := by omega
  have h2 : a.toNat + (((a.toNat % 2 ^ 32) * 4236238847) % 2 ^ 32) * 8380417 < 2 ^ 64 :=
    Nat.lt_trans hsum (by decide)
  have ht : ((a + (((a &&& 4294967295) * 4236238847) &&& 4294967295) * 8380417) >>> 32).toNat =
      (a.toNat + (((a.toNat % 2 ^ 32) * 4236238847) % 2 ^ 32) * 8380417) / 2 ^ 32 := by
    rw [UInt64.toNat_shiftRight, UInt64.toNat_add, UInt64.toNat_mul, hmEq,
      show (8380417 : UInt64).toNat = 8380417 from rfl, Nat.mod_eq_of_lt h1,
      Nat.mod_eq_of_lt h2, show (32 : UInt64).toNat % 64 = 32 by decide, Nat.shiftRight_eq_div_pow]
  refine ⟨?_, ht⟩
  rw [ht]
  exact Nat.div_lt_of_lt_mul (by omega)

private theorem barrettReduce_u64 (a : UInt64) :
    let r := a - mulHi a barrettMu * q
    (r - q + (q &&& ((0 : UInt64) - (r - q) >>> 63))).toNat = a.toNat % qNat ∧
      (r - q + (q &&& ((0 : UInt64) - (r - q) >>> 63))).toNat < qNat := by
  dsimp only
  have hc := barrettReduce_correct a.toNat a.toNat_lt
  have h264 := two_pow_64_barrett.1
  have ht : (a.toNat * barrettMu.toNat / 2 ^ 64) * 8380417 ≤ a.toNat := by
    unfold barrettMu at h264 ⊢
    unfold qNat at h264
    have : (a.toNat * 2201172575745 / 2 ^ 64) * 8380417 * 2 ^ 64 ≤ a.toNat * 2 ^ 64 := by
      calc (a.toNat * 2201172575745 / 2 ^ 64) * 8380417 * 2 ^ 64
          = (a.toNat * 2201172575745 / 2 ^ 64) * 2 ^ 64 * 8380417 := Nat.mul_right_comm _ _ _
        _ ≤ a.toNat * 2201172575745 * 8380417 := Nat.mul_le_mul_right _ (by omega)
        _ ≤ a.toNat * 2 ^ 64 := by
          rw [Nat.mul_assoc]
          exact Nat.mul_le_mul_left _ (by omega)
    exact Nat.le_of_mul_le_mul_right this (by decide)
  have hmul : (mulHi a barrettMu * q).toNat = (a.toNat * barrettMu.toNat / 2 ^ 64) * 8380417 := by
    rw [UInt64.toNat_mul, toNat_mulHi]
    unfold q
    rw [show (8380417 : UInt64).toNat = 8380417 from rfl,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt ht a.toNat_lt)]
  have hsub : (a - mulHi a barrettMu * q).toNat =
      a.toNat - (a.toNat * barrettMu.toNat / 2 ^ 64) * 8380417 := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by
      rw [hmul]
      exact ht)), hmul]
  have hdiff : (a - mulHi a barrettMu * q).toNat < 2 * qNat := by
    have h1 := hc.1
    unfold barrettReduceSpec condSubQSpec qNat at h1
    dsimp only at h1
    unfold qNat
    rw [hsub]
    split at h1 <;> omega
  have hcond := ctCondSubQ_u64 (a - mulHi a barrettMu * q) hdiff
  unfold condSubQSpec qNat at hcond
  unfold barrettReduceSpec condSubQSpec qNat at hc
  unfold qNat
  rw [hsub] at hcond
  exact ⟨hcond.1.trans hc.2, hcond.2⟩

section
variable {ℓ : Secrecy}

-- Constant-time conditional subtraction of `q`, for `r < 2 * q`.
public mp def ctCondSubQ (r : Labeled ℓ UInt64)
    requires r < 2 * qNat
    ensures result = condSubQSpec r ∧ result < qNat : Labeled ℓ UInt64 := do
  let diff := r -% q
  diff +% (q &&& (0 -% (diff >>> 63)))

mp prove ctCondSubQ by
  vcgen [ctCondSubQ]
  case vc1 =>
    simp only [ctCondSubQ.Pre, ctCondSubQ.Post] at *
    exact ctCondSubQ_u64 _ ‹_›
  all_goals
    exfalso
    simp_all [Scalar.toNat_u64, UInt64.reduceToNat]

-- Constant-time modular addition `(a + b) mod q` for `a, b < q`.
public mp def modAdd (a b : Labeled ℓ UInt64)
    requires a < qNat ∧ b < qNat
    ensures result = (a + b) % qNat ∧ result < qNat : Labeled ℓ UInt64 :=
  ctCondSubQ (a +% b)

mp prove modAdd by
  vcgen [modAdd]
  case vc1 =>
    simp only [modAdd.Pre, ctCondSubQ.Pre, UInt64.toNat_add] at *
    omega
  case vc2 =>
    simp only [modAdd.Pre, modAdd.Post, ctCondSubQ.Post] at *
    exact modAdd_u64 _ _ _ ‹_ < _ ∧ _ < _›.1 ‹_ < _ ∧ _ < _›.2 ‹_›
  all_goals
    exfalso
    simp_all

-- Constant-time modular subtraction `(a - b) mod q` for `a, b < q`.
public mp def modSub (a b : Labeled ℓ UInt64)
    requires a < qNat ∧ b < qNat
    ensures result = (a + qNat - b) % qNat ∧ result < qNat : Labeled ℓ UInt64 := do
  let diff := a -% b
  diff +% (q &&& (0 -% (diff >>> 63)))

mp prove modSub by
  vcgen [modSub]
  case vc1 =>
    simp only [modSub.Pre, modSub.Post] at *
    exact modSub_u64 _ _ ‹_›
  all_goals
    exfalso
    simp_all [Scalar.toNat_u64]

-- Constant-time unsigned Montgomery reduction for `a < q * 2^32`.
public mp def montgomeryReduce (a : Labeled ℓ UInt64)
    requires a < qNat * 2 ^ 32
    ensures result * 2 ^ 32 % qNat = a % qNat ∧ result < qNat : Labeled ℓ UInt64 := do
  let m := ((a &&& 0xffffffff) *% qPrime) &&& 0xffffffff
  let t := (a +% m *% q) >>> 32
  ctCondSubQ t

mp prove montgomeryReduce by
  vcgen [montgomeryReduce]
  case vc1 =>
    simp only [montgomeryReduce.Pre, ctCondSubQ.Pre] at *
    exact (montgomeryReduce_u64 _ ‹_›).1
  case vc2 =>
    simp only [montgomeryReduce.Pre, montgomeryReduce.Post, ctCondSubQ.Post] at *
    have hmu := montgomeryReduce_u64 _ ‹_›
    have hc := montgomeryReduce_correct _ ‹_›
    unfold montgomeryReduceSpec at hc
    have hp : _ = condSubQSpec _ ∧ _ < qNat := ‹_›
    rw [hmu.2] at hp
    exact ⟨
      by
        rw [hp.1]
        exact hc.2,
      hp.2⟩
  all_goals
    exfalso
    simp_all [Scalar.toNat_u64, UInt64.reduceToNat]

-- Constant-time Barrett reduction modulo `q` for all 64-bit unsigned inputs.
public mp def barrettReduce (a : Labeled ℓ UInt64)
    ensures result = a % qNat ∧ result < qNat : Labeled ℓ UInt64 := do
  let r := a -% (mulHi a barrettMu) *% q
  let diff := r -% q
  diff +% (q &&& (0 -% (diff >>> 63)))

mp prove barrettReduce by
  vcgen [barrettReduce]
  case vc1 =>
    simp only [barrettReduce.Pre, barrettReduce.Post] at *
    exact barrettReduce_u64 _
  all_goals
    exfalso
    simp_all [Scalar.toNat_u64, UInt64.reduceToNat]

-- Constant-time Montgomery multiplication `a * b * 2⁻³² mod q` for `a, b < q`.
public mp def montMul (a b : Labeled ℓ UInt64)
    requires a < qNat ∧ b < qNat
    ensures result * 2 ^ 32 % qNat = a * b % qNat ∧ result < qNat : Labeled ℓ UInt64 :=
  montgomeryReduce (a *% b)

mp prove montMul by
  vcgen [montMul]
  case vc1 =>
    simp only [montMul.Pre, montgomeryReduce.Pre] at *
    have hmul := Nat.mul_lt_mul'' ‹_ < _ ∧ _ < _›.1 ‹_ < _ ∧ _ < _›.2
    have h64 : _ * _ < 2 ^ 64 := Nat.lt_trans hmul (by decide : 8380417 * 8380417 < 2 ^ 64)
    rw [UInt64.toNat_mul, Nat.mod_eq_of_lt h64]
    exact Nat.lt_trans hmul (by decide : 8380417 * 8380417 < 8380417 * 2 ^ 32)
  case vc2 =>
    simp only [montMul.Pre, montMul.Post, montgomeryReduce.Post] at *
    have hmul := Nat.mul_lt_mul'' ‹_ < _ ∧ _ < _›.1 ‹_ < _ ∧ _ < _›.2
    have h64 : _ * _ < 2 ^ 64 := Nat.lt_trans hmul (by decide : 8380417 * 8380417 < 2 ^ 64)
    have hpost : _ * 2 ^ 32 % 8380417 = _ ∧ _ < 8380417 := ‹_›
    rw [UInt64.toNat_mul, Nat.mod_eq_of_lt h64] at hpost
    exact hpost
  all_goals
    exfalso
    simp_all

end

/-! ## Constant-time rounding and hint operations -/

private theorem power2Round_u64 (r : UInt64) (hr : r.toNat < qNat) :
    let r1 := (r + 4095) >>> 13
    r1.toNat = (power2RoundSpec r.toNat).high ∧
        (bitsToInt64 (r - r1 * 8192)).toInt = (power2RoundSpec r.toNat).low := by
  unfold qNat at hr
  have hct := power2Round_ct_eq r.toNat hr
  dsimp only at hct ⊢
  have hr1 : ((r + 4095) >>> 13).toNat = (r.toNat + 4095) / 8192 := by
    rw [UInt64.toNat_shiftRight, UInt64.toNat_add, show (4095 : UInt64).toNat = 4095 from rfl,
      Nat.mod_eq_of_lt (by omega), show (13 : UInt64).toNat % 64 = 13 by decide,
          Nat.shiftRight_eq_div_pow]
  have hmul : (((r + 4095) >>> 13) * 8192).toNat = ((r + 4095) >>> 13).toNat * 8192 := by
    rw [UInt64.toNat_mul, show (8192 : UInt64).toNat = 8192 from rfl, Nat.mod_eq_of_lt (by omega)]
  refine ⟨by rw [hr1, hct.1], ?_⟩
  rw [bitsToInt64_toInt_eq, UInt64.toNat_sub, hmul, hr1]
  by_cases hle : (r.toNat + 4095) / 8192 * 8192 ≤ r.toNat
  · rw [show 2 ^ 64 - (r.toNat + 4095) / 8192 * 8192 + r.toNat =
      (r.toNat - (r.toNat + 4095) / 8192 * 8192) + 1 * 2 ^ 64 by omega,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    split <;> omega
  · rw [Nat.mod_eq_of_lt (by omega)]
    split <;> omega

private theorem decompose_tail_u64 (r a1 twoG : UInt64) (hr : r.toNat < qNat)
    (htwoG : twoG.toNat = 190464 ∨ twoG.toNat = 523776) (_ha1 : a1.toNat ≤ 44)
    (hrawB : -(twoG.toNat / 2 : Int) ≤ (r.toNat : Int) - (a1.toNat : Int) * twoG.toNat ∧
      (r.toNat : Int) - (a1.toNat : Int) * twoG.toNat < qNat) :
    let raw := r - a1 * twoG
    let wrapMask := (0 : UInt64) - ((qHalf - raw) >>> 63)
    (bitsToInt64 (raw - (q &&& wrapMask))).toInt =
      if 4190208 < (r.toNat : Int) - (a1.toNat : Int) * twoG.toNat then
        (r.toNat : Int) - (a1.toNat : Int) * twoG.toNat - qNat
      else (r.toNat : Int) - (a1.toNat : Int) * twoG.toNat := by
  unfold q qNat qHalf at *
  dsimp only
  let raw := r - a1 * twoG
  have htwoB : a1.toNat * twoG.toNat ≤ 44 * 523776 := by
    rcases htwoG with h | h <;> rw [h] <;> omega
  have hcastM : ((a1.toNat * twoG.toNat : Nat) : Int) = (a1.toNat : Int) * (twoG.toNat : Int) :=
    Int.natCast_mul _ _
  have hmul : (a1 * twoG).toNat = a1.toNat * twoG.toNat := by
    rw [UInt64.toNat_mul, Nat.mod_eq_of_lt (by omega)]
  have hraw : raw.toNat = if a1.toNat * twoG.toNat ≤ r.toNat then r.toNat - a1.toNat * twoG.toNat
      else 2 ^ 64 - a1.toNat * twoG.toNat + r.toNat := by
    dsimp only [raw]
    rw [UInt64.toNat_sub, hmul]
    split
    · rw [show 2 ^ 64 - a1.toNat * twoG.toNat + r.toNat =
        (r.toNat - a1.toNat * twoG.toNat) + 1 * 2 ^ 64 by omega,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    · rw [Nat.mod_eq_of_lt (by omega)]
  have hqsub : ((4190208 : UInt64) - raw).toNat =
      if 4190208 < (r.toNat : Int) - (a1.toNat : Int) * twoG.toNat then
        2 ^ 64 - (r.toNat - a1.toNat * twoG.toNat) + 4190208
      else (4190208 + (a1.toNat : Int) * twoG.toNat - r.toNat).toNat := by
    rw [UInt64.toNat_sub, hraw, show (4190208 : UInt64).toNat = 4190208 from rfl]
    by_cases hgt : 4190208 < (r.toNat : Int) - (a1.toNat : Int) * twoG.toNat
    · have hle : a1.toNat * twoG.toNat ≤ r.toNat := by omega
      simp only [hgt, hle, ↓reduceIte,
        Nat.mod_eq_of_lt (by omega : 2 ^ 64 - (r.toNat - a1.toNat * twoG.toNat) + 4190208 < 2 ^ 64)]
    · simp only [hgt, ↓reduceIte]
      split
      · rw [show 2 ^ 64 - (r.toNat - a1.toNat * twoG.toNat) + 4190208 =
          (4190208 + (a1.toNat : Int) * twoG.toNat - r.toNat).toNat + 1 * 2 ^ 64 by omega,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      · rw [show 2 ^ 64 - (2 ^ 64 - a1.toNat * twoG.toNat + r.toNat) + 4190208 =
          (4190208 + (a1.toNat : Int) * twoG.toNat - r.toNat).toNat by omega,
          Nat.mod_eq_of_lt (by omega)]
  have hbit : (((4190208 : UInt64) - raw) >>> 63).toNat =
      if 4190208 < (r.toNat : Int) - (a1.toNat : Int) * twoG.toNat then 1 else 0 := by
    rw [UInt64.toNat_shiftRight, hqsub, show (63 : UInt64).toNat % 64 = 63 by decide,
      Nat.shiftRight_eq_div_pow]
    split <;> omega
  have hmask := u64_and_mask (((4190208 : UInt64) - raw) >>> 63) (by
    rw [hbit]
    split <;> simp) 8380417
  rw [hbit, show (8380417 : UInt64).toNat = 8380417 from rfl] at hmask
  change (bitsToInt64
    (raw - ((8380417 : UInt64) &&& ((0 : UInt64) - ((4190208 : UInt64) - raw) >>> 63)))).toInt = _
  rw [bitsToInt64_toInt_eq, UInt64.toNat_sub, hmask, hraw]
  by_cases hgt : 4190208 < (r.toNat : Int) - (a1.toNat : Int) * twoG.toNat
  · have hle : a1.toNat * twoG.toNat ≤ r.toNat := by omega
    simp only [hgt, hle, ↓reduceIte]
    rw [Nat.mod_eq_of_lt (by omega : 2 ^ 64 - 8380417 + (r.toNat - a1.toNat * twoG.toNat) < 2 ^ 64)]
    split <;> omega
  · simp only [hgt, ↓reduceIte, Nat.zero_ne_one]
    split
    · rw [show 2 ^ 64 - 0 + (r.toNat - a1.toNat * twoG.toNat) =
        (r.toNat - a1.toNat * twoG.toNat) + 1 * 2 ^ 64 by omega,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      split <;> omega
    · rw [Nat.sub_zero,
        show 2 ^ 64 + (2 ^ 64 - a1.toNat * twoG.toNat + r.toNat) =
          (2 ^ 64 - a1.toNat * twoG.toNat + r.toNat) + 1 * 2 ^ 64 by omega,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      split <;> omega

private theorem decompose_u64 (r gamma2 : UInt64) (hr : r.toNat < qNat)
    (hg : gamma2.toNat = 95232 ∨ gamma2.toNat = 261888) :
    let t := (r + 127) >>> 7
    let q0 := (t * 11275 + 8388608) >>> 24
    let a1 := if gamma2 == 95232 then q0 &&& ~~~((0 : UInt64) - ((43 : UInt64) - q0) >>> 63)
      else ((t * 1025 + 2097152) >>> 22) &&& 15
    let twoG : UInt64 := if gamma2 == 95232 then 190464 else 523776
    let raw := r - a1 * twoG
    let wrapMask := (0 : UInt64) - ((qHalf - raw) >>> 63)
    a1.toNat = (decomposeSpec r.toNat gamma2.toNat).high ∧
      (bitsToInt64 (raw - (q &&& wrapMask))).toInt = (decomposeSpec r.toNat gamma2.toNat).low := by
  unfold qNat at hr
  dsimp only
  have ht : ((r + 127) >>> 7).toNat = (r.toNat + 127) / 128 := by
    rw [UInt64.toNat_shiftRight, UInt64.toNat_add, show (127 : UInt64).toNat = 127 from rfl,
      Nat.mod_eq_of_lt (by omega), show (7 : UInt64).toNat % 64 = 7 by decide,
          Nat.shiftRight_eq_div_pow]
  have htLe : (r.toNat + 127) / 128 ≤ 65472 := by omega
  by_cases hg95 : gamma2 = 95232
  · rw [hg95]
    simp only [beq_self_eq_true, ↓reduceIte, show (95232 : UInt64).toNat = 95232 from rfl]
    let q0 := (((r + 127) >>> 7) * 11275 + 8388608) >>> 24
    have hmulLt : ((r + 127) >>> 7).toNat * 11275 < 2 ^ 64 := by
      rw [ht]
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 11275 htLe) (by decide)
    have hmulEq : (((r + 127) >>> 7) * 11275).toNat = (r.toNat + 127) / 128 * 11275 := by
      rw [UInt64.toNat_mul, show (11275 : UInt64).toNat = 11275 from rfl, Nat.mod_eq_of_lt hmulLt,
        ht]
    have haddLt : (r.toNat + 127) / 128 * 11275 + 8388608 < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_right 11275 htLe) 8388608)
          (by decide)
    have hq0 : q0.toNat = ((r.toNat + 127) / 128 * 11275 + 2 ^ 23) / 2 ^ 24 := by
      dsimp only [q0]
      rw [UInt64.toNat_shiftRight, UInt64.toNat_add, hmulEq,
        show (8388608 : UInt64).toNat = 8388608 from rfl, Nat.mod_eq_of_lt haddLt,
        show (24 : UInt64).toNat % 64 = 24 by decide, Nat.shiftRight_eq_div_pow]
    have hct := decompose_ct_95232_eq r.toNat hr
    have hdec := decompose_correct r.toNat 95232 hr (Or.inl rfl)
    dsimp only [qNat] at hct hdec
    have hq0B : q0.toNat ≤ 44 := by
      rw [hq0]
      have hm := Nat.div_add_mod ((r.toNat + 127) / 128 * 11275 + 2 ^ 23) (2 ^ 24)
      have h128 := Nat.div_add_mod (r.toNat + 127) 128
      omega
    have hbit : (((43 : UInt64) - q0) >>> 63).toNat = if q0.toNat < 44 then 0 else 1 := by
      rw [UInt64.toNat_shiftRight, UInt64.toNat_sub, show (43 : UInt64).toNat = 43 from rfl,
        show (63 : UInt64).toNat % 64 = 63 by decide, Nat.shiftRight_eq_div_pow]
      split
      · rw [show 2 ^ 64 - q0.toNat + 43 = 43 - q0.toNat + 1 * 2 ^ 64 by omega,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        omega
      · rw [Nat.mod_eq_of_lt (by omega)]
        omega
    let a1Nat := if ((r.toNat + 127) / 128 * 11275 + 2 ^ 23) / 2 ^ 24 < 44 then
        ((r.toNat + 127) / 128 * 11275 + 2 ^ 23) / 2 ^ 24 else 0
    have ha1Eq : (q0 &&& ~~~((0 : UInt64) - ((43 : UInt64) - q0) >>> 63)).toNat = a1Nat := by
      rw [u64_and_not_mask _ (by
        rw [hbit]
        split <;> simp), hbit, hq0]
      dsimp only [a1Nat]
      split <;> simp [*]
    have ha1Lt : a1Nat < 44 := by
      dsimp only [a1Nat]
      rw [hct.1]
      exact hdec.1
    have hlo : -95232 ≤ (r.toNat : Int) - (a1Nat : Int) * 190464 ∧
        (r.toNat : Int) - (a1Nat : Int) * 190464 < qNat := by
      have hh := hdec.2.1
      dsimp only [qNat]
      rw [← hct.2] at hh
      dsimp only [a1Nat]
      split at hh <;> omega
    have hlo' : -((190464 : UInt64).toNat / 2 : Int) ≤ (r.toNat : Int) -
        ((q0 &&& ~~~((0 : UInt64) - ((43 : UInt64) - q0) >>> 63)).toNat : Int) *
            (190464 : UInt64).toNat ∧
        (r.toNat : Int) - ((q0 &&& ~~~((0 : UInt64) - ((43 : UInt64) - q0) >>> 63)).toNat : Int) *
          (190464 : UInt64).toNat < qNat := by
      rw [ha1Eq]
      exact hlo
    have htail := decompose_tail_u64 r _ 190464 hr (Or.inl rfl) (by
      rw [ha1Eq]
      omega) hlo'
    refine ⟨
      by
        rw [ha1Eq]
        exact hct.1,
      ?_⟩
    rw [htail, ha1Eq]
    exact hct.2
  · have hg26 : gamma2.toNat = 261888 := by
      rcases hg with h1 | h2
      · exact absurd (UInt64.toNat_inj.mp h1) hg95
      · exact h2
    have hbeq : (gamma2 == 95232) = false := Bool.eq_false_iff.mpr (fun h => hg95 (beq_iff_eq.mp h))
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte, hg26]
    have hmulLt : ((r + 127) >>> 7).toNat * 1025 < 2 ^ 64 := by
      rw [ht]
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 1025 htLe) (by decide)
    have hmulEq : (((r + 127) >>> 7) * 1025).toNat = (r.toNat + 127) / 128 * 1025 := by
      rw [UInt64.toNat_mul, show (1025 : UInt64).toNat = 1025 from rfl, Nat.mod_eq_of_lt hmulLt, ht]
    have haddLt : (r.toNat + 127) / 128 * 1025 + 2097152 < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_right 1025 htLe) 2097152) (by decide)
    have ha1Nat : ((((r + 127) >>> 7) * 1025 + 2097152) >>> 22 &&& 15).toNat =
        ((r.toNat + 127) / 128 * 1025 + 2 ^ 21) / 2 ^ 22 &&& 15 := by
      rw [UInt64.toNat_and, UInt64.toNat_shiftRight, UInt64.toNat_add, hmulEq,
        show (2097152 : UInt64).toNat = 2097152 from rfl, Nat.mod_eq_of_lt haddLt,
        show (22 : UInt64).toNat % 64 = 22 by decide,
        Nat.shiftRight_eq_div_pow, show (15 : UInt64).toNat = 15 from rfl]
    have hct := decompose_ct_261888_eq r.toNat hr
    have hdec := decompose_correct r.toNat 261888 hr (Or.inr rfl)
    dsimp only [qNat] at hct hdec
    have ha1Lt : ((((r + 127) >>> 7) * 1025 + 2097152) >>> 22 &&& 15).toNat < 16 := by
      rw [ha1Nat, hct.1]
      exact hdec.1
    have hlo : -261888 ≤ (r.toNat : Int) -
        (((((r + 127) >>> 7) * 1025 + 2097152) >>> 22 &&& 15).toNat : Int) * 523776 ∧
        (r.toNat : Int) -
            (((((r + 127) >>> 7) * 1025 + 2097152) >>> 22 &&& 15).toNat : Int) * 523776 < qNat := by
      rw [ha1Nat, hct.1]
      unfold qNat
      have := hdec.2.1
      rw [← hct.2] at this
      split at this <;> omega
    have htail := decompose_tail_u64 r _ 523776 hr (Or.inr rfl) (by omega) hlo
    refine ⟨by rw [ha1Nat, hct.1], ?_⟩
    rw [htail, ha1Nat]
    exact hct.2

private theorem makeHint_s1_u64 (z : Int64) (r gamma2 : UInt64)
    (h : r.toNat < qNat ∧ (gamma2.toNat = 95232 ∨ gamma2.toNat = 261888) ∧
      -(gamma2.toNat : Int) ≤ z.toInt ∧ z.toInt ≤ (gamma2.toNat : Int)) :
    let sumSigned := bitsToInt64 r + z
    let s1 := bitsToUInt64 sumSigned + (q &&& ((0 : UInt64) - (bitsToUInt64 sumSigned) >>> 63))
    s1.toNat < 2 * qNat ∧ condSubQSpec s1.toNat = (((r.toNat : Int) + z.toInt) % qNat).toNat := by
  unfold condSubQSpec q qNat at *
  dsimp only
  rcases h with ⟨hr, hg, hz1, hz2⟩
  have hSumInt : (bitsToInt64 r + z).toInt = (r.toNat : Int) + z.toInt := by
    rw [Int64.toInt_add, bitsToInt64_toInt_eq]
    simp only [show r.toNat < 2 ^ 63 by omega, ↓reduceIte]
    rcases hg with h1 | h2 <;> exact Int.bmod_eq_of_le (by omega) (by omega)
  have hbi : (bitsToInt64 (bitsToUInt64 (bitsToInt64 r + z))).toInt = (r.toNat : Int) + z.toInt :=
    hSumInt
  have hs := ctWrapAdd_u64 (bitsToUInt64 (bitsToInt64 r + z)) 8380417 ((r.toNat : Int) + z.toInt)
    (by
      have h8 : (8380417 : UInt64).toNat = 8380417 := rfl
      rcases hg with h1 | h2 <;> omega)
    (by decide) hbi (fun hlt => by
      have h8 : (8380417 : UInt64).toNat = 8380417 := rfl
      rcases hg with h1 | h2 <;> omega)
  have hcastQ : ((8380417 : Nat) : Int) = 8380417 := rfl
  rw [show (8380417 : UInt64).toNat = 8380417 from rfl, hcastQ] at hs
  rw [hs]
  rcases hg with h1 | h2 <;> (
    by_cases hneg : (r.toNat : Int) + z.toInt < 0
    · simp only [hneg, ↓reduceIte]
      have hlt : ((r.toNat : Int) + z.toInt + 8380417).toNat < 8380417 := by omega
      simp only [hlt, ↓reduceIte]
      have hm : ((r.toNat : Int) + z.toInt + 8380417) % 8380417 =
          (r.toNat : Int) + z.toInt + 8380417 :=
        Int.emod_eq_of_lt (by omega) (by omega)
      rw [← Int.add_mul_emod_self_right _ (-1) 8380417] at hm
      rw [show ((r.toNat : Int) + z.toInt + 8380417) + (-1) * 8380417 = (r.toNat : Int) + z.toInt by
        omega] at hm
      exact ⟨
        by omega,
        by
          change _ = (((r.toNat : Int) + z.toInt) % (8380417 : Int)).toNat
          rw [hm]⟩
    · simp only [hneg, ↓reduceIte]
      refine ⟨by omega, ?_⟩
      change _ = (((r.toNat : Int) + z.toInt) % (8380417 : Int)).toNat
      split
      · next hlt =>
        have hbd : (r.toNat : Int) + z.toInt < 8380417 := by omega
        have hm : ((r.toNat : Int) + z.toInt) % (8380417 : Int) = (r.toNat : Int) + z.toInt :=
          Int.emod_eq_of_lt (by omega) hbd
        rw [hm]
      · next hge =>
        have hm : ((r.toNat : Int) + z.toInt - 8380417) % (8380417 : Int) =
            (r.toNat : Int) + z.toInt - 8380417 :=
          Int.emod_eq_of_lt (by omega) (by omega)
        rw [← Int.add_mul_emod_self_right _ 1 8380417, Int.one_mul,
          show ((r.toNat : Int) + z.toInt - 8380417) + 8380417 = (r.toNat : Int) + z.toInt by
              omega] at hm
        rw [hm]
        omega)

private theorem useHint_u64 (h : UInt64) (d : SplitCoeff) (gamma2 : UInt64)
    (hh : h.toNat ≤ 1) (hg : gamma2.toNat = 95232 ∨ gamma2.toNat = 261888)
    (hd : d.high.toNat < (qNat - 1) / (2 * gamma2.toNat) ∧
      -(gamma2.toNat : Int) ≤ d.low.toInt ∧ d.low.toInt ≤ (gamma2.toNat : Int)) :
    let m : UInt64 := (44 : UInt64) - (gamma2 >>> 17) * 28
    let posBit := (bitsToUInt64 ((0 : Int64) - d.low)) >>> 63
    let next := d.high + 1
    let inc := next &&& ((0 : UInt64) - ((next - m) >>> 63))
    let prevRaw := d.high - 1
    let dec := prevRaw + (m &&& ((0 : UInt64) - (prevRaw >>> 63)))
    let posMask := (0 : UInt64) - posBit
    let step := (inc &&& posMask) ||| (dec &&& ~~~posMask)
    let hMask := (0 : UInt64) - h
    let out := (step &&& hMask) ||| (d.high &&& ~~~hMask)
    let mNat := (qNat - 1) / (2 * gamma2.toNat)
    out.toNat = (if h.toNat == 1 then
      if 0 < d.low.toInt then (d.high.toNat + 1) % mNat else (d.high.toNat + mNat - 1) % mNat
      else d.high.toNat) ∧ out.toNat < mNat := by
  unfold qNat at *
  dsimp only
  rcases hd with ⟨hdH, hdL1, hdL2⟩
  let m : UInt64 := (44 : UInt64) - (gamma2 >>> 17) * 28
  have hmVal : m.toNat = 8380416 / (2 * gamma2.toNat) := by
    rcases hg with h1 | h2
    · obtain rfl : gamma2 = 95232 := UInt64.toNat_inj.mp h1
      decide
    · obtain rfl : gamma2 = 261888 := UInt64.toNat_inj.mp h2
      decide
  have hmCases : m.toNat = 44 ∨ m.toNat = 16 := by
    rw [hmVal]
    rcases hg with h1 | h2 <;> (first | rw [h1] | rw [h2]) <;> decide
  have hdHLt : d.high.toNat < m.toNat := by
    rw [hmVal]
    exact hdH
  have hnegLow : ((0 : Int64) - d.low).toInt = -d.low.toInt := by
    rw [Int64.toInt_sub, show (0 : Int64).toInt = 0 from rfl, Int.zero_sub]
    rcases hg with h1 | h2 <;> exact Int.bmod_eq_of_le (by omega) (by omega)
  have hposBit : ((bitsToUInt64 ((0 : Int64) - d.low)) >>> 63).toNat =
      if 0 < d.low.toInt then 1 else 0 := by
    rw [UInt64.toNat_shiftRight, show (63 : UInt64).toNat % 64 = 63 by decide,
      Nat.shiftRight_eq_div_pow,
      bitsToUInt64_toNat_eq, hnegLow]
    rcases hg with h1 | h2 <;> split <;> split <;> omega
  have hnext : (d.high + 1).toNat = d.high.toNat + 1 := by
    rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by rcases hmCases with h | h <;> omega)]
  have hincBit : ((d.high + 1 - m) >>> 63).toNat = if d.high.toNat + 1 < m.toNat then 1 else 0 := by
    rw [UInt64.toNat_shiftRight, UInt64.toNat_sub, hnext,
      show (63 : UInt64).toNat % 64 = 63 by decide, Nat.shiftRight_eq_div_pow]
    rcases hmCases with hm1 | hm1 <;> (
      rw [hm1]
      split <;> (try rw [Nat.mod_eq_of_lt (by omega)]) <;> omega)
  have hinc : ((d.high + (1 : UInt64)) &&& ((0 : UInt64) - (d.high + 1 - m) >>> 63)).toNat =
      (d.high.toNat + 1) % m.toNat := by
    rw [u64_and_mask _ (by
      rw [hincBit]
      split <;> simp), hincBit, hnext]
    by_cases hlt : d.high.toNat + 1 < m.toNat
    · simp [hlt, Nat.mod_eq_of_lt hlt]
    · have : d.high.toNat + 1 = m.toNat := by omega
      simp [this]
  have hdec : ((d.high - (1 : UInt64)) + (m &&& ((0 : UInt64) - (d.high - 1) >>> 63))).toNat =
      (d.high.toNat + m.toNat - 1) % m.toNat := by
    have := ctSubWrap_u64 d.high 1 m (by rcases hmCases with h | h <;> omega) (by decide)
      (by rcases hmCases with h | h <;> omega) (by
        rw [show (1 : UInt64).toNat = 1 from rfl]
        rcases hmCases with h | h <;> omega)
    rw [this]
    simp only [show (1 : UInt64).toNat = 1 from rfl]
    split
    · have : d.high.toNat = 0 := by omega
      rw [this, Nat.zero_add, Nat.mod_eq_of_lt (by rcases hmCases with h | h <;> omega)]
    · rw [show d.high.toNat + m.toNat - 1 = (d.high.toNat - 1) + 1 * m.toNat by omega,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have hstep : (((d.high + (1 : UInt64) &&& ((0 : UInt64) - (d.high + 1 - m) >>> 63)) &&&
        ((0 : UInt64) - (bitsToUInt64 ((0 : Int64) - d.low)) >>> 63)) |||
      (((d.high - (1 : UInt64)) + (m &&& ((0 : UInt64) - (d.high - 1) >>> 63))) &&&
        ~~~((0 : UInt64) - (bitsToUInt64 ((0 : Int64) - d.low)) >>> 63))).toNat =
      if 0 < d.low.toInt then (d.high.toNat + 1) % m.toNat else
          (d.high.toNat + m.toNat - 1) % m.toNat := by
    rw [u64_mux _ _ _ (by
      rw [hposBit]
      split <;> simp), hposBit, hinc, hdec]
    by_cases hp : 0 < d.low.toInt <;> simp [hp]
  rw [u64_mux _ _ _ (by omega), hstep, hmVal]
  by_cases h1 : h.toNat = 1
  · simp only [h1, beq_self_eq_true, ↓reduceIte, true_and]
    split <;> exact Nat.mod_lt _ (by
      rw [← hmVal]
      rcases hmCases with hm1 | hm1 <;> omega)
  · simp only [beq_false_of_ne h1, h1, ↓reduceIte]
    exact ⟨rfl, hdH⟩

section
variable {ℓ : Secrecy}

-- Constant-time FIPS 204 `Power2Round` returning `(r₁, r₀)`.
public mp def power2Round (r : Labeled ℓ UInt64)
    requires r < qNat
    ensures result.high.toNat = (power2RoundSpec r).high ∧
      result.low.toInt = (power2RoundSpec r).low : Labeled ℓ SplitCoeff := do
  let r1 := (r +% 4095) >>> 13
  ⟨r1, bitsToInt64 (r -% r1 *% 8192)⟩

mp prove power2Round by
  vcgen [power2Round]
  case vc1 =>
    simp only [power2Round.Pre, power2Round.Post] at *
    exact power2Round_u64 _ ‹_›
  all_goals
    exfalso
    simp_all

-- Constant-time FIPS 204 `Decompose(r, γ₂)` parameterized by public `γ₂ ∈ {95232, 261888}`.
public mp def decompose (r : Labeled ℓ UInt64) (gamma2 : UInt64)
    requires r < qNat ∧ (gamma2 = 95232 ∨ gamma2 = 261888)
    ensures result.high.toNat = (decomposeSpec r gamma2).high ∧
      result.low.toInt = (decomposeSpec r gamma2).low : Labeled ℓ SplitCoeff := do
  let t := (r +% 127) >>> 7
  let q0 := (t *% 11275 +% 8388608) >>> 24
  let over := 0 -% ((43 -% q0) >>> 63)
  let a195 := q0 &&& ~~~over
  let a126 := ((t *% 1025 +% 2097152) >>> 22) &&& 15
  let a1 := if gamma2 == 95232 then a195 else a126
  let twoG : UInt64 := if gamma2 == 95232 then 190464 else 523776
  let raw := r -% a1 *% twoG
  let wrapMask := 0 -% ((qHalf -% raw) >>> 63)
  ⟨a1, bitsToInt64 (raw -% (q &&& wrapMask))⟩

mp prove decompose by
  vcgen [decompose]
  all_goals try (
    exfalso
    simp_all
    done)
  all_goals
    simp only [decompose.Pre, decompose.Post] at *
    have h := decompose_u64 _ _ ‹_ ∧ _›.1 ‹_ ∧ _›.2
    first
    | (
      simp only [‹(_ == 95232) = true›, ↓reduceIte] at h
      exact h)
    | (have hne := Bool.eq_false_iff.mpr ‹¬ (_ == (95232 : UInt64)) = true›
       simp only [hne, Bool.false_eq_true, ↓reduceIte] at h
       exact h)

-- Constant-time FIPS 204 `HighBits(r, γ₂)`.
public mp def highBits (r : Labeled ℓ UInt64) (gamma2 : UInt64)
    requires r < qNat ∧ (gamma2 = 95232 ∨ gamma2 = 261888)
    ensures result = highBitsSpec r gamma2 ∧ result < (qNat - 1) / (2 * gamma2)
        : Labeled ℓ UInt64 := do
  let d := decompose r gamma2
  d.high

mp prove highBits by
  vcgen [highBits]
  case vc1 =>
    simp only [highBits.Pre, decompose.Pre] at *
    exact ‹_›
  case vc2 =>
    simp only [highBits.Pre, highBits.Post, decompose.Post, highBitsSpec] at *
    have hpre : _ < 8380417 ∧ (_ = 95232 ∨ _ = 261888) := ‹_ < 8380417 ∧ _›
    have hpost : _ = (decomposeSpec _ _).high ∧ _ = (decomposeSpec _ _).low :=
      ‹_ = (decomposeSpec _ _).high ∧ _›
    exact ⟨
      hpost.1,
      by
        rw [hpost.1]
        exact (decompose_correct _ _ hpre.1 hpre.2).1⟩
  all_goals
    exfalso
    simp_all

-- Constant-time FIPS 204 `LowBits(r, γ₂)`.
public mp def lowBits (r : Labeled ℓ UInt64) (gamma2 : UInt64)
    requires r < qNat ∧ (gamma2 = 95232 ∨ gamma2 = 261888)
    ensures result = lowBitsSpec r gamma2 ∧ -(gamma2 : Int) ≤ result ∧ result ≤ (gamma2 : Int)
        : Labeled ℓ Int64 := do
  let d := decompose r gamma2
  d.low

mp prove lowBits by
  vcgen [lowBits]
  case vc1 =>
    simp only [lowBits.Pre, decompose.Pre] at *
    exact ‹_›
  case vc2 =>
    simp only [lowBits.Pre, lowBits.Post, decompose.Post, lowBitsSpec] at *
    have hpre : _ < 8380417 ∧ (_ = 95232 ∨ _ = 261888) := ‹_ < 8380417 ∧ _›
    have hpost : _ = (decomposeSpec _ _).high ∧ _ = (decomposeSpec _ _).low :=
      ‹_ = (decomposeSpec _ _).high ∧ _›
    have hc := decompose_correct _ _ hpre.1 hpre.2
    exact ⟨
      hpost.2,
      by
        rw [hpost.2]
        exact hc.2.1,
      by
        rw [hpost.2]
        exact hc.2.2.1⟩
  all_goals
    exfalso
    simp_all

-- Constant-time FIPS 204 `MakeHint(z, r, γ₂)` returning `0` or `1` without secret branches.
public mp def makeHint (z : Labeled ℓ Int64) (r : Labeled ℓ UInt64) (gamma2 : UInt64)
    requires r < qNat ∧ (gamma2 = 95232 ∨ gamma2 = 261888) ∧ -(gamma2 : Int) ≤ z ∧
        z ≤ (gamma2 : Int)
    ensures result = makeHintSpec z r gamma2 ∧ result ≤ 1 : Labeled ℓ UInt64 := do
  let r1 := highBits r gamma2
  let sumSigned := bitsToInt64 r +% z
  let s1 := bitsToUInt64 sumSigned +% (q &&& (0 -% ((bitsToUInt64 sumSigned) >>> 63)))
  let rz := ctCondSubQ s1
  let v1 := highBits rz gamma2
  let diff := r1 ^^^ v1
  (diff ||| (0 -% diff)) >>> 63

mp prove makeHint by
  vcgen [makeHint]
  case vc1 =>
    simp only [makeHint.Pre, highBits.Pre] at *
    have hpre : _ < 8380417 ∧ (_ = 95232 ∨ _ = 261888) ∧ -(_ : Int) ≤ _ ∧ _ ≤ _ := ‹_›
    exact ⟨hpre.1, hpre.2.1⟩
  case vc2 =>
    simp only [makeHint.Pre, ctCondSubQ.Pre] at *
    have hpre : _ < 8380417 ∧ (_ = 95232 ∨ _ = 261888) ∧ -(_ : Int) ≤ _ ∧ _ ≤ _ := ‹_›
    exact (makeHint_s1_u64 _ _ _ hpre).1
  case vc3 =>
    simp only [makeHint.Pre, highBits.Pre, ctCondSubQ.Post] at *
    have hpre : _ < 8380417 ∧ (_ = 95232 ∨ _ = 261888) ∧ -(_ : Int) ≤ _ ∧ _ ≤ _ := ‹_›
    have hrz : _ = condSubQSpec _ ∧ _ < 8380417 := ‹_›
    exact ⟨hrz.2, hpre.2.1⟩
  case vc4 =>
    simp only [makeHint.Pre, makeHint.Post, highBits.Post, ctCondSubQ.Post] at *
    have hpre : _ < 8380417 ∧ (_ = 95232 ∨ _ = 261888) ∧ -(_ : Int) ≤ _ ∧ _ ≤ _ := ‹_›
    have hs1 := (makeHint_s1_u64 _ _ _ hpre).2
    unfold bitsToInt64 bitsToUInt64 q at hs1
    have hbe : ∀ a b : UInt64, (a != b) = (a.toNat != b.toNat) := fun a b => Bool.eq_iff_iff.mpr (by
      simp only [bne_iff_ne]
      exact ⟨fun h h1 => h (UInt64.toNat_inj.mp h1), fun h h1 => h (congrArg UInt64.toNat h1)⟩)
    rw [xorZeroTest_eq, hbe]
    unfold makeHintSpec
    dsimp only
    rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hpre.1)]
    have hmod : ∀ a b : Int, a.emod b = a % b := fun _ _ => rfl
    rw [hmod, ← hs1]
    have hcongr : ∀ a b c d : Nat, a = c → b = d →
        ((if (a != b) = true then 1 else 0) = if (c != d) = true then 1 else 0) ∧
          (if (a != b) = true then 1 else 0) ≤ 1 := by
      intro a b c d h1 h2
      subst h1 h2
      exact ⟨rfl, by split <;> decide⟩
    refine hcongr _ _ _ _ ?_ ?_
    · exact (‹(_ = _) ∧ _› : (_ = _) ∧ _).1
    · have hv1 : _ = highBitsSpec _ _ ∧ _ := ‹_›
      have hrz : _ = condSubQSpec _ ∧ _ < 8380417 := ‹_›
      rw [hv1.1, hrz.1]
  all_goals
    exfalso
    simp_all

-- Constant-time FIPS 204 `UseHint(h, r, γ₂)` using algebraic modulo-`m` masking.
public mp def useHint (h r : Labeled ℓ UInt64) (gamma2 : UInt64)
    requires h ≤ 1 ∧ r < qNat ∧ (gamma2 = 95232 ∨ gamma2 = 261888)
    ensures result = useHintSpec h r gamma2 ∧ result < (qNat - 1) / (2 * gamma2)
        : Labeled ℓ UInt64 := do
  let d := decompose r gamma2
  let m : UInt64 := 44 -% (gamma2 >>> 17) *% 28
  let posBit := (bitsToUInt64 (0 -% d.low)) >>> 63
  let next := d.high +% 1
  let inc := next &&& (0 -% ((next -% m) >>> 63))
  let prevRaw := d.high -% 1
  let dec := prevRaw +% (m &&& (0 -% (prevRaw >>> 63)))
  let posMask := 0 -% posBit
  let step := (inc &&& posMask) ||| (dec &&& ~~~posMask)
  let hMask := 0 -% h
  (step &&& hMask) ||| (d.high &&& ~~~hMask)

mp prove useHint by
  vcgen [useHint]
  case vc1 =>
    simp only [useHint.Pre, decompose.Pre] at *
    exact ‹_ ≤ 1 ∧ _›.2
  case vc2 =>
    simp only [useHint.Pre, useHint.Post, decompose.Post] at *
    have hp : _ ≤ 1 ∧ _ < qNat ∧ (_ = 95232 ∨ _ = 261888) := ‹_›
    have hd : _ = (decomposeSpec _ _).high ∧ _ = (decomposeSpec _ _).low := ‹_›
    have hc := decompose_correct _ _ hp.2.1 hp.2.2
    have hu := useHint_u64 _ _ _ hp.1 hp.2.2 ⟨
      by
        rw [hd.1]
        exact hc.1,
      by
        rw [hd.2]
        exact hc.2.1,
      by
        rw [hd.2]
        exact hc.2.2.1⟩
    unfold useHintSpec
    dsimp only
    rw [← hd.1, ← hd.2]
    exact hu
  all_goals
    exfalso
    simp_all

end

/-! ## Stage 3: Constant-time 256-point NTT, Inverse NTT, and polynomial operations -/

@[expose] public def rNat : Nat := 2 ^ 32
@[expose] public def inv256Nat : Nat := 8347681
@[expose] public def invRNat : Nat := 8265825

/-- Bit-reversal on 8-bit indices `0..255` for FIPS 204 NTT twiddle ordering. -/
@[expose] public def bitRev8 (n : Nat) : Nat :=
  ((n &&& 1) <<< 7) ||| ((n &&& 2) <<< 5) ||| ((n &&& 4) <<< 3) ||| ((n &&& 8) <<< 1) |||
  ((n &&& 16) >>> 1) ||| ((n &&& 32) >>> 3) ||| ((n &&& 64) >>> 5) ||| ((n &&& 128) >>> 7)

/-- Fuel-bounded modular exponentiation for kernel-reducible twiddle generation. -/
@[expose] public def modPowAux : Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _, acc => acc
  | f + 1, b, e, m, acc =>
      if e = 0 then acc
      else modPowAux f ((b * b) % m) (e / 2) m (if e % 2 = 1 then (acc * b) % m else acc)

private theorem modPowAux_lt : ∀ f b e m acc, 0 < m → acc < m → modPowAux f b e m acc < m
  | 0, _, _, _, _, _, h => h
  | f + 1, b, e, m, acc, hm, h => by
      unfold modPowAux
      by_cases he : e = 0
      · simp [he, h]
      · simp only [he, ↓reduceIte]
        apply modPowAux_lt f _ _ m _ hm
        by_cases h1 : e % 2 = 1 <;> simp [h1]
        · exact Nat.mod_lt _ hm
        · exact h

private theorem modPowAux_eq : ∀ f b e m acc, e < 2 ^ f → 1 < m → acc < m →
    modPowAux f b e m acc = (acc * b ^ e) % m
  | 0, _, e, _, _, he, _, hacc => by
      have : e = 0 := by omega
      subst this
      simp [modPowAux, Nat.mod_eq_of_lt hacc]
  | f + 1, b, e, m, acc, he, hm, hacc => by
      unfold modPowAux
      by_cases he0 : e = 0
      · subst he0
        simp [Nat.mod_eq_of_lt hacc]
      · simp only [he0, ↓reduceIte]
        have heHalf : e / 2 < 2 ^ f := by omega
        have hacc' : (if e % 2 = 1 then (acc * b) % m else acc) < m := by
          by_cases h1 : e % 2 = 1 <;> simp [h1]
          · exact Nat.mod_lt _ (by omega)
          · exact hacc
        rw [modPowAux_eq f ((b * b) % m) (e / 2) m _ heHalf hm hacc']
        have hsq : ((b * b) % m) ^ (e / 2) % m = (b ^ 2) ^ (e / 2) % m := by
          rw [← Nat.pow_mod, ← Nat.pow_two, Nat.pow_mod]
        by_cases hod : e % 2 = 1
        · simp only [hod, ↓reduceIte]
          calc ((acc * b) % m * ((b * b) % m) ^ (e / 2)) % m
              = (((acc * b % m) % m) * (((b * b % m) ^ (e / 2)) % m)) % m := by rw [Nat.mul_mod]
            _ = ((acc * b % m) * ((b ^ 2) ^ (e / 2) % m)) % m := by rw [Nat.mod_mod, hsq]
            _ = (acc * b * (b ^ 2) ^ (e / 2)) % m := by rw [← Nat.mul_mod]
            _ = (acc * (b ^ (2 * (e / 2)) * b)) % m := by
              rw [← Nat.pow_mul, Nat.mul_assoc, Nat.mul_comm b]
            _ = (acc * b ^ e) % m := by rw [← Nat.pow_succ, show (2 * (e / 2)).succ = e by omega]
        · simp only [hod, ↓reduceIte]
          have hev : e = 2 * (e / 2) := by omega
          calc (acc * ((b * b) % m) ^ (e / 2)) % m
              = ((acc % m) * (((b * b) % m) ^ (e / 2) % m)) % m := by rw [Nat.mul_mod]
            _ = ((acc % m) * ((b ^ 2) ^ (e / 2) % m)) % m := by rw [hsq]
            _ = (acc * (b ^ 2) ^ (e / 2)) % m := by rw [← Nat.mul_mod]
            _ = (acc * b ^ e) % m := by rw [← Nat.pow_mul, ← hev]

/-- Standard-domain NTT twiddle factor `ζ^(bitRev8 k) mod q`. -/
@[expose] public def zetaStd (k : Nat) : Nat := modPowAux 9 nttZeta (bitRev8 k) qNat 1

/-- Montgomery-domain NTT twiddle factor `(ζ^(bitRev8 k) * 2^32) mod q`. -/
@[expose] public def zetaMont (k : Nat) : Nat := (zetaStd k * rNat) % qNat

/-- FIPS 204 precomputed Montgomery-domain twiddle factor table. -/
mp table zetasTab : Arr UInt64 256 := Arr.ofFn fun i => (zetaMont i).toUInt64

public theorem zetasTab_get (i : Nat) (hi : i < 256) : (zetasTab[i]'hi).toNat = zetaMont i := by
  rw [zetasTab.get i hi]
  have hm : zetaMont i < qNat := Nat.mod_lt _ (by decide)
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans hm (by decide))]

public theorem zetaStd_lt (k : Nat) : zetaStd k < qNat :=
  modPowAux_lt 9 _ _ qNat 1 (by decide) (by decide)

private theorem zeta_1753_256 : modPowAux 9 1753 256 qNat 1 = qNat - 1 := by decide
private theorem bitRev8_sum : ∀ s < 8, ∀ blk < 2 ^ s,
    bitRev8 (2 ^ s + blk) + bitRev8 (2 * 2 ^ s - 1 - blk) = 256 := by decide

private theorem bitRev8_lt (n : Nat) : bitRev8 n < 256 := by
  have _ : (n &&& 1) ≤ 1 := Nat.and_le_right
  have _ : (n &&& 2) ≤ 2 := Nat.and_le_right
  have _ : (n &&& 4) ≤ 4 := Nat.and_le_right
  have _ : (n &&& 8) ≤ 8 := Nat.and_le_right
  have _ : (n &&& 16) ≤ 16 := Nat.and_le_right
  have _ : (n &&& 32) ≤ 32 := Nat.and_le_right
  have _ : (n &&& 64) ≤ 64 := Nat.and_le_right
  have _ : (n &&& 128) ≤ 128 := Nat.and_le_right
  change bitRev8 n < 2 ^ 8
  unfold bitRev8
  simp only [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  repeat' apply Nat.or_lt_two_pow
  all_goals omega

/-- Forward and inverse twiddle factors at paired indices multiply to `-1 mod q`. -/
public theorem zeta_pair_ok (s : Nat) (hs : s < 8) (blk : Nat) (hblk : blk < 2 ^ s) :
    (zetaStd (2 ^ s + blk) * zetaStd (2 * 2 ^ s - 1 - blk)) % qNat = qNat - 1 := by
  unfold zetaStd nttZeta
  have ha : bitRev8 (2 ^ s + blk) < 2 ^ 9 := Nat.lt_trans (bitRev8_lt _) (by decide)
  have hb : bitRev8 (2 * 2 ^ s - 1 - blk) < 2 ^ 9 := Nat.lt_trans (bitRev8_lt _) (by decide)
  rw [modPowAux_eq 9 _ _ qNat 1 ha (by decide) (by decide),
    modPowAux_eq 9 _ _ qNat 1 hb (by decide) (by decide),
    Nat.one_mul, Nat.one_mul, Nat.mul_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.mul_mod,
    ← Nat.pow_add, bitRev8_sum s hs blk hblk]
  have h256 := modPowAux_eq 9 1753 256 qNat 1 (by decide) (by decide) (by decide)
  rw [Nat.one_mul, zeta_1753_256] at h256
  exact h256.symm

/-- Predicate asserting all 256 coefficients of a polynomial array are canonical modulo `q`. -/
@[expose] public def PolyValid (a : Arr UInt64 256) : Prop :=
  ∀ j, (hj : j < 256) → (a[j]'hj).toNat < qNat

/-- View a 256-word polynomial array as a function `Nat → Nat`. -/
@[expose] public def polyArrFn (a : Arr UInt64 256) (j : Nat) : Nat :=
  if h : j < 256 then (a[j]'h).toNat else 0

/-- Pure specification of layer `s ∈ [0, 7]` of FIPS 204 forward `NTT`. -/
@[expose] public def nttLayerSpec (s : Nat) (p : Nat → Nat) (j : Nat) : Nat :=
  if (j / 2 ^ (7 - s)) % 2 = 0 then
    (p j + zetaStd (2 ^ s + j / (2 * 2 ^ (7 - s))) * p (j + 2 ^ (7 - s))) % qNat
  else
    (p (j - 2 ^ (7 - s)) + qNat - (zetaStd (2 ^ s + j / (2 * 2 ^ (7 - s))) * p j) % qNat) % qNat

/-- Pure specification of layer `s ∈ [0, 7]` (inverse order) of FIPS 204 `InvNTT`. -/
@[expose] public def invNttLayerSpec (s : Nat) (p : Nat → Nat) (j : Nat) : Nat :=
  if (j / 2 ^ (7 - s)) % 2 = 0 then (p j + p (j + 2 ^ (7 - s))) % qNat
  else (zetaStd (2 * 2 ^ s - 1 - j / (2 * 2 ^ (7 - s))) * (p j + qNat - p (j - 2 ^ (7 - s)))) % qNat

@[expose] public def nttFrom : Nat → (Nat → Nat) → (Nat → Nat)
  | 0, p => p
  | s + 1, p => nttLayerSpec s (nttFrom s p)

@[expose] public def invNttPartial : Nat → (Nat → Nat) → (Nat → Nat)
  | 0, p => p
  | m + 1, p => invNttPartial m (invNttLayerSpec m p)

@[expose] public def invNttLoops : Nat → (Nat → Nat) → (Nat → Nat)
  | 0, p => p
  | k + 1, p => invNttLayerSpec (7 - k) (invNttLoops k p)

/-- Pure specification of forward 256-point `NTT`. -/
@[expose] public def nttSpec (p : Nat → Nat) : Nat → Nat := nttFrom 8 p

/-- Pure specification of inverse 256-point `InvNTT` including scaling by `256⁻¹ mod q`. -/
@[expose] public def invNttSpec (p : Nat → Nat) (j : Nat) : Nat :=
  (invNttLoops 8 p j * inv256Nat) % qNat

/-- Pure specification of schoolbook negacyclic polynomial multiplication in `Z_q[X]/(X^256 +
  1)`. -/
@[expose] public def negacyclicMulSpec (f g : Nat → Nat) (k : Nat) : Nat :=
  let sumMod := (List.range 256).foldl
    (fun (acc : Int) i =>
      if i ≤ k then (acc + (f i : Int) * (g (k - i) : Int)) % qNat
      else (acc - (f i : Int) * (g (256 + k - i) : Int)) % qNat) 0
  (sumMod % qNat).toNat

/-- Pure infinity-norm bound check on centered canonical residues mod `q`. -/
@[expose] public def polyNormOkSpec (p : Nat → Nat) (bound : Nat) : Prop :=
  ∀ j < 256, min (p j) (qNat - p j) < bound

private theorem nttLayer_lt (s : Nat) (p : Nat → Nat) (j : Nat) : nttLayerSpec s p j < qNat := by
  unfold nttLayerSpec
  split <;> exact Nat.mod_lt _ (by decide)

private theorem invNttLayer_lt (s : Nat) (p : Nat → Nat) (j : Nat)
    : invNttLayerSpec s p j < qNat := by
  unfold invNttLayerSpec
  split <;> exact Nat.mod_lt _ (by decide)

private theorem nttFrom_lt : ∀ s p j, (∀ i < 256, p i < qNat) → j < 256 → nttFrom s p j < qNat
  | 0, _, _, hp, hj => hp _ hj
  | s + 1, _, j, _, _ => nttLayer_lt s _ j

private theorem partner_idx_facts (s j : Nat) (hs : s < 8) (hj : j < 256) :
    let h := 2 ^ (7 - s)
    (j / (2 * h) < 2 ^ s) ∧
    ((j / h) % 2 = 0 → j + h < 256 ∧ ((j + h) / h) % 2 = 1 ∧ (j + h) / (2 * h) = j / (2 * h) ∧
      (j + h) - h = j) ∧
    ((j / h) % 2 = 1 → j - h < 256 ∧ h ≤ j ∧ ((j - h) / h) % 2 = 0 ∧
      (j - h) / (2 * h) = j / (2 * h) ∧ (j - h) + h = j) := by
  have hhPos : 0 < 2 ^ (7 - s) := Nat.pow_pos (by decide)
  have h256 : 2 ^ s * (2 * 2 ^ (7 - s)) = 256 := by
    calc 2 ^ s * (2 * 2 ^ (7 - s)) = 2 ^ s * (2 ^ 1 * 2 ^ (7 - s)) := by simp
      _ = 2 ^ (s + (1 + (7 - s))) := by rw [← Nat.pow_add, ← Nat.pow_add]
      _ = 2 ^ 8 := by rw [show s + (1 + (7 - s)) = 8 by omega]
      _ = 256 := by decide
  have hjLt : j < (2 * 2 ^ (7 - s)) * 2 ^ s := by
    rw [Nat.mul_comm, h256]
    exact hj
  refine ⟨Nat.div_lt_of_lt_mul hjLt, ?_, ?_⟩
  · intro hev
    have hq2 : j / (2 * 2 ^ (7 - s)) = (j / 2 ^ (7 - s)) / 2 := by
      rw [Nat.mul_comm, ← Nat.div_div_eq_div_mul]
    have hrem : j % (2 * 2 ^ (7 - s)) < 2 ^ (7 - s) := by
      have hdiv2 : 2 * (j / (2 * 2 ^ (7 - s))) = j / 2 ^ (7 - s) := by omega
      have h1 := Nat.div_add_mod j (2 * 2 ^ (7 - s))
      have h2 := Nat.div_add_mod j (2 ^ (7 - s))
      have h3 : 2 * 2 ^ (7 - s) * (j / (2 * 2 ^ (7 - s))) =
          2 ^ (7 - s) * (j / 2 ^ (7 - s)) := by
        calc 2 * 2 ^ (7 - s) * (j / (2 * 2 ^ (7 - s)))
            = 2 ^ (7 - s) * (2 * (j / (2 * 2 ^ (7 - s)))) := by ac_rfl
          _ = 2 ^ (7 - s) * (j / 2 ^ (7 - s)) := by rw [hdiv2]
      have := Nat.mod_lt j hhPos
      omega
    have hsum : (j + 2 ^ (7 - s)) / (2 * 2 ^ (7 - s)) = j / (2 * 2 ^ (7 - s)) := by
      rw [Nat.add_div (by omega)]
      have h1 : j % (2 * 2 ^ (7 - s)) + 2 ^ (7 - s) < 2 * 2 ^ (7 - s) := by omega
      rw [Nat.mod_eq_of_lt (by omega : 2 ^ (7 - s) < 2 * 2 ^ (7 - s)),
        Nat.div_eq_of_lt (by omega : 2 ^ (7 - s) < 2 * 2 ^ (7 - s)), Nat.add_zero]
      simp only [show ¬(2 * 2 ^ (7 - s) ≤ j % (2 * 2 ^ (7 - s)) + 2 ^ (7 - s)) from by omega,
        ↓reduceIte, Nat.add_zero]
    have hdiv : (j + 2 ^ (7 - s)) / 2 ^ (7 - s) = j / 2 ^ (7 - s) + 1 := by
      rw [Nat.add_div_right _ hhPos]
    have hlt : j + 2 ^ (7 - s) < 256 := by
      have hle : j / (2 * 2 ^ (7 - s)) ≤ 2 ^ s - 1 := by
        have := Nat.div_lt_of_lt_mul hjLt
        omega
      have hp1 : 2 * 2 ^ (7 - s) * (j / (2 * 2 ^ (7 - s))) ≤ 2 * 2 ^ (7 - s) * (2 ^ s - 1) :=
        Nat.mul_le_mul_left _ hle
      have hp2 : 2 * 2 ^ (7 - s) * (2 ^ s - 1) + 2 * 2 ^ (7 - s) = 256 := by
        calc 2 * 2 ^ (7 - s) * (2 ^ s - 1) + 2 * 2 ^ (7 - s)
            = 2 * 2 ^ (7 - s) * (2 ^ s - 1 + 1) := by rw [Nat.mul_add, Nat.mul_one]
          _ = 256 := by rw [Nat.sub_add_cancel (Nat.pow_pos (by decide)), Nat.mul_comm, h256]
      have hjEq := Nat.div_add_mod j (2 * 2 ^ (7 - s))
      omega
    exact ⟨hlt, by omega, hsum, by omega⟩
  · intro hod
    have hge : 2 ^ (7 - s) ≤ j := by
      rcases Nat.lt_or_ge j (2 ^ (7 - s)) with hlt | hle
      · exfalso
        rw [Nat.div_eq_of_lt hlt] at hod
        omega
      · exact hle
    have hq2 : j / (2 * 2 ^ (7 - s)) = (j / 2 ^ (7 - s)) / 2 := by
      rw [Nat.mul_comm, ← Nat.div_div_eq_div_mul]
    have hdiv : (j - 2 ^ (7 - s)) / 2 ^ (7 - s) = j / 2 ^ (7 - s) - 1 := by
      have h1 : 1 ≤ j / 2 ^ (7 - s) := Nat.div_pos hge hhPos
      have hde : j = (j / 2 ^ (7 - s)) * 2 ^ (7 - s) + j % 2 ^ (7 - s) := by
        rw [Nat.mul_comm]
        exact (Nat.div_add_mod j _).symm
      have hsub : j - 2 ^ (7 - s) = (j / 2 ^ (7 - s) - 1) * 2 ^ (7 - s) + j % 2 ^ (7 - s) := by
        have hstep : (j / 2 ^ (7 - s) - 1) * 2 ^ (7 - s) + 2 ^ (7 - s) =
            (j / 2 ^ (7 - s)) * 2 ^ (7 - s) := by
          calc (j / 2 ^ (7 - s) - 1) * 2 ^ (7 - s) + 2 ^ (7 - s)
              = (j / 2 ^ (7 - s) - 1) * 2 ^ (7 - s) + 1 * 2 ^ (7 - s) := by rw [Nat.one_mul]
            _ = (j / 2 ^ (7 - s) - 1 + 1) * 2 ^ (7 - s) := (Nat.add_mul _ _ _).symm
            _ = (j / 2 ^ (7 - s)) * 2 ^ (7 - s) := by rw [Nat.sub_add_cancel h1]
        omega
      rw [hsub, Nat.mul_comm (j / _ - 1), Nat.mul_add_div hhPos,
        Nat.div_eq_of_lt (Nat.mod_lt _ hhPos), Nat.add_zero]
    have hsum : (j - 2 ^ (7 - s)) / (2 * 2 ^ (7 - s)) = j / (2 * 2 ^ (7 - s)) := by
      have h2 := Nat.mul_comm 2 (2 ^ (7 - s))
      have hd1 : (j - 2 ^ (7 - s)) / (2 * 2 ^ (7 - s)) = (j - 2 ^ (7 - s)) / 2 ^ (7 - s) / 2 := by
        rw [h2, ← Nat.div_div_eq_div_mul]
      have hrem : j / 2 ^ (7 - s) - 1 = 2 * (j / 2 ^ (7 - s) / 2) := by
        have := Nat.div_add_mod (j / 2 ^ (7 - s)) 2
        omega
      rw [hd1, hdiv, hq2, hrem, Nat.mul_div_right _ (by decide)]
    exact ⟨
      by omega,
      hge,
      by
        rw [hdiv]
        omega,
      hsum,
      by omega⟩

private theorem nat_mod_eq_of_int (a b : Nat) (h : (a : Int) % qNat = (b : Int) % qNat) :
    a % qNat = b % qNat :=
  Int.ofNat.inj (by
    change Int.ofNat (a % qNat) = Int.ofNat (b % qNat)
    rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, Int.natCast_emod, Int.natCast_emod]
    exact h)

private theorem int_add_q (a n : Int) : (a + n) % n = a % n := by
  rw [Int.add_emod, Int.emod_self, Int.add_zero, Int.emod_emod]
private theorem int_add_q_sub (a b n : Int) : (a + n - b) % n = (a - b) % n := by
  rw [show a + n - b = (a - b) + n from by omega, int_add_q]

private theorem invNttLayer_nttLayer (s : Nat) (hs : s < 8) (p : Nat → Nat)
    (j : Nat) (hj : j < 256) :
    invNttLayerSpec s (nttLayerSpec s p) j = (2 * p j) % qNat := by
  have pf := partner_idx_facts s j hs hj
  dsimp only at pf
  unfold invNttLayerSpec nttLayerSpec
  have hblk : j / (2 * 2 ^ (7 - s)) < 2 ^ s := pf.1
  by_cases hev : (j / 2 ^ (7 - s)) % 2 = 0
  · obtain ⟨_, hdiv1, hblk1, hsub1⟩ := pf.2.1 hev
    simp only [hev, ↓reduceIte, hdiv1, hblk1, hsub1, show ¬(1 = 0) from by decide]
    apply nat_mod_eq_of_int
    have hsubLe : zetaStd (2 ^ s + j / (2 * 2 ^ (7 - s))) * p (j + 2 ^ (7 - s)) % qNat ≤ p j +
        qNat :=
      Nat.le_trans (Nat.le_of_lt (Nat.mod_lt _ (by decide))) (Nat.le_add_left _ _)
    have hrhs :
        (↑(p j + qNat -
          zetaStd (2 ^ s + j / (2 * 2 ^ (7 - s))) * p (j + 2 ^ (7 - s)) % qNat) : Int) % qNat =
        (↑(p j) - ↑(zetaStd (2 ^ s + j / (2 * 2 ^ (7 - s)))) * ↑(p (j + 2 ^ (7 - s)))) % qNat := by
      rw [Int.natCast_sub hsubLe, Int.natCast_add, Int.natCast_emod, Int.natCast_mul, int_add_q_sub,
        Int.sub_emod, Int.emod_emod, ← Int.sub_emod]
    rw [Int.natCast_add, Int.add_emod, Int.natCast_emod, Int.emod_emod, Int.natCast_emod,
      Int.emod_emod,
      Int.natCast_add, Int.natCast_mul, hrhs, ← Int.add_emod, Int.natCast_mul]
    congr 1
    omega
  · have hod : (j / 2 ^ (7 - s)) % 2 = 1 := by omega
    obtain ⟨_, _, hdiv0, hblk0, hadd0⟩ := pf.2.2 hod
    simp only [hev, ↓reduceIte, hdiv0, hblk0, hadd0]
    apply nat_mod_eq_of_int
    have hpair := zeta_pair_ok s hs _ hblk
    have htLe : zetaStd (2 ^ s + j / (2 * 2 ^ (7 - s))) * p j % qNat ≤ p (j - 2 ^ (7 - s)) + qNat :=
      Nat.le_trans (Nat.le_of_lt (Nat.mod_lt _ (by decide))) (Nat.le_add_left _ _)
    have huLe : (p (j - 2 ^ (7 - s)) + zetaStd (2 ^ s + j / (2 * 2 ^ (7 - s))) * p j) % qNat ≤
        (p (j - 2 ^ (7 - s)) + qNat - zetaStd (2 ^ s + j / (2 * 2 ^ (7 - s))) * p j % qNat) % qNat +
            qNat :=
      Nat.le_trans (Nat.le_of_lt (Nat.mod_lt _ (by decide))) (Nat.le_add_left _ _)
    have hpairInt : ((zetaStd (2 * 2 ^ s - 1 - j / (2 * 2 ^ (7 - s))) : Int) *
        (zetaStd (2 ^ s + j / (2 * 2 ^ (7 - s))) : Int)) % qNat = (-1 : Int) % qNat := by
      have heq : ((zetaStd (2 * 2 ^ s - 1 - j / (2 * 2 ^ (7 - s))) : Int) *
          (zetaStd (2 ^ s + j / (2 * 2 ^ (7 - s))) : Int)) % qNat =
          ((zetaStd (2 ^ s + j / (2 * 2 ^ (7 - s))) *
            zetaStd (2 * 2 ^ s - 1 - j / (2 * 2 ^ (7 - s))) % qNat : Nat) : Int) := by
        rw [Int.mul_comm, ← Int.natCast_mul, Int.natCast_emod]
      rw [heq, hpair, show ((qNat - 1 : Nat) : Int) = (qNat : Int) - 1 from by decide,
        show (-1 : Int) % qNat = (-1 + qNat) % qNat from by rw [int_add_q],
        show (-1 : Int) + qNat = qNat - 1 from by omega, Int.emod_eq_of_lt (by decide) (by decide)]
    have hdiff :
        ((↑((p (j - 2 ^ (7 - s)) + qNat -
          zetaStd (2 ^ s + j / (2 * 2 ^ (7 - s))) * p j % qNat) % qNat +
        qNat) - ↑((p (j - 2 ^ (7 - s)) +
          zetaStd (2 ^ s + j / (2 * 2 ^ (7 - s))) * p j) % qNat)) : Int) % (qNat : Int) =
        (-(↑(zetaStd (2 ^ s + j / (2 * 2 ^ (7 - s)))) * ((2 : Int) * ↑(p j)))) % (qNat : Int) := by
      have ht1 :
          (↑((p (j - 2 ^ (7 - s)) + qNat -
            zetaStd (2 ^ s + j / (2 * 2 ^ (7 - s))) * p j % qNat) % qNat +
          qNat) : Int) % (qNat : Int) =
          (↑(p (j - 2 ^ (7 - s))) - ↑(zetaStd (2 ^ s + j / (2 * 2 ^ (7 - s)))) * ↑(p j)) %
              (qNat : Int) := by
        rw [Int.natCast_add, int_add_q, Int.natCast_emod, Int.emod_emod, Int.natCast_sub htLe,
          Int.natCast_add, Int.natCast_emod, Int.natCast_mul, int_add_q_sub,
          Int.sub_emod, Int.emod_emod, ← Int.sub_emod]
      rw [Int.sub_emod, ht1, Int.natCast_emod, Int.emod_emod, Int.natCast_add, Int.natCast_mul,
        ← Int.sub_emod]
      congr 1
      rw [Int.mul_left_comm _ (2 : Int)]
      omega
    rw [Int.natCast_mul, Int.natCast_sub huLe, Int.mul_emod, hdiff, ← Int.mul_emod,
      show (↑(zetaStd (2 * 2 ^ s - 1 - j / (2 * 2 ^ (7 - s)))) : Int) *
        (-(↑(zetaStd (2 ^ s + j / (2 * 2 ^ (7 - s)))) * ((2 : Int) * ↑(p j)))) =
        (↑(zetaStd (2 * 2 ^ s - 1 - j / (2 * 2 ^ (7 - s)))) *
          ↑(zetaStd (2 ^ s + j / (2 * 2 ^ (7 - s))))) *
        (-(2 * ↑(p j))) by rw [Int.mul_neg, Int.mul_neg, Int.mul_assoc],
      Int.mul_emod, hpairInt, ← Int.mul_emod, Int.natCast_mul]
    congr 1
    omega

private theorem nttLayer_congr (s : Nat) (hs : s < 8) (p p' : Nat → Nat)
    (h : ∀ i < 256, p i = p' i) (j : Nat) (hj : j < 256) :
    nttLayerSpec s p j = nttLayerSpec s p' j := by
  have pf := partner_idx_facts s j hs hj
  dsimp only at pf
  unfold nttLayerSpec
  by_cases hev : (j / 2 ^ (7 - s)) % 2 = 0
  · simp only [hev, ↓reduceIte, h j hj, h _ (pf.2.1 hev).1]
  · simp only [hev, ↓reduceIte, h j hj, h _ (pf.2.2 (by omega)).1]

private theorem invNttLayer_congr (s : Nat) (hs : s < 8) (p p' : Nat → Nat)
    (h : ∀ i < 256, p i = p' i) (j : Nat) (hj : j < 256) :
    invNttLayerSpec s p j = invNttLayerSpec s p' j := by
  have pf := partner_idx_facts s j hs hj
  dsimp only at pf
  unfold invNttLayerSpec
  by_cases hev : (j / 2 ^ (7 - s)) % 2 = 0
  · simp only [hev, ↓reduceIte, h j hj, h _ (pf.2.1 hev).1]
  · simp only [hev, ↓reduceIte, h j hj, h _ (pf.2.2 (by omega)).1]

private theorem invNttPartial_congr : ∀ m, m ≤ 8 → ∀ p p', (∀ i < 256, p i = p' i) →
    ∀ j < 256, invNttPartial m p j = invNttPartial m p' j
  | 0, _, _, _, h, j, hj => h j hj
  | m + 1, _, p, p', h, j, hj =>
      invNttPartial_congr m (by omega) _ _
          (fun i hi => invNttLayer_congr m (by omega) p p' h i hi) j hj

private theorem invNttLayer_scale (s c : Nat) (hs : s < 8) (p : Nat → Nat)
    (hp : ∀ j < 256, p j < qNat)
    (j : Nat) (hj : j < 256) :
    invNttLayerSpec s (fun i => (c * p i) % qNat) j = (c * invNttLayerSpec s p j) % qNat := by
  have pf := partner_idx_facts s j hs hj
  dsimp only at pf
  unfold invNttLayerSpec
  by_cases hev : (j / 2 ^ (7 - s)) % 2 = 0
  · simp only [hev, ↓reduceIte]
    apply nat_mod_eq_of_int
    simp only [Int.natCast_add, Int.natCast_emod, Int.natCast_mul]
    rw [Int.add_emod, Int.emod_emod, Int.emod_emod _ ↑qNat, ← Int.add_emod,
      Int.mul_emod, Int.emod_emod _ ↑qNat, ← Int.mul_emod, ← Int.mul_add]
  · have hjLt := (pf.2.2 (by omega)).1
    simp only [hev, ↓reduceIte]
    apply nat_mod_eq_of_int
    have h1 : (c * p (j - 2 ^ (7 - s))) % qNat ≤ (c * p j) % qNat + qNat :=
      Nat.le_trans (Nat.le_of_lt (Nat.mod_lt _ (by decide))) (Nat.le_add_left _ _)
    have h2 : p (j - 2 ^ (7 - s)) ≤ p j + qNat :=
      Nat.le_trans (Nat.le_of_lt (hp _ hjLt)) (Nat.le_add_left _ _)
    have hL : (↑(zetaStd (2 * 2 ^ s - 1 - j / (2 * 2 ^ (7 - s))) *
        (c * p j % qNat + qNat - c * p (j - 2 ^ (7 - s)) % qNat)) : Int) % ↑qNat =
        (↑(zetaStd (2 * 2 ^ s - 1 - j / (2 * 2 ^ (7 - s)))) *
          (↑c * (↑(p j) - ↑(p (j - 2 ^ (7 - s)))))) % ↑qNat := by
      rw [Int.natCast_mul, Int.mul_emod, Int.natCast_sub h1, Int.natCast_add,
        Int.natCast_emod, Int.natCast_emod, int_add_q_sub, Int.sub_emod, Int.emod_emod,
        Int.emod_emod _ ↑qNat, ← Int.sub_emod, Int.natCast_mul, Int.natCast_mul,
        ← Int.mul_sub, ← Int.mul_emod]
    have hR : (↑(c * (zetaStd (2 * 2 ^ s - 1 - j / (2 * 2 ^ (7 - s))) *
        (p j + qNat - p (j - 2 ^ (7 - s))) % qNat)) : Int) % ↑qNat =
        (↑c * (↑(zetaStd (2 * 2 ^ s - 1 - j / (2 * 2 ^ (7 - s)))) *
          (↑(p j) - ↑(p (j - 2 ^ (7 - s)))))) % ↑qNat := by
      have hIn : (↑(zetaStd (2 * 2 ^ s - 1 - j / (2 * 2 ^ (7 - s))) *
          (p j + qNat - p (j - 2 ^ (7 - s)))) : Int) % ↑qNat =
          (↑(zetaStd (2 * 2 ^ s - 1 - j / (2 * 2 ^ (7 - s)))) *
            (↑(p j) - ↑(p (j - 2 ^ (7 - s))))) % ↑qNat := by
        rw [Int.natCast_mul, Int.mul_emod, Int.natCast_sub h2, Int.natCast_add,
          int_add_q_sub, ← Int.mul_emod]
      rw [Int.natCast_mul, Int.mul_emod, Int.natCast_emod, Int.emod_emod, hIn, ← Int.mul_emod]
    rw [hL, hR]
    congr 1
    ac_rfl

private theorem invNttPartial_scale : ∀ m, m ≤ 8 → ∀ c p, (∀ j < 256, p j < qNat) →
    ∀ j < 256, invNttPartial m (fun i => (c * p i) % qNat) j = (c * invNttPartial m p j) % qNat
  | 0, _, c, p, _, j, _ => by simp [invNttPartial]
  | m + 1, _, c, p, hp, j, hj => by
      unfold invNttPartial
      have hlayer : ∀ i < 256, invNttLayerSpec m (fun k => (c * p k) % qNat) i =
          (c * invNttLayerSpec m p i) % qNat := fun i hi =>
            invNttLayer_scale m c (by omega) p hp i hi
      rw [invNttPartial_congr m (by omega) _ _ hlayer j hj,
        invNttPartial_scale m (by omega) c _ (fun i _ => invNttLayer_lt m p i) j hj]

private theorem invNttPartial_nttFrom : ∀ m, m ≤ 8 → ∀ p, (∀ j < 256, p j < qNat) →
    ∀ j < 256, invNttPartial m (nttFrom m p) j = (2 ^ m * p j) % qNat
  | 0, _, p, hp, j, hj => by simp [invNttPartial, nttFrom, Nat.mod_eq_of_lt (hp j hj)]
  | m + 1, _, p, hp, j, hj => by
      unfold invNttPartial nttFrom
      have hinv : ∀ i < 256, invNttLayerSpec m (nttLayerSpec m (nttFrom m p)) i =
          (2 * nttFrom m p i) % qNat := fun i hi => invNttLayer_nttLayer m (by omega) _ i hi
      rw [invNttPartial_congr m (by omega) _ _ hinv j hj,
        invNttPartial_scale m (by omega) 2 _ (fun i hi => nttFrom_lt m p i hp hi) j hj,
        invNttPartial_nttFrom m (by omega) p hp j hj, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod,
        ← Nat.mul_assoc, show 2 * 2 ^ m = 2 ^ (m + 1) by rw [Nat.pow_succ, Nat.mul_comm]]

private theorem invNttPartial_eq_loops : ∀ m k, m + k = 8 → ∀ p j,
    invNttPartial m (invNttLoops k p) j = invNttLoops 8 p j
  | 0, k, hmk, p, j => by
    rw [show k = 8 from by omega]
    rfl
  | m + 1, k, hmk, p, j => by
      unfold invNttPartial
      have h7 : 7 - k = m := by omega
      have step : invNttLayerSpec m (invNttLoops k p) = invNttLoops (k + 1) p := by
        simp [invNttLoops, h7]
      rw [step]
      exact invNttPartial_eq_loops m (k + 1) (by omega) p j

/-- Algebraic inverse theorem: `InvNTT (NTT p) = p` for every `< q` polynomial. -/
public theorem invNttSpec_nttSpec (p : Nat → Nat) (hp : ∀ j < 256, p j < qNat)
    (j : Nat) (hj : j < 256) : invNttSpec (nttSpec p) j = p j := by
  unfold invNttSpec nttSpec
  have hloop : invNttLoops 8 (nttFrom 8 p) j = invNttPartial 8 (invNttLoops 0 (nttFrom 8 p)) j :=
    (invNttPartial_eq_loops 8 0 (by omega) (nttFrom 8 p) j).symm
  rw [hloop]
  dsimp only [invNttLoops]
  rw [invNttPartial_nttFrom 8 (Nat.le_refl 8) p hp j hj,
    Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod,
    Nat.mul_comm _ inv256Nat, ← Nat.mul_assoc,
    show inv256Nat * 2 ^ 8 = (256 * inv256Nat) by decide]
  rw [Nat.mul_mod, show (256 * inv256Nat) % qNat = 1 by decide, Nat.one_mul, Nat.mod_mod,
    Nat.mod_eq_of_lt (hp j hj)]

private theorem mont_cancel (r x : Nat) (hr : r < qNat)
    (hm : (r * 2 ^ 32) % qNat = (x * 2 ^ 32) % qNat) : r = x % qNat := by
  have h1 : (r * (2 ^ 32 * invRNat)) % qNat = (x * (2 ^ 32 * invRNat)) % qNat := by
    rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_mod (r * 2 ^ 32), Nat.mul_mod (x * 2 ^ 32), hm]
  rw [Nat.mul_mod r, Nat.mul_mod x, show (2 ^ 32 * invRNat) % qNat = 1 by decide,
    Nat.mul_one, Nat.mul_one] at h1
  simpa [Nat.mod_eq_of_lt hr] using h1

private theorem montMul_std_eq (r a c cMont : Nat) (hr : r < qNat)
    (hc : cMont = (c * 2 ^ 32) % qNat) (hm : (r * 2 ^ 32) % qNat = (a * cMont) % qNat) :
    r = (a * c) % qNat := by
  apply mont_cancel r (a * c) hr
  rw [hm, hc, Nat.mul_assoc, Nat.mul_mod a, Nat.mod_mod, ← Nat.mul_mod]

private theorem montMul_r2_eq (r m a b : Nat) (hr : r < qNat)
    (hm1 : (m * 2 ^ 32) % qNat = (a * b) % qNat)
    (hm2 : (r * 2 ^ 32) % qNat = (m * r2ModQ.toNat) % qNat) :
    r = (a * b) % qNat := by
  apply mont_cancel r (a * b) hr
  rw [hm2, show r2ModQ.toNat = (2 ^ 32 * 2 ^ 32) % qNat by decide, Nat.mul_mod m, Nat.mod_mod,
    ← Nat.mul_mod, ← Nat.mul_assoc, Nat.mul_mod (m * 2 ^ 32), hm1, ← Nat.mul_mod]

@[expose] public def kOf (half j : Nat) : Nat := (j / (2 * half)) * half + j % half

@[expose] public def LayerInv (step : Nat → (Nat → Nat) → Nat → Nat)
    (a a' : Arr UInt64 256) (shift halfLen k : Nat) : Prop :=
  (∀ j, (hj : j < 256) → (a'[j]'hj).toNat =
    if kOf halfLen j < k then step (7 - shift) (polyArrFn a) j else (a[j]'hj).toNat) ∧
  PolyValid a'

public abbrev NttLayerInv := LayerInv nttLayerSpec
public abbrev InvNttLayerInv := LayerInv invNttLayerSpec

private theorem kOf_lt (half j : Nat) (hh : 0 < half) (hb : ∃ b, 1 ≤ b ∧ b * (2 * half) = 256)
    (hj : j < 256) : kOf half j < 128 := by
  obtain ⟨b, hb0, hb256⟩ := hb
  unfold kOf
  have hjLt : j < (2 * half) * b := by
    rw [Nat.mul_comm, hb256]
    exact hj
  have h1 : j / (2 * half) < b := Nat.div_lt_of_lt_mul hjLt
  have hrem := Nat.mod_lt j hh
  have h128 : b * half = 128 := by
    have : 2 * (b * half) = 256 := by
      rw [← Nat.mul_assoc, Nat.mul_comm 2 b, Nat.mul_assoc]
      exact hb256
    omega
  have hp : j / (2 * half) * half ≤ (b - 1) * half := Nat.mul_le_mul_right _ (by omega)
  have hmul : (b - 1) * half + half = b * half := by rw [← Nat.add_one_mul, Nat.sub_add_cancel hb0]
  omega

private structure LayerIdx (shift blocks halfLen k : Nat) where
  hhPos : 0 < halfLen
  h2h : 2 * halfLen < sizeMax
  hb2h : (k / halfLen) * (2 * halfLen) < sizeMax
  hi0 : (k / halfLen) * (2 * halfLen) + k % halfLen < 256
  hi1 : (k / halfLen) * (2 * halfLen) + k % halfLen + halfLen < 256
  hlt : (k / halfLen) * (2 * halfLen) + k % halfLen < (k / halfLen) * (2 * halfLen) + k % halfLen +
      halfLen
  hFwdZ : blocks + k / halfLen < 256
  hInvZ : 2 * blocks - 1 - k / halfLen < 256
  hInvPos : 1 ≤ 2 * blocks - k / halfLen
  hblkLt : k / halfLen < blocks
  hk0 : kOf halfLen ((k / halfLen) * (2 * halfLen) + k % halfLen) = k
  hk1 : kOf halfLen ((k / halfLen) * (2 * halfLen) + k % halfLen + halfLen) = k
  heven0 : (((k / halfLen) * (2 * halfLen) + k % halfLen) / halfLen) % 2 = 0
  hblk0 : ((k / halfLen) * (2 * halfLen) + k % halfLen) / (2 * halfLen) = k / halfLen
  hodd1 : (((k / halfLen) * (2 * halfLen) + k % halfLen + halfLen) / halfLen) % 2 = 1
  hblk1 : ((k / halfLen) * (2 * halfLen) + k % halfLen + halfLen) / (2 * halfLen) = k / halfLen
  hsub1 : (k / halfLen) * (2 * halfLen) + k % halfLen + halfLen - halfLen =
    (k / halfLen) * (2 * halfLen) + k % halfLen
  huniq : ∀ j < 256, kOf halfLen j = k →
    j = (k / halfLen) * (2 * halfLen) + k % halfLen ∨
    j = (k / halfLen) * (2 * halfLen) + k % halfLen + halfLen
  hex : ∃ b, 1 ≤ b ∧ b * (2 * halfLen) = 256

private theorem mkLayerIdx (shift blocks halfLen k : Nat)
    (hs : shift ≤ 7) (hh : halfLen = 2 ^ shift) (hb : blocks = 2 ^ (7 - shift)) (hk : k < 128) :
    LayerIdx shift blocks halfLen k := by
  subst hh hb
  have hhPos : 0 < 2 ^ shift := Nat.pow_pos (by decide)
  have hbPos : 0 < 2 ^ (7 - shift) := Nat.pow_pos (by decide)
  have hmul : 2 ^ shift * 2 ^ (7 - shift) = 128 := by
    rw [← Nat.pow_add, show shift + (7 - shift) = 7 from by omega]
  have h256 : 2 ^ (7 - shift) * (2 * 2 ^ shift) = 256 := by
    calc 2 ^ (7 - shift) * (2 * 2 ^ shift) = 2 * (2 ^ shift * 2 ^ (7 - shift)) := by ac_rfl
      _ = 256 := by rw [hmul]
  have hblkLt : k / 2 ^ shift < 2 ^ (7 - shift) := Nat.div_lt_of_lt_mul (by
    rw [hmul]
    exact hk)
  have hoffLt : k % 2 ^ shift < 2 ^ shift := Nat.mod_lt _ hhPos
  have hi1Lt : (k / 2 ^ shift) * (2 * 2 ^ shift) + (k % 2 ^ shift) + 2 ^ shift < 256 := by
    have hp : k / 2 ^ shift * (2 * 2 ^ shift) ≤ (2 ^ (7 - shift) - 1) * (2 * 2 ^ shift) :=
      Nat.mul_le_mul_right _ (by omega)
    have h2 : (2 ^ (7 - shift) - 1) * (2 * 2 ^ shift) + 2 * 2 ^ shift = 256 := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel hbPos, h256]
    omega
  have hbLe : 2 ^ (7 - shift) ≤ 128 := @Nat.pow_le_pow_right 2 (by decide) _ 7 (by omega)
  have hhLe : 2 ^ shift ≤ 128 := @Nat.pow_le_pow_right 2 (by decide) _ 7 hs
  have hsm : 256 < sizeMax := by
    unfold sizeMax
    decide
  have hk0 : kOf (2 ^ shift) (k / 2 ^ shift * (2 * 2 ^ shift) + k % 2 ^ shift) = k := by
    unfold kOf
    rw [Nat.mul_comm (k / _), Nat.mul_add_div (by omega : 0 < 2 * 2 ^ shift),
      Nat.div_eq_of_lt (by omega : k % 2 ^ shift < 2 * 2 ^ shift), Nat.add_zero,
      show 2 * 2 ^ shift * (k / 2 ^ shift) + k % 2 ^ shift =
        k % 2 ^ shift + (2 * (k / 2 ^ shift)) * 2 ^ shift by ac_rfl,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hoffLt, Nat.mul_comm _ (2 ^ shift),
          Nat.div_add_mod]
  have hk1 : kOf (2 ^ shift) (k / 2 ^ shift * (2 * 2 ^ shift) + k % 2 ^ shift + 2 ^ shift) = k := by
    unfold kOf
    rw [show (k / 2 ^ shift) * (2 * 2 ^ shift) + k % 2 ^ shift + 2 ^ shift =
        (2 * 2 ^ shift) * (k / 2 ^ shift) + (k % 2 ^ shift + 2 ^ shift) by ac_rfl,
      Nat.mul_add_div (by omega : 0 < 2 * 2 ^ shift),
      Nat.div_eq_of_lt (by omega : k % 2 ^ shift + 2 ^ shift < 2 * 2 ^ shift), Nat.add_zero,
      show (2 * 2 ^ shift) * (k / 2 ^ shift) + (k % 2 ^ shift + 2 ^ shift) =
        k % 2 ^ shift + (2 * (k / 2 ^ shift) + 1) * 2 ^ shift by
          rw [Nat.add_mul, Nat.one_mul]
          ac_rfl,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hoffLt, Nat.mul_comm _ (2 ^ shift),
          Nat.div_add_mod]
  have heven0 : (k / 2 ^ shift * (2 * 2 ^ shift) + k % 2 ^ shift) / 2 ^ shift % 2 = 0 := by
    rw [show (k / 2 ^ shift) * (2 * 2 ^ shift) + k % 2 ^ shift =
        k % 2 ^ shift + (2 * (k / 2 ^ shift)) * 2 ^ shift by ac_rfl,
      Nat.add_mul_div_right _ _ hhPos, Nat.div_eq_of_lt hoffLt, Nat.zero_add, Nat.mul_mod_right]
  have hblk0 : (k / 2 ^ shift * (2 * 2 ^ shift) + k % 2 ^ shift) / (2 * 2 ^ shift) =
      k / 2 ^ shift := by
    rw [Nat.mul_comm (k / _), Nat.mul_add_div (by omega : 0 < 2 * 2 ^ shift),
      Nat.div_eq_of_lt (by omega : k % 2 ^ shift < 2 * 2 ^ shift), Nat.add_zero]
  have hodd1 : (k / 2 ^ shift * (2 * 2 ^ shift) + k % 2 ^ shift + 2 ^ shift) / 2 ^ shift % 2 =
      1 := by
    rw [show (k / 2 ^ shift) * (2 * 2 ^ shift) + k % 2 ^ shift + 2 ^ shift =
        k % 2 ^ shift + (2 * (k / 2 ^ shift) + 1) * 2 ^ shift by
          rw [Nat.add_mul, Nat.one_mul]
          ac_rfl,
      Nat.add_mul_div_right _ _ hhPos, Nat.div_eq_of_lt hoffLt, Nat.zero_add]
    omega
  have hblk1 : (k / 2 ^ shift * (2 * 2 ^ shift) + k % 2 ^ shift + 2 ^ shift) / (2 * 2 ^ shift) =
      k / 2 ^ shift := by
    rw [show (k / 2 ^ shift) * (2 * 2 ^ shift) + k % 2 ^ shift + 2 ^ shift =
        (2 * 2 ^ shift) * (k / 2 ^ shift) + (k % 2 ^ shift + 2 ^ shift) by ac_rfl,
      Nat.mul_add_div (by omega : 0 < 2 * 2 ^ shift),
      Nat.div_eq_of_lt (by omega : k % 2 ^ shift + 2 ^ shift < 2 * 2 ^ shift), Nat.add_zero]
  have huniq : ∀ j < 256, kOf (2 ^ shift) j = k →
      j = k / 2 ^ shift * (2 * 2 ^ shift) + k % 2 ^ shift ∨
      j = k / 2 ^ shift * (2 * 2 ^ shift) + k % 2 ^ shift + 2 ^ shift := by
    intro j _ hjk
    unfold kOf at hjk
    have hmod : j % 2 ^ shift = k % 2 ^ shift := by
      have := congrArg (· % 2 ^ shift) hjk
      simpa [Nat.mul_comm _ (2 ^ shift), Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt (Nat.mod_lt _ hhPos)] using this
    have hdiv : j / (2 * 2 ^ shift) = k / 2 ^ shift := by
      have hj1 := Nat.mod_lt j hhPos
      have hk1 := Nat.mod_lt k hhPos
      have := congrArg (· / 2 ^ shift) hjk
      simpa [Nat.mul_comm _ (2 ^ shift), Nat.mul_add_div hhPos, Nat.div_eq_of_lt hj1,
        Nat.div_eq_of_lt hk1] using this
    have hjDe := (Nat.div_add_mod j (2 * 2 ^ shift)).symm
    have hmDe := Nat.div_add_mod (j % (2 * 2 ^ shift)) (2 ^ shift)
    have hjM : j % (2 * 2 ^ shift) % 2 ^ shift = j % 2 ^ shift := Nat.mod_mod_of_dvd _ ⟨2, by omega⟩
    have hqlt : j % (2 * 2 ^ shift) / 2 ^ shift < 2 :=
      Nat.div_lt_of_lt_mul (by
        rw [Nat.mul_comm]
        exact Nat.mod_lt _ (by omega))
    rw [hdiv] at hjDe
    rcases Nat.lt_or_ge (j % (2 * 2 ^ shift) / 2 ^ shift) 1 with h0 | h1
    · left
      rw [Nat.lt_one_iff.mp h0, Nat.mul_zero, Nat.zero_add, hjM, hmod] at hmDe
      rw [hjDe, ← hmDe, Nat.mul_comm]
    · right
      rw [Nat.le_antisymm (Nat.lt_succ_iff.mp hqlt) h1, Nat.mul_one, hjM, hmod] at hmDe
      rw [hjDe, ← hmDe, Nat.mul_comm (2 * 2 ^ shift)]
      ac_rfl
  exact ⟨hhPos, by omega, by omega, by omega, hi1Lt, by omega, by omega,
    Nat.lt_of_le_of_lt (Nat.sub_le _ _) (by omega), Nat.sub_pos_of_lt (by omega),
    hblkLt, hk0, hk1, heven0, hblk0, hodd1, hblk1, by omega, huniq, ⟨2 ^ (7 - shift), hbPos, h256⟩⟩

private theorem layer_at_k {step : Nat → (Nat → Nat) → Nat → Nat}
    {a a' : Arr UInt64 256} {shift blocks halfLen k : Nat}
    (lf : LayerIdx shift blocks halfLen k) (hinv : LayerInv step a a' shift halfLen k) :
    (a'[k / halfLen * (2 * halfLen) + k % halfLen]'lf.hi0).toNat =
      (a[k / halfLen * (2 * halfLen) + k % halfLen]'lf.hi0).toNat ∧
    (a'[k / halfLen * (2 * halfLen) + k % halfLen + halfLen]'lf.hi1).toNat =
      (a[k / halfLen * (2 * halfLen) + k % halfLen + halfLen]'lf.hi1).toNat := by
  have h0 := hinv.1 _ lf.hi0
  have h1 := hinv.1 _ lf.hi1
  simp only [lf.hk0, lf.hk1, Nat.lt_irrefl, ↓reduceIte] at h0 h1
  exact ⟨h0, h1⟩

private theorem layer_step_ok (step : Nat → (Nat → Nat) → Nat → Nat)
    (a a' : Arr UInt64 256) (shift blocks halfLen k : Nat)
    (lf : LayerIdx shift blocks halfLen k) (hinv : LayerInv step a a' shift halfLen k)
    (v0 v1 : UInt64)
    (hv0Lt : v0.toNat < qNat)
    (hv0Eq : v0.toNat = step (7 - shift) (polyArrFn a) (k / halfLen * (2 * halfLen) + k % halfLen))
    (hv1Lt : v1.toNat < qNat)
    (hv1Eq : v1.toNat =
      step (7 - shift) (polyArrFn a) (k / halfLen * (2 * halfLen) + k % halfLen + halfLen)) :
    LayerInv step a ((a'.set (k / halfLen * (2 * halfLen) + k % halfLen) v0 lf.hi0).set
      (k / halfLen * (2 * halfLen) + k % halfLen + halfLen) v1 lf.hi1) shift halfLen (k + 1) := by
  let i0 := k / halfLen * (2 * halfLen) + k % halfLen
  let i1 := i0 + halfLen
  constructor
  · intro j hj
    by_cases hji1 : j = i1
    · subst j
      rw [Vector.getElem_set_self]
      simp only [i1, i0, lf.hk1, Nat.lt_add_one, ↓reduceIte]
      exact hv1Eq
    · rw [Vector.getElem_set_ne _ _ (Ne.symm hji1)]
      by_cases hji0 : j = i0
      · subst j
        rw [Vector.getElem_set_self]
        simp only [i0, lf.hk0, Nat.lt_add_one, ↓reduceIte]
        exact hv0Eq
      · rw [Vector.getElem_set_ne _ _ (Ne.symm hji0)]
        have hkneq : kOf halfLen j ≠ k := fun h => by
          rcases lf.huniq j hj h with rfl | rfl <;> contradiction
        simp only [show (kOf halfLen j < k + 1) ↔ (kOf halfLen j < k) by omega]
        exact hinv.1 j hj
  · intro j hj
    by_cases hji1 : j = i1
    · subst j
      rw [Vector.getElem_set_self]
      exact hv1Lt
    · rw [Vector.getElem_set_ne _ _ (Ne.symm hji1)]
      by_cases hji0 : j = i0
      · subst j
        rw [Vector.getElem_set_self]
        exact hv0Lt
      · rw [Vector.getElem_set_ne _ _ (Ne.symm hji0)]
        exact hinv.2 j hj

@[expose] public def PolyMapInv (f : Nat → Nat) (dst' dst : Arr UInt64 256) (n : Nat) : Prop :=
  ∀ j, (hj : j < 256) → (dst'[j]'hj).toNat = if j < n then f j else (dst[j]'hj).toNat

private theorem polyMap_step {f : Nat → Nat} {dst' dst : Arr UInt64 256} {i : Nat}
    (hinv : PolyMapInv f dst' dst i) (hi : i < 256) (v : UInt64) (hv : v.toNat = f i) :
    PolyMapInv f (dst'.set i v hi) dst (i + 1) := by
  intro j hj
  by_cases hji : j = i
  · subst j
    rw [Vector.getElem_set_self]
    simp only [Nat.lt_add_one, ↓reduceIte]
    exact hv
  · rw [Vector.getElem_set_ne _ _ (Ne.symm hji)]
    by_cases hlt : j < i + 1
    · have : j < i := by omega
      simpa [hlt, this] using hinv j hj
    · have : ¬(j < i) := by omega
      simpa [hlt, this] using hinv j hj

private theorem polyMap_exit {f : Nat → Nat} {dst' dst : Arr UInt64 256}
    (hinv : PolyMapInv f dst' dst 256) (hbnd : ∀ j < 256, f j < qNat) :
    (∀ j, (hj : j < 256) → (dst'[j]'hj).toNat = f j) ∧ PolyValid dst' :=
  ⟨fun j hj => by simpa [hj] using hinv j hj,
    fun j hj => by
      have heq : (dst'[j]'hj).toNat = f j := (by simpa [hj] using hinv j hj)
      rw [heq]
      exact hbnd j hj⟩

@[expose] public def NttPost (a a' : Arr UInt64 256) : Prop :=
  (∀ j, (hj : j < 256) → (a'[j]'hj).toNat = nttSpec (polyArrFn a) j) ∧ PolyValid a'

@[expose] public def InvNttPost (a a' : Arr UInt64 256) : Prop :=
  (∀ j, (hj : j < 256) → (a'[j]'hj).toNat = invNttSpec (polyArrFn a) j) ∧ PolyValid a'

private theorem norm_bit_ok (r bound : UInt64) (hr : r.toNat < qNat) (hb : bound.toNat ≤ 4190208) :
    let okBit := ((r - bound) ||| ((q - bound) - r)) >>> 63
    let failBit := okBit ^^^ 1
    (failBit.toNat = 0 ∨ failBit.toNat = 1) ∧
    (failBit.toNat = 0 ↔ min r.toNat (qNat - r.toNat) < bound.toNat) := by
  dsimp only
  unfold q qNat at *
  have hqbNat : ((8380417 : UInt64) - bound).toNat = 8380417 - bound.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by
      rw [show (8380417 : UInt64).toNat = 8380417 from rfl]
      omega)),
      show (8380417 : UInt64).toNat = 8380417 from rfl]
  have hb1 : (r - bound).toNat =
      if bound.toNat ≤ r.toNat then r.toNat - bound.toNat
      else 2 ^ 64 - bound.toNat + r.toNat := by
    by_cases hle : bound.toNat ≤ r.toNat
    · rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hle)]
      simp [hle]
    · rw [UInt64.toNat_sub, Nat.mod_eq_of_lt (by omega)]
      simp [hle]
  have hb2 : (((8380417 : UInt64) - bound) - r).toNat =
      if r.toNat ≤ 8380417 - bound.toNat then 8380417 - bound.toNat - r.toNat
      else 2 ^ 64 - r.toNat + (8380417 - bound.toNat) := by
    by_cases hle : r.toNat ≤ 8380417 - bound.toNat
    · rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by
          rw [hqbNat]
          exact hle)),
        hqbNat]
      simp [hle]
    · rw [UInt64.toNat_sub, hqbNat, Nat.mod_eq_of_lt (by omega)]
      simp [hle]
  have hok : (((r - bound) ||| (((8380417 : UInt64) - bound) - r)) >>> 63).toNat =
      if r.toNat < bound.toNat ∨ 8380417 - bound.toNat < r.toNat then 1 else 0 := by
    rw [UInt64.toNat_shiftRight, show (63 : UInt64).toNat % 64 = 63 from rfl,
      Nat.shiftRight_eq_div_pow, UInt64.toNat_or]
    have hltOr := ((r - bound) ||| (((8380417 : UInt64) - bound) - r)).toNat_lt
    by_cases hc1 : bound.toNat ≤ r.toNat
    · by_cases hc2 : r.toNat ≤ 8380417 - bound.toNat
      · simp only [hb1, hb2, hc1, hc2, ↓reduceIte]
        have hsum : ((r.toNat - bound.toNat) ||| (8380417 - bound.toNat - r.toNat)) < 2 ^ 63 :=
          Nat.or_lt_two_pow (by omega) (by omega)
        simp only [show ¬(r.toNat < bound.toNat ∨ 8380417 - bound.toNat < r.toNat) from by omega,
          ↓reduceIte]
        exact Nat.div_eq_of_lt hsum
      · simp only [hb1, hb2, hc1, hc2, ↓reduceIte,
          show r.toNat < bound.toNat ∨ 8380417 - bound.toNat < r.toNat from Or.inr (by omega)]
        have hge : 2 ^ 63 ≤
            (r.toNat - bound.toNat) ||| (2 ^ 64 - r.toNat + (8380417 - bound.toNat)) :=
          Nat.le_trans (by omega) Nat.right_le_or
        rw [UInt64.toNat_or, hb1, hb2] at hltOr
        simp only [hc1, hc2, ↓reduceIte] at hltOr
        omega
    · have hc2 : r.toNat ≤ 8380417 - bound.toNat := by omega
      simp only [hb1, hb2, hc1, hc2, ↓reduceIte,
        show r.toNat < bound.toNat ∨ 8380417 - bound.toNat < r.toNat from Or.inl (by omega)]
      have hge : 2 ^ 63 ≤ (2 ^ 64 - bound.toNat + r.toNat) ||| (8380417 - bound.toNat - r.toNat) :=
        Nat.le_trans (by omega) Nat.left_le_or
      rw [UInt64.toNat_or, hb1, hb2] at hltOr
      simp only [hc1, hc2, ↓reduceIte] at hltOr
      omega
  have hfail : ((((r - bound) ||| (((8380417 : UInt64) - bound) - r)) >>> 63) ^^^ 1).toNat =
      if r.toNat < bound.toNat ∨ 8380417 - bound.toNat < r.toNat then 0 else 1 := by
    rw [UInt64.toNat_xor, hok, show (1 : UInt64).toNat = 1 from rfl]
    split <;> decide
  rw [hfail]
  refine ⟨by split <;> simp, ?_⟩
  split <;> omega

section
variable {ℓ : Secrecy}

-- Single constant-time NTT Cooley-Tukey butterfly layer over `128` disjoint pairs.
mp def nttLayer (a : &mut Arr (Labeled ℓ UInt64) 256) (zetas : &Arr UInt64 256)
    (shift blocks halfLen : usize)
    requires PolyValid a ∧
      shift ≤ 7 ∧ halfLen = 2 ^ shift ∧ blocks = 2 ^ (7 - shift) ∧ zetas = zetasTab
    ensures (∀ j, (hj : j < 256) → (a'[j]'hj).toNat = nttLayerSpec (7 - shift) (polyArrFn a) j) ∧
      PolyValid a' : Unit := do
  for k in 0...<128 invariant pref _ => NttLayerInv a a' shift halfLen pref.length do
    let blk : usize := k / halfLen
    let off : usize := k % halfLen
    let i0 : usize := blk * (2 * halfLen) + off
    let i1 : usize := i0 + halfLen
    let z : UInt64 := zetas[blocks + blk]
    let u := a[i0]
    let v := a[i1]
    let t := montMul v z
    a[i0] := modAdd u t
    a[i1] := modSub u t

mp prove nttLayer by
  intro a zetas shift blocks halfLen
  mp_vcgen
  all_goals try have hsp := Range.split_usize hsplit
  all_goals try simp only [nttLayer.Pre, nttLayer.Post, LayerInv, PolyValid,
    Scalar.toNat_usize, Scalar.bound_usize, sizeMax,
    Millipede.length_range_usize, List.length_nil, List.length_append, List.length_singleton] at *
  all_goals try mp_case obligation.loop_step.k =>
    exfalso
    have lf := mkLayerIdx shift blocks halfLen k h_pre.2.1 h_pre.2.2.1 h_pre.2.2.2.1 (by omega)
    have _ := lf.hhPos
    have _ := lf.h2h
    have _ := lf.hb2h
    have _ := lf.hi0
    have _ := lf.hi1
    have _ := lf.hFwdZ
    omega
  mp_case loop_entry.k => refine ⟨fun j hj => by simp [kOf], h_pre.1⟩
  mp_case pre.Millipede.Lib.Crypto.MlDsa.montMul =>
    simp only [montMul.Pre]
    have lf := mkLayerIdx shift blocks halfLen k h_pre.2.1 h_pre.2.2.1 h_pre.2.2.2.1 (by omega)
    refine ⟨hinv.2 _ lf.hi1, ?_⟩
    rw [h_pre.2.2.2.2.1, zetasTab_get _ lf.hFwdZ]
    exact Nat.mod_lt _ (by decide)
  mp_case pre.Millipede.Lib.Crypto.MlDsa.modAdd =>
    simp only [modAdd.Pre, montMul.Post] at *
    have lf := mkLayerIdx shift blocks halfLen k h_pre.2.1 h_pre.2.2.1 h_pre.2.2.2.1 (by omega)
    exact ⟨hinv.2 _ lf.hi0, h_montMul.2⟩
  mp_case pre.Millipede.Lib.Crypto.MlDsa.modSub =>
    simp only [modSub.Pre, montMul.Post] at *
    have lf := mkLayerIdx shift blocks halfLen k h_pre.2.1 h_pre.2.2.1 h_pre.2.2.2.1 (by omega)
    exact ⟨hinv.2 _ lf.hi0, h_montMul.2⟩
  mp_case loop_step.k =>
    simp only [montMul.Post, modAdd.Post, modSub.Post] at *
    obtain ⟨rfl, _⟩ := hsp
    have lf := mkLayerIdx shift blocks halfLen pref.length h_pre.2.1 h_pre.2.2.1 h_pre.2.2.2.1
        (by omega)
    rw [h_pre.2.2.2.2.1, zetasTab_get _ lf.hFwdZ, h_pre.2.2.2.1] at h_montMul
    have htEq := montMul_std_eq _ _ _ _ h_montMul.2 (by
      unfold zetaMont rNat
      rfl) h_montMul.1
    have ⟨ha0, ha1⟩ := layer_at_k lf hinv
    have hss : 7 - (7 - shift) = shift := by omega
    refine layer_step_ok nttLayerSpec a a' shift blocks halfLen pref.length lf hinv _ _
      h_modAdd.2 ?_ h_modSub.2 ?_
    · unfold nttLayerSpec polyArrFn
      have hev := lf.heven0
      have hbl := lf.hblk0
      have hi0 := lf.hi0
      have hi1 := lf.hi1
      rw [hss, ← h_pre.2.2.1]
      simp only [hev, ↓reduceIte, hbl, hi0, hi1, dite_true]
      rw [h_modAdd.1, ha0, htEq, ha1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        Nat.mul_comm
            (a[pref.length / halfLen * (2 * halfLen) + pref.length % halfLen + halfLen]'hi1).toNat]
    · unfold nttLayerSpec polyArrFn
      have hod := lf.hodd1
      have hbl := lf.hblk1
      have hsb := lf.hsub1
      have hi0 := lf.hi0
      have hi1 := lf.hi1
      rw [hss, ← h_pre.2.2.1]
      simp only [hod, show ¬(1 = 0) from by decide, ↓reduceIte, hbl, hsb, hi0, hi1, dite_true]
      rw [h_modSub.1, ha0, htEq, ha1,
        Nat.mul_comm
            (a[pref.length / halfLen * (2 * halfLen) + pref.length % halfLen + halfLen]'hi1).toNat]
  mp_case loop_exit.k =>
    have lf := mkLayerIdx shift blocks halfLen 0 h_pre.2.1 h_pre.2.2.1 h_pre.2.2.2.1 (by decide)
    refine ⟨fun j hj => ?_, hinv.2⟩
    have hkl := kOf_lt halfLen j lf.hhPos lf.hex hj
    have hinvj := hinv.1 j hj
    simp only [hkl, ↓reduceIte] at hinvj
    exact hinvj

-- Constant-time 256-point FIPS 204 forward `NTT` (in-place, outputs reduced mod `q`).
public mp def ntt (a : &mut Arr (Labeled ℓ UInt64) 256)
    requires PolyValid a
    ensures NttPost a a' : Unit := do
  let zetas := zetasTab.make ()
  let mut shift : usize := 7
  let mut blocks : usize := 1
  let mut halfLen : usize := 128
  for _s in 0...<8 invariant pref _ =>
      (pref.length < 8 → shift' = 7 - pref.length ∧
        blocks' = 2 ^ pref.length ∧ halfLen' = 2 ^ (7 - pref.length)) ∧
      (∀ j, (hj : j < 256) → (a'[j]'hj).toNat = nttFrom pref.length (polyArrFn a) j) ∧
      PolyValid a' do
    nttLayer (&mut a) (&zetas) shift blocks halfLen
    if shift > 0 then
      shift := shift - 1
      blocks := blocks * 2
      halfLen := halfLen / 2

mp prove ntt by
  intro a
  mp_vcgen
  all_goals try have _hsp := Range.split_usize hsplit
  all_goals try simp only [ntt.Pre, ntt.Post, NttPost, nttSpec, PolyValid, zetasTab.make.Post,
    Scalar.toNat_usize, Scalar.bound_usize, sizeMax,
    Millipede.length_range_usize, List.length_nil, List.length_append,
    List.length_singleton] at *
  all_goals try mp_case obligation.loop_step._s obligation.loop_step._s.then =>
    exfalso
    simp only [decide_eq_true_eq] at *
    have hbnd := hinv.1 (by omega)
    have _ : 2 ^ pref.length ≤ 128 := @Nat.pow_le_pow_right 2 (by decide) _ 7 (by omega)
    omega
  mp_case pre.Millipede.Lib.Crypto.MlDsa.zetasTab.make => simp [zetasTab.make.Pre]
  mp_case loop_entry._s =>
    refine ⟨fun _ => by simp, fun j hj => by simp [nttFrom, polyArrFn, hj], h_pre⟩
  mp_case pre.Millipede.Lib.Crypto.MlDsa.nttLayer =>
    simp only [nttLayer.Pre]
    have hbnd := hinv.1 (by omega)
    have _ : 2 ^ pref.length ≤ 128 := @Nat.pow_le_pow_right 2 (by decide) _ 7 (by omega)
    have _ : 2 ^ (7 - pref.length) ≤ 128 := @Nat.pow_le_pow_right 2 (by decide) _ 7 (by omega)
    refine ⟨hinv.2.2, by omega, ?_, ?_, h_make, by omega, by omega, by omega⟩
    · rw [hbnd.1]
      exact hbnd.2.2
    · rw [hbnd.1, show 7 - (7 - pref.length) = pref.length by omega]
      exact hbnd.2.1
  mp_case loop_step._s =>
    simp only [nttLayer.Post, decide_eq_true_eq] at *
    have h7 : 7 - shift' = pref.length := by
      have := hinv.1 (by omega)
      omega
    refine ⟨fun hlt => ?_, fun j hj => ?_, h_nttLayer.2⟩
    · have hb := hinv.1 (by omega)
      first
      | (
        exfalso
        omega)
      | exact ⟨by omega, by rw [hb.2.1, Nat.pow_succ], by
          rw [hb.2.2, show 7 - pref.length = (7 - (pref.length + 1)) + 1 by omega,
            Nat.pow_succ, Nat.mul_div_left _ (by decide)]⟩
    · rw [h_nttLayer.1 j hj, h7]
      unfold nttFrom
      exact nttLayer_congr pref.length (by omega) _ _
        (fun i hi => by
          simp [polyArrFn, hi]
          exact hinv.2.1 i hi) j hj
  mp_case loop_exit._s =>
    exact hinv.2

-- Single constant-time FIPS 204 `InvNTT` Gentleman-Sande butterfly layer (without `1/256` scaling).
mp def invNttLayer (a : &mut Arr (Labeled ℓ UInt64) 256) (zetas : &Arr UInt64 256)
    (shift blocks halfLen : usize)
    requires PolyValid a ∧
      shift ≤ 7 ∧ halfLen = 2 ^ shift ∧ blocks = 2 ^ (7 - shift) ∧ zetas = zetasTab
    ensures (∀ j, (hj : j < 256) → (a'[j]'hj).toNat = invNttLayerSpec (7 - shift) (polyArrFn a) j) ∧
      PolyValid a' : Unit := do
  for k in 0...<128 invariant pref _ => InvNttLayerInv a a' shift halfLen pref.length do
    let blk : usize := k / halfLen
    let off : usize := k % halfLen
    let i0 : usize := blk * (2 * halfLen) + off
    let i1 : usize := i0 + halfLen
    let z : UInt64 := zetas[2 * blocks - 1 - blk]
    let u := a[i0]
    let v := a[i1]
    let diff := modSub v u
    a[i0] := modAdd u v
    a[i1] := montMul diff z

mp prove invNttLayer by
  intro a zetas shift blocks halfLen
  mp_vcgen
  all_goals try have hsp := Range.split_usize hsplit
  all_goals try simp only [invNttLayer.Pre, invNttLayer.Post, LayerInv, PolyValid,
    Scalar.toNat_usize, Scalar.bound_usize, sizeMax,
    Millipede.length_range_usize, List.length_nil, List.length_append, List.length_singleton] at *
  all_goals try mp_case obligation.loop_step.k =>
    exfalso
    have lf := mkLayerIdx shift blocks halfLen k h_pre.2.1 h_pre.2.2.1 h_pre.2.2.2.1 (by omega)
    have _ := lf.hhPos
    have _ := lf.h2h
    have _ := lf.hb2h
    have _ := lf.hi0
    have _ := lf.hi1
    have _ := lf.hInvZ
    have _ := lf.hInvPos
    have _ : 1 ≤ blocks := by
      rw [h_pre.2.2.2.1]
      exact Nat.pow_pos (by decide)
    have _ : blocks ≤ 128 := by
      rw [h_pre.2.2.2.1]
      exact @Nat.pow_le_pow_right 2 (by decide) _ 7 (by omega)
    omega
  mp_case loop_entry.k => refine ⟨fun j hj => by simp [kOf], h_pre.1⟩
  mp_case pre.Millipede.Lib.Crypto.MlDsa.modSub =>
    simp only [modSub.Pre]
    have lf := mkLayerIdx shift blocks halfLen k h_pre.2.1 h_pre.2.2.1 h_pre.2.2.2.1 (by omega)
    exact ⟨hinv.2 _ lf.hi1, hinv.2 _ lf.hi0⟩
  mp_case pre.Millipede.Lib.Crypto.MlDsa.modAdd =>
    simp only [modAdd.Pre]
    have lf := mkLayerIdx shift blocks halfLen k h_pre.2.1 h_pre.2.2.1 h_pre.2.2.2.1 (by omega)
    exact ⟨hinv.2 _ lf.hi0, hinv.2 _ lf.hi1⟩
  mp_case pre.Millipede.Lib.Crypto.MlDsa.montMul =>
    simp only [montMul.Pre, modSub.Post] at *
    have lf := mkLayerIdx shift blocks halfLen k h_pre.2.1 h_pre.2.2.1 h_pre.2.2.2.1 (by omega)
    refine ⟨h_modSub.2, ?_⟩
    rw [h_pre.2.2.2.2.1, zetasTab_get _ lf.hInvZ]
    exact Nat.mod_lt _ (by decide)
  mp_case loop_step.k =>
    simp only [modSub.Post, modAdd.Post, montMul.Post] at *
    obtain ⟨rfl, _⟩ := hsp
    have lf := mkLayerIdx shift blocks halfLen pref.length h_pre.2.1 h_pre.2.2.1 h_pre.2.2.2.1
        (by omega)
    rw [h_pre.2.2.2.2.1, zetasTab_get _ lf.hInvZ, h_pre.2.2.2.1] at h_montMul
    have hmEq := montMul_std_eq _ _ _ _ h_montMul.2 (by
      unfold zetaMont rNat
      rfl) h_montMul.1
    rw [h_modSub.1, Nat.mul_comm] at hmEq
    have ⟨ha0, ha1⟩ := layer_at_k lf hinv
    have hss : 7 - (7 - shift) = shift := by omega
    refine layer_step_ok invNttLayerSpec a a' shift blocks halfLen pref.length lf hinv _ _
      h_modAdd.2 ?_ h_montMul.2 ?_
    · unfold invNttLayerSpec polyArrFn
      have hev := lf.heven0
      have hi0 := lf.hi0
      have hi1 := lf.hi1
      rw [hss, ← h_pre.2.2.1]
      simp only [hev, ↓reduceIte, hi0, hi1, dite_true]
      rw [h_modAdd.1, ha0, ha1]
    · unfold invNttLayerSpec polyArrFn
      have hod := lf.hodd1
      have hbl := lf.hblk1
      have hsb := lf.hsub1
      have hi0 := lf.hi0
      have hi1 := lf.hi1
      rw [hss, ← h_pre.2.2.1]
      simp only [hod, show ¬(1 = 0) from by decide, ↓reduceIte, hbl, hsb, hi0, hi1, dite_true]
      rw [hmEq, ha0, ha1, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  mp_case loop_exit.k =>
    have lf := mkLayerIdx shift blocks halfLen 0 h_pre.2.1 h_pre.2.2.1 h_pre.2.2.2.1 (by decide)
    refine ⟨fun j hj => ?_, hinv.2⟩
    have hkl := kOf_lt halfLen j lf.hhPos lf.hex hj
    have hinvj := hinv.1 j hj
    simp only [hkl, ↓reduceIte] at hinvj
    exact hinvj

-- Unscaled `InvNTT` Gentleman-Sande 8-layer pass.
mp def invNttRaw (a : &mut Arr (Labeled ℓ UInt64) 256)
    requires PolyValid a
    ensures (∀ j, (hj : j < 256) → (a'[j]'hj).toNat = invNttLoops 8 (polyArrFn a) j) ∧
      PolyValid a' : Unit := do
  let zetas := zetasTab.make ()
  let mut shift : usize := 0
  let mut blocks : usize := 128
  let mut halfLen : usize := 1
  for _s in 0...<8 invariant pref _ =>
      (pref.length < 8 → shift' = pref.length ∧
        blocks' = 2 ^ (7 - pref.length) ∧ halfLen' = 2 ^ pref.length) ∧
      (∀ j, (hj : j < 256) → (a'[j]'hj).toNat = invNttLoops pref.length (polyArrFn a) j) ∧
      PolyValid a' do
    invNttLayer (&mut a) (&zetas) shift blocks halfLen
    if shift < 7 then
      shift := shift + 1
      blocks := blocks / 2
      halfLen := halfLen * 2

mp prove invNttRaw by
  intro a
  mp_vcgen
  all_goals try have _hsp := Range.split_usize hsplit
  all_goals try simp only [invNttRaw.Pre, invNttRaw.Post, PolyValid, zetasTab.make.Post,
    Scalar.toNat_usize, Scalar.bound_usize, sizeMax,
    Millipede.length_range_usize, List.length_nil, List.length_append,
    List.length_singleton] at *
  all_goals try mp_case obligation.loop_step._s obligation.loop_step._s.then =>
    exfalso
    simp only [decide_eq_true_eq] at *
    have hbnd := hinv.1 (by omega)
    have _ : 2 ^ pref.length ≤ 128 := @Nat.pow_le_pow_right 2 (by decide) _ 7 (by omega)
    omega
  mp_case pre.Millipede.Lib.Crypto.MlDsa.zetasTab.make => simp [zetasTab.make.Pre]
  mp_case loop_entry._s =>
    refine ⟨fun _ => by simp, fun j hj => by simp [invNttLoops, polyArrFn, hj], h_pre⟩
  mp_case pre.Millipede.Lib.Crypto.MlDsa.invNttLayer =>
    simp only [invNttLayer.Pre]
    have hbnd := hinv.1 (by omega)
    have _ : 2 ^ pref.length ≤ 128 := @Nat.pow_le_pow_right 2 (by decide) _ 7 (by omega)
    have _ : 2 ^ (7 - pref.length) ≤ 128 := @Nat.pow_le_pow_right 2 (by decide) _ 7 (by omega)
    refine ⟨hinv.2.2, by omega, ?_, ?_, h_make, by omega, by omega, by omega⟩
    · rw [hbnd.1]
      exact hbnd.2.2
    · rw [hbnd.1]
      exact hbnd.2.1
  mp_case loop_step._s =>
    simp only [invNttLayer.Post, decide_eq_true_eq] at *
    have h7 : shift' = pref.length := (hinv.1 (by omega)).1
    refine ⟨fun hlt => ?_, fun j hj => ?_, h_invNttLayer.2⟩
    · have hb := hinv.1 (by omega)
      first
      | (
        exfalso
        omega)
      | exact ⟨by omega, by
          rw [hb.2.1, show 7 - pref.length = (7 - (pref.length + 1)) + 1 by omega,
            Nat.pow_succ, Nat.mul_div_left _ (by decide)],
          by rw [hb.2.2, Nat.pow_succ]⟩
    · rw [h_invNttLayer.1 j hj, h7]
      unfold invNttLoops
      exact invNttLayer_congr (7 - pref.length) (by omega) _ _
        (fun i hi => by
          simp [polyArrFn, hi]
          exact hinv.2.1 i hi) j hj
  mp_case loop_exit._s =>
    exact hinv.2

-- Constant-time `256⁻¹` normalization pass for `InvNTT`.
mp def invNttScale (a : &mut Arr (Labeled ℓ UInt64) 256)
    requires PolyValid a
    ensures (∀ j, (hj : j < 256) → (a'[j]'hj).toNat = ((a[j]'hj).toNat * inv256Nat) % qNat) ∧
      PolyValid a' : Unit := do
  for i in 0...<256 invariant pref _ =>
      PolyMapInv
          (fun j => if hj : j < 256 then ((a[j]'hj).toNat * inv256Nat) % qNat else
            0) a' a pref.length do
    let v := a[i]
    a[i] := montMul v inv256Mont

mp prove invNttScale by
  intro a
  mp_vcgen
  all_goals try have _hsp := Range.split_usize hsplit
  all_goals try simp only [invNttScale.Pre, invNttScale.Post, PolyValid,
    Millipede.length_range_usize, List.length_nil, List.length_append, List.length_singleton] at *
  all_goals try
    mp_case obligation.loop_step.i =>
      exfalso
      omega
  mp_case loop_entry.i =>
    unfold PolyMapInv
    exact fun j hj => by simp
  mp_case pre.Millipede.Lib.Crypto.MlDsa.montMul =>
    simp only [montMul.Pre]
    have hi : i < 256 := by omega
    have haeq := hinv i hi
    simp only [show ¬(i < pref.length) from by omega, ↓reduceIte] at haeq
    exact ⟨
      by
        rw [haeq]
        exact h_pre i hi,
      by decide⟩
  mp_case loop_step.i =>
    simp only [montMul.Post] at *
    obtain ⟨rfl, _⟩ := _hsp
    have hi : pref.length < 256 := by omega
    have hEq := montMul_std_eq r.toNat _ inv256Nat _ h_montMul.2 (by decide) h_montMul.1
    have haeq := hinv pref.length hi
    simp only [Nat.lt_irrefl, ↓reduceIte] at haeq
    rw [haeq] at hEq
    exact polyMap_step hinv hi _ (by
      simp only [hi, dite_true]
      exact hEq)
  mp_case loop_exit.i =>
    have h := polyMap_exit hinv (fun j hj => by
      simp [hj]
      exact Nat.mod_lt _ (by decide))
    exact ⟨fun j hj => by simpa [hj] using h.1 j hj, h.2⟩

-- Constant-time 256-point FIPS 204 `InvNTT` with `256⁻¹` Montgomery normalization.
public mp def invNtt (a : &mut Arr (Labeled ℓ UInt64) 256)
    requires PolyValid a
    ensures InvNttPost a a' : Unit := do
  invNttRaw (&mut a)
  invNttScale (&mut a)

mp prove invNtt by
  intro a
  mp_vcgen
  all_goals simp only [invNtt.Pre, invNtt.Post, InvNttPost, invNttRaw.Pre, invNttRaw.Post,
    invNttScale.Pre, invNttScale.Post, invNttSpec] at *
  all_goals first
    | exact h_pre
    | exact h_invNttRaw.2
    | exact ⟨fun j hj => by rw [h_invNttScale.1 j hj, h_invNttRaw.1 j hj], h_invNttScale.2⟩

-- Constant-time pointwise polynomial addition `dst := a + b mod q`.
public mp def polyAdd (dst : &mut Arr (Labeled ℓ UInt64) 256)
    (a b : &Arr (Labeled ℓ UInt64) 256)
    requires PolyValid a ∧ PolyValid b
    ensures (∀ j, (hj : j < 256) →
      (dst'[j]'hj).toNat = ((a[j]'hj).toNat + (b[j]'hj).toNat) % qNat) ∧
      PolyValid dst' : Unit := do
  for i in 0...<256 invariant pref _ =>
      PolyMapInv
          (fun j => if hj : j < 256 then ((a[j]'hj).toNat + (b[j]'hj).toNat) % qNat else
            0) dst' dst pref.length do
    let x := a[i]
    let y := b[i]
    dst[i] := modAdd x y

mp prove polyAdd by
  intro dst a b
  mp_vcgen
  all_goals try have _hsp := Range.split_usize hsplit
  all_goals try simp only [polyAdd.Pre, polyAdd.Post, PolyValid,
    Millipede.length_range_usize, List.length_nil, List.length_append, List.length_singleton] at *
  all_goals try
    mp_case obligation.loop_step.i =>
      exfalso
      omega
  mp_case loop_entry.i =>
    unfold PolyMapInv
    exact fun j hj => by simp
  mp_case pre.Millipede.Lib.Crypto.MlDsa.modAdd =>
    simp only [modAdd.Pre]
    exact ⟨h_pre.1 _ (by omega), h_pre.2 _ (by omega)⟩
  mp_case loop_step.i =>
    simp only [modAdd.Post] at *
    obtain ⟨rfl, _⟩ := _hsp
    have hi : pref.length < 256 := by omega
    exact polyMap_step hinv hi _ (by
      simp only [hi, dite_true]
      exact h_modAdd.1)
  mp_case loop_exit.i =>
    have h := polyMap_exit hinv (fun j hj => by
      simp [hj]
      exact Nat.mod_lt _ (by decide))
    exact ⟨fun j hj => by simpa [hj] using h.1 j hj, h.2⟩

-- Constant-time pointwise polynomial subtraction `dst := a - b mod q`.
public mp def polySub (dst : &mut Arr (Labeled ℓ UInt64) 256)
    (a b : &Arr (Labeled ℓ UInt64) 256)
    requires PolyValid a ∧ PolyValid b
    ensures (∀ j, (hj : j < 256) →
      (dst'[j]'hj).toNat = ((a[j]'hj).toNat + qNat - (b[j]'hj).toNat) % qNat) ∧
      PolyValid dst' : Unit := do
  for i in 0...<256 invariant pref _ =>
      PolyMapInv
          (fun j => if hj : j < 256 then ((a[j]'hj).toNat + qNat - (b[j]'hj).toNat) % qNat else
            0) dst' dst pref.length do
    let x := a[i]
    let y := b[i]
    dst[i] := modSub x y

mp prove polySub by
  intro dst a b
  mp_vcgen
  all_goals try have _hsp := Range.split_usize hsplit
  all_goals try simp only [polySub.Pre, polySub.Post, PolyValid,
    Millipede.length_range_usize, List.length_nil, List.length_append, List.length_singleton] at *
  all_goals try
    mp_case obligation.loop_step.i =>
      exfalso
      omega
  mp_case loop_entry.i =>
    unfold PolyMapInv
    exact fun j hj => by simp
  mp_case pre.Millipede.Lib.Crypto.MlDsa.modSub =>
    simp only [modSub.Pre]
    exact ⟨h_pre.1 _ (by omega), h_pre.2 _ (by omega)⟩
  mp_case loop_step.i =>
    simp only [modSub.Post] at *
    obtain ⟨rfl, _⟩ := _hsp
    have hi : pref.length < 256 := by omega
    exact polyMap_step hinv hi _ (by
      simp only [hi, dite_true]
      exact h_modSub.1)
  mp_case loop_exit.i =>
    have h := polyMap_exit hinv (fun j hj => by
      simp [hj]
      exact Nat.mod_lt _ (by decide))
    exact ⟨fun j hj => by simpa [hj] using h.1 j hj, h.2⟩

-- Constant-time pointwise NTT-domain polynomial multiplication `dst := a ∘ b mod q`.
public mp def polyMulPointwise (dst : &mut Arr (Labeled ℓ UInt64) 256)
    (a b : &Arr (Labeled ℓ UInt64) 256)
    requires PolyValid a ∧ PolyValid b
    ensures (∀ j, (hj : j < 256) →
      (dst'[j]'hj).toNat = ((a[j]'hj).toNat * (b[j]'hj).toNat) % qNat) ∧
      PolyValid dst' : Unit := do
  for i in 0...<256 invariant pref _ =>
      PolyMapInv
          (fun j => if hj : j < 256 then ((a[j]'hj).toNat * (b[j]'hj).toNat) % qNat else
            0) dst' dst pref.length do
    let x := a[i]
    let y := b[i]
    let m := montMul x y
    dst[i] := montMul m r2ModQ

mp prove polyMulPointwise by
  intro dst a b
  mp_vcgen
  all_goals try have _hsp := Range.split_usize hsplit
  all_goals try simp only [polyMulPointwise.Pre, polyMulPointwise.Post, PolyValid,
    Millipede.length_range_usize, List.length_nil, List.length_append, List.length_singleton] at *
  all_goals try
    mp_case obligation.loop_step.i =>
      exfalso
      omega
  mp_case loop_entry.i =>
    unfold PolyMapInv
    exact fun j hj => by simp
  mp_case pre.Millipede.Lib.Crypto.MlDsa.montMul =>
    simp only [montMul.Pre] at *
    first | exact ⟨h_pre.1 _ (by omega), h_pre.2 _ (by omega)⟩ | exact ⟨h_montMul.2, by decide⟩
  mp_case loop_step.i =>
    simp only [montMul.Post] at *
    obtain ⟨rfl, _⟩ := _hsp
    have hi : pref.length < 256 := by omega
    exact polyMap_step hinv hi _ (by
      simp only [hi, dite_true]
      exact montMul_r2_eq r.toNat _ (a[pref.length]'hi).toNat
          (b[pref.length]'hi).toNat h_montMul_2.2 h_montMul.1 h_montMul_2.1)
  mp_case loop_exit.i =>
    have h := polyMap_exit hinv (fun j hj => by
      simp [hj]
      exact Nat.mod_lt _ (by decide))
    exact ⟨fun j hj => by simpa [hj] using h.1 j hj, h.2⟩

-- Constant-time infinity norm check returning `1` iff every centered residue satisfies `|c| <
-- bound`.
public mp def polyCheckNorm (a : &Arr (Labeled ℓ UInt64) 256) (bound : UInt64)
    requires PolyValid a ∧ bound ≤ 4190208
    ensures (result = 0 ∨ result = 1) ∧
      (result = 1 ↔ polyNormOkSpec (polyArrFn a) bound) : Labeled ℓ UInt64 := do
  let mut bad : Labeled ℓ UInt64 := a[0] ^^^ a[0]
  for i in 0...<256 invariant pref _ =>
      (bad'.toNat = 0 ∨ bad'.toNat = 1) ∧
      (bad'.toNat = 0 ↔ ∀ j < pref.length,
        min (polyArrFn a j) (qNat - polyArrFn a j) < bound.toNat) do
    let r := a[i]
    let okBit := ((r -% bound) ||| ((q -% bound) -% r)) >>> 63
    bad := bad ||| (okBit ^^^ 1)
  1 -% bad

mp prove polyCheckNorm by
  intro a bound
  mp_vcgen
  all_goals try have _hsp := Range.split_usize hsplit
  all_goals try simp only [polyCheckNorm.Pre, polyCheckNorm.Post, PolyValid, polyNormOkSpec,
    polyArrFn,
    Scalar.toNat, Millipede.length_range_usize, List.length_nil, List.length_append,
    List.length_singleton] at *
  all_goals try mp_case obligation obligation.loop_step.i =>
    exfalso
    first | omega | exact absurd (by decide : UInt64.toNat 63 < 64) ‹_›
  mp_case loop_entry.i =>
    refine ⟨Or.inl (by simp), ⟨fun _ j hj => by omega, fun _ => by simp⟩⟩
  mp_case loop_step.i =>
    have hi : i < 256 := by omega
    have _hb := norm_bit_ok (a[i]'hi) bound (h_pre.1 i hi) h_pre.2
    dsimp only at _hb
    have hor :
        ((bad' ||| (((a[i]'hi - bound ||| ((q - bound) - a[i]'hi)) >>> 63) ^^^ 1)).toNat = 0 ∨
        (bad' ||| (((a[i]'hi - bound ||| ((q - bound) - a[i]'hi)) >>> 63) ^^^ 1)).toNat = 1) ∧
        ((bad' ||| (((a[i]'hi - bound ||| ((q - bound) - a[i]'hi)) >>> 63) ^^^ 1)).toNat = 0 ↔
          bad'.toNat = 0 ∧
              (((a[i]'hi - bound ||| ((q - bound) - a[i]'hi)) >>> 63) ^^^ 1).toNat = 0) := by
      rw [UInt64.toNat_or]
      rcases hinv.1 with h0 | h1 <;> rcases _hb.1 with f0 | f1 <;>
        (try rw [h0]) <;> (try rw [h1]) <;> (try rw [f0]) <;> (try rw [f1]) <;> simp
    refine ⟨hor.1, ⟨fun hzero j hj => ?_, fun hall => ?_⟩⟩
    · have hboth := hor.2.mp hzero
      by_cases hji : j = i
      · subst j
        simpa [hi] using _hb.2.mp hboth.2
      · exact (hinv.2.mp hboth.1) j (by omega)
    · apply hor.2.mpr
      refine ⟨hinv.2.mpr fun j hj => hall j (by omega), _hb.2.mpr ?_⟩
      simpa [hi] using hall i (by omega)
  mp_case loop_exit.i =>
    have hle : bad'.toNat ≤ 1 := by rcases hinv.1 with h0 | h1 <;> omega
    have h1sub : (1 - bad').toNat = 1 - bad'.toNat := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by
        rw [show (1 : UInt64).toNat = 1 from rfl]
        omega)),
        show (1 : UInt64).toNat = 1 from rfl]
    refine ⟨?_, ?_⟩
    · rw [h1sub]
      rcases hinv.1 with h0 | h1 <;> (try rw [h0]) <;> (try rw [h1]) <;> simp
    · rw [h1sub]
      constructor
      · intro h j hj
        have hbad0 : bad'.toNat = 0 := by rcases hinv.1 with h0 | h1 <;> omega
        simpa [hj] using (hinv.2.mp hbad0) j hj
      · intro hall
        have hbad0 : bad'.toNat = 0 := hinv.2.mpr fun j hj => by
          simpa [hj] using hall j hj
        omega

end

/-! ## Variable-width bit packing, Keccak/SHAKE, sampling and hint codecs -/

/-- Upper bound for sponge slice lengths to keep loop ranges statically bounded. -/
public abbrev maxMsgLen : Nat := 65536

/-- Little-endian natural number encoded by packing `n` `w`-bit coefficients from `c`. -/
@[expose] public def bitStream (w : Nat) (c : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => bitStream w c n + (c n % 2 ^ w) * 2 ^ (n * w)

/-- Little-endian natural number encoded by `k` bytes from `b`. -/
@[expose] public def bytesVal (b : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => bytesVal b k + (b k % 256) * 2 ^ (8 * k)

/-- Byte `k` of a byte list, defaulting to `0` out of bounds. -/
@[expose] public def byteAt (bs : List UInt8) (k : Nat) : Nat := (bs.getD k 0).toNat

/-- Mathematical specification of byte `k` produced by FIPS 204 `SimpleBitPack`/`BitPack`. -/
@[expose] public def packBitsSpec (w : Nat) (c : Nat → Nat) (k : Nat) : Nat :=
  (bitStream w c 256 / 2 ^ (8 * k)) % 256

/-- Mathematical specification of coefficient `j` decoded by FIPS 204
  `SimpleBitUnpack`/`BitUnpack`. -/
@[expose] public def unpackBitsSpec (w : Nat) (b : Nat → Nat) (j : Nat) : Nat :=
  (bytesVal b (32 * w) / 2 ^ (j * w)) % 2 ^ w

private theorem nat_lor_disjoint (a b k : Nat) (ha : a < 2 ^ k) :
    a ||| (b * 2 ^ k) = a + b * 2 ^ k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or]
  by_cases hik : i < k
  · have hb : (b * 2 ^ k).testBit i = false := by
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]
      rw [show k = (k - i) + i by omega, Nat.pow_add, ← Nat.mul_assoc,
        Nat.mul_div_cancel _ (Nat.two_pow_pos i),
        show k - i = (k - i - 1) + 1 by omega, Nat.pow_succ, ← Nat.mul_assoc]
      simp
    have hsum : (a + b * 2 ^ k).testBit i = a.testBit i := by
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]
      rw [show k = (k - i) + i by omega, Nat.pow_add, ← Nat.mul_assoc,
        Nat.add_mul_div_right _ _ (Nat.two_pow_pos i),
        show k - i = (k - i - 1) + 1 by omega, Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm _ 2]
      rw [show (a / 2 ^ i + 2 * (b * 2 ^ (k - i - 1))) % 2 = (a / 2 ^ i) % 2 by omega]
    rw [hb, Bool.or_false, hsum]
  · have ha0 : a.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega)))
    have hsum : (a + b * 2 ^ k).testBit i = (b * 2 ^ k).testBit i := by
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
      rw [show i = k + (i - k) by omega, Nat.pow_add]
      have hk1 : (a + b * 2 ^ k) / 2 ^ k = b := by
        rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos k), Nat.div_eq_of_lt ha]
        omega
      have hk2 : (b * 2 ^ k) / (2 ^ k * 2 ^ (i - k)) = b / 2 ^ (i - k) := by
        rw [← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ (Nat.two_pow_pos k)]
      rw [← Nat.div_div_eq_div_mul, hk1, hk2]
    rw [ha0, Bool.false_or, hsum]

private theorem bitStream_lt (w : Nat) (c : Nat → Nat) : ∀ n, bitStream w c n < 2 ^ (n * w)
  | 0 => by simp [bitStream]
  | n + 1 => by
    have ih := bitStream_lt w c n
    have hcw : c n % 2 ^ w < 2 ^ w := Nat.mod_lt _ (Nat.two_pow_pos w)
    calc bitStream w c (n + 1)
        = bitStream w c n + (c n % 2 ^ w) * 2 ^ (n * w) := rfl
      _ < 2 ^ (n * w) + (c n % 2 ^ w) * 2 ^ (n * w) := by omega
      _ = (c n % 2 ^ w + 1) * 2 ^ (n * w) := by
          rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      _ ≤ 2 ^ w * 2 ^ (n * w) := Nat.mul_le_mul_right _ hcw
      _ = 2 ^ ((n + 1) * w) := by rw [Nat.add_mul, Nat.one_mul, Nat.pow_add, Nat.mul_comm (2 ^ w)]

private theorem bytesVal_div_pow2 (x : Nat) :
    ∀ k, bytesVal (fun i => (x / 2 ^ (8 * i)) % 256) k = x % 2 ^ (8 * k)
  | 0 => by simp [bytesVal, Nat.mod_one]
  | k + 1 => by
    have ih := bytesVal_div_pow2 x k
    simp only [bytesVal, ih]
    rw [Nat.mod_mod, show 8 * (k + 1) = 8 * k + 8 by omega, Nat.pow_add]
    have hmod2 : (x / 2 ^ (8 * k)) % 256 < 256 := Nat.mod_lt _ (by decide)
    have hmod1 : x % 2 ^ (8 * k) < 2 ^ (8 * k) := Nat.mod_lt _ (Nat.two_pow_pos _)
    have hp8 : (2 ^ 8 : Nat) = 256 := by decide
    rw [hp8]
    have h1 := Nat.div_add_mod x (2 ^ (8 * k))
    have h2 := Nat.div_add_mod (x / 2 ^ (8 * k)) 256
    have hq : x = x % 2 ^ (8 * k) + ((x / 2 ^ (8 * k)) % 256) * 2 ^ (8 * k) +
        (x / 2 ^ (8 * k) / 256) * (2 ^ (8 * k) * 256) := by
      calc x = 2 ^ (8 * k) * (x / 2 ^ (8 * k)) + x % 2 ^ (8 * k) := h1.symm
        _ = 2 ^ (8 * k) * (256 * (x / 2 ^ (8 * k) / 256) + (x / 2 ^ (8 * k)) % 256) +
            x % 2 ^ (8 * k) := by
            rw [h2]
        _ = (x / 2 ^ (8 * k) / 256) * (2 ^ (8 * k) * 256) +
            (x % 2 ^ (8 * k) + ((x / 2 ^ (8 * k)) % 256) * 2 ^ (8 * k)) := by
            rw [Nat.mul_add, Nat.mul_comm (2 ^ (8 * k)) (256 * _), Nat.mul_comm 256, Nat.mul_assoc,
              Nat.mul_comm (2 ^ (8 * k)) 256, Nat.mul_comm (2 ^ (8 * k)) (_ % 256),
              Nat.add_assoc, Nat.add_comm _ (x % 2 ^ (8 * k))]
        _ = _ := Nat.add_comm _ _
    have hm := Nat.mul_le_mul_right (2 ^ (8 * k)) hmod2
    rw [Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul, Nat.mul_comm 256] at hm
    have hlt : x % 2 ^ (8 * k) + ((x / 2 ^ (8 * k)) % 256) * 2 ^ (8 * k) < 2 ^ (8 * k) * 256 := by
      omega
    have hr : x % (2 ^ (8 * k) * 256) =
        x % 2 ^ (8 * k) + ((x / 2 ^ (8 * k)) % 256) * 2 ^ (8 * k) := by
      calc x % (2 ^ (8 * k) * 256)
          = ((x % 2 ^ (8 * k) + ((x / 2 ^ (8 * k)) % 256) * 2 ^ (8 * k)) +
              (x / 2 ^ (8 * k) / 256) * (2 ^ (8 * k) * 256)) % (2 ^ (8 * k) * 256) := by rw [← hq]
        _ = (x % 2 ^ (8 * k) + ((x / 2 ^ (8 * k)) % 256) * 2 ^ (8 * k)) % (2 ^ (8 * k) * 256) :=
            Nat.add_mul_mod_self_right _ _ _
        _ = _ := Nat.mod_eq_of_lt hlt
    exact hr.symm

private theorem bitStream_split (w : Nat) (c : Nat → Nat) (j : Nat) :
    ∀ n, j < n → ∃ hi,
        bitStream w c n = bitStream w c j + (c j % 2 ^ w) * 2 ^ (j * w) + hi * 2 ^ ((j + 1) * w)
  | 0, hj => by omega
  | n + 1, hj => by
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hjn | rfl
    · obtain ⟨hi, h⟩ := bitStream_split w c j n hjn
      have hd : n * w = (j + 1) * w + (n - j - 1) * w := by
        have : n = (j + 1) + (n - j - 1) := by omega
        calc n * w = ((j + 1) + (n - j - 1)) * w := by rw [← this]
          _ = (j + 1) * w + (n - j - 1) * w := Nat.add_mul _ _ _
      refine ⟨hi + (c n % 2 ^ w) * 2 ^ ((n - j - 1) * w), ?_⟩
      simp only [bitStream, h]
      rw [hd, Nat.pow_add, Nat.mul_comm (2 ^ ((j + 1) * w)), ← Nat.mul_assoc,
        Nat.add_assoc, ← Nat.add_mul]
    · exact ⟨0, by simp [bitStream]⟩

/-- Mathematical round-trip theorem: unpacking packed `w`-bit coefficients recovers the
  original values. -/
public theorem unpackBitsSpec_packBitsSpec (w : Nat) (c : Nat → Nat)
    (hc : ∀ j < 256, c j < 2 ^ w) (j : Nat) (hj : j < 256) :
    unpackBitsSpec w (packBitsSpec w c) j = c j := by
  unfold unpackBitsSpec packBitsSpec
  rw [bytesVal_div_pow2 (bitStream w c 256) (32 * w)]
  have hlt := bitStream_lt w c 256
  rw [show 8 * (32 * w) = 256 * w by omega, Nat.mod_eq_of_lt hlt]
  obtain ⟨hi, hsp⟩ := bitStream_split w c j 256 hj
  rw [hsp, Nat.add_assoc,
    show (j + 1) * w = w + j * w by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm],
    Nat.pow_add]
  have hp : 0 < 2 ^ (j * w) := Nat.two_pow_pos _
  have hlow := bitStream_lt w c j
  have hcomb : bitStream w c j + (c j % 2 ^ w * 2 ^ (j * w) + hi * (2 ^ w * 2 ^ (j * w))) =
      bitStream w c j + (c j % 2 ^ w + hi * 2 ^ w) * 2 ^ (j * w) := by
    rw [Nat.add_mul, Nat.mul_assoc hi]
  rw [hcomb, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hlow, Nat.zero_add]
  rw [Nat.add_mul_mod_self_right, Nat.mod_mod, Nat.mod_eq_of_lt (hc j hj)]

private theorem bytesVal_split (b : Nat → Nat) (m : Nat) :
    ∀ n, m ≤ n → ∃ hi, bytesVal b n = bytesVal b m + hi * 2 ^ (8 * m)
  | 0, h => by simp [show m = 0 by omega, bytesVal]
  | n + 1, h => by
    rcases Nat.lt_or_eq_of_le h with hlt | rfl
    · obtain ⟨hi, hs⟩ := bytesVal_split b m n (by omega)
      have hd : 2 ^ (8 * n) = 2 ^ (8 * m) * 2 ^ (8 * (n - m)) := by
        rw [← Nat.pow_add, ← Nat.mul_add, show m + (n - m) = n by omega]
      refine ⟨hi + (b n % 256) * 2 ^ (8 * (n - m)), ?_⟩
      simp only [bytesVal, hs, hd]
      have hm1 : b n % 256 * (2 ^ (8 * m) * 2 ^ (8 * (n - m))) =
          (b n % 256 * 2 ^ (8 * (n - m))) * 2 ^ (8 * m) := by
        rw [Nat.mul_comm (2 ^ (8 * m)), Nat.mul_assoc]
      have hm2 : (hi + b n % 256 * 2 ^ (8 * (n - m))) * 2 ^ (8 * m) =
          hi * 2 ^ (8 * m) + b n % 256 * 2 ^ (8 * (n - m)) * 2 ^ (8 * m) :=
        Nat.add_mul _ _ _
      omega
    · exact ⟨0, by simp⟩

private theorem bytesVal_set_ge (xs : List UInt8) (k n : Nat) (v : UInt8) (h : n ≤ k) :
    bytesVal (byteAt (xs.set k v)) n = bytesVal (byteAt xs) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [bytesVal, ih (by omega), byteAt, List.getD_eq_getElem?_getD,
      List.getElem?_set_ne (by omega : k ≠ n)]

private theorem bytesVal_set_eq (xs : List UInt8) (n : Nat) (v : UInt8) (hn : n < xs.length) :
    bytesVal (byteAt (xs.set n v)) (n + 1) = bytesVal (byteAt xs) n + v.toNat * 2 ^ (8 * n) := by
  simp only [bytesVal, bytesVal_set_ge xs n n v (Nat.le_refl _), byteAt,
    List.getD_eq_getElem?_getD, List.getElem?_set_self hn, Option.getD_some,
    Nat.mod_eq_of_lt v.toNat_lt]

private theorem polyValid_set (a : Arr UInt64 256) (h : PolyValid a) (idx : Nat) (hi : idx < 256)
    (v : UInt64) (hv : v.toNat < qNat) : PolyValid (a.set idx v hi) := by
  intro j hj
  by_cases hji : j = idx
  · subst hji
    simpa [Vector.getElem_set_self] using hv
  · simpa [Vector.getElem_set_ne _ _ (Ne.symm hji)] using h j hj

private theorem byteAt_set_le_one (xs : List UInt8) (k : Nat) (v : UInt8) (hv : v.toNat ≤ 1)
    (lim : Nat) (hx : ∀ p < lim, byteAt xs p ≤ 1) : ∀ p < lim, byteAt (xs.set k v) p ≤ 1 := by
  intro p hp
  by_cases hpk : p = k
  · subst hpk
    simp only [byteAt, List.getD_eq_getElem?_getD]
    by_cases hk : p < xs.length
    · simp [List.getElem?_set_self hk, hv]
    · have : (xs.set p v)[p]? = none := List.getElem?_eq_none (by
      simp
      omega)
      simp [this]
  · simp only [byteAt, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hpk)]
    exact hx p hp

private theorem slice_u8_toNat_lt (s : Slice UInt8) (i : Nat) (h : i < s.toList.length) :
    (s.toVector[i]'(by
      simp only [Slice.len]
      exact h)).toNat < 256 := UInt8.toNat_lt _

private theorem nat_and_255_lt (x : Nat) : x &&& 255 < 256 := by
  rw [show (255 : Nat) = 2 ^ 8 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (by decide)

-- Keccak-f[1600] 24 round constants for SHAKE128/SHAKE256.
mp table keccakRc : Arr UInt64 24 := #v[
  0x0000000000000001, 0x0000000000008082, 0x800000000000808a, 0x8000000080008000,
  0x000000000000808b, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
  0x000000000000008a, 0x0000000000000088, 0x0000000080008009, 0x000000008000000a,
  0x000000008000808b, 0x800000000000008b, 0x8000000000008089, 0x8000000000008003,
  0x8000000000008002, 0x8000000000000080, 0x000000000000800a, 0x800000008000000a,
  0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008
]

-- Keccak pi permutation lane indices.
mp table keccakPi : Arr UInt8 24 := #v[
  10, 7, 11, 17, 18, 3, 5, 16, 8, 21, 24, 4, 15, 23, 19, 13, 12, 2, 20, 14, 22, 9, 6, 1
]

-- Keccak rho lane rotation counts.
mp table keccakRho : Arr UInt64 24 := #v[
  1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 2, 14, 27, 41, 56, 8, 25, 43, 62, 18, 39, 61, 20, 44
]

private theorem keccakPi_lt_fin : ∀ k : Fin 24, (keccakPi[k.1]'k.2).toNat < 25 := by decide
private theorem keccakRho_lt_fin : ∀ k : Fin 24, 1 ≤ (keccakRho[k.1]'k.2).toNat ∧
    (keccakRho[k.1]'k.2).toNat < 64 := by decide
private theorem keccakPi_lt (k : Nat) (hk : k < 24) : (keccakPi[k]'hk).toNat < 25 :=
  keccakPi_lt_fin ⟨k, hk⟩
private theorem keccakRho_lt (k : Nat) (hk : k < 24) : 1 ≤ (keccakRho[k]'hk).toNat ∧
    (keccakRho[k]'hk).toNat < 64 := keccakRho_lt_fin ⟨k, hk⟩

section
variable {ℓ : Secrecy}

-- Constant-time variable-width bit packing (`1 ≤ w ≤ 20`) from 256 coefficients to `32 * w` bytes.
public mp def packBits (a : &Arr (Labeled ℓ UInt64) 256) (out : &mut [Labeled ℓ UInt8])
    (w : usize)
    requires 1 ≤ w ∧ w ≤ 20 ∧ 32 * w ≤ out.len ∧ ∀ j, (hj : j < 256) → (a[j]'hj).toNat < 2 ^ w
    ensures bytesVal (byteAt out'.toList) (32 * w) = bitStream w (polyArrFn a) 256 ∧
      out'.toList.length = out.toList.length : Unit := do
  let mut acc : Labeled ℓ UInt64 := 0
  let mut bits : usize := 0
  let mut outIdx : usize := 0
  for i in 0...<256 invariant pref _ =>
      bits' < 8 ∧ 8 * outIdx' + bits' = pref.length * w ∧
      acc'.toNat < 2 ^ bits' ∧ out'.toList.length = out.toList.length ∧
      bytesVal (byteAt out'.toList) outIdx' + acc'.toNat * 2 ^ (8 * outIdx') =
        bitStream w (polyArrFn a) pref.length do
    acc := acc ||| (a[i] <<< bits.toUInt64)
    bits := bits + w
    for _k in 0...<3 invariant kpref _ =>
        bits' < 8 + 8 * (3 - kpref.length) ∧
        8 * outIdx' + bits' = (i + 1) * w ∧
        acc'.toNat < 2 ^ bits' ∧ out'.toList.length = out.toList.length ∧
        bytesVal (byteAt out'.toList) outIdx' + acc'.toNat * 2 ^ (8 * outIdx') =
          bitStream w (polyArrFn a) (i + 1) do
      if 8 ≤ bits then
        out[outIdx] := (acc &&& 255).toUInt8
        acc := acc >>> 8
        bits := bits - 8
        outIdx := outIdx + 1

mp prove packBits by
  intro a out w
  mp_vcgen
  mp_case obligation =>
    exfalso
    have := out.bounded
    simp_all [packBits.Pre, Slice.len, sizeMax, Scalar.toNat_usize, Scalar.toNat_u64,
      Scalar.bound_usize]
    all_goals try omega
    all_goals (
      try (have _hsp := Range.split_usize hsplit)
      try (have hmw : (i + 1) * w ≤ 256 * w := Nat.mul_le_mul_right w (by omega))
      try (have hand : acc'.toNat &&& 255 < 256 := nat_and_255_lt _)
      omega)
  mp_case loop_entry.i =>
    simp [bytesVal, bitStream]
  mp_case loop_entry._k =>
    obtain ⟨rfl, _⟩ := Range.split_usize hsplit
    simp only [packBits.Pre, Scalar.toNat_usize, Scalar.toNat_u64, List.length_nil] at *
    have ha_lt := h_pre.2.2.2.1 pref.length ‹_›
    have hbw : UInt64.toNat (UInt64.ofNat bits') % 64 = bits' := by
      simp
      omega
    have hsh_lt : (a[pref.length]).toNat * 2 ^ bits' < 2 ^ (bits' + w) := by
      have hm := Nat.mul_lt_mul_of_pos_right ha_lt (Nat.two_pow_pos bits')
      rwa [← Nat.pow_add, Nat.add_comm w bits'] at hm
    have hpow_le : 2 ^ (bits' + w) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
    have hsh_eq : (a[pref.length] <<< UInt64.ofNat bits').toNat =
        (a[pref.length]).toNat * 2 ^ bits' := by
      rw [UInt64.toNat_shiftLeft, hbw, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
    have hacc_eq : (acc' ||| a[pref.length] <<< UInt64.ofNat bits').toNat =
        acc'.toNat + (a[pref.length]).toNat * 2 ^ bits' := by
      rw [UInt64.toNat_or, hsh_eq, nat_lor_disjoint _ _ _ hinv.2.2.1]
    have hpow : 2 ^ (bits' + w) = 2 ^ w * 2 ^ bits' := by
      rw [Nat.add_comm bits' w, Nat.pow_add]
    have hmul : (a[pref.length]).toNat * 2 ^ bits' + 2 ^ bits' ≤ 2 ^ w * 2 ^ bits' := by
      have := Nat.mul_le_mul_right (2 ^ bits') ha_lt
      rwa [Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul] at this
    have hp_eq : 2 ^ bits' * 2 ^ (8 * outIdx') = 2 ^ (pref.length * w) := by
      rw [← Nat.pow_add, Nat.add_comm bits', hinv.2.1]
    refine ⟨
      by omega,
      ?_,
      by
        rw [hacc_eq]
        have := hinv.2.2.1
        omega,
      trivial,
      ?_⟩
    · rw [Nat.add_mul, Nat.one_mul]
      omega
    · rw [hacc_eq, Nat.add_mul, Nat.mul_assoc, hp_eq, ← Nat.add_assoc, hinv.2.2.2.2]
      simp only [bitStream, polyArrFn, dif_pos ‹pref.length < 256›, Nat.mod_eq_of_lt ha_lt]
  mp_case loop_step._k.then =>
    obtain ⟨_, _⟩ := Range.split_usize hsplit
    simp only [packBits.Pre, Slice.len, Scalar.toNat_usize, Scalar.toNat_u64, UInt64.toNat_and,
      UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow, Vector.toList_set, List.length_append,
      List.length_singleton, decide_eq_true_eq] at *
    have hlt : acc'.toNat / 2 ^ 8 < 2 ^ (bits' - 8) := by
      rw [Nat.div_lt_iff_lt_mul (by decide), ← Nat.pow_add,
        show bits' - 8 + 8 = bits' by omega]
      exact hinv.2.2.1
    have h256 : (2 ^ 8 : Nat) = 256 := by decide
    have hm8 : UInt64.toNat 8 % 64 = 8 := by decide
    rw [Nat.zero_add, hm8, h256, bytesVal_set_eq _ _ _ (by omega)]
    have hbyte : ((acc' &&& 255).toUInt8).toNat = acc'.toNat % 256 := by
      rw [UInt64.toNat_toUInt8, UInt64.toNat_and, show (255 : UInt64).toNat = 2 ^ 8 - 1 by decide,
        Nat.and_two_pow_sub_one_eq_mod, h256, Nat.mod_mod]
    rw [hbyte, show 8 * (outIdx' + 1) = 8 * outIdx' + 8 by omega, Nat.pow_add, h256]
    have hsum : acc'.toNat % 256 + 256 * (acc'.toNat / 256) = acc'.toNat := by omega
    refine ⟨by omega, by omega, hlt, by simpa using hinv.2.2.2.1, ?_⟩
    have hm : acc'.toNat / 256 * (2 ^ (8 * outIdx') * 256) =
        (256 * (acc'.toNat / 256)) * 2 ^ (8 * outIdx') := by
      rw [Nat.mul_comm (2 ^ (8 * outIdx')) 256, ← Nat.mul_assoc, Nat.mul_comm _ 256]
    rw [hm, Nat.add_assoc (bytesVal (byteAt out'.toList) outIdx'), ← Nat.add_mul, hsum]
    exact hinv.2.2.2.2
  mp_case loop_step._k.else =>
    obtain ⟨_, _⟩ := Range.split_usize hsplit
    simp only [List.length_append, List.length_singleton, decide_eq_true_eq] at *
    exact ⟨by omega, hinv.2.1, hinv.2.2.1, hinv.2.2.2.1, hinv.2.2.2.2⟩
  mp_case loop_exit._k =>
    simp only [length_range_usize] at hinv
    obtain ⟨rfl, _⟩ := Range.split_usize hsplit
    simp only [List.length_append, List.length_singleton]
    omega
  mp_case loop_exit.i =>
    simp only [packBits.Post, length_range_usize] at *
    have hw0 : bits' = 0 ∧ outIdx' = 32 * w := by omega
    rw [hw0.1] at hinv
    have ha0 : acc'.toNat = 0 := by
      have := hinv.2.2.1
      simp at this
      exact this
    have hm := hinv.2.2.2.2
    rw [hw0.2, ha0, Nat.zero_mul, Nat.add_zero] at hm
    exact ⟨hm, hinv.2.2.2.1⟩

-- Constant-time variable-width bit unpacking (`1 ≤ w ≤ 20`) from `32 * w` bytes to 256
-- coefficients.
public mp def unpackBits (inp : &[Labeled ℓ UInt8]) (out : &mut Arr (Labeled ℓ UInt64) 256)
    (w : usize)
    requires 1 ≤ w ∧ w ≤ 20 ∧ 32 * w ≤ inp.len
    ensures (∀ j, (hj : j < 256) → (out'[j]'hj).toNat = unpackBitsSpec w (byteAt inp.toList) j) ∧
      ∀ j, (hj : j < 256) → (out'[j]'hj).toNat < 2 ^ w : Unit := do
  let mask : UInt64 := (1 <<< w.toUInt64) -% 1
  let mut acc : Labeled ℓ UInt64 := 0
  let mut bits : usize := 0
  let mut inIdx : usize := 0
  for i in 0...<256 invariant pref _ =>
      bits' < 8 ∧ inIdx' ≤ 32 * w ∧ 8 * inIdx' = pref.length * w + bits' ∧
      acc'.toNat < 2 ^ bits' ∧
          acc'.toNat = bytesVal (byteAt inp.toList) inIdx' / 2 ^ (pref.length * w) ∧
      ∀ j, (hj : j < 256) → (out'[j]'hj).toNat =
        if j < pref.length then unpackBitsSpec w (byteAt inp.toList) j else (out[j]'hj).toNat do
    for _k in 0...<3 invariant kpref _ =>
        i < 256 ∧ bits' < w + 8 ∧ (w ≤ bits' ∨ 8 * kpref.length ≤ bits') ∧
        inIdx' ≤ 32 * w ∧ 8 * inIdx' = i * w + bits' ∧
        acc'.toNat < 2 ^ bits' ∧
        acc'.toNat = bytesVal (byteAt inp.toList) inIdx' / 2 ^ (i * w) do
      if bits < w then
        acc := acc ||| (inp[inIdx].toUInt64 <<< bits.toUInt64)
        bits := bits + 8
        inIdx := inIdx + 1
    out[i] := acc &&& mask
    acc := acc >>> w.toUInt64
    bits := bits - w

mp prove unpackBits by
  intro inp out w
  mp_vcgen
  mp_case obligation =>
    exfalso
    have := inp.bounded
    simp_all [unpackBits.Pre, Slice.len, sizeMax, Scalar.toNat_usize, Scalar.toNat_u64,
      Scalar.bound_usize, length_range_usize]
    all_goals (
      first
      | exact h_pre.2.1
      | omega
      | (have _hmw : (i + 1) * w ≤ 256 * w := Nat.mul_le_mul_right w (by omega)
         have _ := Nat.add_mul i 1 w
         omega)
      | (have _hsh : ((1 : UInt64) <<< UInt64.ofNat w).toNat = 2 ^ w := by
           have _ := Nat.pow_le_pow_right (by decide : 1 ≤ 2) h_pre.2.1
           rw [UInt64.toNat_shiftLeft,
             show (UInt64.ofNat w).toNat % 64 = w from by
               simp
               omega,
             show (1 : UInt64).toNat = 1 by decide, Nat.shiftLeft_eq,
             Nat.one_mul, Nat.mod_eq_of_lt (by omega)]
         have _hpos : 0 < 2 ^ w := Nat.two_pow_pos w
         have _hle : (1 : UInt64) ≤ 1 <<< UInt64.ofNat w := by
           simp [UInt64.le_iff_toNat_le, _hsh]
           omega
         omega))
  mp_case loop_entry.i =>
    simp [bytesVal]
  mp_case loop_entry._k =>
    obtain ⟨rfl, _⟩ := Range.split_usize hsplit
    exact ⟨by omega, by omega, Or.inr (by simp), hinv.2.1, hinv.2.2.1, hinv.2.2.2.1, hinv.2.2.2.2.1⟩
  mp_case loop_step._k.then =>
    obtain ⟨_, _⟩ := Range.split_usize hsplit
    simp only [unpackBits.Pre, Slice.len, Scalar.toNat_usize, Scalar.toNat_u64,
      List.length_append, List.length_singleton, decide_eq_true_eq] at *
    have hbmod : UInt64.toNat (UInt64.ofNat bits') % 64 = bits' := by
      simp
      omega
    have hin : inIdx' < inp.toList.length := by omega
    have hb_lt : (inp.toList[inIdx']).toNat < 256 := UInt8.toNat_lt _
    have hpow_le : 2 ^ (bits' + 8) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
    have hbat : byteAt inp.toList inIdx' = (inp.toList[inIdx']).toNat := by
      simp [byteAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hin]
    have hv : inp.toVector[0 + inIdx'] = inp.toList[inIdx'] := by simp [Slice.toVector]
    have hsh : inp.toVector[0 + inIdx'].toNat * 2 ^ ((UInt64.ofNat bits').toNat % 64) % 2 ^ 64 =
        byteAt inp.toList inIdx' * 2 ^ bits' := by
      have hm := Nat.mul_lt_mul_of_pos_right hb_lt (Nat.two_pow_pos bits')
      rw [show 256 = 2 ^ 8 by decide, ← Nat.pow_add, Nat.add_comm 8 bits'] at hm
      rw [hv, hbmod, Nat.mod_eq_of_lt (by omega), hbat]
    have hsum_eq : acc'.toNat ||| byteAt inp.toList inIdx' * 2 ^ bits' =
        acc'.toNat + byteAt inp.toList inIdx' * 2 ^ bits' :=
      nat_lor_disjoint _ _ _ hinv.2.2.2.2.2.1
    have hbat2 : byteAt inp.toList inIdx' < 2 ^ 8 := by
      rw [hbat]
      exact hb_lt
    have hm2 := Nat.mul_le_mul_right (2 ^ bits') hbat2
    rw [Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul,
      show 2 ^ 8 * 2 ^ bits' = 2 ^ (bits' + 8) by rw [Nat.add_comm bits' 8, Nat.pow_add]] at hm2
    have hlt_acc : (acc' ||| inp.toVector[0 + inIdx'].toUInt64 <<< UInt64.ofNat bits').toNat <
        2 ^ (bits' + 8) := by
      rw [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt8.toNat_toUInt64, Nat.shiftLeft_eq, hsh,
        hsum_eq]
      have := hinv.2.2.2.2.2.1
      omega
    have hp : 2 ^ (8 * inIdx') = 2 ^ bits' * 2 ^ (i * w) := by
      rw [hinv.2.2.2.2.1, Nat.add_comm, Nat.pow_add]
    have hacc_eq : (acc' ||| inp.toVector[0 + inIdx'].toUInt64 <<< UInt64.ofNat bits').toNat =
        bytesVal (byteAt inp.toList) (inIdx' + 1) / 2 ^ (i * w) := by
      rw [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt8.toNat_toUInt64, Nat.shiftLeft_eq, hsh,
        hsum_eq,
        bytesVal, byteAt, Nat.mod_eq_of_lt (UInt8.toNat_lt _), hp, ← Nat.mul_assoc,
        Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), hinv.2.2.2.2.2.2]
    have hk_or : w ≤ bits' + 8 ∨ 8 * (kpref.length + 1) ≤ bits' + 8 := by
      rcases hinv.2.2.1 with hw | hk <;> omega
    have _hmw : (i + 1) * w ≤ 256 * w := Nat.mul_le_mul_right w hinv.1
    have _haddw : (i + 1) * w = i * w + 1 * w := Nat.add_mul i 1 w
    refine ⟨hinv.1, by omega, hk_or, by omega, by omega, hlt_acc, hacc_eq⟩
  mp_case loop_step._k.else =>
    obtain ⟨_, _⟩ := Range.split_usize hsplit
    simp only [List.length_append, List.length_singleton, decide_eq_true_eq] at *
    exact ⟨hinv.1, hinv.2.1, Or.inl (by omega), hinv.2.2.2.1, hinv.2.2.2.2.1, hinv.2.2.2.2.2.1,
      hinv.2.2.2.2.2.2⟩
  mp_case loop_exit._k =>
    obtain ⟨rfl, _⟩ := Range.split_usize hsplit
    simp only [unpackBits.Pre, Scalar.toNat_usize, Scalar.toNat_u64, List.length_append,
      List.length_singleton, length_range_usize] at *
    have _hw_le : w ≤ bits' := by
      rcases hinv.2.2.1 with _hw | _hk <;> omega
    have h8_3 : 8 * inIdx' = pref.length * w + bits' := hinv.2.2.2.2.1
    have hi_bound : inIdx' ≤ 32 * w := hinv.2.2.2.1
    have hacc3 : acc'.toNat = bytesVal (byteAt inp.toList) inIdx' / 2 ^ (pref.length * w) :=
      hinv.2.2.2.2.2.2
    have hwm : UInt64.toNat (UInt64.ofNat w) % 64 = w := by
      simp
      omega
    have h1lt : 2 ^ w ≤ 2 ^ 20 := Nat.pow_le_pow_right (by decide) h_pre.2.1
    have hsh : ((1 : UInt64) <<< UInt64.ofNat w).toNat = 2 ^ w := by
      rw [UInt64.toNat_shiftLeft, hwm, show (1 : UInt64).toNat = 1 by decide, Nat.shiftLeft_eq,
        Nat.one_mul, Nat.mod_eq_of_lt (by omega)]
    have hpos : 0 < 2 ^ w := Nat.two_pow_pos w
    have hmask : ((1 <<< UInt64.ofNat w) - 1).toNat = 2 ^ w - 1 := by
      have hle : (1 : UInt64) ≤ 1 <<< UInt64.ofNat w := by
        simp [UInt64.le_iff_toNat_le, hsh]
        omega
      rw [UInt64.toNat_sub_of_le _ _ hle, hsh]
      rfl
    have hand_eq : (acc' &&& (1 <<< UInt64.ofNat w - 1)).toNat = acc'.toNat % 2 ^ w := by
      rw [UInt64.toNat_and, hmask, Nat.and_two_pow_sub_one_eq_mod]
    have hsplit_b : bytesVal (byteAt inp.toList) (32 * w) / 2 ^ (pref.length * w) % 2 ^ w =
        acc'.toNat % 2 ^ w := by
      obtain ⟨hi, hsp⟩ := bytesVal_split (byteAt inp.toList) inIdx' (32 * w) hi_bound
      have hexp : 2 ^ (8 * inIdx') = 2 ^ (bits' - w) * 2 ^ w * 2 ^ (pref.length * w) := by
        rw [h8_3, show pref.length * w + bits' = (bits' - w) + w + pref.length * w by omega,
          Nat.pow_add, Nat.pow_add]
      rw [hsp, hexp, ← Nat.mul_assoc hi _ _,
        Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), ← hacc3,
        ← Nat.mul_assoc hi _ _, Nat.add_mul_mod_self_right]
    have hdiv_w : (acc' >>> UInt64.ofNat w).toNat =
        bytesVal (byteAt inp.toList) inIdx' / 2 ^ ((pref.length + 1) * w) := by
      rw [UInt64.toNat_shiftRight, hwm, Nat.shiftRight_eq_div_pow, hacc3, Nat.div_div_eq_div_mul,
        ← Nat.pow_add,
            show pref.length * w + w = (pref.length + 1) * w by rw [Nat.add_mul, Nat.one_mul]]
    have hacc_lt : (acc' >>> UInt64.ofNat w).toNat < 2 ^ (bits' - w) := by
      rw [UInt64.toNat_shiftRight, hwm, Nat.shiftRight_eq_div_pow,
        Nat.div_lt_iff_lt_mul hpos, ← Nat.pow_add, show bits' - w + w = bits' by omega]
      exact hinv.2.2.2.2.2.1
    refine ⟨by omega, hi_bound, ?_, hacc_lt, hdiv_w, ?_⟩
    · rw [Nat.add_mul, Nat.one_mul]
      omega
    · intro j hj
      by_cases hjp : j = pref.length
      · subst hjp
        simp only [Vector.getElem_set_self, hand_eq, hsplit_b, unpackBitsSpec]
        simp
      · have hprev : ∀ j, (hj : j < 256) → (out'[j]'hj).toNat =
            if j < pref.length then unpackBitsSpec w (byteAt inp.toList) j else (out[j]'hj).toNat :=
          ‹_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ ∀ j, (hj : j < 256) → _›.2.2.2.2.2
        simp only [Vector.getElem_set_ne _ _ (by omega : pref.length ≠ j), hprev j hj]
        have : (j < pref.length + 1) = (j < pref.length) :=
          propext ⟨fun _ => by omega, fun _ => by omega⟩
        simp [this]
  mp_case loop_exit.i =>
    simp only [unpackBits.Post, length_range_usize] at *
    exact ⟨fun j hj => by simpa [hj] using hinv.2.2.2.2.2 j hj, fun j hj => by
      have heq := hinv.2.2.2.2.2 j hj
      simp only [hj, ↓reduceIte, unpackBitsSpec] at heq
      rw [heq]
      exact Nat.mod_lt _ (Nat.two_pow_pos w)⟩

-- Single Keccak-f[1600] permutation round parameterized by `rnd < 24`.
mp def keccakRound (st : &mut Arr (Labeled ℓ UInt64) 25) (rnd : usize)
    requires rnd < 24 ensures True : Unit := do
  let pi := keccakPi.make ()
  let rho := keccakRho.make ()
  let rc := keccakRc.make ()
  let mut bc : Arr (Labeled ℓ UInt64) 5 := .replicate _ 0
  for x in 0...<5 invariant _ _ => True do
    bc[x] := st[x] ^^^ st[x + 5] ^^^ st[x + 10] ^^^ st[x + 15] ^^^ st[x + 20]
  for x in 0...<5 invariant _ _ => True do
    let d := bc[(x + 4) % 5] ^^^ ((bc[(x + 1) % 5] <<< 1) ||| (bc[(x + 1) % 5] >>> 63))
    st[x] := st[x] ^^^ d
    st[x + 5] := st[x + 5] ^^^ d
    st[x + 10] := st[x + 10] ^^^ d
    st[x + 15] := st[x + 15] ^^^ d
    st[x + 20] := st[x + 20] ^^^ d
  let mut t := st[1]
  for k in 0...<24 invariant _ _ => True do
    let j := pi[k].toUsize
    let r := rho[k]
    let next := st[j]
    st[j] := (t <<< r) ||| (t >>> (64 -% r))
    t := next
  for y in 0...<5 invariant _ _ => True do
    let row := 5 * y
    let b0 := st[row]
    let b1 := st[row + 1]
    let b2 := st[row + 2]
    let b3 := st[row + 3]
    let b4 := st[row + 4]
    st[row] := b0 ^^^ ((~~~b1) &&& b2)
    st[row + 1] := b1 ^^^ ((~~~b2) &&& b3)
    st[row + 2] := b2 ^^^ ((~~~b3) &&& b4)
    st[row + 3] := b3 ^^^ ((~~~b4) &&& b0)
    st[row + 4] := b4 ^^^ ((~~~b0) &&& b1)
  st[0] := st[0] ^^^ rc[rnd]

mp prove keccakRound by
  intro st rnd
  mp_vcgen
  all_goals try exact trivial
  all_goals exfalso
  all_goals try (obtain ⟨rfl, _⟩ := Range.split_usize ‹_ = _ ++ _ :: _›)
  all_goals simp_all [keccakRound.Pre, keccakPi.make.Post, keccakRho.make.Post, keccakRc.make.Post,
    Scalar.toNat_usize, Scalar.toNat_u64, Scalar.bound_usize, sizeMax]
  all_goals try omega
  all_goals (
    have hk := keccakPi_lt _ ‹_›
    have hr := keccakRho_lt _ ‹_›
    try (
      have hsub : (64 - keccakRho[pref.length]).toNat = 64 - keccakRho[pref.length].toNat :=
        UInt64.toNat_sub_of_le _ _ (by
          simp [UInt64.le_iff_toNat_le]
          omega)
      omega)
    try omega)

-- Full 24-round Keccak-f[1600] state permutation.
public mp def keccakPermute (st : &mut Arr (Labeled ℓ UInt64) 25)
    requires True ensures True : Unit := do
  for rnd in 0...<24 invariant _ _ => True do
    keccakRound (&mut st) rnd

mp prove keccakPermute by
  intro st
  mp_vcgen
  all_goals try exact trivial
  all_goals try (
    have := Range.split_usize ‹_ = _ ++ _ :: _›
    simp_all [keccakRound.Pre]
    omega)
  all_goals (
    exfalso
    try have := Range.split_usize ‹_ = _ ++ _ :: _›)
  all_goals (
    simp_all [Scalar.toNat_usize, Scalar.bound_usize, sizeMax]
    omega)

-- Absorb one byte into an active SHAKE sponge state.
mp def shakeAbsorbByte (st : &mut Arr (Labeled ℓ UInt64) 25) (pos : &mut usize)
    (rate : usize) (b : Labeled ℓ UInt8)
    requires (rate = 168 ∨ rate = 136) ∧ pos < rate
    ensures pos' < rate : Unit := do
  let w := pos / 8
  let sh := ((pos % 8) * 8).toUInt64
  st[w] := st[w] ^^^ (b.toUInt64 <<< sh)
  pos := pos + 1
  if pos == rate then
    keccakPermute (&mut st)
    pos := 0

mp prove shakeAbsorbByte by
  intro st pos rate b
  mp_vcgen
  all_goals try exact trivial
  all_goals try mp_case post =>
    simp_all [shakeAbsorbByte.Pre, shakeAbsorbByte.Post]
    omega
  all_goals exfalso
  all_goals simp_all [shakeAbsorbByte.Pre, Scalar.toNat_usize, Scalar.toNat_u64, Scalar.bound_usize,
    sizeMax]
  all_goals omega

-- Absorb a slice of at most `maxMsgLen` bytes into an active SHAKE sponge state.
mp def shakeAbsorbSlice (st : &mut Arr (Labeled ℓ UInt64) 25) (pos : &mut usize)
    (rate : usize) (inp : &[Labeled ℓ UInt8])
    requires (rate = 168 ∨ rate = 136) ∧ pos < rate ∧ inp.len ≤ maxMsgLen
    ensures pos' < rate : Unit := do
  for i in 0...<min inp.len maxMsgLen invariant _ _ => pos' < rate do
    shakeAbsorbByte (&mut st) (&mut pos) rate inp[i]

mp prove shakeAbsorbSlice by
  intro st pos rate inp
  mp_vcgen
  all_goals try (
    have := inp.bounded
    simp_all [shakeAbsorbSlice.Pre, shakeAbsorbSlice.Post,
      shakeAbsorbByte.Pre, shakeAbsorbByte.Post, Slice.len, sizeMax]
    try omega)
  all_goals try (
    have := Range.split_usize ‹_ = _ ++ _ :: _›
    omega)

-- Apply SHAKE domain-separation padding (`0x1f`, `0x80`) and permute.
mp def shakeFinal (st : &mut Arr (Labeled ℓ UInt64) 25) (pos : &mut usize) (rate : usize)
    requires (rate = 168 ∨ rate = 136) ∧ pos < rate
    ensures pos' = 0 : Unit := do
  let w := pos / 8
  let sh := ((pos % 8) * 8).toUInt64
  st[w] := st[w] ^^^ ((0x1f : UInt64) <<< sh)
  let lw := (rate - 1) / 8
  let lsh := (((rate - 1) % 8) * 8).toUInt64
  st[lw] := st[lw] ^^^ ((0x80 : UInt64) <<< lsh)
  keccakPermute (&mut st)
  pos := 0

mp prove shakeFinal by
  intro st pos rate
  mp_vcgen
  all_goals try (
    simp_all [keccakPermute.Pre, shakeFinal.Post]
    try omega)
  all_goals exfalso
  all_goals simp_all [shakeFinal.Pre, sizeMax]
  all_goals omega

-- Squeeze one byte from a finalized SHAKE sponge state.
mp def shakeSqueezeByte (st : &mut Arr (Labeled ℓ UInt64) 25) (pos : &mut usize) (rate : usize)
    requires (rate = 168 ∨ rate = 136) ∧ pos ≤ rate
    ensures pos' ≤ rate : Labeled ℓ UInt8 := do
  if pos == rate then
    keccakPermute (&mut st)
    pos := 0
  let w := pos / 8
  let sh := ((pos % 8) * 8).toUInt64
  let out := ((st[w] >>> sh) &&& 255).toUInt8
  pos := pos + 1
  out

mp prove shakeSqueezeByte by
  intro st pos rate
  mp_vcgen
  all_goals try exact trivial
  mp_case post.then =>
    simp [shakeSqueezeByte.Pre, shakeSqueezeByte.Post] at *
    omega
  mp_case post.else =>
    simp [shakeSqueezeByte.Pre, shakeSqueezeByte.Post] at *
    omega
  all_goals exfalso
  all_goals try dsimp only at *
  all_goals simp_all [shakeSqueezeByte.Pre, Scalar.toNat_usize, Scalar.toNat_u64,
    Scalar.bound_usize, UInt64.toNat_and, nat_and_255_lt]
  all_goals try simp only [sizeMax] at *
  all_goals omega

-- Shared SHAKE XOF sponge driver parameterized by rate (`168` for SHAKE128, `136` for SHAKE256).
mp def shakeXof (rate : usize) (inp : &[Labeled ℓ UInt8]) (out : &mut [Labeled ℓ UInt8])
    requires (rate = 168 ∨ rate = 136) ∧ inp.len ≤ maxMsgLen ∧ out.len ≤ maxMsgLen
    ensures out'.toList.length = out.toList.length : Unit := do
  let mut st : Arr (Labeled ℓ UInt64) 25 := .replicate _ 0
  let mut pos : usize := 0
  shakeAbsorbSlice (&mut st) (&mut pos) rate inp
  shakeFinal (&mut st) (&mut pos) rate
  for i in 0...<min out.len maxMsgLen invariant _ _ =>
      pos' ≤ rate ∧ out'.toList.length = out.toList.length do
    out[i] := shakeSqueezeByte (&mut st) (&mut pos) rate

mp prove shakeXof by
  intro rate inp out
  mp_vcgen
  all_goals try (
    have := inp.bounded
    have := out.bounded
    simp only [Nat.zero_add, Vector.length_toList, and_self, ↓reduceIte] at *
    try omega)
  all_goals try (
    simp_all [shakeXof.Pre, shakeXof.Post, shakeAbsorbSlice.Pre, shakeAbsorbSlice.Post,
      shakeFinal.Pre,
      shakeFinal.Post, shakeSqueezeByte.Pre, shakeSqueezeByte.Post, Slice.len]
    all_goals try (have := Range.split_usize ‹_ = _ ++ _ :: _›)
    all_goals omega)

-- FIPS 202 SHAKE128 over byte slices of at most `maxMsgLen` bytes.
public mp def shake128 (inp : &[Labeled ℓ UInt8]) (out : &mut [Labeled ℓ UInt8])
    requires inp.len ≤ maxMsgLen ∧ out.len ≤ maxMsgLen
    ensures out'.toList.length = out.toList.length : Unit :=
  shakeXof 168 inp (&mut out)

mp prove shake128 by
  intro inp out
  mp_vcgen
  all_goals have := inp.bounded
  all_goals have := out.bounded
  all_goals simp_all [shake128.Pre, shake128.Post, shakeXof.Pre, shakeXof.Post, Slice.len, sizeMax]

-- FIPS 202 SHAKE256 over byte slices of at most `maxMsgLen` bytes.
public mp def shake256 (inp : &[Labeled ℓ UInt8]) (out : &mut [Labeled ℓ UInt8])
    requires inp.len ≤ maxMsgLen ∧ out.len ≤ maxMsgLen
    ensures out'.toList.length = out.toList.length : Unit :=
  shakeXof 136 inp (&mut out)

mp prove shake256 by
  intro inp out
  mp_vcgen
  all_goals have := inp.bounded
  all_goals have := out.bounded
  all_goals simp_all [shake256.Pre, shake256.Post, shakeXof.Pre, shakeXof.Post, Slice.len, sizeMax]

-- FIPS 204 Algorithm 30 `RejNTTPoly`: rejection-sample an NTT polynomial from `rho || col || row`.
public mp def rejNTTPoly (rho : &[UInt8]) (col row : UInt8) (out : &mut Arr UInt64 256)
    requires rho.len = 32
    ensures PolyValid out' : Bool := do
  for p in 0...<256 invariant pref _ =>
      ∀ j, (hj : j < 256) → j < pref.length → (out'[j]'hj).toNat < qNat do
    out[p] := 0
  let mut st : Arr UInt64 25 := .replicate _ 0
  let mut pos : usize := 0
  shakeAbsorbSlice (&mut st) (&mut pos) 168 rho
  shakeAbsorbByte (&mut st) (&mut pos) 168 col
  shakeAbsorbByte (&mut st) (&mut pos) 168 row
  shakeFinal (&mut st) (&mut pos) 168
  let mut cnt : usize := 0
  for _s in 0...<1024 invariant _ _ => cnt' ≤ 256 ∧ pos' ≤ 168 ∧ PolyValid out' do
    if cnt < 256 then
      let b0 := shakeSqueezeByte (&mut st) (&mut pos) 168
      let b1 := shakeSqueezeByte (&mut st) (&mut pos) 168
      let b2 := shakeSqueezeByte (&mut st) (&mut pos) 168
      let t := b0.toUInt64 ||| (b1.toUInt64 <<< 8) ||| ((b2 &&& 0x7f).toUInt64 <<< 16)
      if t < q then
        out[cnt] := t
        cnt := cnt + 1
  cnt == 256

mp prove rejNTTPoly by
  intro rho col row out
  mp_vcgen
  all_goals (
    have := rho.bounded
    simp only [rejNTTPoly.Pre, rejNTTPoly.Post, shakeAbsorbSlice.Pre, shakeAbsorbSlice.Post,
      shakeAbsorbByte.Pre, shakeAbsorbByte.Post, shakeFinal.Pre, shakeFinal.Post,
      shakeSqueezeByte.Pre, shakeSqueezeByte.Post, Slice.len, sizeMax, Scalar.toNat_usize,
      Scalar.toNat_u64, Scalar.bound_usize, UInt64.lt_iff_toNat_lt, Nat.zero_add, and_self,
      ↓reduceIte, List.length_nil, length_range_usize] at *
    all_goals try obtain ⟨rfl, _⟩ := Range.split_usize hsplit
    all_goals try simp only [decide_eq_true_eq] at *
    all_goals try (repeat' refine And.intro ?_ ?_)
    all_goals try exact trivial
    all_goals try exact Or.inl trivial
    all_goals try omega
    all_goals try (
      exfalso
      omega)
    all_goals try (
      exfalso
      exact ‹¬ _ < _› (by decide)))
  mp_case loop_step.p =>
    intro j hj hlt
    by_cases hjp : j = pref.length
    · subst hjp
      simp [Vector.getElem_set_self]
    · simp only [Vector.getElem_set_ne _ _ (by omega : pref.length ≠ j)]
      exact hinv j hj (by
        simp only [List.length_append, List.length_singleton] at hlt
        omega)
  mp_case loop_entry._s =>
    exact fun j hj => hinv j hj (by omega)
  mp_case loop_step._s.then.then =>
    have hprev : PolyValid out' := ‹_ ∧ _ ∧ PolyValid out'›.2.2
    exact polyValid_set _ hprev _ _ _ (by
      simp [qNat] at *
      omega)
  mp_case pre.Millipede.Lib.Crypto.MlDsa.shakeAbsorbSlice =>
    have hx : x.toList = Vector.toList rho.toVector := by assumption
    rw [hx]
    simp only [Vector.length_toList, Slice.len]
    omega
  all_goals exact ‹_ ∧ _ ∧ PolyValid out'›.2.2

-- FIPS 204 Algorithm 29 `SampleInBall`: sample challenge polynomial `c` of weight `tau ≤ 60`.
public mp def sampleInBall (cTilde : &[UInt8]) (tau : usize) (out : &mut Arr UInt64 256)
    requires tau ≤ 60 ∧ cTilde.len ≤ 64
    ensures PolyValid out' : Bool := do
  for p in 0...<256 invariant pref _ =>
      ∀ j, (hj : j < 256) → j < pref.length → (out'[j]'hj).toNat < qNat do
    out[p] := 0
  let mut st : Arr UInt64 25 := .replicate _ 0
  let mut pos : usize := 0
  shakeAbsorbSlice (&mut st) (&mut pos) 136 cTilde
  shakeFinal (&mut st) (&mut pos) 136
  let mut signs : UInt64 := 0
  for k in 0...<8 invariant _ _ => pos' ≤ 136 do
    let b := shakeSqueezeByte (&mut st) (&mut pos) 136
    signs := signs ||| (b.toUInt64 <<< (k * 8).toUInt64)
  let mut idx : usize := 256 - tau
  for _s in 0...<512 invariant _ _ => idx' ≤ 256 ∧ pos' ≤ 136 ∧ PolyValid out' do
    if idx < 256 then
      let b := shakeSqueezeByte (&mut st) (&mut pos) 136
      let j := b.toUsize
      if j ≤ idx then
        out[idx] := out[j]
        out[j] := if (signs &&& 1) == 1 then q -% 1 else 1
        signs := signs >>> 1
        idx := idx + 1
  idx == 256

mp prove sampleInBall by
  intro cTilde tau out
  mp_vcgen
  all_goals (
    have := cTilde.bounded
    simp only [sampleInBall.Pre, sampleInBall.Post, shakeAbsorbSlice.Pre, shakeAbsorbSlice.Post,
      shakeFinal.Pre, shakeFinal.Post, shakeSqueezeByte.Pre, shakeSqueezeByte.Post, Slice.len,
      sizeMax, Scalar.toNat_usize, Scalar.toNat_u64, Scalar.bound_usize, Nat.zero_add, and_self,
      ↓reduceIte, List.length_nil, length_range_usize] at *
    all_goals try obtain ⟨rfl, _⟩ := Range.split_usize hsplit
    all_goals try simp only [decide_eq_true_eq] at *
    all_goals try (repeat' refine And.intro ?_ ?_)
    all_goals try exact trivial
    all_goals try exact Or.inr trivial
    all_goals try omega
    all_goals try (
      exfalso
      omega)
    all_goals try (
      exfalso
      exact ‹¬ _ < _› (by decide))
    all_goals try (
      exfalso
      simp at *
      omega)
    all_goals try (
      exfalso
      have := UInt8.toNat_lt ‹UInt8›
      omega))
  mp_case loop_step.p =>
    intro j hj hlt
    by_cases hjp : j = pref.length
    · subst hjp
      simp [Vector.getElem_set_self]
    · simp only [Vector.getElem_set_ne _ _ (by omega : pref.length ≠ j)]
      exact hinv j hj (by
        simp only [List.length_append, List.length_singleton] at hlt
        omega)
  mp_case loop_entry._s =>
    exact fun j hj => hinv j hj (by omega)
  mp_case loop_step._s.then.then.then loop_step._s.then.then.else =>
    have hprev : PolyValid out' := ‹_ ∧ _ ∧ PolyValid out'›.2.2
    exact polyValid_set _ (polyValid_set _ hprev _ _ _ (hprev _ ‹_›)) _ _ _ (by simp [qNat])
  mp_case pre.Millipede.Lib.Crypto.MlDsa.shakeAbsorbSlice =>
    have hx : x.toList = Vector.toList cTilde.toVector := by assumption
    rw [hx]
    simp only [Vector.length_toList, Slice.len]
    omega
  all_goals exact ‹_ ∧ _ ∧ PolyValid out'›.2.2

-- FIPS 204 Algorithm 20 `HintBitPack`: encode `k` hint polynomials into `omega + k` bytes.
public mp def hintBitPack (h : &[UInt8]) (out : &mut [UInt8]) (k omega : usize)
    requires 1 ≤ k ∧ k ≤ 8 ∧ omega ≤ 80 ∧ k * 256 ≤ h.len ∧ omega + k ≤ out.len
    ensures out'.toList.length = out.toList.length : Bool := do
  for p in 0...<min (omega + k) 128 invariant _ _ => out'.toList.length = out.toList.length do
    out[p] := 0
  let mut idx : usize := 0
  let mut ok : Bool := true
  for i in 0...<min k 8 invariant _ _ => idx' ≤ omega ∧ out'.toList.length = out.toList.length do
    for j in 0...<256 invariant _ _ => idx' ≤ omega ∧ out'.toList.length = out.toList.length do
      if h[i * 256 + j] != 0 then
        if idx < omega then
          out[idx] := j.toUInt8
          idx := idx + 1
        else
          ok := false
    out[omega + i] := idx.toUInt8
  ok

mp prove hintBitPack by
  intro h out k omega
  mp_vcgen
  all_goals try (
    have := h.bounded
    have := out.bounded
    simp_all [hintBitPack.Pre, hintBitPack.Post, Slice.len, sizeMax, Scalar.toNat_usize,
      Scalar.bound_usize, Vector.toList_set]
    all_goals try (have := Range.split_usize ‹_ = _ ++ _ :: _›)
    all_goals omega)

-- FIPS 204 Algorithm 21 `HintBitUnpack`: decode and validate `k` canonical hint polynomials.
public mp def hintBitUnpack (inp : &[UInt8]) (h : &mut [UInt8]) (k omega : usize)
    requires 1 ≤ k ∧ k ≤ 8 ∧ omega ≤ 80 ∧ omega + k ≤ inp.len ∧ k * 256 ≤ h.len
    ensures (∀ p < k * 256, byteAt h'.toList p ≤ 1) ∧ h'.toList.length = h.toList.length
        : Bool := do
  for p in 0...<2048 invariant pref _ =>
      ∀ q < k * 256, q < pref.length → byteAt h'.toList q ≤ 1 do
    if p < k * 256 then
      h[p] := 0
  let mut idx : usize := 0
  let mut ok : Bool := true
  for i in 0...<min k 8 invariant _ _ => idx' ≤ omega ∧ ∀ q < k * 256, byteAt h'.toList q ≤ 1 do
    let lim := inp[omega + i].toUsize
    if idx ≤ lim && lim ≤ omega then
      let mut prev : usize := 0
      let mut first : Bool := true
      for t in 0...<min omega 80 invariant _ _ => ∀ q < k * 256, byteAt h'.toList q ≤ 1 do
        if idx ≤ t && t < lim then
          let pos := inp[t].toUsize
          ok := ok && (first || prev < pos)
          prev := pos
          first := false
          h[i * 256 + pos] := 1
      idx := lim
    else
      ok := false
  for t in 0...<min omega 80 invariant _ _ => True do
    ok := ok && !(idx ≤ t && inp[t] != 0)
  ok

mp prove hintBitUnpack by
  intro inp h k omega
  mp_vcgen
  try all_goals try exact trivial
  try all_goals try (
    have := inp.bounded
    have := h.bounded
    simp only [hintBitUnpack.Pre, hintBitUnpack.Post, Slice.len, sizeMax,
      Scalar.toNat_usize, Scalar.bound_usize, Nat.zero_add, List.length_append,
      List.length_singleton, List.length_nil, length_range_usize, Vector.toList_set] at *)
  try all_goals try (obtain ⟨rfl, _⟩ := Range.split_usize hsplit)
  try all_goals try (simp only [decide_eq_true_eq, Bool.false_eq_true] at *)
  try all_goals try omega
  try (mp_case obligation =>
    try (
      exfalso
      try (have := slice_u8_toNat_lt inp pref.length ‹pref.length < inp.toList.length›)
      omega))
  mp_case loop_step.p.then =>
    intro q hqk hq
    have := h'.length_toList
    by_cases hqp : q = pref.length
    · subst hqp
      simp only [byteAt, List.getD_eq_getElem?_getD]
      rw [List.getElem?_set_self (by omega)]
      simp
    · simp only [byteAt, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hqp)]
      exact hinv q hqk (by omega)
  mp_case loop_step.p.else =>
    intro q hqk hq
    exact hinv q hqk (by omega)
  mp_case loop_entry.i =>
    refine ⟨Nat.zero_le _, fun q hqk => hinv q hqk (by omega)⟩
  try all_goals try assumption
  try all_goals try exact (‹_ ∧ ∀ q < k * 256, byteAt h'.toList q ≤ 1›).2 _ ‹_›
  try all_goals try exact
      (byteAt_set_le_one _ _ 1 (by decide) (k * 256) ‹∀ q < k * 256, byteAt h'.toList q ≤ 1›)
  try all_goals try exact ⟨by assumption, ‹∀ q < k * 256, byteAt h'.toList q ≤ 1›⟩
  try all_goals try exact ⟨(‹_ ∧ ∀ q < k * 256, byteAt h'.toList q ≤ 1›).2, h'.length_toList⟩
  try all_goals try exact (‹_ ∧ ∀ q < k * 256, byteAt h'.toList q ≤ 1›).2

-- Validate canonical FIPS 204 hint encoding in `inp` without materializing a `k * 256` buffer.
mp def hintBitCheck (inp : &[UInt8]) (k omega : usize)
    requires 1 ≤ k ∧ k ≤ 8 ∧ omega ≤ 80 ∧ omega + k ≤ inp.len
    ensures True : Bool := do
  let mut idx : usize := 0
  let mut ok : Bool := true
  for i in 0...<min k 8 invariant _ _ => idx' ≤ omega do
    let lim := inp[omega + i].toUsize
    if idx ≤ lim && lim ≤ omega then
      let mut prev : usize := 0
      let mut first : Bool := true
      for t in 0...<min omega 80 invariant _ _ => True do
        if idx ≤ t && t < lim then
          let pos := inp[t].toUsize
          ok := ok && (first || prev < pos)
          prev := pos
          first := false
      idx := lim
    else
      ok := false
  for t in 0...<min omega 80 invariant _ _ => True do
    ok := ok && !(idx ≤ t && inp[t] != 0)
  ok

mp prove hintBitCheck by
  intro inp k omega
  mp_vcgen
  all_goals try exact trivial
  all_goals (
    have := inp.bounded
    simp only [hintBitCheck.Pre, Slice.len, sizeMax, Scalar.toNat_usize, Scalar.bound_usize,
      Nat.zero_add] at *
    all_goals try obtain ⟨rfl, _⟩ := Range.split_usize hsplit
    all_goals try simp only [decide_eq_true_eq] at *
    all_goals try omega)

-- Unpack row `rowIdx` from FIPS 204 hint bytes into `hRow` (`0`/`1` entries).
mp def hintRowUnpack (inp : &[UInt8]) (omega rowIdx : usize) (hRow : &mut Arr UInt64 256)
    requires rowIdx < 8 ∧ omega ≤ 80 ∧ omega + rowIdx < inp.len
    ensures ∀ p, (hp : p < 256) → (hRow'[p]'hp).toNat ≤ 1 : Unit := do
  for p in 0...<256 invariant pref _ =>
      ∀ j, (hj : j < 256) → j < pref.length → (hRow'[j]'hj).toNat ≤ 1 do
    hRow[p] := 0
  let mut rawStart : usize := 0
  if rowIdx > 0 then
    rawStart := inp[omega + rowIdx - 1].toUsize
  let rawLim : usize := inp[omega + rowIdx].toUsize
  let start : usize := if rawStart ≤ omega then rawStart else omega
  let lim : usize := if rawLim ≤ omega then rawLim else omega
  for t in 0...<min omega 80 invariant _ _ =>
      ∀ j, (hj : j < 256) → (hRow'[j]'hj).toNat ≤ 1 do
    if start ≤ t && t < lim then
      let pos := inp[t].toUsize
      hRow[pos] := 1

mp prove hintRowUnpack by
  intro inp omega rowIdx hRow
  mp_vcgen
  try all_goals try (
    have := inp.bounded
    simp only [hintRowUnpack.Pre, hintRowUnpack.Post, Slice.len, sizeMax,
      Scalar.toNat_usize, Scalar.bound_usize, Nat.zero_add, List.length_append,
      List.length_singleton, List.length_nil, length_range_usize, decide_eq_true_eq] at *)
  try all_goals try (obtain ⟨rfl, _⟩ := Range.split_usize hsplit)
  try all_goals try omega
  try (mp_case obligation.loop_step.p =>
    try (
      exfalso
      omega))
  try (mp_case obligation =>
    try (
      exfalso
      try (have := slice_u8_toNat_lt inp pref.length ‹pref.length < inp.toList.length›)
      omega))
  mp_case loop_step.p =>
    intro j hj hlt
    by_cases hjp : j = pref.length
    · subst hjp
      simp [Vector.getElem_set_self]
    · simp only [Vector.getElem_set_ne _ _ (by omega : pref.length ≠ j)]
      exact hinv j hj (by omega)
  mp_case loop_entry.t =>
    try intro j hj
    exact hinv _ ‹_› (by omega)
  try all_goals try assumption
  try all_goals try exact ‹∀ j, (hj : j < 256) → (hRow'[j]'hj).toNat ≤ 1›
  try all_goals try exact (‹∀ j, (hj : j < 256) → (hRow'[j]'hj).toNat ≤ 1› _ ‹_›)
  try all_goals (
    intro j hj
    have hlt : pref.length < inp.toList.length := ‹pref.length < inp.toList.length›
    by_cases hjp : j = (inp.toVector[pref.length]'(by
      simp only [Slice.len]
      exact hlt)).toNat
    · subst hjp
      simp [Vector.getElem_set_self]
    · simp only [Vector.getElem_set_ne _ _ (Ne.symm hjp)]
      exact ‹∀ j, (hj : j < 256) → (hRow'[j]'hj).toNat ≤ 1› j hj)

private theorem slice_len_if {α : Type} {P : Prop} [Decidable P] {xs : List α} {n : Nat}
    {v : Vector α n} {lo lo' hi : Nat}
    (h : if P then xs = Vector.toList v
         else xs = List.take (hi - lo) (List.drop lo' (Vector.toList v)))
    (hfull : P → hi - lo = n) (hlo : lo' = lo) (hle : lo ≤ hi) (hhi : hi ≤ n) :
    xs.length = hi - lo := by
  subst hlo
  by_cases hp : P
  · simp only [hp, ↓reduceIte] at h
    rw [h, Vector.length_toList, hfull hp]
  · simp only [hp, ↓reduceIte] at h
    rw [h, List.length_take, List.length_drop, Vector.length_toList]
    omega

private theorem slice_len_prefix {α : Type} {P : Prop} [Decidable P] {xs : List α} {n hi : Nat}
    {v : Vector α n}
    (h : if P then xs = Vector.toList v else xs = List.take hi (List.drop 0 (Vector.toList v)))
    (hfull : P → hi = n) (hhi : hi ≤ n) : xs.length = hi := by
  have := @slice_len_if α P _ xs n v 0 0 hi
  simpa using this h (by simpa using hfull) rfl (Nat.zero_le hi) hhi

private theorem ite_len_false {α : Type} {P : Prop} {d : Decidable P} {xs : List α} {n hi : Nat}
    {v : Vector α n} (hnp : ¬P)
    (h : @ite _ P d (xs = v.toList) (xs = List.take hi (List.drop 0 v.toList)))
    (hhi : hi ≤ n) : xs.length = hi := by
  cases d with
  | isTrue hp => exact absurd hp hnp
  | isFalse _ =>
    change xs = _ at h
    rw [h, List.length_take, List.length_drop, Vector.length_toList]
    omega

end

-- Zero-initialized polynomial and small output byte workspace used by verification.
mp table zeroPoly : Arr UInt64 256 := Vector.replicate 256 0
mp table zeroU8_192 : Arr UInt8 192 := Vector.replicate 192 0

private theorem zeroPoly_valid : PolyValid zeroPoly := by
  intro j hj
  simp [zeroPoly]

/-- Predicate asserting all 256 coefficients of a polynomial array are strictly below `bound`. -/
@[expose] public def PolyLt (bound : Nat) (a : Arr UInt64 256) : Prop :=
  ∀ j, (hj : j < 256) → (a[j]'hj).toNat < bound

section
variable {ℓ : Secrecy}

-- Constant-time in-place polynomial addition modulo `q`.
public mp def polyAddInPlace (acc : &mut Arr (Labeled ℓ UInt64) 256)
    (b : &Arr (Labeled ℓ UInt64) 256)
    requires PolyValid acc ∧ PolyValid b
    ensures PolyValid acc' : Unit := do
  for i in 0...<256 invariant _ _ => PolyValid acc' do
    acc[i] := modAdd acc[i] b[i]

mp prove polyAddInPlace by
  intro acc b
  mp_vcgen
  all_goals simp_all [polyAddInPlace.Pre, polyAddInPlace.Post, modAdd.Pre, modAdd.Post, PolyValid]
  all_goals try exact trivial
  all_goals try (
    have := Range.split_usize ‹_ = _ ++ _ :: _›
    omega)
  all_goals try omega
  mp_case loop_step.i =>
    exact polyValid_set _ ‹PolyValid acc'› _ _ _ h_modAdd.2

-- Constant-time in-place polynomial subtraction modulo `q`.
public mp def polySubInPlace (acc : &mut Arr (Labeled ℓ UInt64) 256)
    (b : &Arr (Labeled ℓ UInt64) 256)
    requires PolyValid acc ∧ PolyValid b
    ensures PolyValid acc' : Unit := do
  for i in 0...<256 invariant _ _ => PolyValid acc' do
    acc[i] := modSub acc[i] b[i]

mp prove polySubInPlace by
  intro acc b
  mp_vcgen
  all_goals simp_all [polySubInPlace.Pre, polySubInPlace.Post, modSub.Pre, modSub.Post, PolyValid]
  all_goals try exact trivial
  all_goals try (
    have := Range.split_usize ‹_ = _ ++ _ :: _›
    omega)
  all_goals try omega
  mp_case loop_step.i =>
    exact polyValid_set _ ‹PolyValid acc'› _ _ _ h_modSub.2

-- Constant-time in-place multiplication by `2^13` modulo `q` for `t1` (`< 1024`).
public mp def polyShiftL (a : &mut Arr (Labeled ℓ UInt64) 256)
    requires PolyLt 1024 a
    ensures PolyValid a' : Unit := do
  for i in 0...<256 invariant pref _ =>
      (∀ j, (hj : j < 256) → j < pref.length → (a'[j]'hj).toNat < qNat) ∧
      (∀ j, (hj : j < 256) → pref.length ≤ j → (a'[j]'hj).toNat < 1024) do
    a[i] := ctCondSubQ (a[i] <<< (13 : UInt64))

mp prove polyShiftL by
  intro a
  mp_vcgen
  all_goals try simp_all [polyShiftL.Pre, polyShiftL.Post, ctCondSubQ.Pre, ctCondSubQ.Post,
    PolyLt, PolyValid, length_range_usize]
  all_goals try exact trivial
  all_goals try (
    exfalso
    have := Range.split_usize ‹_ = _ ++ _ :: _›
    omega)
  all_goals try (
    exfalso
    exact ‹¬ UInt64.toNat _ < 64› (by decide))
  mp_case pre.Millipede.Lib.Crypto.MlDsa.ctCondSubQ =>
    have := Range.split_usize hsplit
    have ha := hinv.2 i ‹_› (by omega)
    rw [Nat.shiftLeft_eq]
    have : a'[i].toNat * 2 ^ 13 < 1024 * 2 ^ 13 := Nat.mul_lt_mul_of_pos_right ha (by decide)
    omega
  mp_case loop_step.i =>
    have := Range.split_usize hsplit
    refine ⟨fun j hj hlt => ?_, fun j hj hge => ?_⟩
    · by_cases hjp : j = i
      · subst hjp
        simp [Vector.getElem_set_self, ‹_ ∧ _ < qNat›.2]
      · simp [Vector.getElem_set_ne _ _ (by omega : i ≠ j)]
        exact hinv.1 j hj (by omega)
    · simp [Vector.getElem_set_ne _ _ (by omega : i ≠ j)]
      exact hinv.2 j hj (by omega)

-- Constant-time variable-width signed/offset unpacking (`b - packed mod q`).
public mp def unpackOffsetPoly (b : UInt64) (w : usize) (inp : &[Labeled ℓ UInt8])
    (out : &mut Arr (Labeled ℓ UInt64) 256)
    requires 1 ≤ w ∧ w ≤ 20 ∧ b < qNat ∧ 32 * w ≤ inp.len
    ensures PolyValid out' : Unit := do
  unpackBits inp (&mut out) w
  for i in 0...<256 invariant _ _ => PolyValid out' do
    out[i] := modSub b out[i]

mp prove unpackOffsetPoly by
  intro b w inp out
  mp_vcgen
  all_goals try (
    have := inp.bounded
    simp_all [unpackOffsetPoly.Pre, unpackOffsetPoly.Post, unpackBits.Pre,
      modSub.Pre, modSub.Post, PolyValid, Slice.len, sizeMax, qNat]
    all_goals try (have := Range.split_usize ‹_ = _ ++ _ :: _›)
    all_goals try omega)
  all_goals try exact trivial
  mp_case loop_entry.i =>
    intro j hj
    have h2w := h_unpackBits.2 j hj
    have h20 : 2 ^ w ≤ 2 ^ 20 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  mp_case loop_step.i =>
    exact polyValid_set _ ‹PolyValid out'› _ _ _ ‹_ ∧ _ < qNat›.2

end

-- Recover `w1` polynomial from unpacked `0`/`1` hint array `hRow` and `r`.
public mp def useHintPoly (hRow : &Arr UInt64 256) (r : &Arr UInt64 256)
    (gamma2 : UInt64) (w1 : &mut Arr UInt64 256)
    requires (∀ p, (hp : p < 256) → (hRow[p]'hp).toNat ≤ 1) ∧
      PolyValid r ∧ (gamma2 = 95232 ∨ gamma2 = 261888)
    ensures PolyLt ((qNat - 1) / (2 * gamma2)) w1' : Unit := do
  for i in 0...<256 invariant pref _ =>
      ∀ j, (hj : j < 256) → j < pref.length → (w1'[j]'hj).toNat < (qNat - 1) / (2 * gamma2.toNat) do
    w1[i] := useHint hRow[i] r[i] gamma2

mp prove useHintPoly by
  intro hRow r gamma2 w1
  mp_vcgen
  all_goals try (
    simp_all [useHintPoly.Pre, useHintPoly.Post, useHint.Pre, useHint.Post,
      PolyLt, PolyValid, length_range_usize]
    all_goals try (
      have := Range.split_usize hsplit
      omega)
    all_goals try omega)
  mp_case loop_step.i =>
    have := Range.split_usize hsplit
    intro j hj hlt
    by_cases hjp : j = i
    · subst hjp
      simp [Vector.getElem_set_self, h_useHint.2]
    · simp [Vector.getElem_set_ne _ _ (by omega : i ≠ j)]
      exact hinv j hj (by omega)

-- FIPS 204 `tr = H(pk, 64)` and `mu = H(tr || [0, |ctx|, ctx] || m, 64)`.
public mp def mlDsaComputeMu (pk m ctx : &[UInt8]) (useDomain : Bool)
    (mu : &mut Arr UInt8 64)
    requires pk.len ≤ maxMsgLen ∧ m.len ≤ maxMsgLen ∧ ctx.len ≤ 255 : Unit := do
  let mut tr : Arr UInt8 64 := .replicate _ 0
  shake256 pk (&mut tr[0...<64])
  let mut st : Arr UInt64 25 := .replicate _ 0
  let mut pos : usize := 0
  shakeAbsorbSlice (&mut st) (&mut pos) 136 (&tr[0...<64])
  if useDomain then
    shakeAbsorbByte (&mut st) (&mut pos) 136 0
    shakeAbsorbByte (&mut st) (&mut pos) 136 ctx.len.toUInt8
    shakeAbsorbSlice (&mut st) (&mut pos) 136 ctx
  shakeAbsorbSlice (&mut st) (&mut pos) 136 m
  shakeFinal (&mut st) (&mut pos) 136
  for i in 0...<64 invariant _ _ => pos' ≤ 136 do
    mu[i] := shakeSqueezeByte (&mut st) (&mut pos) 136

mp prove mlDsaComputeMu by
  intro pk m ctx useDomain mu
  mp_vcgen
  all_goals try (
    have := pk.bounded
    have := m.bounded
    have := ctx.bounded
    simp_all [mlDsaComputeMu.Pre, shake256.Pre, shake256.Post, shakeAbsorbSlice.Pre,
      shakeAbsorbSlice.Post, shakeAbsorbByte.Pre, shakeAbsorbByte.Post, shakeFinal.Pre,
      shakeFinal.Post, shakeSqueezeByte.Pre, shakeSqueezeByte.Post, Slice.len, sizeMax]
    all_goals try (have := Range.split_usize ‹_ = _ ++ _ :: _›)
    all_goals try omega)
  all_goals try exact trivial
  all_goals try (
    have hx : x.toList = Vector.toList pk.toVector := by assumption
    rw [hx]
    simp [Vector.length_toList, Slice.len]
    omega)
  all_goals try (
    have hx : x.toList = Vector.toList ctx.toVector := by assumption
    rw [hx]
    simp [Vector.length_toList, Slice.len]
    omega)
  all_goals try (
    have hx : x.toList = Vector.toList m.toVector := by assumption
    rw [hx]
    simp [Vector.length_toList, Slice.len]
    omega)
  all_goals try (
    have htr : tr.toList.length = 64 := Vector.length_toList _
    rw [‹_ = _›] at *
    simp [Vector.length_toList, htr, Slice.len]
    omega)

-- Check infinity norm bound `‖z_j‖∞ < bound` over `l` packed `z` polynomials.
mp def mlDsaCheckZNorm (zBytes : &[UInt8]) (l zBits : usize) (gamma1 bound : UInt64)
    requires 1 ≤ l ∧ l ≤ 7 ∧ (zBits = 18 ∨ zBits = 20) ∧ zBytes.len = l * (32 * zBits) ∧
      gamma1 < qNat ∧ bound ≤ 4190208 : Bool := do
  let mut ok : Bool := true
  let mut zj := zeroPoly.make ()
  let stride := 32 * zBits
  for j in 0...<min l 7 invariant _ _ => True do
    unpackOffsetPoly gamma1 zBits (&zBytes[j * stride ...< (j + 1) * stride]) (&mut zj)
    if polyCheckNorm (&zj) bound == 0 then
      ok := false
  ok

mp prove mlDsaCheckZNorm by
  intro zBytes l zBits gamma1 bound
  mp_vcgen
  all_goals try exact trivial
  all_goals (
    have := zBytes.bounded
    simp only [mlDsaCheckZNorm.Pre, unpackOffsetPoly.Pre, unpackOffsetPoly.Post, polyCheckNorm.Pre,
      zeroPoly.make.Post, Slice.len, sizeMax, Nat.zero_add, Scalar.toNat_usize, Scalar.bound_usize,
      decide_eq_true_eq] at *)
  all_goals try obtain ⟨rfl, _⟩ := Range.split_usize ‹_ = _ ++ _ :: _›
  all_goals try exact zeroPoly_valid
  all_goals try exact ⟨‹PolyValid _›, by omega⟩
  all_goals try omega
  all_goals (
    have _hm := Nat.mul_le_mul_right (32 * zBits) (by omega : pref.length + 1 ≤ l)
    have _ha := Nat.add_mul pref.length 1 (32 * zBits)
    try (
      have _hxl :=
        slice_len_if ‹if _ then _ = _ else _ = _› (fun h => by omega) rfl (by omega) (by omega))
    omega)

-- Reconstruct one row `i` of `w'₁ = UseHint(hᵢ, NTT⁻¹(Aᵢ·ẑ - ĉ·(t₁ᵢ·2^13)^))` and pack it.
mp def mlDsaVerifyRow (rho pkRow zBytes : &[UInt8]) (cHat : &Arr UInt64 256)
    (hBytes : &[UInt8]) (l zBits : usize) (gamma1 gamma2 : UInt64) (omega rowIdx : usize)
    (w1Out : &mut [UInt8])
    requires rho.len = 32 ∧ pkRow.len = 320 ∧ 1 ≤ l ∧ l ≤ 7 ∧ (zBits = 18 ∨ zBits = 20) ∧
      zBytes.len = l * (32 * zBits) ∧ gamma1 < qNat ∧ (gamma2 = 95232 ∨ gamma2 = 261888) ∧
      PolyValid cHat ∧ rowIdx < 8 ∧ omega ≤ 80 ∧ omega + rowIdx < hBytes.len ∧
      ((gamma2 = 95232 ∧ 192 ≤ w1Out.len) ∨ (gamma2 = 261888 ∧ 128 ≤ w1Out.len))
    ensures w1Out'.toList.length = w1Out.toList.length : Unit := do
  let mut acc := zeroPoly.make ()
  let mut aij := zeroPoly.make ()
  let mut zj := zeroPoly.make ()
  let mut prod := zeroPoly.make ()
  let stride := 32 * zBits
  for j in 0...<min l 7 invariant _ _ => PolyValid acc' do
    let _ := rejNTTPoly rho j.toUInt8 rowIdx.toUInt8 (&mut aij)
    unpackOffsetPoly gamma1 zBits (&zBytes[j * stride ...< (j + 1) * stride]) (&mut zj)
    ntt (&mut zj)
    polyMulPointwise (&mut prod) (&aij) (&zj)
    polyAddInPlace (&mut acc) (&prod)
  unpackBits pkRow (&mut zj) 10
  polyShiftL (&mut zj)
  ntt (&mut zj)
  polyMulPointwise (&mut prod) (&cHat) (&zj)
  polySubInPlace (&mut acc) (&prod)
  invNtt (&mut acc)
  hintRowUnpack hBytes omega rowIdx (&mut aij)
  useHintPoly (&aij) (&acc) gamma2 (&mut zj)
  let w1Bits : usize := if gamma2 == 95232 then 6 else 4
  packBits (&zj) (&mut w1Out) w1Bits

mp prove mlDsaVerifyRow by
  intro rho pkRow zBytes cHat hBytes l zBits gamma1 gamma2 omega rowIdx w1Out
  mp_vcgen
  all_goals (
    have := rho.bounded
    have := pkRow.bounded
    have := zBytes.bounded
    have := hBytes.bounded
    have := w1Out.bounded
    simp only [mlDsaVerifyRow.Pre, mlDsaVerifyRow.Post, rejNTTPoly.Pre, rejNTTPoly.Post,
      unpackOffsetPoly.Pre, unpackOffsetPoly.Post, ntt.Pre, ntt.Post, invNtt.Pre, invNtt.Post,
      NttPost, InvNttPost, polyMulPointwise.Pre, polyMulPointwise.Post, polyAddInPlace.Pre,
      polyAddInPlace.Post, polySubInPlace.Pre, polySubInPlace.Post, unpackBits.Pre, unpackBits.Post,
      polyShiftL.Pre, polyShiftL.Post, hintRowUnpack.Pre, hintRowUnpack.Post, useHintPoly.Pre,
      useHintPoly.Post, packBits.Pre, packBits.Post, zeroPoly.make.Post, PolyValid, PolyLt,
      Slice.len, Slice.ofVector, sizeMax, Scalar.toNat_usize, Scalar.bound_usize, qNat,
      Vector.length_toList, Nat.zero_add, Nat.sub_zero, true_and, ↓reduceIte,
          decide_eq_true_eq] at *)
  all_goals try obtain ⟨rfl, _⟩ := Range.split_usize ‹_ = _ ++ _ :: _›
  all_goals try subst_vars
  all_goals try (repeat' refine And.intro ?_ ?_)
  all_goals try exact trivial
  all_goals try assumption
  all_goals try exact zeroPoly_valid
  all_goals try exact h_pre.2.2.2.2.2.2.2.2.1
  all_goals try exact (‹_ ∧ PolyValid _›).2
  all_goals try (
    intro j hj
    exact Nat.lt_of_lt_of_eq (h_unpackBits.2 j hj) (by decide))
  all_goals try (
    have hx := congrArg List.length (by assumption : Slice.toList _ = Vector.toList _)
    rw [Vector.length_toList] at hx
    try omega)
  try all_goals try (
    have : gamma2.toNat = 95232 :=
      (congrArg UInt64.toNat (beq_iff_eq.mp ‹(gamma2 == 95232) = true›)).trans (by decide))
  try all_goals try (
    have : gamma2.toNat ≠ 95232 := fun h =>
      ‹¬(gamma2 == 95232) = true› (beq_iff_eq.mpr (UInt64.toNat_inj.mp (h.trans (by decide)))))
  all_goals try omega
  all_goals try (
    have _hm := Nat.mul_le_mul_right (32 * zBits) (by omega : pref.length + 1 ≤ l)
    have _ha := Nat.add_mul pref.length 1 (32 * zBits)
    try (
      have _hxl :=
        slice_len_if ‹if _ then _ = _ else _ = _› (fun h => by omega) rfl (by omega) (by omega))
    omega)
  all_goals try (
    intro p hp
    have hlt := h_useHintPoly p hp
    rcases h_pre.2.2.2.2.2.2.2.1 with hg | hg <;> simp only [hg] at hlt ⊢ <;> omega)
  try all_goals try (
    rcases h_pre.2.2.2.2.2.2.2.1 with hg | hg <;> simp only [hg] at * <;> omega)

-- Absorb `mu` and `k` rows of `w'₁` into SHAKE256 and check the digest against `cTilde`.
mp def mlDsaVerifyHash (k cTildeBytes l zBits : usize) (gamma1 gamma2 : UInt64)
    (omega : usize) (pk sig : &[UInt8]) (mu : &Arr UInt8 64) (cPoly : &Arr UInt64 256)
    requires (k = 4 ∨ k = 6 ∨ k = 8) ∧ 1 ≤ l ∧ l ≤ 7 ∧
      1 ≤ cTildeBytes ∧ cTildeBytes ≤ 64 ∧ (zBits = 18 ∨ zBits = 20) ∧
      gamma1 < qNat ∧ (gamma2 = 95232 ∨ gamma2 = 261888) ∧ omega ≤ 80 ∧
      PolyValid cPoly ∧ pk.len = 32 + 320 * k ∧
      sig.len = cTildeBytes + l * (32 * zBits) + omega + k : Bool := do
  let zLen := l * (32 * zBits)
  let sigLen := cTildeBytes + zLen + omega + k
  let mut st2 : Arr UInt64 25 := .replicate _ 0
  let mut pos2 : usize := 0
  shakeAbsorbSlice (&mut st2) (&mut pos2) 136 (&mu[0...<64])
  let w1Bytes : usize := if gamma2 == 95232 then 192 else 128
  let mut w1Buf := zeroU8_192.make ()
  for i in 0...<min k 8 invariant _ _ => pos2' < 136 do
    mlDsaVerifyRow (&pk[0...<32]) (&pk[32 + i * 320 ...< 32 + (i + 1) * 320])
      (&sig[cTildeBytes ...< cTildeBytes + zLen]) (&cPoly) (&sig[cTildeBytes + zLen ...< sigLen])
      l zBits gamma1 gamma2 omega i (&mut w1Buf[0...<w1Bytes])
    shakeAbsorbSlice (&mut st2) (&mut pos2) 136 (&w1Buf[0...<w1Bytes])
  shakeFinal (&mut st2) (&mut pos2) 136
  let mut ok : Bool := true
  for i in 0...<min cTildeBytes 64 invariant _ _ => pos2' ≤ 136 do
    let b := shakeSqueezeByte (&mut st2) (&mut pos2) 136
    ok := ok && (b == sig[i])
  ok

mp prove mlDsaVerifyHash by
  intro k cTildeBytes l zBits gamma1 gamma2 omega pk sig mu cPoly
  mp_vcgen
  try all_goals try (
    have := pk.bounded
    have := sig.bounded
    simp only [mlDsaVerifyHash.Pre, shakeAbsorbSlice.Pre, shakeAbsorbSlice.Post,
      mlDsaVerifyRow.Pre, mlDsaVerifyRow.Post, shakeFinal.Pre, shakeFinal.Post,
      shakeSqueezeByte.Pre, shakeSqueezeByte.Post, PolyValid, Slice.len, Slice.ofVector,
      sizeMax, Scalar.toNat_usize, Scalar.bound_usize, Nat.zero_add, Nat.sub_zero,
      true_and, ↓reduceIte, decide_eq_true_eq] at *)
  try all_goals try (obtain ⟨rfl, _⟩ := Range.split_usize ‹_ = _ ++ _ :: _›)
  try all_goals try (
    have _hzlen : l * (32 * zBits) ≤ 4480 :=
      Nat.le_trans (Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left 32 (by omega))) (by decide))
  try all_goals try (repeat' refine And.intro ?_ ?_)
  try all_goals try exact trivial
  try all_goals try exact Or.inr trivial
  try all_goals try assumption
  try all_goals try exact h_pre.2.2.2.2.2.2.2.2.2.1
  try all_goals try omega
  try all_goals try (
    try (have _hm1 := Nat.mul_le_mul_right 320 (by omega : pref.length + 1 ≤ k)
         have _ha1 := Nat.add_mul pref.length 1 320)
    try (
      have _hpk0 :=
        slice_len_prefix ‹if 32 = pk.toList.length then _ else _› (fun h => by omega) (by omega))
    try (
      have _hpk1 :=
        slice_len_if ‹if 32 + pref.length * 320 = 0 ∧ _ then _ else _› (fun h => by omega) rfl
            (by omega) (by omega))
    try (
      have _hz := slice_len_if ‹if cTildeBytes = 0 ∧ _ then _ else _› (fun h => by omega) rfl
          (by omega) (by omega))
    try (
      have _hh := slice_len_if ‹if cTildeBytes + l * (32 * zBits) = 0 ∧ _ then _ else _›
          (fun h => by omega) rfl (by omega) (by omega))
    try (
      have _hx := congrArg List.length (by assumption : Slice.toList _ = Vector.toList _)
      rw [Vector.length_toList] at _hx)
    try (
      have _hx2 :=
        congrArg List.length
            (by assumption : Slice.toList _ = List.take _ (List.drop _ (Vector.toList _)))
      rw [List.length_take, List.length_drop, Vector.length_toList] at _hx2)
    omega)
  try all_goals try (
    have : gamma2.toNat = 95232 :=
      (congrArg UInt64.toNat (beq_iff_eq.mp ‹(gamma2 == 95232) = true›)).trans (by decide))
  try all_goals try (
    have : gamma2.toNat ≠ 95232 := fun h =>
      ‹¬(gamma2 == 95232) = true› (beq_iff_eq.mpr (UInt64.toNat_inj.mp (h.trans (by decide)))))
  try all_goals try (
    rcases h_pre.2.2.2.2.2.2.2.1 with hg | hg <;> (
      simp only [hg] at *
      try (
        have _hw1 := congrArg List.length (by assumption : Slice.toList _ = Vector.toList _)
        rw [Vector.length_toList] at _hw1)
      try (
        have _hw2 :=
          congrArg List.length
              (by assumption : Slice.toList _ = List.take 128 (List.drop 0 (Vector.toList _)))
        rw [List.length_take, List.length_drop, Vector.length_toList] at _hw2)
      try (have _hw3 := ite_len_false (P := 128 = 192) (by decide) (by assumption) (by decide))
      first
      | exact Or.inl ⟨rfl, by omega⟩
      | exact Or.inr ⟨rfl, by omega⟩
      | exact Or.inl ⟨trivial, by omega⟩
      | exact Or.inr ⟨trivial, by omega⟩
      | omega))

-- Parameterized FIPS 204 ML-DSA verification (`useDomain = true` for `Verify`, `false` for
-- `Verify_internal`).
public mp def mlDsaVerify (k l tau cTildeBytes zBits : usize) (gamma1 gamma2 beta : UInt64)
    (omega : usize) (pk m ctx sig : &[UInt8]) (useDomain : Bool)
    requires (k = 4 ∨ k = 6 ∨ k = 8) ∧ 1 ≤ l ∧ l ≤ 7 ∧ tau ≤ 60 ∧
      1 ≤ cTildeBytes ∧ cTildeBytes ≤ 64 ∧ (zBits = 18 ∨ zBits = 20) ∧
      gamma1 < qNat ∧ (gamma2 = 95232 ∨ gamma2 = 261888) ∧
      beta < gamma1 ∧ gamma1 - beta ≤ 4190208 ∧ omega ≤ 80 ∧
      m.len ≤ maxMsgLen ∧ ctx.len ≤ 255 : Bool := do
  let pkLen := 32 + 320 * k
  let zLen := l * (32 * zBits)
  let sigLen := cTildeBytes + zLen + omega + k
  if pk.len == pkLen && sig.len == sigLen then
    let hOk := hintBitCheck (&sig[cTildeBytes + zLen ...< sigLen]) k omega
    let zOk := mlDsaCheckZNorm (&sig[cTildeBytes ...< cTildeBytes + zLen]) l zBits gamma1
        (gamma1 - beta)
    let mut mu : Arr UInt8 64 := .replicate _ 0
    mlDsaComputeMu pk m ctx useDomain (&mut mu)
    let mut cPoly := zeroPoly.make ()
    let cOk := sampleInBall (&sig[0...<cTildeBytes]) tau (&mut cPoly)
    ntt (&mut cPoly)
    let hMatch := mlDsaVerifyHash k cTildeBytes l zBits gamma1 gamma2 omega pk sig (&mu) (&cPoly)
    hOk && zOk && cOk && hMatch
  else
    false

mp prove mlDsaVerify by
  intro k l tau cTildeBytes zBits gamma1 gamma2 beta omega pk m ctx sig useDomain
  mp_vcgen
  try all_goals try (
    have := pk.bounded
    have := m.bounded
    have := ctx.bounded
    have := sig.bounded
    simp only [mlDsaVerify.Pre, hintBitCheck.Pre, mlDsaCheckZNorm.Pre,
      mlDsaComputeMu.Pre, sampleInBall.Pre, sampleInBall.Post, ntt.Pre, ntt.Post, NttPost,
      mlDsaVerifyHash.Pre, PolyValid, Slice.len, sizeMax, Scalar.toNat_usize, Scalar.toNat_u64,
      Scalar.bound_usize, Nat.zero_add, Nat.sub_zero, true_and, ↓reduceIte, beq_iff_eq] at *)
  try all_goals try (
    obtain ⟨hk, hl1, hl7, htau, hc1, hc64, hzbits,
      hg1, hg2, _hbeta, hdiff, hom, _hm, _hctx, _⟩ := h_pre)
  try all_goals try (obtain ⟨hpkLen, hsigLen⟩ := h_then)
  try all_goals try (
    have _hzlen : l * (32 * zBits) ≤ 4480 :=
      Nat.le_trans (Nat.mul_le_mul hl7 (Nat.mul_le_mul_left 32 (by omega : zBits ≤ 20)))
        (by decide))
  try (mp_case obligation =>
    try (
      exfalso
      omega))
  try all_goals try (repeat' refine And.intro ?_ ?_)
  try all_goals try exact trivial
  try all_goals try assumption
  try all_goals try exact h_ntt.2
  try all_goals try (
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))]
    exact hdiff)
  try all_goals try omega
  try all_goals try (
    try (
      have _hz :=
        slice_len_if ‹if cTildeBytes = 0 ∧ _ then _ else _›
          (by
            intro h
            exact absurd h (by omega)) rfl (by omega) (by omega))
    try (
      have _hh :=
        slice_len_if ‹if cTildeBytes + l * (32 * zBits) = 0 ∧ _ then _ else _›
          (by
            intro h
            exact absurd h (by omega)) rfl (by omega) (by omega))
    try (
      have _hc :=
        slice_len_prefix ‹if cTildeBytes = sig.toList.length then _ else _›
          (by
            intro h
            exact absurd h (by omega)) (by omega))
    try (
      have _hxpk :=
        congrArg List.length (by assumption : Slice.toList _ = Vector.toList pk.toVector)
      rw [Vector.length_toList, Slice.len] at _hxpk)
    try (
      have _hxm :=
        congrArg List.length (by assumption : Slice.toList _ = Vector.toList m.toVector)
      rw [Vector.length_toList, Slice.len] at _hxm)
    try (
      have _hxctx :=
        congrArg List.length (by assumption : Slice.toList _ = Vector.toList ctx.toVector)
      rw [Vector.length_toList, Slice.len] at _hxctx)
    try (
      have _hxsig :=
        congrArg List.length (by assumption : Slice.toList _ = Vector.toList sig.toVector)
      rw [Vector.length_toList, Slice.len] at _hxsig)
    try (
      have _hx2 :=
        congrArg List.length
          (by assumption : Slice.toList _ = List.take _ (List.drop _ (Vector.toList _)))
      rw [List.length_take, List.length_drop, Vector.length_toList, Slice.len] at _hx2)
    omega)

-- FIPS 204 ML-DSA-44 verification.
public mp def mlDsaVerify44 (pk m ctx sig : &[UInt8]) (useDomain : Bool)
    requires m.len ≤ maxMsgLen ∧ ctx.len ≤ 255 : Bool :=
  mlDsaVerify 4 4 39 32 18 131072 95232 78 80 pk m ctx sig useDomain

mp prove mlDsaVerify44 by
  intro pk m ctx sig useDomain
  mp_vcgen
  all_goals (
    have := pk.bounded
    have := m.bounded
    have := ctx.bounded
    have := sig.bounded
    simp only [mlDsaVerify44.Pre, mlDsaVerify.Pre, Slice.len, sizeMax,
      Nat.zero_add, true_and, ↓reduceIte] at *
    try (mp_case obligation => try (
      exfalso
      omega))
    repeat' refine And.intro ?_ ?_
    try all_goals try (
      have _hxm :=
        congrArg List.length (by assumption : Slice.toList _ = Vector.toList m.toVector)
      rw [Vector.length_toList, Slice.len] at _hxm)
    try all_goals try (
      have _hxctx :=
        congrArg List.length (by assumption : Slice.toList _ = Vector.toList ctx.toVector)
      rw [Vector.length_toList, Slice.len] at _hxctx)
    try all_goals first | exact trivial | decide | omega)

-- FIPS 204 ML-DSA-65 verification.
public mp def mlDsaVerify65 (pk m ctx sig : &[UInt8]) (useDomain : Bool)
    requires m.len ≤ maxMsgLen ∧ ctx.len ≤ 255 : Bool :=
  mlDsaVerify 6 5 49 48 20 524288 261888 196 55 pk m ctx sig useDomain

mp prove mlDsaVerify65 by
  intro pk m ctx sig useDomain
  mp_vcgen
  all_goals (
    have := pk.bounded
    have := m.bounded
    have := ctx.bounded
    have := sig.bounded
    simp only [mlDsaVerify65.Pre, mlDsaVerify.Pre, Slice.len, sizeMax,
      Nat.zero_add, true_and, ↓reduceIte] at *
    try (mp_case obligation => try (
      exfalso
      omega))
    repeat' refine And.intro ?_ ?_
    try all_goals try (
      have _hxm :=
        congrArg List.length (by assumption : Slice.toList _ = Vector.toList m.toVector)
      rw [Vector.length_toList, Slice.len] at _hxm)
    try all_goals try (
      have _hxctx :=
        congrArg List.length (by assumption : Slice.toList _ = Vector.toList ctx.toVector)
      rw [Vector.length_toList, Slice.len] at _hxctx)
    try all_goals first | exact trivial | decide | omega)

-- FIPS 204 ML-DSA-87 verification.
public mp def mlDsaVerify87 (pk m ctx sig : &[UInt8]) (useDomain : Bool)
    requires m.len ≤ maxMsgLen ∧ ctx.len ≤ 255 : Bool :=
  mlDsaVerify 8 7 60 64 20 524288 261888 120 75 pk m ctx sig useDomain

mp prove mlDsaVerify87 by
  intro pk m ctx sig useDomain
  mp_vcgen
  all_goals (
    have := pk.bounded
    have := m.bounded
    have := ctx.bounded
    have := sig.bounded
    simp only [mlDsaVerify87.Pre, mlDsaVerify.Pre, Slice.len, sizeMax,
      Nat.zero_add, true_and, ↓reduceIte] at *
    try (mp_case obligation => try (
      exfalso
      omega))
    repeat' refine And.intro ?_ ?_
    try all_goals try (
      have _hxm :=
        congrArg List.length (by assumption : Slice.toList _ = Vector.toList m.toVector)
      rw [Vector.length_toList, Slice.len] at _hxm)
    try all_goals try (
      have _hxctx :=
        congrArg List.length (by assumption : Slice.toList _ = Vector.toList ctx.toVector)
      rw [Vector.length_toList, Slice.len] at _hxctx)
    try all_goals first | exact trivial | decide | omega)

end Millipede.Lib.Crypto.MlDsa

mp unit

module

public import Millipede.Meta
public import Millipede.Lib.Crypto.Sha3

/-!
# Constant-time FIPS 204 ML-DSA primitives and verification

This module implements constant-time arithmetic modulo `q = 8380417`, 256-point forward and
inverse NTTs, coefficient rounding and hint operations (`Power2Round`, `Decompose`, `HighBits`,
`LowBits`, `MakeHint`, `UseHint`), variable-width bit packing and unpacking, and FIPS 204 ML-DSA
verification for ML-DSA-44, ML-DSA-65 and ML-DSA-87 backed by the verified Keccak-f[1600] and
incremental SHAKE128/SHAKE256 sponge in `Millipede.Lib.Crypto.Sha3`.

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
open Sha3 (shakeSqueezeSpec_succ_right shakeAbsorbSliceSpec_append shakeAbsorbSliceSpec_singleton
  shakeSqueezeSpec_length shake256Spec_length)

/-! ## Constants and parameter sets -/

/-- The ML-DSA prime modulus `2^23 - 2^13 + 1`. -/
public abbrev q : UInt64 :=
  8380417

/-- The ML-DSA prime modulus as a natural number. -/
public abbrev qNat : Nat :=
  8380417

/-- Half of `q - 1`, the centered bound for representatives modulo `q`. -/
public abbrev qHalf : UInt64 :=
  4190208

/-- Negative modular inverse `(-q)⁻¹ mod 2^32`, used by unsigned Montgomery reduction. -/
public abbrev qPrime : UInt64 :=
  4236238847

/-- Barrett multiplier `⌊2^64 / q⌋` for 64-bit unsigned reduction. -/
public abbrev barrettMu : UInt64 :=
  2201172575745

/-- Montgomery constant `2^32 mod q`. -/
public abbrev rModQ : UInt64 :=
  4193792

/-- Montgomery square `2^64 mod q`. -/
public abbrev r2ModQ : UInt64 :=
  2365951

/-- Inverse of `256` in Montgomery domain, `256⁻¹ * 2^32 mod q`. -/
public abbrev inv256Mont : UInt64 :=
  16382

/-- The primitive 512th root of unity modulo `q`. -/
public abbrev nttZeta : Nat :=
  1753

/-- Dropped bits `d = 13` in `Power2Round`. -/
public abbrev dropBits : Nat :=
  13

/-- Low-order rounding parameter `γ₂ = (q - 1) / 88` for ML-DSA-44. -/
public abbrev gamma2Low : UInt64 :=
  95232

/-- Low-order rounding parameter `γ₂ = (q - 1) / 32` for ML-DSA-65 and ML-DSA-87. -/
public abbrev gamma2High : UInt64 :=
  261888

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
@[expose]
public def params44 : Params :=
  { k := 4, l := 4, tau := 39, cTildeBytes := 32, zBits := 18, gamma1 := 131072, gamma2 := 95232,
    eta := 2, beta := 78, omega := 80 }

/-- FIPS 204 parameter set ML-DSA-65. -/
@[expose]
public def params65 : Params :=
  { k := 6, l := 5, tau := 49, cTildeBytes := 48, zBits := 20, gamma1 := 524288, gamma2 := 261888,
    eta := 4, beta := 196, omega := 55 }

/-- FIPS 204 parameter set ML-DSA-87. -/
@[expose]
public def params87 : Params :=
  { k := 8, l := 7, tau := 60, cTildeBytes := 64, zBits := 20, gamma1 := 524288, gamma2 := 261888,
    eta := 2, beta := 120, omega := 75 }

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
@[expose]
public def modSym (r alpha : Nat) : Int :=
  let m := r % alpha
  if 2 * m ≤ alpha then (m : Int) else (m : Int) - (alpha : Int)

/-- Conditional subtraction of `q` on a number below `2 * q`. -/
@[expose]
public def condSubQSpec (r : Nat) : Nat :=
  if r < qNat then r else r - qNat

/-- Pure specification of unsigned Montgomery reduction modulo `q` with `R = 2^32`. -/
@[expose]
public def montgomeryReduceSpec (a : Nat) : Nat :=
  let m := ((a % 2 ^ 32) * qPrime.toNat) % 2 ^ 32
  condSubQSpec ((a + m * qNat) / 2 ^ 32)

/-- Pure specification of Barrett reduction modulo `q` over 64-bit unsigned inputs. -/
@[expose]
public def barrettReduceSpec (a : Nat) : Nat :=
  let t := (a * barrettMu.toNat) / 2 ^ 64
  condSubQSpec (a - t * qNat)

/-- Pure specification of FIPS 204 `Power2Round(r)`. -/
@[expose]
public def power2RoundSpec (r : Nat) : SplitSpec :=
  let rMod := r % qNat
  let r0 := modSym rMod 8192
  ⟨((rMod : Int) - r0).toNat / 8192, r0⟩

/-- Pure specification of FIPS 204 `Decompose(r, γ₂)`. -/
@[expose]
public def decomposeSpec (r gamma2 : Nat) : SplitSpec :=
  let rMod := r % qNat
  let twoG := 2 * gamma2
  let r0 := modSym rMod twoG
  if (rMod : Int) - r0 = (qNat : Int) - 1 then ⟨0, r0 - 1⟩
  else ⟨((rMod : Int) - r0).toNat / twoG, r0⟩

/-- High bits of `r` relative to `γ₂`. -/
@[expose]
public def highBitsSpec (r gamma2 : Nat) : Nat :=
  (decomposeSpec r gamma2).high

/-- Low bits of `r` relative to `γ₂`. -/
@[expose]
public def lowBitsSpec (r gamma2 : Nat) : Int :=
  (decomposeSpec r gamma2).low

/-- Pure specification of FIPS 204 `MakeHint(z, r, γ₂)`. -/
@[expose]
public def makeHintSpec (z : Int) (r gamma2 : Nat) : Nat :=
  let r1 := highBitsSpec r gamma2
  let rz := (((r % qNat : Int) + z).emod qNat).toNat
  let v1 := highBitsSpec rz gamma2
  if r1 != v1 then 1 else 0

/-- Pure specification of FIPS 204 `UseHint(h, r, γ₂)`. -/
@[expose]
public def useHintSpec (h r gamma2 : Nat) : Nat :=
  let m := (qNat - 1) / (2 * gamma2)
  let d := decomposeSpec r gamma2
  if h == 1 then if 0 < d.low then (d.high + 1) % m else (d.high + m - 1) % m else d.high

/-! ## Algebraic correctness theorems -/

/-- `q * qPrime + 1` is divisible by `2^32`, the key identity for Montgomery reduction. -/
public theorem q_mul_qPrime_mod : (qNat * qPrime.toNat + 1) % 2 ^ 32 = 0 := by decide

/-- `2^64 = barrettMu * q + r2ModQ` with remainder below `q`. -/
public theorem two_pow_64_barrett :
    2 ^ 64 = barrettMu.toNat * qNat + r2ModQ.toNat ∧ r2ModQ.toNat < qNat := by decide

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
      rw [Nat.mul_mod _ 8380417, Nat.mod_mod, Nat.mul_mod (a % 2 ^ 32), Nat.mod_mod, ←
        Nat.mul_mod a qPrime.toNat, ← Nat.mul_mod]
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
      show
        ((a + m * 8380417) / 2 ^ 32 - 8380417) * 2 ^ 32 + 2 ^ 32 * 8380417 =
          (a + m * 8380417) / 2 ^ 32 * 2 ^ 32
        by
        rw [Nat.mul_comm (2 ^ 32), ← Nat.add_mul]
        omega,
      hCong]

private theorem barrett_prod_le (a : Nat) : ((a * barrettMu.toNat) / 2 ^ 64) * 8380417 ≤ a := by
  obtain ⟨h264, _⟩ := two_pow_64_barrett
  unfold qNat at h264
  have hmuEq : 2 ^ 64 - r2ModQ.toNat = barrettMu.toNat * 8380417 := by omega
  have hmul : a * (2 ^ 64 - r2ModQ.toNat) = a * barrettMu.toNat * 8380417 := by
    rw [hmuEq, Nat.mul_assoc]
  have h1 : ((a * barrettMu.toNat) / 2 ^ 64) * 8380417 * 2 ^ 64 ≤ a * 2 ^ 64 := by
    calc
      ((a * barrettMu.toNat) / 2 ^ 64) * 8380417 * 2 ^ 64 =
          ((a * barrettMu.toNat) / 2 ^ 64) * 2 ^ 64 * 8380417 :=
        Nat.mul_right_comm _ 8380417 (2 ^ 64)
      _ ≤ a * barrettMu.toNat * 8380417 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_of_le_div _ _ _ (Nat.le_refl _))
      _ = a * (2 ^ 64 - r2ModQ.toNat) := hmul.symm
      _ ≤ a * 2 ^ 64 := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  exact Nat.le_of_mul_le_mul_right h1 (by decide)

private theorem barrett_diff_lt (a : Nat) (ha : a < 2 ^ 64) :
    a - ((a * barrettMu.toNat) / 2 ^ 64) * 8380417 < 2 * 8380417 := by
  obtain ⟨h264, hr2⟩ := two_pow_64_barrett
  unfold qNat at h264 hr2
  let mu := barrettMu.toNat
  let t := (a * mu) / 2 ^ 64
  have htEq : a * mu = t * 2 ^ 64 + (a * mu) % 2 ^ 64 := by
    have := (Nat.div_add_mod (a * mu) (2 ^ 64)).symm
    rwa [Nat.mul_comm (2 ^ 64)] at this
  have h1 : (a - t * 8380417) * 2 ^ 64 = a * r2ModQ.toNat + ((a * mu) % 2 ^ 64) * 8380417 := by
    have h2a :
      a * 2 ^ 64 = t * 2 ^ 64 * 8380417 + ((a * mu) % 2 ^ 64) * 8380417 + a * r2ModQ.toNat := by
      calc
        a * 2 ^ 64 = a * (mu * 8380417 + r2ModQ.toNat) := by rw [← h264]
        _ = a * mu * 8380417 + a * r2ModQ.toNat := by rw [Nat.mul_add, Nat.mul_assoc]
        _ = (t * 2 ^ 64 + (a * mu) % 2 ^ 64) * 8380417 + a * r2ModQ.toNat := by rw [← htEq]
        _ = _ := by rw [Nat.add_mul]
    rw [Nat.sub_mul, Nat.mul_right_comm t 8380417 (2 ^ 64), h2a]
    omega
  have h2 : a * r2ModQ.toNat + ((a * mu) % 2 ^ 64) * 8380417 < 2 * 8380417 * 2 ^ 64 := by
    have :=
      Nat.add_lt_add (Nat.mul_lt_mul'' ha hr2)
        (Nat.mul_lt_mul_of_pos_right (Nat.mod_lt (a * mu) (by decide : 0 < 2 ^ 64))
          (by decide : 0 < 8380417))
    omega
  exact
    Nat.lt_of_mul_lt_mul_right
      (by
        rw [h1]
        exact h2)

/-- Barrett reduction of any 64-bit value `a < 2^64` produces `a % q`. -/
public theorem barrettReduce_correct (a : Nat) (ha : a < 2 ^ 64) :
    barrettReduceSpec a < qNat ∧ barrettReduceSpec a = a % qNat := by
  unfold barrettReduceSpec condSubQSpec qNat
  let t := (a * barrettMu.toNat) / 2 ^ 64
  have hProdLe : t * 8380417 ≤ a := barrett_prod_le a
  have hDiffLt : a - t * 8380417 < 2 * 8380417 := barrett_diff_lt a ha
  have hMod : (a - t * 8380417) % 8380417 = a % 8380417 := by
    rw [← Nat.add_mul_mod_self_right (a - t * 8380417) t 8380417, Nat.sub_add_cancel hProdLe]
  dsimp only
  split
  · next hlt => exact ⟨hlt, by rw [← hMod, Nat.mod_eq_of_lt hlt]⟩
  · next
      hnlt =>
      have hlt2 : a - t * 8380417 - 8380417 < 8380417 := by
        revert hDiffLt hnlt
        generalize a - t * 8380417 = x
        intros
        omega
      have hMod2 : (a - t * 8380417 - 8380417) % 8380417 = a % 8380417 := by
        rw [← Nat.add_mul_mod_self_right _ 1 8380417,
          show a - t * 8380417 - 8380417 + 1 * 8380417 = a - t * 8380417
            by
            revert hDiffLt hnlt
            generalize a - t * 8380417 = x
            intros
            omega,
          hMod]
      exact ⟨hlt2, by rw [← hMod2, Nat.mod_eq_of_lt hlt2]⟩

/-- Bounds and exact reconstruction identity for `power2RoundSpec`. -/
public theorem power2Round_correct (r : Nat) (hr : r < qNat) :
    let s := power2RoundSpec r
    s.high < 1024 ∧ -4095 ≤ s.low ∧ s.low ≤ 4096 ∧ (s.high : Int) * 8192 + s.low = (r : Int) := by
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
    s.high < m ∧
      -(gamma2 : Int) ≤ s.low ∧
      s.low ≤ (gamma2 : Int) ∧
      ((s.high : Int) * (2 * gamma2 : Int) + s.low) % (qNat : Int) = (r : Int) := by
  unfold qNat at *
  have hneg :
    ∀ x : Int, -↑(8380417 : Nat) ≤ x → x < 0 → x % ↑(8380417 : Nat) = x + ↑(8380417 : Nat) := by
    intro x hlo hhi
    change x % (8380417 : Int) = x + (8380417 : Int)
    rw [← Int.add_mul_emod_self_right x 1 8380417, Int.one_mul,
      Int.emod_eq_of_lt (by omega) (by omega)]
  have hz0 : ∀ b x : Int, ((0 : Nat) : Int) * b + x = x := fun _ _ => by simp
  have hpos : 0 < 2 * gamma2 := by rcases hg with rfl | rfl <;> decide
  have hm := Nat.mod_lt r hpos
  have hdiv := Nat.div_add_mod r (2 * gamma2)
  rcases hg with rfl | rfl <;>
    ( simp only [decomposeSpec, modSym, qNat, Nat.mod_eq_of_lt hr]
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
    ((r : Int) -
            if 2 * (r % (2 * g2)) ≤ 2 * g2 then ((r % (2 * g2) : Nat) : Int)
            else ((r % (2 * g2) : Nat) : Int) - ((2 * g2 : Nat) : Int)).toNat /
        (2 * g2) =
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
  · have hm2 : ¬2 * (r % (2 * g2)) ≤ 2 * g2 := by omega
    simp only [hle, hm2, ↓reduceIte]
    have hsub :
      ((r : Int) - (((r % (2 * g2) : Nat) : Int) - ((2 * g2 : Nat) : Int))).toNat =
        (2 * g2) * (r / (2 * g2) + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      omega
    rw [hsub, Nat.mul_div_right _ hpos]

/-- Proof-only evidence bundling the preconditions of `decompose_ct_body`. -/
private structure DecomposeCtBodyHyps (r g2 q0 a1 : Nat) : Prop where
  /-- Input `r` is canonical modulo `q`. -/
  hr : r < qNat
  /-- `g2` is one of the two FIPS 204 `γ₂` values. -/
  hg : g2 = 95232 ∨ g2 = 261888
  /-- Quotient `q0` equals the rounded division by `2 * g2`. -/
  hq0 : q0 = if r % (2 * g2) ≤ g2 then r / (2 * g2) else r / (2 * g2) + 1
  /-- Wrapped high part `a1` reduces `q0` modulo `(q - 1) / (2 * g2)`. -/
  ha1 : a1 = if q0 < (qNat - 1) / (2 * g2) then q0 else 0

private theorem decompose_ct_body (r g2 q0 a1 : Nat) (h : DecomposeCtBodyHyps r g2 q0 a1) :
    let raw : Int := (r : Int) - (a1 : Int) * (2 * g2)
    let a0 : Int := if 4190208 < raw then raw - (qNat : Int) else raw
    a1 = (decomposeSpec r g2).high ∧ a0 = (decomposeSpec r g2).low := by
  have hr := h.hr
  have hg := h.hg
  have hq0 := h.hq0
  have ha1 := h.ha1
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
    rcases hg with rfl | rfl <;>
      ( rw [hdv]
        refine ⟨?_, ?_⟩
        · split <;> split <;> dsimp only <;> omega
        · split <;> split <;> (try split) <;> dsimp only <;> omega)
  · have h2 : ¬2 * (r % (2 * g2)) ≤ 2 * g2 := by omega
    simp only [hle, h2, ↓reduceIte] at hdv ⊢
    rcases hg with rfl | rfl <;>
      ( rw [hdv]
        refine ⟨?_, ?_⟩
        · split <;> split <;> dsimp only <;> omega
        · split <;> split <;> (try split) <;> dsimp only <;> omega)

/-- Data bundle of parameters for constant-time division-by-`2 * γ₂` rounding via
shift-and-multiply. -/
private structure MulShiftParams where
  /-- Divisor `2 * γ₂`. -/
  twoG : Nat
  /-- Step `2 * γ₂ / 128`. -/
  step : Nat
  /-- Reciprocal multiplier. -/
  mul : Nat
  /-- Right-shift exponent. -/
  sh : Nat
  /-- Upper bound on `(u + 127) / 128` for `u ≤ twoG / 2`. -/
  dHi1 : Nat
  /-- Lower bound on `(u + 127) / 128` for `twoG / 2 < u < twoG`. -/
  dLo2 : Nat
  /-- Upper bound on `(u + 127) / 128` for `twoG / 2 < u < twoG`. -/
  dHi2 : Nat
  /-- Reciprocal approximation defect `2^sh - step * mul`. -/
  eps : Nat
  /-- Maximum quotient `r / twoG`. -/
  kMax1 : Nat
  /-- Maximum quotient when `twoG / 2 < r % twoG`. -/
  kMax2 : Nat

/-- Proof-only evidence that `p` accurately rounds `r / p.twoG`. -/
private structure MulShiftValid (p : MulShiftParams) (r : Nat) : Prop where
  /-- Divisor is positive. -/
  hg : 0 < p.twoG
  /-- Divisor factors as `128 * step`. -/
  hst : p.twoG = 128 * p.step
  /-- Shift power `2^sh` is positive. -/
  hsh : 0 < 2 ^ p.sh
  /-- Reciprocal identity `step * mul + eps = 2^sh`. -/
  heps : p.step * p.mul + p.eps = 2 ^ p.sh
  /-- Upper bound on quotient. -/
  hk1 : r / p.twoG ≤ p.kMax1
  /-- Upper bound on quotient in upper half of residue interval. -/
  hk2 : p.twoG / 2 < r % p.twoG → r / p.twoG ≤ p.kMax2
  /-- Scaled-remainder upper bound on lower half. -/
  hd1 : ∀ u, u ≤ p.twoG / 2 → (u + 127) / 128 ≤ p.dHi1
  /-- Scaled-remainder lower bound on upper half. -/
  hd2Lo : ∀ u, p.twoG / 2 < u → u < p.twoG → p.dLo2 ≤ (u + 127) / 128
  /-- Scaled-remainder upper bound on upper half. -/
  hd2Hi : ∀ u, p.twoG / 2 < u → u < p.twoG → (u + 127) / 128 ≤ p.dHi2
  /-- Lower-half rounding lower bound. -/
  hb1 : p.eps * p.kMax1 ≤ 2 ^ (p.sh - 1)
  /-- Lower-half rounding upper bound. -/
  hb2 : p.dHi1 * p.mul + 2 ^ (p.sh - 1) < 2 ^ p.sh
  /-- Upper-half rounding lower bound. -/
  hb3 : 2 ^ p.sh + p.eps * p.kMax2 ≤ p.dLo2 * p.mul + 2 ^ (p.sh - 1)
  /-- Upper-half rounding upper bound. -/
  hb4 : p.dHi2 * p.mul + 2 ^ (p.sh - 1) < 2 * 2 ^ p.sh

private theorem div_eq_of_between (x q d : Nat) (hd : 0 < d) (hlo : q * d ≤ x)
    (hhi : x < (q + 1) * d) : x / d = q := by
  have h1 : (x / d) * d ≤ x := Nat.div_mul_le_self x d
  have h2 : x < (x / d + 1) * d := by
    have hdiv := Nat.div_add_mod x d
    have hmod := Nat.mod_lt x hd
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (x / d)]
    omega
  have hltA : x / d < q + 1 := Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt h1 hhi)
  have hltB : q < x / d + 1 := Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt hlo h2)
  omega

private theorem mul_shift_round_le (p : MulShiftParams) (r : Nat) (h : MulShiftValid p r)
    (hle : r % p.twoG ≤ p.twoG / 2) :
    let k := r / p.twoG
    let d := (r % p.twoG + 127) / 128
    ((k * p.step + d) * p.mul + 2 ^ (p.sh - 1)) / 2 ^ p.sh = k := by
  dsimp only
  let k := r / p.twoG
  let d := (r % p.twoG + 127) / 128
  let x := (k * p.step + d) * p.mul + 2 ^ (p.sh - 1)
  have hxEq : x + k * p.eps = k * 2 ^ p.sh + (d * p.mul + 2 ^ (p.sh - 1)) := by
    calc
      x + k * p.eps = k * (p.step * p.mul) + d * p.mul + 2 ^ (p.sh - 1) + k * p.eps := by
        dsimp only [x]
        rw [Nat.add_mul, Nat.mul_assoc]
      _ = k * (p.step * p.mul + p.eps) + (d * p.mul + 2 ^ (p.sh - 1)) := by
        rw [Nat.mul_add]
        ac_rfl
      _ = k * 2 ^ p.sh + (d * p.mul + 2 ^ (p.sh - 1)) := by rw [h.heps]
  have hdB := Nat.mul_le_mul_right p.mul (h.hd1 (r % p.twoG) hle)
  have hek : k * p.eps ≤ p.eps * p.kMax1 := by
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_left p.eps h.hk1
  have hlo : k * 2 ^ p.sh ≤ x := by
    apply Nat.le_of_add_le_add_right (b := k * p.eps)
    rw [hxEq]
    have h1 : k * p.eps ≤ d * p.mul + 2 ^ (p.sh - 1) :=
      Nat.le_trans (Nat.le_trans hek h.hb1) (Nat.le_add_left _ _)
    exact Nat.add_le_add_left h1 _
  have hhi : x < (k + 1) * 2 ^ p.sh := by
    have hsum : d * p.mul + 2 ^ (p.sh - 1) < 2 ^ p.sh :=
      Nat.lt_of_le_of_lt (Nat.add_le_add_right hdB _) h.hb2
    have hxlt : x ≤ x + k * p.eps := Nat.le_add_right _ _
    rw [hxEq] at hxlt
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.lt_of_le_of_lt hxlt (Nat.add_lt_add_left hsum _)
  exact div_eq_of_between x k (2 ^ p.sh) h.hsh hlo hhi

private theorem mul_shift_round_gt (p : MulShiftParams) (r : Nat) (h : MulShiftValid p r)
    (hlt1 : p.twoG / 2 < r % p.twoG) :
    let k := r / p.twoG
    let d := (r % p.twoG + 127) / 128
    ((k * p.step + d) * p.mul + 2 ^ (p.sh - 1)) / 2 ^ p.sh = k + 1 := by
  dsimp only
  let k := r / p.twoG
  let d := (r % p.twoG + 127) / 128
  let x := (k * p.step + d) * p.mul + 2 ^ (p.sh - 1)
  have hxEq : x + k * p.eps = k * 2 ^ p.sh + (d * p.mul + 2 ^ (p.sh - 1)) := by
    calc
      x + k * p.eps = k * (p.step * p.mul) + d * p.mul + 2 ^ (p.sh - 1) + k * p.eps := by
        dsimp only [x]
        rw [Nat.add_mul, Nat.mul_assoc]
      _ = k * (p.step * p.mul + p.eps) + (d * p.mul + 2 ^ (p.sh - 1)) := by
        rw [Nat.mul_add]
        ac_rfl
      _ = k * 2 ^ p.sh + (d * p.mul + 2 ^ (p.sh - 1)) := by rw [h.heps]
  have hdLo := Nat.mul_le_mul_right p.mul (h.hd2Lo (r % p.twoG) hlt1 (Nat.mod_lt r h.hg))
  have hdHi := Nat.mul_le_mul_right p.mul (h.hd2Hi (r % p.twoG) hlt1 (Nat.mod_lt r h.hg))
  have hek : k * p.eps ≤ p.eps * p.kMax2 := by
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_left p.eps (h.hk2 hlt1)
  have hlo : (k + 1) * 2 ^ p.sh ≤ x := by
    apply Nat.le_of_add_le_add_right (b := k * p.eps)
    rw [hxEq, Nat.add_mul, Nat.one_mul, Nat.add_assoc]
    have h1 : 2 ^ p.sh + k * p.eps ≤ d * p.mul + 2 ^ (p.sh - 1) :=
      Nat.le_trans (Nat.add_le_add_left hek _) (Nat.le_trans h.hb3 (Nat.add_le_add_right hdLo _))
    exact Nat.add_le_add_left h1 _
  have hhi : x < (k + 2) * 2 ^ p.sh := by
    have hsum : d * p.mul + 2 ^ (p.sh - 1) < 2 * 2 ^ p.sh :=
      Nat.lt_of_le_of_lt (Nat.add_le_add_right hdHi _) h.hb4
    have hxlt : x ≤ x + k * p.eps := Nat.le_add_right _ _
    rw [hxEq] at hxlt
    rw [Nat.add_mul]
    exact Nat.lt_of_le_of_lt hxlt (Nat.add_lt_add_left hsum _)
  exact div_eq_of_between x (k + 1) (2 ^ p.sh) h.hsh hlo hhi

private theorem mul_shift_round (p : MulShiftParams) (r : Nat) (h : MulShiftValid p r) :
    ((r + 127) / 128 * p.mul + 2 ^ (p.sh - 1)) / 2 ^ p.sh =
      if r % p.twoG ≤ p.twoG / 2 then r / p.twoG else r / p.twoG + 1 := by
  have hk := Nat.div_add_mod r p.twoG
  have h128 : (r + 127) / 128 = (r / p.twoG) * p.step + (r % p.twoG + 127) / 128 := by
    have hst' : 128 * ((r / p.twoG) * p.step) + (r % p.twoG + 127) = r + 127 := by
      rw [← Nat.mul_assoc, Nat.mul_comm 128, Nat.mul_assoc, ← h.hst, Nat.mul_comm (r / p.twoG), ←
        Nat.add_assoc, hk]
    rw [← hst', Nat.mul_add_div (by decide)]
  rw [h128]
  split
  · next hle => exact mul_shift_round_le p r h hle
  · next hgt => exact mul_shift_round_gt p r h (Nat.lt_of_not_le hgt)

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
  have hq0 :
    ((r + 127) / 128 * 1025 + 2 ^ 21) / 2 ^ 22 =
      if r % 523776 ≤ 523776 / 2 then r / 523776 else r / 523776 + 1 :=
    mul_shift_round ⟨523776, 4092, 1025, 22, 2046, 2047, 4092, 4, 16, 15⟩ r
      ⟨by decide, by decide, by decide, by decide, hk1, hk2, fun u hu => by
        dsimp only at hu ⊢
        omega, fun u h1 h2 => by
        dsimp only at h1 h2 ⊢
        omega, fun u h1 h2 => by
        dsimp only at h1 h2 ⊢
        omega, by decide, by decide, by decide, by decide⟩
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
  exact decompose_ct_body r 261888 q0 (q0 &&& 15) ⟨hr, Or.inr rfl, hq0, ha1⟩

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
  have hq0 :
    ((r + 127) / 128 * 11275 + 2 ^ 23) / 2 ^ 24 =
      if r % 190464 ≤ 190464 / 2 then r / 190464 else r / 190464 + 1 :=
    mul_shift_round ⟨190464, 1488, 11275, 24, 744, 745, 1488, 16, 44, 43⟩ r
      ⟨by decide, by decide, by decide, by decide, hk1, hk2, fun u hu => by
        dsimp only at hu ⊢
        omega, fun u h1 h2 => by
        dsimp only at h1 h2 ⊢
        omega, fun u h1 h2 => by
        dsimp only at h1 h2 ⊢
        omega, by decide, by decide, by decide, by decide⟩
  exact decompose_ct_body r 95232 _ _ ⟨hr, Or.inl rfl, hq0, rfl⟩

private theorem decompose_low_strict (r gamma2 : Nat) (hr : r < qNat)
    (hg : gamma2 = 95232 ∨ gamma2 = 261888) :
    -(gamma2 : Int) < (decomposeSpec r gamma2).low ∨ (decomposeSpec r gamma2).high = 0 := by
  unfold decomposeSpec modSym qNat at *
  have hpos : 0 < 2 * gamma2 := by rcases hg with rfl | rfl <;> decide
  have hm := Nat.mod_lt r hpos
  rcases hg with rfl | rfl <;>
    ( simp only [Nat.mod_eq_of_lt hr]
      split <;> split <;>
        ( dsimp
          omega))

/-- Proof-only evidence bundling the arithmetic preconditions of `useHint_arith`. -/
private structure UseHintArithHyps (gamma2 dr dv : Nat) (dl vl z kd : Int) : Prop where
  /-- `γ₂` is one of the two FIPS 204 values. -/
  hg : gamma2 = 95232 ∨ gamma2 = 261888
  /-- High bits of `r` lie below `m`. -/
  hr1 : dr < (qNat - 1) / (2 * gamma2)
  /-- Low bits of `r` are at least `-γ₂`. -/
  hrLo : -(gamma2 : Int) ≤ dl
  /-- Low bits of `r` are at most `γ₂`. -/
  hrHi : dl ≤ gamma2
  /-- High bits of `r + z` lie below `m`. -/
  hv1 : dv < (qNat - 1) / (2 * gamma2)
  /-- Low bits of `r + z` are at least `-γ₂`. -/
  hvLo : -(gamma2 : Int) ≤ vl
  /-- Low bits of `r + z` are at most `γ₂`. -/
  hvHi : vl ≤ gamma2
  /-- Perturbation `z` is at least `-γ₂`. -/
  hzLo : -(gamma2 : Int) ≤ z
  /-- Perturbation `z` is at most `γ₂`. -/
  hzHi : z ≤ gamma2
  /-- Modular congruence difference equals `kd * q`. -/
  hkd : (dv : Int) * (2 * gamma2) + vl - ((dr : Int) * (2 * gamma2) + dl + z) = kd * qNat
  /-- Quotient `kd` is `-1`, `0`, or `1`. -/
  hk : kd = -1 ∨ kd = 0 ∨ kd = 1
  /-- High bits differ so a hint step is needed. -/
  hne : dr ≠ dv
  /-- Strict lower bound on `r`'s low bits when `dr ≠ 0`. -/
  hr_strict : -(gamma2 : Int) < dl ∨ dr = 0
  /-- Strict lower bound on `r + z`'s low bits when `dv ≠ 0`. -/
  hv_strict : -(gamma2 : Int) < vl ∨ dv = 0

private theorem useHint_arith (gamma2 : Nat) {dr dv : Nat} {dl vl : Int} (z kd : Int)
    (h : UseHintArithHyps gamma2 dr dv dl vl z kd) :
    (if 0 < dl then (dr + 1) % ((qNat - 1) / (2 * gamma2))
      else (dr + (qNat - 1) / (2 * gamma2) - 1) % ((qNat - 1) / (2 * gamma2))) =
      dv := by
  have _ := h.hr1
  have _ := h.hrLo
  have _ := h.hrHi
  have _ := h.hv1
  have _ := h.hvLo
  have _ := h.hvHi
  have _ := h.hzLo
  have _ := h.hzHi
  have _ := h.hkd
  have _ := h.hne
  have _ := h.hr_strict
  have _ := h.hv_strict
  unfold qNat at *
  rcases h.hg with rfl | rfl <;> rcases h.hk with rfl | rfl | rfl <;> split <;> omega

private theorem useHint_mod_diff (z : Int) (r gamma2 : Nat) (hr : r < 8380417)
    (hg : gamma2 = 95232 ∨ gamma2 = 261888) :
    (((decomposeSpec (((r : Int) + z) % (8380417 : Int)).toNat gamma2).high : Int) * (2 * gamma2) +
            (decomposeSpec (((r : Int) + z) % (8380417 : Int)).toNat gamma2).low -
          (((decomposeSpec r gamma2).high : Int) * (2 * gamma2) + (decomposeSpec r gamma2).low +
            z)) %
        (8380417 : Int) =
      0 := by
  have hzlt : (((r : Int) + z) % (8380417 : Int)).toNat < 8380417 := by
    have := Int.emod_nonneg ((r : Int) + z) (by decide : (8380417 : Int) ≠ 0)
    have := Int.emod_lt_of_pos ((r : Int) + z) (by decide : (0 : Int) < 8380417)
    omega
  have hr_dec := decompose_correct r gamma2 hr hg
  have hv_dec := decompose_correct (((r : Int) + z) % (8380417 : Int)).toNat gamma2 hzlt hg
  unfold qNat at hr_dec hv_dec
  have he1 :
    (((decomposeSpec (((r : Int) + z) % (8380417 : Int)).toNat gamma2).high : Int) * (2 * gamma2) +
          (decomposeSpec (((r : Int) + z) % (8380417 : Int)).toNat gamma2).low) %
        (8380417 : Int) =
      ((r : Int) + z) % 8380417 := by
    have hnn : 0 ≤ ((r : Int) + z) % 8380417 := Int.emod_nonneg _ (by decide)
    exact hv_dec.2.2.2.trans (Int.toNat_of_nonneg hnn)
  have he2 :
    (((decomposeSpec r gamma2).high : Int) * (2 * gamma2) + (decomposeSpec r gamma2).low + z) %
        (8380417 : Int) =
      ((r : Int) + z) % 8380417 := by
    have hdr :
      (((decomposeSpec r gamma2).high : Int) * (2 * gamma2) + (decomposeSpec r gamma2).low) %
          (8380417 : Int) =
        (r : Int) :=
      hr_dec.2.2.2
    rw [Int.add_emod _ z, hdr, Int.add_emod (r : Int) z 8380417,
      Int.emod_eq_of_lt (Int.natCast_nonneg r) (by omega : (r : Int) < 8380417)]
  rw [Int.sub_emod, he1, he2, Int.sub_self, Int.zero_emod]

/-- Key FIPS 204 hint theorem: for `r < q`, `γ₂ ∈ {95232, 261888}`, and `|z| ≤ γ₂`,
`UseHint(MakeHint(z, r, γ₂), r, γ₂) = HighBits((r + z) mod q, γ₂)`. -/
-- readability-allow: binders (pre-existing public signature called by Tests/CryptoMlDsa.lean:190)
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
  have hmodEq := useHint_mod_diff z r gamma2 hr hg
  obtain ⟨kd, hkd⟩ :
    ∃ k : Int,
      ((decomposeSpec (((r : Int) + z) % (8380417 : Int)).toNat gamma2).high : Int) * (2 * gamma2) +
            (decomposeSpec (((r : Int) + z) % (8380417 : Int)).toNat gamma2).low -
          (((decomposeSpec r gamma2).high : Int) * (2 * gamma2) + (decomposeSpec r gamma2).low +
            z) =
        k * 8380417 :=
    ⟨_, (Int.ediv_mul_cancel (Int.dvd_of_emod_eq_zero hmodEq)).symm⟩
  have hk_cases : kd = -1 ∨ kd = 0 ∨ kd = 1 := by rcases hg with rfl | rfl <;> omega
  unfold useHintSpec makeHintSpec highBitsSpec qNat
  rw [show ((r : Int) % ↑(8380417 : Nat)) = (r : Int) from
      Int.emod_eq_of_lt (Int.natCast_nonneg r) (by omega)]
  by_cases heq :
    (decomposeSpec r gamma2).high =
      (decomposeSpec ((↑r + z).emod ↑(8380417 : Nat)).toNat gamma2).high
  · simp [heq]
  · simp only [bne_iff_ne.mpr heq, ↓reduceIte, beq_self_eq_true]
    exact
      useHint_arith gamma2 z kd
        ⟨hg, hr_dec.1, hr_dec.2.1, hr_dec.2.2.1, hv_dec.1, hv_dec.2.1, hv_dec.2.2.1, hz.1, hz.2,
          hkd, hk_cases, heq, hrs, hvs⟩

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
    have hnot : ¬0 ≤ (x.toBitVec.toNat : Int) - 2 ^ 64 := by omega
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
      show (UInt64.ofNat (2 ^ 64 - 1)).toNat = 2 ^ 64 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_eq_of_lt x.toNat_lt, show (1 : UInt64).toNat = 1 from rfl]
    simp

private theorem u64_and_not_mask (b : UInt64) (hb : b.toNat = 0 ∨ b.toNat = 1) (x : UInt64) :
    (x &&& ~~~((0 : UInt64) - b)).toNat = if b.toNat = 1 then 0 else x.toNat := by
  rcases hb with h0 | h1
  · obtain rfl : b = 0 := UInt64.toNat_inj.mp h0
    rw [show (~~~((0 : UInt64) - 0)) = UInt64.ofNat (2 ^ 64 - 1) from by decide, UInt64.toNat_and,
      show (UInt64.ofNat (2 ^ 64 - 1)).toNat = 2 ^ 64 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_eq_of_lt x.toNat_lt, show (0 : UInt64).toNat = 0 from rfl]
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

/-- Proof-only evidence bundling the preconditions of `ctWrapAdd_u64`. -/
private structure CtWrapAddHyps (w c : UInt64) (z : Int) : Prop where
  /-- Signed value `z` is at least `-2^62`. -/
  hzLo : -2 ^ 62 ≤ z
  /-- Signed value `z` is strictly below `2^62`. -/
  hzHi : z < 2 ^ 62
  /-- Correction `c` is strictly below `2^62`. -/
  hc : c.toNat < 2 ^ 62
  /-- Unsigned word `w` reinterprets as signed `z`. -/
  hw : (bitsToInt64 w).toInt = z
  /-- Adding `c` makes negative `z` non-negative. -/
  hsum : z < 0 → 0 ≤ z + c.toNat

private theorem ctWrapAdd_u64 (w c : UInt64) (z : Int) (h : CtWrapAddHyps w c z) :
    (w + (c &&& ((0 : UInt64) - (w >>> (63 : UInt64))))).toNat =
      if z < 0 then (z + c.toNat).toNat else z.toNat := by
  have hzLo := h.hzLo
  have hzHi := h.hzHi
  have hc := h.hc
  have hw := h.hw
  have hsum := h.hsum
  rw [bitsToInt64_toInt_eq] at hw
  have hw_lt := w.toNat_lt
  have hbit : (w >>> (63 : UInt64)).toNat = if z < 0 then 1 else 0 := by
    rw [UInt64.toNat_shiftRight, show (63 : UInt64).toNat % 64 = 63 by decide,
      Nat.shiftRight_eq_div_pow]
    split at hw <;> split <;> omega
  have hm :=
    u64_and_mask (w >>> (63 : UInt64))
      (by
        rw [hbit]
        split <;> simp)
      c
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

/-- Proof-only evidence bundling the preconditions of `ctSubWrap_u64`. -/
private structure CtSubWrapHyps (a b c : UInt64) : Prop where
  /-- Minuend `a` is strictly below `2^62`. -/
  ha : a.toNat < 2 ^ 62
  /-- Subtrahend `b` is strictly below `2^62`. -/
  hb : b.toNat < 2 ^ 62
  /-- Correction `c` is strictly below `2^62`. -/
  hc : c.toNat < 2 ^ 62
  /-- Adding `c` restores non-negativity on underflow. -/
  hleSum : a.toNat < b.toNat → b.toNat ≤ a.toNat + c.toNat

private theorem ctSubWrap_u64 (a b c : UInt64) (h : CtSubWrapHyps a b c) :
    (a - b + (c &&& ((0 : UInt64) - (a - b) >>> (63 : UInt64)))).toNat =
      if a.toNat < b.toNat then a.toNat + c.toNat - b.toNat else a.toNat - b.toNat := by
  have ha := h.ha
  have hb := h.hb
  have hc := h.hc
  have hleSum := h.hleSum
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
  have hwrap :=
    ctWrapAdd_u64 (a - b) c ((a.toNat : Int) - b.toNat)
      ⟨by omega, by omega, hc, hbi, fun hlt => by
        have := hleSum (by omega)
        omega⟩
  rw [hwrap]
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
  have h := ctSubWrap_u64 r 8380417 8380417 ⟨by omega, by decide, by decide, by omega⟩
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
  have h1 :=
    ctSubWrap_u64 a b 8380417
      ⟨by omega, by omega, by decide, fun _ => by
        rw [show (8380417 : UInt64).toNat = 8380417 from rfl]
        omega⟩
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
  have hmEq :
    (((a &&& 4294967295) * 4236238847) &&& 4294967295).toNat =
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
  have hsum :
    a.toNat + (((a.toNat % 2 ^ 32) * 4236238847) % 2 ^ 32) * 8380417 < 2 * 8380417 * 2 ^ 32 := by
    omega
  have h2 : a.toNat + (((a.toNat % 2 ^ 32) * 4236238847) % 2 ^ 32) * 8380417 < 2 ^ 64 :=
    Nat.lt_trans hsum (by decide)
  have ht :
    ((a + (((a &&& 4294967295) * 4236238847) &&& 4294967295) * 8380417) >>> 32).toNat =
      (a.toNat + (((a.toNat % 2 ^ 32) * 4236238847) % 2 ^ 32) * 8380417) / 2 ^ 32 := by
    rw [UInt64.toNat_shiftRight, UInt64.toNat_add, UInt64.toNat_mul, hmEq,
      show (8380417 : UInt64).toNat = 8380417 from rfl, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2,
      show (32 : UInt64).toNat % 64 = 32 by decide, Nat.shiftRight_eq_div_pow]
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
      calc
        (a.toNat * 2201172575745 / 2 ^ 64) * 8380417 * 2 ^ 64 =
            (a.toNat * 2201172575745 / 2 ^ 64) * 2 ^ 64 * 8380417 :=
          Nat.mul_right_comm (a.toNat * 2201172575745 / 2 ^ 64) 8380417 (2 ^ 64)
        _ ≤ a.toNat * 2201172575745 * 8380417 := Nat.mul_le_mul_right 8380417 (by omega)
        _ ≤ a.toNat * 2 ^ 64 := by
          rw [Nat.mul_assoc]
          exact Nat.mul_le_mul_left a.toNat (by omega)
    exact Nat.le_of_mul_le_mul_right this (by decide)
  have hmul : (mulHi a barrettMu * q).toNat = (a.toNat * barrettMu.toNat / 2 ^ 64) * 8380417 := by
    rw [UInt64.toNat_mul, toNat_mulHi]
    unfold q
    rw [show (8380417 : UInt64).toNat = 8380417 from rfl,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt ht a.toNat_lt)]
  have hsub :
    (a - mulHi a barrettMu * q).toNat =
      a.toNat - (a.toNat * barrettMu.toNat / 2 ^ 64) * 8380417 := by
    rw [UInt64.toNat_sub_of_le _ _
        (UInt64.le_iff_toNat_le.mpr
          (by
            rw [hmul]
            exact ht)),
      hmul]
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
public mp def ctCondSubQ (r : Labeled ℓ UInt64) requires r < 2 * qNat ensures
  result = condSubQSpec r ∧ result < qNat : Labeled ℓ UInt64 := do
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
public mp def modAdd (a b : Labeled ℓ UInt64) requires a < qNat ∧ b < qNat ensures
  result = (a + b) % qNat ∧ result < qNat : Labeled ℓ UInt64 := ctCondSubQ (a +% b)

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
public mp def modSub (a b : Labeled ℓ UInt64) requires a < qNat ∧ b < qNat ensures
  result = (a + qNat - b) % qNat ∧ result < qNat : Labeled ℓ UInt64 := do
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
public mp def montgomeryReduce (a : Labeled ℓ UInt64) requires a < qNat * 2 ^ 32 ensures
  result * 2 ^ 32 % qNat = a % qNat ∧ result < qNat : Labeled ℓ UInt64 := do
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
    exact
      ⟨by
        rw [hp.1]
        exact hc.2, hp.2⟩
  all_goals
    exfalso
    simp_all [Scalar.toNat_u64, UInt64.reduceToNat]

-- Constant-time Barrett reduction modulo `q` for all 64-bit unsigned inputs.
public mp def barrettReduce (a : Labeled ℓ UInt64) ensures result = a % qNat ∧ result < qNat :
  Labeled ℓ UInt64 := do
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
public mp def montMul (a b : Labeled ℓ UInt64) requires a < qNat ∧ b < qNat ensures
  result * 2 ^ 32 % qNat = a * b % qNat ∧ result < qNat : Labeled ℓ UInt64 :=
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
  · rw [show
        2 ^ 64 - (r.toNat + 4095) / 8192 * 8192 + r.toNat =
          (r.toNat - (r.toNat + 4095) / 8192 * 8192) + 1 * 2 ^ 64
        by omega,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    split <;> omega
  · rw [Nat.mod_eq_of_lt (by omega)]
    split <;> omega

/-- Constant-time `UInt64` low-bits tail wrap used by `decompose`. -/
private def decomposeTailLow (r a1 twoG : UInt64) : Int64 :=
  let raw := r - a1 * twoG
  let wrapMask := (0 : UInt64) - ((qHalf - raw) >>> 63)
  bitsToInt64 (raw - (q &&& wrapMask))

/-- Proof-only evidence bundling the preconditions of `decompose_tail_u64`. -/
private structure DecomposeTailHyps (r a1 twoG : UInt64) : Prop where
  /-- Input `r` is canonical modulo `q`. -/
  hr : r.toNat < qNat
  /-- `twoG` is `2 * 95232` or `2 * 261888`. -/
  htwoG : twoG.toNat = 190464 ∨ twoG.toNat = 523776
  /-- High part `a1` is at most `44`. -/
  ha1 : a1.toNat ≤ 44
  /-- Signed remainder is at least `-twoG / 2`. -/
  hrawLo : -(twoG.toNat / 2 : Int) ≤ (r.toNat : Int) - (a1.toNat : Int) * twoG.toNat
  /-- Signed remainder is strictly below `q`. -/
  hrawHi : (r.toNat : Int) - (a1.toNat : Int) * twoG.toNat < qNat

private theorem decompose_tail_raw (r a1 twoG : UInt64) (h : DecomposeTailHyps r a1 twoG) :
    (r - a1 * twoG).toNat =
      if a1.toNat * twoG.toNat ≤ r.toNat then r.toNat - a1.toNat * twoG.toNat
      else 2 ^ 64 - a1.toNat * twoG.toNat + r.toNat := by
  have hr := h.hr
  have htwoG := h.htwoG
  have ha1 := h.ha1
  unfold qNat at hr
  have htwoB : a1.toNat * twoG.toNat ≤ 44 * 523776 := by
    rcases htwoG with h | h <;> rw [h] <;> omega
  have hmul : (a1 * twoG).toNat = a1.toNat * twoG.toNat := by
    rw [UInt64.toNat_mul, Nat.mod_eq_of_lt (by omega)]
  rw [UInt64.toNat_sub, hmul]
  split
  · rw [show
        2 ^ 64 - a1.toNat * twoG.toNat + r.toNat = (r.toNat - a1.toNat * twoG.toNat) + 1 * 2 ^ 64 by
        omega,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.mod_eq_of_lt (by omega)]

private theorem decompose_tail_qsub (r a1 twoG : UInt64) (h : DecomposeTailHyps r a1 twoG) :
    ((4190208 : UInt64) - (r - a1 * twoG)).toNat =
      if 4190208 < (r.toNat : Int) - (a1.toNat : Int) * twoG.toNat then
        2 ^ 64 - (r.toNat - a1.toNat * twoG.toNat) + 4190208
      else (4190208 + (a1.toNat : Int) * twoG.toNat - r.toNat).toNat := by
  have hr := h.hr
  have htwoG := h.htwoG
  have ha1 := h.ha1
  have hrawLo := h.hrawLo
  have hrawHi := h.hrawHi
  unfold qNat at hr hrawHi
  have htwoB : a1.toNat * twoG.toNat ≤ 44 * 523776 := by
    rcases htwoG with h | h <;> rw [h] <;> omega
  have hcastM : ((a1.toNat * twoG.toNat : Nat) : Int) = (a1.toNat : Int) * (twoG.toNat : Int) :=
    Int.natCast_mul _ _
  rw [UInt64.toNat_sub, decompose_tail_raw r a1 twoG h,
    show (4190208 : UInt64).toNat = 4190208 from rfl]
  by_cases hgt : 4190208 < (r.toNat : Int) - (a1.toNat : Int) * twoG.toNat
  · have hle : a1.toNat * twoG.toNat ≤ r.toNat := by omega
    simp only [hgt, hle, ↓reduceIte,
      Nat.mod_eq_of_lt (by omega : 2 ^ 64 - (r.toNat - a1.toNat * twoG.toNat) + 4190208 < 2 ^ 64)]
  · simp only [hgt, ↓reduceIte]
    split
    · rw [show
          2 ^ 64 - (r.toNat - a1.toNat * twoG.toNat) + 4190208 =
            (4190208 + (a1.toNat : Int) * twoG.toNat - r.toNat).toNat + 1 * 2 ^ 64
          by omega,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    · rw [show
          2 ^ 64 - (2 ^ 64 - a1.toNat * twoG.toNat + r.toNat) + 4190208 =
            (4190208 + (a1.toNat : Int) * twoG.toNat - r.toNat).toNat
          by omega,
        Nat.mod_eq_of_lt (by omega)]

private theorem decompose_tail_u64 (r a1 twoG : UInt64) (h : DecomposeTailHyps r a1 twoG) :
    (decomposeTailLow r a1 twoG).toInt =
      if 4190208 < (r.toNat : Int) - (a1.toNat : Int) * twoG.toNat then
        (r.toNat : Int) - (a1.toNat : Int) * twoG.toNat - qNat
      else (r.toNat : Int) - (a1.toNat : Int) * twoG.toNat := by
  have hr := h.hr
  have htwoG := h.htwoG
  have ha1 := h.ha1
  have hrawLo := h.hrawLo
  have hrawHi := h.hrawHi
  unfold decomposeTailLow q qNat qHalf at *
  dsimp only
  have htwoB : a1.toNat * twoG.toNat ≤ 44 * 523776 := by
    rcases htwoG with h | h <;> rw [h] <;> omega
  have hcastM : ((a1.toNat * twoG.toNat : Nat) : Int) = (a1.toNat : Int) * (twoG.toNat : Int) :=
    Int.natCast_mul _ _
  have hraw := decompose_tail_raw r a1 twoG h
  have hqsub := decompose_tail_qsub r a1 twoG h
  have hbit :
    (((4190208 : UInt64) - (r - a1 * twoG)) >>> 63).toNat =
      if 4190208 < (r.toNat : Int) - (a1.toNat : Int) * twoG.toNat then 1 else 0 := by
    rw [UInt64.toNat_shiftRight, hqsub, show (63 : UInt64).toNat % 64 = 63 by decide,
      Nat.shiftRight_eq_div_pow]
    split <;> omega
  have hmask :=
    u64_and_mask (((4190208 : UInt64) - (r - a1 * twoG)) >>> 63)
      (by
        rw [hbit]
        split <;> simp)
      8380417
  rw [hbit, show (8380417 : UInt64).toNat = 8380417 from rfl] at hmask
  rw [bitsToInt64_toInt_eq, UInt64.toNat_sub, hmask, hraw]
  by_cases hgt : 4190208 < (r.toNat : Int) - (a1.toNat : Int) * twoG.toNat
  · have hle : a1.toNat * twoG.toNat ≤ r.toNat := by omega
    simp only [hgt, hle, ↓reduceIte]
    rw [Nat.mod_eq_of_lt (by omega : 2 ^ 64 - 8380417 + (r.toNat - a1.toNat * twoG.toNat) < 2 ^ 64)]
    split <;> omega
  · simp only [hgt, ↓reduceIte, Nat.zero_ne_one]
    split
    · rw [show
          2 ^ 64 - 0 + (r.toNat - a1.toNat * twoG.toNat) =
            (r.toNat - a1.toNat * twoG.toNat) + 1 * 2 ^ 64
          by omega,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      split <;> omega
    · rw [Nat.sub_zero,
        show
          2 ^ 64 + (2 ^ 64 - a1.toNat * twoG.toNat + r.toNat) =
            (2 ^ 64 - a1.toNat * twoG.toNat + r.toNat) + 1 * 2 ^ 64
          by omega,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      split <;> omega

private theorem u64_mul_add_shr (t m b sh : UInt64) (hsum : t.toNat * m.toNat + b.toNat < 2 ^ 64)
    (hsh : sh.toNat < 64) :
    ((t * m + b) >>> sh).toNat = (t.toNat * m.toNat + b.toNat) / 2 ^ sh.toNat := by
  rw [UInt64.toNat_shiftRight, UInt64.toNat_add, UInt64.toNat_mul,
    Nat.mod_eq_of_lt (by omega : t.toNat * m.toNat < 2 ^ 64), Nat.mod_eq_of_lt hsum,
    Nat.mod_eq_of_lt hsh, Nat.shiftRight_eq_div_pow]

/-- Proof-only evidence bundling the inputs of `decompose_finish`. -/
private structure DecomposeFinishHyps (r a1 twoG : UInt64) (g : Nat) : Prop where
  /-- Input `r` is canonical modulo `q`. -/
  hr : r.toNat < qNat
  /-- `g` is one of the two FIPS 204 `γ₂` values. -/
  hg : g = 95232 ∨ g = 261888
  /-- `twoG` equals `2 * g`. -/
  htwoG : twoG.toNat = 2 * g
  /-- Computed `a1` matches the high bits of `decomposeSpec`. -/
  ha1 : a1.toNat = (decomposeSpec r.toNat g).high
  /-- Wrapped remainder matches the low bits of `decomposeSpec`. -/
  hlow :
    (if 4190208 < (r.toNat : Int) - (a1.toNat : Int) * twoG.toNat then
        (r.toNat : Int) - (a1.toNat : Int) * twoG.toNat - qNat
      else (r.toNat : Int) - (a1.toNat : Int) * twoG.toNat) =
      (decomposeSpec r.toNat g).low

private theorem decompose_finish (r a1 twoG : UInt64) (g : Nat)
    (h : DecomposeFinishHyps r a1 twoG g) :
    a1.toNat = (decomposeSpec r.toNat g).high ∧
      (decomposeTailLow r a1 twoG).toInt = (decomposeSpec r.toNat g).low := by
  have hr := h.hr
  have hg := h.hg
  have htwoG := h.htwoG
  have ha1 := h.ha1
  have hlow := h.hlow
  have hdec := decompose_correct r.toNat g hr hg
  have htwoG' : twoG.toNat = 190464 ∨ twoG.toNat = 523776 := by rcases hg with rfl | rfl <;> omega
  have ha1B : a1.toNat ≤ 44 := by
    rw [ha1]
    have h1 := hdec.1
    unfold qNat at h1
    rcases hg with rfl | rfl <;> omega
  have hlo :
    -(twoG.toNat / 2 : Int) ≤ (r.toNat : Int) - (a1.toNat : Int) * twoG.toNat ∧
      (r.toNat : Int) - (a1.toNat : Int) * twoG.toNat < qNat := by
    have hh := hdec.2.1
    unfold qNat at hr hlow hh ⊢
    rw [← hlow] at hh
    rw [htwoG] at hh ⊢
    rcases hg with rfl | rfl <;> (split at hh <;> omega)
  exact ⟨ha1, (decompose_tail_u64 r a1 twoG ⟨hr, htwoG', ha1B, hlo.1, hlo.2⟩).trans hlow⟩

/-- Constant-time `UInt64` high-bits computation used by `decompose`. -/
private def decomposeHighU64 (r gamma2 : UInt64) : UInt64 :=
  let t := (r + 127) >>> 7
  let q0 := (t * 11275 + 8388608) >>> 24
  if gamma2 == 95232 then q0 &&& ~~~((0 : UInt64) - ((43 : UInt64) - q0) >>> 63)
  else ((t * 1025 + 2097152) >>> 22) &&& 15

/-- Constant-time `UInt64` `2 * γ₂` multiplier selection used by `decompose`. -/
private def decomposeTwoGU64 (gamma2 : UInt64) : UInt64 :=
  if gamma2 == 95232 then 190464 else 523776

private theorem decompose_u64_95232 (r : UInt64) (hr : r.toNat < qNat) :
    (decomposeHighU64 r 95232).toNat = (decomposeSpec r.toNat 95232).high ∧
      (decomposeTailLow r (decomposeHighU64 r 95232) (decomposeTwoGU64 95232)).toInt =
        (decomposeSpec r.toNat 95232).low := by
  unfold decomposeHighU64 decomposeTwoGU64 qNat at *
  simp only [beq_self_eq_true, ↓reduceIte]
  have ht : ((r + 127) >>> 7).toNat = (r.toNat + 127) / 128 := by
    rw [UInt64.toNat_shiftRight, UInt64.toNat_add, show (127 : UInt64).toNat = 127 from rfl,
      Nat.mod_eq_of_lt (by omega), show (7 : UInt64).toNat % 64 = 7 by decide,
      Nat.shiftRight_eq_div_pow]
  have htLe : (r.toNat + 127) / 128 ≤ 65472 := by omega
  let q0 := (((r + 127) >>> 7) * 11275 + 8388608) >>> 24
  have hq0 : q0.toNat = ((r.toNat + 127) / 128 * 11275 + 2 ^ 23) / 2 ^ 24 := by
    have h :=
      u64_mul_add_shr ((r + 127) >>> 7) 11275 8388608 24
        (by
          rw [ht]
          exact
            Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_right 11275 htLe) _)
              (by decide))
        (by decide)
    rw [ht] at h
    exact h
  have hq0B : q0.toNat ≤ 44 := by
    rw [hq0]
    have := Nat.mul_le_mul_right 11275 htLe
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
  have ha1Eq :
    (q0 &&& ~~~((0 : UInt64) - ((43 : UInt64) - q0) >>> 63)).toNat =
      if ((r.toNat + 127) / 128 * 11275 + 2 ^ 23) / 2 ^ 24 < 44 then
        ((r.toNat + 127) / 128 * 11275 + 2 ^ 23) / 2 ^ 24
      else 0 := by
    rw [u64_and_not_mask _
        (by
          rw [hbit]
          split <;> simp),
      hbit, hq0]
    split <;> simp [*]
  have hct := decompose_ct_95232_eq r.toNat hr
  exact
    decompose_finish r _ 190464 95232
      ⟨hr, Or.inl rfl, rfl, ha1Eq.trans hct.1, by
        rw [ha1Eq, show (190464 : UInt64).toNat = 190464 from rfl]
        exact hct.2⟩

private theorem decompose_u64_261888 (r : UInt64) (hr : r.toNat < qNat) :
    (decomposeHighU64 r 261888).toNat = (decomposeSpec r.toNat 261888).high ∧
      (decomposeTailLow r (decomposeHighU64 r 261888) (decomposeTwoGU64 261888)).toInt =
        (decomposeSpec r.toNat 261888).low := by
  unfold decomposeHighU64 decomposeTwoGU64 qNat at *
  simp only [show ((261888 : UInt64) == 95232) = false from by decide, Bool.false_eq_true,
    ↓reduceIte]
  have ht : ((r + 127) >>> 7).toNat = (r.toNat + 127) / 128 := by
    rw [UInt64.toNat_shiftRight, UInt64.toNat_add, show (127 : UInt64).toNat = 127 from rfl,
      Nat.mod_eq_of_lt (by omega), show (7 : UInt64).toNat % 64 = 7 by decide,
      Nat.shiftRight_eq_div_pow]
  have htLe : (r.toNat + 127) / 128 ≤ 65472 := by omega
  have ha1Nat :
    ((((r + 127) >>> 7) * 1025 + 2097152) >>> 22 &&& 15).toNat =
      ((r.toNat + 127) / 128 * 1025 + 2 ^ 21) / 2 ^ 22 &&& 15 := by
    rw [UInt64.toNat_and, show (15 : UInt64).toNat = 15 from rfl,
      u64_mul_add_shr ((r + 127) >>> 7) 1025 2097152 22
        (by
          rw [ht]
          exact
            Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_right 1025 htLe) _)
              (by decide))
        (by decide),
      ht]
    rfl
  have hct := decompose_ct_261888_eq r.toNat hr
  exact
    decompose_finish r _ 523776 261888
      ⟨hr, Or.inr rfl, rfl, ha1Nat.trans hct.1, by
        rw [ha1Nat, show (523776 : UInt64).toNat = 523776 from rfl]
        exact hct.2⟩

private theorem decompose_u64 (r gamma2 : UInt64) (hr : r.toNat < qNat)
    (hg : gamma2.toNat = 95232 ∨ gamma2.toNat = 261888) :
    (decomposeHighU64 r gamma2).toNat = (decomposeSpec r.toNat gamma2.toNat).high ∧
      (decomposeTailLow r (decomposeHighU64 r gamma2) (decomposeTwoGU64 gamma2)).toInt =
        (decomposeSpec r.toNat gamma2.toNat).low := by
  rcases hg with h95 | h26
  · obtain rfl : gamma2 = 95232 := UInt64.toNat_inj.mp h95
    exact decompose_u64_95232 r hr
  · obtain rfl : gamma2 = 261888 := UInt64.toNat_inj.mp h26
    exact decompose_u64_261888 r hr

/-- Constant-time `UInt64` non-negative sum `r + z` mod `q` pre-reduction used by `makeHint`. -/
private def makeHintS1U64 (z : Int64) (r : UInt64) : UInt64 :=
  let sumSigned := bitsToInt64 r + z
  bitsToUInt64 sumSigned + (q &&& ((0 : UInt64) - (bitsToUInt64 sumSigned) >>> 63))

/-- Proof-only evidence bundling the preconditions of `makeHint_s1_u64`. -/
private structure MakeHintS1Hyps (z : Int64) (r gamma2 : UInt64) : Prop where
  /-- Input `r` is canonical modulo `q`. -/
  hr : r.toNat < qNat
  /-- `γ₂` is one of the two FIPS 204 values. -/
  hg : gamma2.toNat = 95232 ∨ gamma2.toNat = 261888
  /-- Perturbation `z` is at least `-γ₂`. -/
  hzLo : -(gamma2.toNat : Int) ≤ z.toInt
  /-- Perturbation `z` is at most `γ₂`. -/
  hzHi : z.toInt ≤ (gamma2.toNat : Int)

private theorem makeHint_s1_u64 (z : Int64) (r gamma2 : UInt64) (h : MakeHintS1Hyps z r gamma2) :
    (makeHintS1U64 z r).toNat < 2 * qNat ∧
      condSubQSpec (makeHintS1U64 z r).toNat = (((r.toNat : Int) + z.toInt) % qNat).toNat := by
  have hr := h.hr
  have hg := h.hg
  have hz1 := h.hzLo
  have hz2 := h.hzHi
  unfold makeHintS1U64 condSubQSpec q qNat at *
  dsimp only
  have hSumInt : (bitsToInt64 r + z).toInt = (r.toNat : Int) + z.toInt := by
    rw [Int64.toInt_add, bitsToInt64_toInt_eq]
    simp only [show r.toNat < 2 ^ 63 by omega, ↓reduceIte]
    rcases hg with h1 | h2 <;> exact Int.bmod_eq_of_le (by omega) (by omega)
  have hbi : (bitsToInt64 (bitsToUInt64 (bitsToInt64 r + z))).toInt = (r.toNat : Int) + z.toInt :=
    hSumInt
  have hs :=
    ctWrapAdd_u64 (bitsToUInt64 (bitsToInt64 r + z)) 8380417 ((r.toNat : Int) + z.toInt)
      ⟨by
        have h8 : (8380417 : UInt64).toNat = 8380417 := rfl
        rcases hg with h1 | h2 <;> omega, by
        have h8 : (8380417 : UInt64).toNat = 8380417 := rfl
        rcases hg with h1 | h2 <;> omega, by decide, hbi, fun hlt => by
        have h8 : (8380417 : UInt64).toNat = 8380417 := rfl
        rcases hg with h1 | h2 <;> omega⟩
  have hcastQ : ((8380417 : Nat) : Int) = 8380417 := rfl
  rw [show (8380417 : UInt64).toNat = 8380417 from rfl, hcastQ] at hs
  rw [hs]
  rcases hg with h1 | h2 <;>
    ( by_cases hneg : (r.toNat : Int) + z.toInt < 0
      · simp only [hneg, ↓reduceIte]
        have hlt : ((r.toNat : Int) + z.toInt + 8380417).toNat < 8380417 := by omega
        simp only [hlt, ↓reduceIte]
        have hm :
          ((r.toNat : Int) + z.toInt + 8380417) % 8380417 = (r.toNat : Int) + z.toInt + 8380417 :=
          Int.emod_eq_of_lt (by omega) (by omega)
        rw [← Int.add_mul_emod_self_right _ (-1) 8380417] at hm
        rw [show ((r.toNat : Int) + z.toInt + 8380417) + (-1) * 8380417 = (r.toNat : Int) + z.toInt
            by omega] at hm
        exact
          ⟨by omega, by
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
        · next
            hge =>
            have hm :
              ((r.toNat : Int) + z.toInt - 8380417) % (8380417 : Int) =
                (r.toNat : Int) + z.toInt - 8380417 :=
              Int.emod_eq_of_lt (by omega) (by omega)
            rw [← Int.add_mul_emod_self_right _ 1 8380417, Int.one_mul,
              show ((r.toNat : Int) + z.toInt - 8380417) + 8380417 = (r.toNat : Int) + z.toInt by
                omega] at hm
            rw [hm]
            omega)

/-- Constant-time `UInt64` implementation of `UseHint` over a decomposed pair `d`. -/
private def useHintU64 (h gamma2 : UInt64) (d : SplitCoeff) : UInt64 :=
  let m : UInt64 := (44 : UInt64) - (gamma2 >>> 17) * 28
  let posBit := (bitsToUInt64 ((0 : Int64) - d.low)) >>> 63
  let next := d.high + 1
  let inc := next &&& ((0 : UInt64) - ((next - m) >>> 63))
  let prevRaw := d.high - 1
  let dec := prevRaw + (m &&& ((0 : UInt64) - (prevRaw >>> 63)))
  let posMask := (0 : UInt64) - posBit
  let step := (inc &&& posMask) ||| (dec &&& ~~~posMask)
  let hMask := (0 : UInt64) - h
  (step &&& hMask) ||| (d.high &&& ~~~hMask)

/-- Proof-only evidence bundling the preconditions of `useHint_u64`. -/
private structure UseHintU64Hyps (h gamma2 : UInt64) (d : SplitCoeff) : Prop where
  /-- Hint bit `h` is `0` or `1`. -/
  hh : h.toNat ≤ 1
  /-- `γ₂` is one of the two FIPS 204 values. -/
  hg : gamma2.toNat = 95232 ∨ gamma2.toNat = 261888
  /-- High bits lie below `m = (q - 1) / (2 * γ₂)`. -/
  hdH : d.high.toNat < (qNat - 1) / (2 * gamma2.toNat)
  /-- Low bits are at least `-γ₂`. -/
  hdLo : -(gamma2.toNat : Int) ≤ d.low.toInt
  /-- Low bits are at most `γ₂`. -/
  hdHi : d.low.toInt ≤ (gamma2.toNat : Int)

private theorem useHint_inc_u64 (hi m : UInt64) (hm : m.toNat = 44 ∨ m.toNat = 16)
    (hhi : hi.toNat < m.toNat) :
    ((hi + (1 : UInt64)) &&& ((0 : UInt64) - (hi + 1 - m) >>> 63)).toNat =
      (hi.toNat + 1) % m.toNat := by
  have hnext : (hi + 1).toNat = hi.toNat + 1 := by
    rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by rcases hm with h | h <;> omega)]
  have hincBit : ((hi + 1 - m) >>> 63).toNat = if hi.toNat + 1 < m.toNat then 1 else 0 := by
    rw [UInt64.toNat_shiftRight, UInt64.toNat_sub, hnext,
      show (63 : UInt64).toNat % 64 = 63 by decide, Nat.shiftRight_eq_div_pow]
    rcases hm with hm1 | hm1 <;>
      ( rw [hm1]
        split <;> (try rw [Nat.mod_eq_of_lt (by omega)]) <;> omega)
  rw [u64_and_mask _
      (by
        rw [hincBit]
        split <;> simp),
    hincBit, hnext]
  by_cases hlt : hi.toNat + 1 < m.toNat
  · simp [hlt, Nat.mod_eq_of_lt hlt]
  · have : hi.toNat + 1 = m.toNat := by omega
    simp [this]

private theorem useHint_dec_u64 (hi m : UInt64) (hm : m.toNat = 44 ∨ m.toNat = 16)
    (hhi : hi.toNat < m.toNat) :
    ((hi - (1 : UInt64)) + (m &&& ((0 : UInt64) - (hi - 1) >>> 63))).toNat =
      (hi.toNat + m.toNat - 1) % m.toNat := by
  have :=
    ctSubWrap_u64 hi 1 m
      ⟨by rcases hm with h | h <;> omega, by decide, by rcases hm with h | h <;> omega, by
        rw [show (1 : UInt64).toNat = 1 from rfl]
        rcases hm with h | h <;> omega⟩
  rw [this]
  simp only [show (1 : UInt64).toNat = 1 from rfl]
  split
  · have : hi.toNat = 0 := by omega
    rw [this, Nat.zero_add, Nat.mod_eq_of_lt (by rcases hm with h | h <;> omega)]
  · rw [show hi.toNat + m.toNat - 1 = (hi.toNat - 1) + 1 * m.toNat by omega,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]

private theorem useHint_u64 (h gamma2 : UInt64) (d : SplitCoeff) (hp : UseHintU64Hyps h gamma2 d) :
    (useHintU64 h gamma2 d).toNat =
        (if h.toNat == 1 then
          if 0 < d.low.toInt then (d.high.toNat + 1) % ((qNat - 1) / (2 * gamma2.toNat))
          else
            (d.high.toNat + (qNat - 1) / (2 * gamma2.toNat) - 1) % ((qNat - 1) / (2 * gamma2.toNat))
        else d.high.toNat) ∧
      (useHintU64 h gamma2 d).toNat < (qNat - 1) / (2 * gamma2.toNat) := by
  have hh := hp.hh
  have hg := hp.hg
  have hdH := hp.hdH
  have hdL1 := hp.hdLo
  have hdL2 := hp.hdHi
  unfold useHintU64 qNat at *
  dsimp only
  let m : UInt64 := (44 : UInt64) - (gamma2 >>> 17) * 28
  have hmVal : m.toNat = 8380416 / (2 * gamma2.toNat) := by
    rcases hg with h1 | h2
    · obtain rfl : gamma2 = 95232 := UInt64.toNat_inj.mp h1
      decide
    · obtain rfl : gamma2 = 261888 := UInt64.toNat_inj.mp h2
      decide
  have hmCases : m.toNat = 44 ∨ m.toNat = 16 := by
    rw [hmVal]
    rcases hg with h1 | h2 <;>
      (first
        | rw [h1]
        | rw [h2]) <;>
      decide
  have hdHLt : d.high.toNat < m.toNat := by
    rw [hmVal]
    exact hdH
  have hnegLow : ((0 : Int64) - d.low).toInt = -d.low.toInt := by
    rw [Int64.toInt_sub, show (0 : Int64).toInt = 0 from rfl, Int.zero_sub]
    rcases hg with h1 | h2 <;> exact Int.bmod_eq_of_le (by omega) (by omega)
  have hposBit :
    ((bitsToUInt64 ((0 : Int64) - d.low)) >>> 63).toNat = if 0 < d.low.toInt then 1 else 0 := by
    rw [UInt64.toNat_shiftRight, show (63 : UInt64).toNat % 64 = 63 by decide,
      Nat.shiftRight_eq_div_pow, bitsToUInt64_toNat_eq, hnegLow]
    rcases hg with h1 | h2 <;> split <;> split <;> omega
  have hstep :
    (((d.high + (1 : UInt64) &&& ((0 : UInt64) - (d.high + 1 - m) >>> 63)) &&&
            ((0 : UInt64) - (bitsToUInt64 ((0 : Int64) - d.low)) >>> 63)) |||
          (((d.high - (1 : UInt64)) + (m &&& ((0 : UInt64) - (d.high - 1) >>> 63))) &&&
            ~~~((0 : UInt64) - (bitsToUInt64 ((0 : Int64) - d.low)) >>> 63))).toNat =
      if 0 < d.low.toInt then (d.high.toNat + 1) % m.toNat
      else (d.high.toNat + m.toNat - 1) % m.toNat := by
    rw [u64_mux _ _ _
        (by
          rw [hposBit]
          split <;> simp),
      hposBit, useHint_inc_u64 d.high m hmCases hdHLt, useHint_dec_u64 d.high m hmCases hdHLt]
    by_cases hp : 0 < d.low.toInt <;> simp [hp]
  rw [u64_mux _ _ _ (by omega), hstep, hmVal]
  by_cases h1 : h.toNat = 1
  · simp only [h1, beq_self_eq_true, ↓reduceIte, true_and]
    split <;>
      exact
        Nat.mod_lt _
          (by
            rw [← hmVal]
            rcases hmCases with hm1 | hm1 <;> omega)
  · simp only [beq_false_of_ne h1, h1, ↓reduceIte]
    exact ⟨rfl, hdH⟩

section

variable {ℓ : Secrecy}

-- Constant-time FIPS 204 `Power2Round` returning `(r₁, r₀)`.
public mp def power2Round (r : Labeled ℓ UInt64) requires r < qNat ensures
  result.high.toNat = (power2RoundSpec r).high ∧ result.low.toInt = (power2RoundSpec r).low :
  Labeled ℓ SplitCoeff := do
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
public mp def decompose (r : Labeled ℓ UInt64) (gamma2 : UInt64) requires
  r < qNat ∧ (gamma2 = 95232 ∨ gamma2 = 261888) ensures
  result.high.toNat = (decomposeSpec r gamma2).high ∧
    result.low.toInt = (decomposeSpec r gamma2).low :
  Labeled ℓ SplitCoeff := do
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
  all_goals
    try (
        exfalso
        simp_all
        done)
  all_goals
    simp only [decompose.Pre, decompose.Post] at *
    have h := decompose_u64 _ _ ‹_ ∧ _›.1 ‹_ ∧ _›.2
    unfold decomposeHighU64 decomposeTwoGU64 decomposeTailLow at h
    first
    | ( simp only [‹(_ == 95232) = true›, ↓reduceIte] at h
        exact h)
    | ( have hne := Bool.eq_false_iff.mpr ‹¬(_ == (95232 : UInt64)) = true›
        simp only [hne, Bool.false_eq_true, ↓reduceIte] at h
        exact h)

-- Constant-time FIPS 204 `HighBits(r, γ₂)`.
public mp def highBits (r : Labeled ℓ UInt64) (gamma2 : UInt64) requires
  r < qNat ∧ (gamma2 = 95232 ∨ gamma2 = 261888) ensures
  result = highBitsSpec r gamma2 ∧ result < (qNat - 1) / (2 * gamma2) : Labeled ℓ UInt64 := do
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
    exact
      ⟨hpost.1, by
        rw [hpost.1]
        exact (decompose_correct _ _ hpre.1 hpre.2).1⟩
  all_goals
    exfalso
    simp_all

-- Constant-time FIPS 204 `LowBits(r, γ₂)`.
public mp def lowBits (r : Labeled ℓ UInt64) (gamma2 : UInt64) requires
  r < qNat ∧ (gamma2 = 95232 ∨ gamma2 = 261888) ensures
  result = lowBitsSpec r gamma2 ∧ -(gamma2 : Int) ≤ result ∧ result ≤ (gamma2 : Int) :
  Labeled ℓ Int64 := do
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
    exact
      ⟨hpost.2, by
        rw [hpost.2]
        exact hc.2.1, by
        rw [hpost.2]
        exact hc.2.2.1⟩
  all_goals
    exfalso
    simp_all

-- Constant-time FIPS 204 `MakeHint(z, r, γ₂)` returning `0` or `1` without secret branches.
public mp def makeHint (z : Labeled ℓ Int64) (r : Labeled ℓ UInt64) (gamma2 : UInt64) requires
  r < qNat ∧ (gamma2 = 95232 ∨ gamma2 = 261888) ∧ -(gamma2 : Int) ≤ z ∧ z ≤ (gamma2 : Int) ensures
  result = makeHintSpec z r gamma2 ∧ result ≤ 1 : Labeled ℓ UInt64 := do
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
    have hs1 := (makeHint_s1_u64 _ _ _ ⟨hpre.1, hpre.2.1, hpre.2.2.1, hpre.2.2.2⟩).1
    unfold makeHintS1U64 at hs1
    exact hs1
  case vc3 =>
    simp only [makeHint.Pre, highBits.Pre, ctCondSubQ.Post] at *
    have hpre : _ < 8380417 ∧ (_ = 95232 ∨ _ = 261888) ∧ -(_ : Int) ≤ _ ∧ _ ≤ _ := ‹_›
    have hrz : _ = condSubQSpec _ ∧ _ < 8380417 := ‹_›
    exact ⟨hrz.2, hpre.2.1⟩
  case vc4 =>
    simp only [makeHint.Pre, makeHint.Post, highBits.Post, ctCondSubQ.Post] at *
    have hpre : _ < 8380417 ∧ (_ = 95232 ∨ _ = 261888) ∧ -(_ : Int) ≤ _ ∧ _ ≤ _ := ‹_›
    have hs1 := (makeHint_s1_u64 _ _ _ ⟨hpre.1, hpre.2.1, hpre.2.2.1, hpre.2.2.2⟩).2
    unfold makeHintS1U64 bitsToInt64 bitsToUInt64 q at hs1
    have hbe : ∀ a b : UInt64, (a != b) = (a.toNat != b.toNat) := fun a b =>
      Bool.eq_iff_iff.mpr
        (by
          simp only [bne_iff_ne]
          exact ⟨fun h h1 => h (UInt64.toNat_inj.mp h1), fun h h1 => h (congrArg UInt64.toNat h1)⟩)
    rw [xorZeroTest_eq, hbe]
    unfold makeHintSpec
    dsimp only
    rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hpre.1)]
    have hmod : ∀ a b : Int, a.emod b = a % b := fun _ _ => rfl
    rw [hmod, ← hs1]
    have hcongr :
      ∀ a b c d : Nat,
        a = c →
          b = d →
          ((if (a != b) = true then 1 else 0) = if (c != d) = true then 1 else 0) ∧
            (if (a != b) = true then 1 else 0) ≤ 1 := by
      intro a b c d h1 h2
      subst h1 h2
      exact ⟨rfl, by split <;> decide⟩
    apply hcongr
    · exact (‹(_ = _) ∧ _› : (_ = _) ∧ _).1
    · have hv1 : _ = highBitsSpec _ _ ∧ _ := ‹_›
      have hrz : _ = condSubQSpec _ ∧ _ < 8380417 := ‹_›
      rw [hv1.1, hrz.1]
  all_goals
    exfalso
    simp_all

-- Constant-time FIPS 204 `UseHint(h, r, γ₂)` using algebraic modulo-`m` masking.
public mp def useHint (h r : Labeled ℓ UInt64) (gamma2 : UInt64) requires
  h ≤ 1 ∧ r < qNat ∧ (gamma2 = 95232 ∨ gamma2 = 261888) ensures
  result = useHintSpec h r gamma2 ∧ result < (qNat - 1) / (2 * gamma2) : Labeled ℓ UInt64 := do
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
    have hu :=
      useHint_u64 _ _ _
        ⟨hp.1, hp.2.2, by
          rw [hd.1]
          exact hc.1, by
          rw [hd.2]
          exact hc.2.1, by
          rw [hd.2]
          exact hc.2.2.1⟩
    unfold useHintU64 at hu
    unfold useHintSpec
    dsimp only
    rw [← hd.1, ← hd.2]
    exact hu
  all_goals
    exfalso
    simp_all

end

/-! ## Stage 3: Constant-time 256-point NTT, Inverse NTT, and polynomial operations -/

@[expose]
public def rNat : Nat :=
  2 ^ 32

@[expose]
public def inv256Nat : Nat :=
  8347681

@[expose]
public def invRNat : Nat :=
  8265825

/-- Bit-reversal on 8-bit indices `0..255` for FIPS 204 NTT twiddle ordering. -/
@[expose]
public def bitRev8 (n : Nat) : Nat :=
  ((n &&& 1) <<< 7) ||| ((n &&& 2) <<< 5) ||| ((n &&& 4) <<< 3) ||| ((n &&& 8) <<< 1) |||
    ((n &&& 16) >>> 1) |||
    ((n &&& 32) >>> 3) |||
    ((n &&& 64) >>> 5) |||
    ((n &&& 128) >>> 7)

/-- Fuel-bounded modular exponentiation for kernel-reducible twiddle generation. -/
@[expose]
public def modPowAux : Nat → Nat → Nat → Nat → Nat → Nat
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

private theorem modPowAux_eq :
    ∀ f b e m acc, e < 2 ^ f → 1 < m → acc < m → modPowAux f b e m acc = (acc * b ^ e) % m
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
        calc
          ((acc * b) % m * ((b * b) % m) ^ (e / 2)) % m =
              (((acc * b % m) % m) * (((b * b % m) ^ (e / 2)) % m)) % m :=
            by rw [Nat.mul_mod]
          _ = ((acc * b % m) * ((b ^ 2) ^ (e / 2) % m)) % m := by rw [Nat.mod_mod, hsq]
          _ = (acc * b * (b ^ 2) ^ (e / 2)) % m := by rw [← Nat.mul_mod]
          _ = (acc * (b ^ (2 * (e / 2)) * b)) % m := by
            rw [← Nat.pow_mul, Nat.mul_assoc, Nat.mul_comm b]
          _ = (acc * b ^ e) % m := by rw [← Nat.pow_succ, show (2 * (e / 2)).succ = e by omega]
      · simp only [hod, ↓reduceIte]
        have hev : e = 2 * (e / 2) := by omega
        calc
          (acc * ((b * b) % m) ^ (e / 2)) % m = ((acc % m) * (((b * b) % m) ^ (e / 2) % m)) % m :=
            by rw [Nat.mul_mod]
          _ = ((acc % m) * ((b ^ 2) ^ (e / 2) % m)) % m := by rw [hsq]
          _ = (acc * (b ^ 2) ^ (e / 2)) % m := by rw [← Nat.mul_mod]
          _ = (acc * b ^ e) % m := by rw [← Nat.pow_mul, ← hev]

/-- Standard-domain NTT twiddle factor `ζ^(bitRev8 k) mod q`. -/
@[expose]
public def zetaStd (k : Nat) : Nat :=
  modPowAux 9 nttZeta (bitRev8 k) qNat 1

/-- Montgomery-domain NTT twiddle factor `(ζ^(bitRev8 k) * 2^32) mod q`. -/
@[expose]
public def zetaMont (k : Nat) : Nat :=
  (zetaStd k * rNat) % qNat

/-- FIPS 204 precomputed Montgomery-domain twiddle factor table. -/
mp table zetasTab : Arr UInt64 256 := Arr.ofFn fun i => (zetaMont i).toUInt64

public theorem zetasTab_get (i : Nat) (hi : i < 256) : (zetasTab[i]'hi).toNat = zetaMont i := by
  rw [zetasTab.get i hi]
  have hm : zetaMont i < qNat := Nat.mod_lt _ (by decide)
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans hm (by decide))]

public theorem zetaStd_lt (k : Nat) : zetaStd k < qNat :=
  modPowAux_lt 9 _ _ qNat 1 (by decide) (by decide)

private theorem zeta_1753_256 : modPowAux 9 1753 256 qNat 1 = qNat - 1 := by decide

private theorem bitRev8_sum :
    ∀ s < 8, ∀ blk < 2 ^ s, bitRev8 (2 ^ s + blk) + bitRev8 (2 * 2 ^ s - 1 - blk) = 256 := by decide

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
    modPowAux_eq 9 _ _ qNat 1 hb (by decide) (by decide), Nat.one_mul, Nat.one_mul, Nat.mul_mod,
    Nat.mod_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.pow_add, bitRev8_sum s hs blk hblk]
  have h256 := modPowAux_eq 9 1753 256 qNat 1 (by decide) (by decide) (by decide)
  rw [Nat.one_mul, zeta_1753_256] at h256
  exact h256.symm

/-- Predicate asserting all 256 coefficients of a polynomial array are canonical modulo `q`. -/
@[expose]
public def PolyValid (a : Arr UInt64 256) : Prop :=
  ∀ j, (hj : j < 256) → (a[j]'hj).toNat < qNat

/-- View a 256-word polynomial array as a function `Nat → Nat`. -/
@[expose]
public def polyArrFn (a : Arr UInt64 256) (j : Nat) : Nat :=
  if h : j < 256 then (a[j]'h).toNat else 0

/-- Pure specification of layer `s ∈ [0, 7]` of FIPS 204 forward `NTT`. -/
@[expose]
public def nttLayerSpec (s : Nat) (p : Nat → Nat) (j : Nat) : Nat :=
  if (j / 2 ^ (7 - s)) % 2 = 0 then
    (p j + zetaStd (2 ^ s + j / (2 * 2 ^ (7 - s))) * p (j + 2 ^ (7 - s))) % qNat
  else (p (j - 2 ^ (7 - s)) + qNat - (zetaStd (2 ^ s + j / (2 * 2 ^ (7 - s))) * p j) % qNat) % qNat

/-- Pure specification of layer `s ∈ [0, 7]` (inverse order) of FIPS 204 `InvNTT`. -/
@[expose]
public def invNttLayerSpec (s : Nat) (p : Nat → Nat) (j : Nat) : Nat :=
  if (j / 2 ^ (7 - s)) % 2 = 0 then (p j + p (j + 2 ^ (7 - s))) % qNat
  else (zetaStd (2 * 2 ^ s - 1 - j / (2 * 2 ^ (7 - s))) * (p j + qNat - p (j - 2 ^ (7 - s)))) % qNat

@[expose]
public def nttFrom : Nat → (Nat → Nat) → (Nat → Nat)
  | 0, p => p
  | s + 1, p => nttLayerSpec s (nttFrom s p)

@[expose]
public def invNttPartial : Nat → (Nat → Nat) → (Nat → Nat)
  | 0, p => p
  | m + 1, p => invNttPartial m (invNttLayerSpec m p)

@[expose]
public def invNttLoops : Nat → (Nat → Nat) → (Nat → Nat)
  | 0, p => p
  | k + 1, p => invNttLayerSpec (7 - k) (invNttLoops k p)

/-- Pure specification of forward 256-point `NTT`. -/
@[expose]
public def nttSpec (p : Nat → Nat) : Nat → Nat :=
  nttFrom 8 p

/-- Pure specification of inverse 256-point `InvNTT` including scaling by `256⁻¹ mod q`. -/
@[expose]
public def invNttSpec (p : Nat → Nat) (j : Nat) : Nat :=
  (invNttLoops 8 p j * inv256Nat) % qNat

/-- Pure specification of schoolbook negacyclic polynomial multiplication in `Z_q[X]/(X^256 +
  1)`. -/
@[expose]
public def negacyclicMulSpec (f g : Nat → Nat) (k : Nat) : Nat :=
  let sumMod :=
    (List.range 256).foldl
      (fun (acc : Int) i =>
        if i ≤ k then (acc + (f i : Int) * (g (k - i) : Int)) % qNat
        else (acc - (f i : Int) * (g (256 + k - i) : Int)) % qNat)
      0
  (sumMod % qNat).toNat

/-- Pure infinity-norm bound check on centered canonical residues mod `q`. -/
@[expose]
public def polyNormOkSpec (p : Nat → Nat) (bound : Nat) : Prop :=
  ∀ j < 256, min (p j) (qNat - p j) < bound

private theorem nttLayer_lt (s : Nat) (p : Nat → Nat) (j : Nat) : nttLayerSpec s p j < qNat := by
  unfold nttLayerSpec
  split <;> exact Nat.mod_lt _ (by decide)

private theorem invNttLayer_lt (s : Nat) (p : Nat → Nat) (j : Nat) :
    invNttLayerSpec s p j < qNat := by
  unfold invNttLayerSpec
  split <;> exact Nat.mod_lt _ (by decide)

private theorem nttFrom_lt : ∀ s p j, (∀ i < 256, p i < qNat) → j < 256 → nttFrom s p j < qNat
  | 0, _, _, hp, hj => hp _ hj
  | s + 1, _, j, _, _ => nttLayer_lt s _ j

/-- Proof bundle for an even butterfly partner index `j + 2 ^ (7 - s)`. -/
private structure EvenPartner (s j : Nat) : Prop where
  /-- Partner index stays below `256`. -/
  hlt : j + 2 ^ (7 - s) < 256
  /-- Partner index lies in the odd half of its butterfly block. -/
  hdiv1 : ((j + 2 ^ (7 - s)) / 2 ^ (7 - s)) % 2 = 1
  /-- Partner index shares the same butterfly block index. -/
  hblk1 : (j + 2 ^ (7 - s)) / (2 * 2 ^ (7 - s)) = j / (2 * 2 ^ (7 - s))
  /-- Subtracting the stride recovers `j`. -/
  hsub1 : (j + 2 ^ (7 - s)) - 2 ^ (7 - s) = j

/-- Proof bundle for an odd butterfly partner index `j - 2 ^ (7 - s)`. -/
private structure OddPartner (s j : Nat) : Prop where
  /-- Partner index stays below `256`. -/
  hlt : j - 2 ^ (7 - s) < 256
  /-- Stride does not exceed `j`. -/
  hge : 2 ^ (7 - s) ≤ j
  /-- Partner index lies in the even half of its butterfly block. -/
  hdiv0 : ((j - 2 ^ (7 - s)) / 2 ^ (7 - s)) % 2 = 0
  /-- Partner index shares the same butterfly block index. -/
  hblk0 : (j - 2 ^ (7 - s)) / (2 * 2 ^ (7 - s)) = j / (2 * 2 ^ (7 - s))
  /-- Adding the stride recovers `j`. -/
  hadd0 : (j - 2 ^ (7 - s)) + 2 ^ (7 - s) = j

private theorem even_partner_facts (s j : Nat) (hs : s < 8) (hj : j < 256)
    (hev : (j / 2 ^ (7 - s)) % 2 = 0) : EvenPartner s j := by
  have hhPos : 0 < 2 ^ (7 - s) := Nat.pow_pos (by decide)
  have h256 : 2 ^ s * (2 * 2 ^ (7 - s)) = 256 := by
    calc
      2 ^ s * (2 * 2 ^ (7 - s)) = 2 ^ s * (2 ^ 1 * 2 ^ (7 - s)) := by simp
      _ = 2 ^ (s + (1 + (7 - s))) := by rw [← Nat.pow_add, ← Nat.pow_add]
      _ = 2 ^ 8 := by rw [show s + (1 + (7 - s)) = 8 by omega]
      _ = 256 := by decide
  have hjLt : j < (2 * 2 ^ (7 - s)) * 2 ^ s := by
    rw [Nat.mul_comm, h256]
    exact hj
  have hq2 : j / (2 * 2 ^ (7 - s)) = (j / 2 ^ (7 - s)) / 2 := by
    rw [Nat.mul_comm, ← Nat.div_div_eq_div_mul]
  have hrem : j % (2 * 2 ^ (7 - s)) < 2 ^ (7 - s) := by
    have hdiv2 : 2 * (j / (2 * 2 ^ (7 - s))) = j / 2 ^ (7 - s) := by omega
    have h1 := Nat.div_add_mod j (2 * 2 ^ (7 - s))
    have h2 := Nat.div_add_mod j (2 ^ (7 - s))
    have h3 : 2 * 2 ^ (7 - s) * (j / (2 * 2 ^ (7 - s))) = 2 ^ (7 - s) * (j / 2 ^ (7 - s)) := by
      calc
        2 * 2 ^ (7 - s) * (j / (2 * 2 ^ (7 - s))) = 2 ^ (7 - s) * (2 * (j / (2 * 2 ^ (7 - s)))) :=
          by ac_rfl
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
      calc
        2 * 2 ^ (7 - s) * (2 ^ s - 1) + 2 * 2 ^ (7 - s) = 2 * 2 ^ (7 - s) * (2 ^ s - 1 + 1) := by
          rw [Nat.mul_add, Nat.mul_one]
        _ = 256 := by rw [Nat.sub_add_cancel (Nat.pow_pos (by decide)), Nat.mul_comm, h256]
    have hjEq := Nat.div_add_mod j (2 * 2 ^ (7 - s))
    omega
  exact ⟨hlt, by omega, hsum, by omega⟩

private theorem odd_partner_facts (s j : Nat) (hj : j < 256) (hod : (j / 2 ^ (7 - s)) % 2 = 1) :
    OddPartner s j := by
  have hhPos : 0 < 2 ^ (7 - s) := Nat.pow_pos (by decide)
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
      have hstep :
        (j / 2 ^ (7 - s) - 1) * 2 ^ (7 - s) + 2 ^ (7 - s) = (j / 2 ^ (7 - s)) * 2 ^ (7 - s) := by
        calc
          (j / 2 ^ (7 - s) - 1) * 2 ^ (7 - s) + 2 ^ (7 - s) =
              (j / 2 ^ (7 - s) - 1) * 2 ^ (7 - s) + 1 * 2 ^ (7 - s) :=
            by rw [Nat.one_mul]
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
  exact
    ⟨by omega, hge, by
      rw [hdiv]
      omega, hsum, by omega⟩

private theorem partner_idx_facts (s j : Nat) (hs : s < 8) (hj : j < 256) :
    (j / (2 * 2 ^ (7 - s)) < 2 ^ s) ∧
      ((j / 2 ^ (7 - s)) % 2 = 0 → EvenPartner s j) ∧
      ((j / 2 ^ (7 - s)) % 2 = 1 → OddPartner s j) := by
  have h256 : 2 ^ s * (2 * 2 ^ (7 - s)) = 256 := by
    calc
      2 ^ s * (2 * 2 ^ (7 - s)) = 2 ^ s * (2 ^ 1 * 2 ^ (7 - s)) := by simp
      _ = 2 ^ (s + (1 + (7 - s))) := by rw [← Nat.pow_add, ← Nat.pow_add]
      _ = 2 ^ 8 := by rw [show s + (1 + (7 - s)) = 8 by omega]
      _ = 256 := by decide
  have hjLt : j < (2 * 2 ^ (7 - s)) * 2 ^ s := by
    rw [Nat.mul_comm, h256]
    exact hj
  exact ⟨Nat.div_lt_of_lt_mul hjLt, even_partner_facts s j hs hj, odd_partner_facts s j hj⟩

private theorem nat_mod_eq_of_int (a b : Nat) (h : (a : Int) % qNat = (b : Int) % qNat) :
    a % qNat = b % qNat :=
  Int.ofNat.inj
    (by
      change Int.ofNat (a % qNat) = Int.ofNat (b % qNat)
      rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, Int.natCast_emod, Int.natCast_emod]
      exact h)

private theorem int_add_q (a n : Int) : (a + n) % n = a % n := by
  rw [Int.add_emod, Int.emod_self, Int.add_zero, Int.emod_emod]

private theorem int_add_q_sub (a b n : Int) : (a + n - b) % n = (a - b) % n := by
  rw [show a + n - b = (a - b) + n from by omega, int_add_q]

private theorem invNttLayer_nttLayer_even {p : Nat → Nat} (s j : Nat)
    (hev : (j / 2 ^ (7 - s)) % 2 = 0) (he : EvenPartner s j) :
    invNttLayerSpec s (nttLayerSpec s p) j = (2 * p j) % qNat := by
  unfold invNttLayerSpec nttLayerSpec
  simp only [hev, ↓reduceIte, he.hdiv1, he.hblk1, he.hsub1, show ¬(1 = 0) from by decide]
  apply nat_mod_eq_of_int
  have hsubLe : zetaStd (2 ^ s + j / (2 * 2 ^ (7 - s))) * p (j + 2 ^ (7 - s)) % qNat ≤ p j + qNat :=
    Nat.le_trans (Nat.le_of_lt (Nat.mod_lt _ (by decide))) (Nat.le_add_left _ _)
  have hrhs :
    (↑(p j + qNat - zetaStd (2 ^ s + j / (2 * 2 ^ (7 - s))) * p (j + 2 ^ (7 - s)) % qNat) : Int) %
        qNat =
      (↑(p j) - ↑(zetaStd (2 ^ s + j / (2 * 2 ^ (7 - s)))) * ↑(p (j + 2 ^ (7 - s)))) % qNat := by
    rw [Int.natCast_sub hsubLe, Int.natCast_add, Int.natCast_emod, Int.natCast_mul, int_add_q_sub,
      Int.sub_emod, Int.emod_emod, ← Int.sub_emod]
  rw [Int.natCast_add, Int.add_emod, Int.natCast_emod, Int.emod_emod, Int.natCast_emod,
    Int.emod_emod, Int.natCast_add, Int.natCast_mul, hrhs, ← Int.add_emod, Int.natCast_mul]
  congr 1
  omega

private theorem zeta_pair_int_mod (s blk : Nat) (hs : s < 8) (hblk : blk < 2 ^ s) :
    ((zetaStd (2 * 2 ^ s - 1 - blk) : Int) * (zetaStd (2 ^ s + blk) : Int)) % qNat =
      (-1 : Int) % qNat := by
  have hpair := zeta_pair_ok s hs blk hblk
  have heq :
    ((zetaStd (2 * 2 ^ s - 1 - blk) : Int) * (zetaStd (2 ^ s + blk) : Int)) % qNat =
      ((zetaStd (2 ^ s + blk) * zetaStd (2 * 2 ^ s - 1 - blk) % qNat : Nat) : Int) := by
    rw [Int.mul_comm, ← Int.natCast_mul, Int.natCast_emod]
  rw [heq, hpair, show ((qNat - 1 : Nat) : Int) = (qNat : Int) - 1 from by decide,
    show (-1 : Int) % qNat = (-1 + qNat) % qNat from by rw [int_add_q],
    show (-1 : Int) + qNat = qNat - 1 from by omega, Int.emod_eq_of_lt (by decide) (by decide)]

private theorem invNttLayer_odd_diff (a z b : Nat) :
    ((↑((a + qNat - z * b % qNat) % qNat + qNat) - ↑((a + z * b) % qNat)) : Int) % (qNat : Int) =
      (-(↑z * ((2 : Int) * ↑b))) % (qNat : Int) := by
  have htLe : z * b % qNat ≤ a + qNat :=
    Nat.le_trans (Nat.le_of_lt (Nat.mod_lt _ (by decide))) (Nat.le_add_left _ _)
  have ht1 :
    (↑((a + qNat - z * b % qNat) % qNat + qNat) : Int) % (qNat : Int) =
      (↑a - ↑z * ↑b) % (qNat : Int) := by
    rw [Int.natCast_add, int_add_q, Int.natCast_emod, Int.emod_emod, Int.natCast_sub htLe,
      Int.natCast_add, Int.natCast_emod, Int.natCast_mul, int_add_q_sub, Int.sub_emod,
      Int.emod_emod, ← Int.sub_emod]
  rw [Int.sub_emod, ht1, Int.natCast_emod, Int.emod_emod, Int.natCast_add, Int.natCast_mul, ←
    Int.sub_emod]
  congr 1
  rw [Int.mul_left_comm _ (2 : Int)]
  omega

private theorem invNttLayer_nttLayer_odd {p : Nat → Nat} {s j : Nat} (hs : s < 8)
    (hblk : j / (2 * 2 ^ (7 - s)) < 2 ^ s) (hev : (j / 2 ^ (7 - s)) % 2 ≠ 0) (ho : OddPartner s j) :
    invNttLayerSpec s (nttLayerSpec s p) j = (2 * p j) % qNat := by
  unfold invNttLayerSpec nttLayerSpec
  simp only [hev, ↓reduceIte, ho.hdiv0, ho.hblk0, ho.hadd0]
  apply nat_mod_eq_of_int
  have huLe :
    (p (j - 2 ^ (7 - s)) + zetaStd (2 ^ s + j / (2 * 2 ^ (7 - s))) * p j) % qNat ≤
      (p (j - 2 ^ (7 - s)) + qNat - zetaStd (2 ^ s + j / (2 * 2 ^ (7 - s))) * p j % qNat) % qNat +
        qNat :=
    Nat.le_trans (Nat.le_of_lt (Nat.mod_lt _ (by decide))) (Nat.le_add_left _ _)
  have hpairInt := zeta_pair_int_mod s (j / (2 * 2 ^ (7 - s))) hs hblk
  have hdiff :=
    invNttLayer_odd_diff (p (j - 2 ^ (7 - s))) (zetaStd (2 ^ s + j / (2 * 2 ^ (7 - s)))) (p j)
  rw [Int.natCast_mul, Int.natCast_sub huLe, Int.mul_emod, hdiff, ← Int.mul_emod,
    show
      (↑(zetaStd (2 * 2 ^ s - 1 - j / (2 * 2 ^ (7 - s)))) : Int) *
          (-(↑(zetaStd (2 ^ s + j / (2 * 2 ^ (7 - s)))) * ((2 : Int) * ↑(p j)))) =
        (↑(zetaStd (2 * 2 ^ s - 1 - j / (2 * 2 ^ (7 - s)))) *
            ↑(zetaStd (2 ^ s + j / (2 * 2 ^ (7 - s))))) *
          (-(2 * ↑(p j)))
      by rw [Int.mul_neg, Int.mul_neg, Int.mul_assoc],
    Int.mul_emod, hpairInt, ← Int.mul_emod, Int.natCast_mul]
  congr 1
  omega

private theorem invNttLayer_nttLayer {p : Nat → Nat} (s j : Nat) (hs : s < 8) (hj : j < 256) :
    invNttLayerSpec s (nttLayerSpec s p) j = (2 * p j) % qNat := by
  have pf := partner_idx_facts s j hs hj
  by_cases hev : (j / 2 ^ (7 - s)) % 2 = 0
  · exact invNttLayer_nttLayer_even s j hev (pf.2.1 hev)
  · exact invNttLayer_nttLayer_odd hs pf.1 hev (pf.2.2 (by omega))

private theorem nttLayer_congr {p p' : Nat → Nat} (s j : Nat) (hs : s < 8) (hj : j < 256)
    (h : ∀ i < 256, p i = p' i) : nttLayerSpec s p j = nttLayerSpec s p' j := by
  have pf := partner_idx_facts s j hs hj
  unfold nttLayerSpec
  by_cases hev : (j / 2 ^ (7 - s)) % 2 = 0
  · simp only [hev, ↓reduceIte, h j hj, h _ (pf.2.1 hev).hlt]
  · simp only [hev, ↓reduceIte, h j hj, h _ (pf.2.2 (by omega)).hlt]

private theorem invNttLayer_congr {p p' : Nat → Nat} (s j : Nat) (hs : s < 8) (hj : j < 256)
    (h : ∀ i < 256, p i = p' i) : invNttLayerSpec s p j = invNttLayerSpec s p' j := by
  have pf := partner_idx_facts s j hs hj
  unfold invNttLayerSpec
  by_cases hev : (j / 2 ^ (7 - s)) % 2 = 0
  · simp only [hev, ↓reduceIte, h j hj, h _ (pf.2.1 hev).hlt]
  · simp only [hev, ↓reduceIte, h j hj, h _ (pf.2.2 (by omega)).hlt]

private theorem invNttPartial_congr :
    ∀ m,
      m ≤ 8 →
        ∀ p p', (∀ i < 256, p i = p' i) → ∀ j < 256, invNttPartial m p j = invNttPartial m p' j
  | 0, _, _, _, h, j, hj => h j hj
  | m + 1, _, p, p', h, j, hj =>
    invNttPartial_congr m (by omega) _ _ (fun i hi => invNttLayer_congr m i (by omega) hi h) j hj

private theorem invNttLayer_scale {p : Nat → Nat} (s c j : Nat) (hs : s < 8) (hj : j < 256)
    (hp : ∀ i < 256, p i < qNat) :
    invNttLayerSpec s (fun i => (c * p i) % qNat) j = (c * invNttLayerSpec s p j) % qNat := by
  have pf := partner_idx_facts s j hs hj
  unfold invNttLayerSpec
  by_cases hev : (j / 2 ^ (7 - s)) % 2 = 0
  · simp only [hev, ↓reduceIte]
    apply nat_mod_eq_of_int
    simp only [Int.natCast_add, Int.natCast_emod, Int.natCast_mul]
    rw [Int.add_emod, Int.emod_emod, Int.emod_emod _ ↑qNat, ← Int.add_emod, Int.mul_emod,
      Int.emod_emod _ ↑qNat, ← Int.mul_emod, ← Int.mul_add]
  · have hjLt := (pf.2.2 (by omega)).hlt
    simp only [hev, ↓reduceIte]
    apply nat_mod_eq_of_int
    have h1 : (c * p (j - 2 ^ (7 - s))) % qNat ≤ (c * p j) % qNat + qNat :=
      Nat.le_trans (Nat.le_of_lt (Nat.mod_lt _ (by decide))) (Nat.le_add_left _ _)
    have h2 : p (j - 2 ^ (7 - s)) ≤ p j + qNat :=
      Nat.le_trans (Nat.le_of_lt (hp _ hjLt)) (Nat.le_add_left _ _)
    have hL :
      (↑(zetaStd (2 * 2 ^ s - 1 - j / (2 * 2 ^ (7 - s))) *
                (c * p j % qNat + qNat - c * p (j - 2 ^ (7 - s)) % qNat)) :
            Int) %
          ↑qNat =
        (↑(zetaStd (2 * 2 ^ s - 1 - j / (2 * 2 ^ (7 - s)))) *
            (↑c * (↑(p j) - ↑(p (j - 2 ^ (7 - s)))))) %
          ↑qNat := by
      rw [Int.natCast_mul, Int.mul_emod, Int.natCast_sub h1, Int.natCast_add, Int.natCast_emod,
        Int.natCast_emod, int_add_q_sub, Int.sub_emod, Int.emod_emod, Int.emod_emod _ ↑qNat, ←
        Int.sub_emod, Int.natCast_mul, Int.natCast_mul, ← Int.mul_sub, ← Int.mul_emod]
    have hR :
      (↑(c *
                (zetaStd (2 * 2 ^ s - 1 - j / (2 * 2 ^ (7 - s))) *
                    (p j + qNat - p (j - 2 ^ (7 - s))) %
                  qNat)) :
            Int) %
          ↑qNat =
        (↑c *
            (↑(zetaStd (2 * 2 ^ s - 1 - j / (2 * 2 ^ (7 - s)))) *
              (↑(p j) - ↑(p (j - 2 ^ (7 - s)))))) %
          ↑qNat := by
      have hIn :
        (↑(zetaStd (2 * 2 ^ s - 1 - j / (2 * 2 ^ (7 - s))) * (p j + qNat - p (j - 2 ^ (7 - s)))) :
              Int) %
            ↑qNat =
          (↑(zetaStd (2 * 2 ^ s - 1 - j / (2 * 2 ^ (7 - s)))) * (↑(p j) - ↑(p (j - 2 ^ (7 - s))))) %
            ↑qNat := by
        rw [Int.natCast_mul, Int.mul_emod, Int.natCast_sub h2, Int.natCast_add, int_add_q_sub, ←
          Int.mul_emod]
      rw [Int.natCast_mul, Int.mul_emod, Int.natCast_emod, Int.emod_emod, hIn, ← Int.mul_emod]
    rw [hL, hR]
    congr 1
    ac_rfl

private theorem invNttPartial_scale :
    ∀ m,
      m ≤ 8 →
        ∀ c p,
          (∀ j < 256, p j < qNat) →
            ∀ j < 256,
              invNttPartial m (fun i => (c * p i) % qNat) j = (c * invNttPartial m p j) % qNat
  | 0, _, c, p, _, j, _ => by simp [invNttPartial]
  | m + 1, _, c, p, hp, j, hj => by
    unfold invNttPartial
    have hlayer :
      ∀ i < 256,
        invNttLayerSpec m (fun k => (c * p k) % qNat) i = (c * invNttLayerSpec m p i) % qNat :=
      fun i hi => invNttLayer_scale m c i (by omega) hi hp
    rw [invNttPartial_congr m (by omega) _ _ hlayer j hj,
      invNttPartial_scale m (by omega) c _ (fun i _ => invNttLayer_lt m p i) j hj]

private theorem invNttPartial_nttFrom :
    ∀ m,
      m ≤ 8 →
        ∀ p,
          (∀ j < 256, p j < qNat) →
            ∀ j < 256, invNttPartial m (nttFrom m p) j = (2 ^ m * p j) % qNat
  | 0, _, p, hp, j, hj => by simp [invNttPartial, nttFrom, Nat.mod_eq_of_lt (hp j hj)]
  | m + 1, _, p, hp, j, hj => by
    unfold invNttPartial nttFrom
    have hinv :
      ∀ i < 256, invNttLayerSpec m (nttLayerSpec m (nttFrom m p)) i = (2 * nttFrom m p i) % qNat :=
      fun i hi => invNttLayer_nttLayer m i (by omega) hi
    rw [invNttPartial_congr m (by omega) _ _ hinv j hj,
      invNttPartial_scale m (by omega) 2 _ (fun i hi => nttFrom_lt m p i hp hi) j hj,
      invNttPartial_nttFrom m (by omega) p hp j hj, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ←
      Nat.mul_assoc, show 2 * 2 ^ m = 2 ^ (m + 1) by rw [Nat.pow_succ, Nat.mul_comm]]

private theorem invNttPartial_eq_loops :
    ∀ m k, m + k = 8 → ∀ p j, invNttPartial m (invNttLoops k p) j = invNttLoops 8 p j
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
public theorem invNttSpec_nttSpec (p : Nat → Nat) (hp : ∀ j < 256, p j < qNat) (j : Nat)
    (hj : j < 256) : invNttSpec (nttSpec p) j = p j := by
  unfold invNttSpec nttSpec
  have hloop : invNttLoops 8 (nttFrom 8 p) j = invNttPartial 8 (invNttLoops 0 (nttFrom 8 p)) j :=
    (invNttPartial_eq_loops 8 0 (by omega) (nttFrom 8 p) j).symm
  rw [hloop]
  dsimp only [invNttLoops]
  rw [invNttPartial_nttFrom 8 (Nat.le_refl 8) p hp j hj, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod,
    Nat.mul_comm _ inv256Nat, ← Nat.mul_assoc, show inv256Nat * 2 ^ 8 = (256 * inv256Nat) by decide]
  rw [Nat.mul_mod, show (256 * inv256Nat) % qNat = 1 by decide, Nat.one_mul, Nat.mod_mod,
    Nat.mod_eq_of_lt (hp j hj)]

private theorem mont_cancel (r x : Nat) (hr : r < qNat)
    (hm : (r * 2 ^ 32) % qNat = (x * 2 ^ 32) % qNat) : r = x % qNat := by
  have h1 : (r * (2 ^ 32 * invRNat)) % qNat = (x * (2 ^ 32 * invRNat)) % qNat := by
    rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_mod (r * 2 ^ 32), Nat.mul_mod (x * 2 ^ 32), hm]
  rw [Nat.mul_mod r, Nat.mul_mod x, show (2 ^ 32 * invRNat) % qNat = 1 by decide, Nat.mul_one,
    Nat.mul_one] at h1
  simpa [Nat.mod_eq_of_lt hr] using h1

private theorem montMul_std_eq (r a c cMont : Nat) (hr : r < qNat)
    (hc : cMont = (c * 2 ^ 32) % qNat) (hm : (r * 2 ^ 32) % qNat = (a * cMont) % qNat) :
    r = (a * c) % qNat := by
  apply mont_cancel r (a * c) hr
  rw [hm, hc, Nat.mul_assoc, Nat.mul_mod a, Nat.mod_mod, ← Nat.mul_mod]

private theorem montMul_r2_eq (r m a b : Nat) (hr : r < qNat)
    (hm1 : (m * 2 ^ 32) % qNat = (a * b) % qNat)
    (hm2 : (r * 2 ^ 32) % qNat = (m * r2ModQ.toNat) % qNat) : r = (a * b) % qNat := by
  apply mont_cancel r (a * b) hr
  rw [hm2, show r2ModQ.toNat = (2 ^ 32 * 2 ^ 32) % qNat by decide, Nat.mul_mod m, Nat.mod_mod, ←
    Nat.mul_mod, ← Nat.mul_assoc, Nat.mul_mod (m * 2 ^ 32), hm1, ← Nat.mul_mod]

@[expose]
public def kOf (half j : Nat) : Nat :=
  (j / (2 * half)) * half + j % half

@[expose]
public def LayerInv (step : Nat → (Nat → Nat) → Nat → Nat) (a a' : Arr UInt64 256)
    (shift halfLen k : Nat) : Prop :=
  (∀ j,
      (hj : j < 256) →
        (a'[j]'hj).toNat =
          if kOf halfLen j < k then step (7 - shift) (polyArrFn a) j else (a[j]'hj).toNat) ∧
    PolyValid a'

public abbrev NttLayerInv :=
  LayerInv nttLayerSpec

public abbrev InvNttLayerInv :=
  LayerInv invNttLayerSpec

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

/-- Proof bundle of index bounds, parity, and uniqueness for one NTT butterfly step. -/
private structure LayerIdx (shift blocks halfLen k : Nat) where
  /-- Half-block stride is strictly positive. -/
  hhPos : 0 < halfLen
  /-- Full butterfly block stride fits in `usize`. -/
  h2h : 2 * halfLen < sizeMax
  /-- Block base offset fits in `usize`. -/
  hb2h : (k / halfLen) * (2 * halfLen) < sizeMax
  /-- Even butterfly element index is below `256`. -/
  hi0 : (k / halfLen) * (2 * halfLen) + k % halfLen < 256
  /-- Odd butterfly element index is below `256`. -/
  hi1 : (k / halfLen) * (2 * halfLen) + k % halfLen + halfLen < 256
  /-- Even index is strictly less than odd index. -/
  hlt :
    (k / halfLen) * (2 * halfLen) + k % halfLen <
      (k / halfLen) * (2 * halfLen) + k % halfLen + halfLen
  /-- Forward twiddle lookup index is below `256`. -/
  hFwdZ : blocks + k / halfLen < 256
  /-- Inverse twiddle lookup index is below `256`. -/
  hInvZ : 2 * blocks - 1 - k / halfLen < 256
  /-- Inverse twiddle subtraction does not underflow. -/
  hInvPos : 1 ≤ 2 * blocks - k / halfLen
  /-- Block index is strictly below `blocks`. -/
  hblkLt : k / halfLen < blocks
  /-- Butterfly step index of the even element equals `k`. -/
  hk0 : kOf halfLen ((k / halfLen) * (2 * halfLen) + k % halfLen) = k
  /-- Butterfly step index of the odd element equals `k`. -/
  hk1 : kOf halfLen ((k / halfLen) * (2 * halfLen) + k % halfLen + halfLen) = k
  /-- Even element lies in the even half of its block. -/
  heven0 : (((k / halfLen) * (2 * halfLen) + k % halfLen) / halfLen) % 2 = 0
  /-- Block quotient of the even element equals `k / halfLen`. -/
  hblk0 : ((k / halfLen) * (2 * halfLen) + k % halfLen) / (2 * halfLen) = k / halfLen
  /-- Odd element lies in the odd half of its block. -/
  hodd1 : (((k / halfLen) * (2 * halfLen) + k % halfLen + halfLen) / halfLen) % 2 = 1
  /-- Block quotient of the odd element equals `k / halfLen`. -/
  hblk1 : ((k / halfLen) * (2 * halfLen) + k % halfLen + halfLen) / (2 * halfLen) = k / halfLen
  /-- Subtracting the stride from the odd index recovers the even index. -/
  hsub1 :
    (k / halfLen) * (2 * halfLen) + k % halfLen + halfLen - halfLen =
      (k / halfLen) * (2 * halfLen) + k % halfLen
  /-- Only the two butterfly indices map to step `k` under `kOf`. -/
  huniq :
    ∀ j < 256,
      kOf halfLen j = k →
        j = (k / halfLen) * (2 * halfLen) + k % halfLen ∨
          j = (k / halfLen) * (2 * halfLen) + k % halfLen + halfLen
  /-- Factorization witness `b * (2 * halfLen) = 256`. -/
  hex : ∃ b, 1 ≤ b ∧ b * (2 * halfLen) = 256

/-- Proof bundle of NTT layer parameter constraints for `mkLayerIdx`. -/
private structure LayerSpec (shift blocks halfLen k : Nat) : Prop where
  /-- Layer shift is at most `7`. -/
  hs : shift ≤ 7
  /-- Half-block stride equals `2 ^ shift`. -/
  hh : halfLen = 2 ^ shift
  /-- Block count equals `2 ^ (7 - shift)`. -/
  hb : blocks = 2 ^ (7 - shift)
  /-- Butterfly step index is below `128`. -/
  hk : k < 128

private theorem mkLayerIdx_kOf_parity (shift k : Nat) :
    let h := 2 ^ shift
    kOf h (k / h * (2 * h) + k % h) = k ∧
      kOf h (k / h * (2 * h) + k % h + h) = k ∧
      (k / h * (2 * h) + k % h) / h % 2 = 0 ∧
      (k / h * (2 * h) + k % h) / (2 * h) = k / h ∧
      (k / h * (2 * h) + k % h + h) / h % 2 = 1 ∧
      (k / h * (2 * h) + k % h + h) / (2 * h) = k / h := by
  have hhPos : 0 < 2 ^ shift := Nat.pow_pos (by decide)
  have hoffLt : k % 2 ^ shift < 2 ^ shift := Nat.mod_lt _ hhPos
  have hblk0 :
    (k / 2 ^ shift * (2 * 2 ^ shift) + k % 2 ^ shift) / (2 * 2 ^ shift) = k / 2 ^ shift := by
    rw [Nat.mul_comm (k / _), Nat.mul_add_div (by omega : 0 < 2 * 2 ^ shift),
      Nat.div_eq_of_lt (by omega : k % 2 ^ shift < 2 * 2 ^ shift), Nat.add_zero]
  have hblk1 :
    (k / 2 ^ shift * (2 * 2 ^ shift) + k % 2 ^ shift + 2 ^ shift) / (2 * 2 ^ shift) =
      k / 2 ^ shift := by
    rw [show
        (k / 2 ^ shift) * (2 * 2 ^ shift) + k % 2 ^ shift + 2 ^ shift =
          (2 * 2 ^ shift) * (k / 2 ^ shift) + (k % 2 ^ shift + 2 ^ shift)
        by ac_rfl,
      Nat.mul_add_div (by omega : 0 < 2 * 2 ^ shift),
      Nat.div_eq_of_lt (by omega : k % 2 ^ shift + 2 ^ shift < 2 * 2 ^ shift), Nat.add_zero]
  have hev_rew :
    (k / 2 ^ shift) * (2 * 2 ^ shift) + k % 2 ^ shift =
      k % 2 ^ shift + (2 * (k / 2 ^ shift)) * 2 ^ shift := by
    ac_rfl
  have hodd_rew :
    (k / 2 ^ shift) * (2 * 2 ^ shift) + k % 2 ^ shift + 2 ^ shift =
      k % 2 ^ shift + (2 * (k / 2 ^ shift) + 1) * 2 ^ shift := by
    rw [Nat.add_mul, Nat.one_mul]
    ac_rfl
  refine ⟨?_, ?_, ?_, hblk0, ?_, hblk1⟩
  · unfold kOf
    rw [hblk0, hev_rew, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hoffLt,
      Nat.mul_comm _ (2 ^ shift), Nat.div_add_mod]
  · unfold kOf
    rw [hblk1, hodd_rew, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hoffLt,
      Nat.mul_comm _ (2 ^ shift), Nat.div_add_mod]
  · rw [hev_rew, Nat.add_mul_div_right _ _ hhPos, Nat.div_eq_of_lt hoffLt, Nat.zero_add,
      Nat.mul_mod_right]
  · rw [hodd_rew, Nat.add_mul_div_right _ _ hhPos, Nat.div_eq_of_lt hoffLt, Nat.zero_add]
    omega

private theorem mkLayerIdx_uniq (shift k j : Nat) (hjk : kOf (2 ^ shift) j = k) :
    j = k / 2 ^ shift * (2 * 2 ^ shift) + k % 2 ^ shift ∨
      j = k / 2 ^ shift * (2 * 2 ^ shift) + k % 2 ^ shift + 2 ^ shift := by
  have hhPos : 0 < 2 ^ shift := Nat.pow_pos (by decide)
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
    Nat.div_lt_of_lt_mul
      (by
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

private theorem mkLayerIdx {shift blocks halfLen : Nat} (k : Nat)
    (hp : LayerSpec shift blocks halfLen k) : LayerIdx shift blocks halfLen k := by
  have hs := hp.hs
  have hk := hp.hk
  rw [hp.hh, hp.hb]
  have hhPos : 0 < 2 ^ shift := Nat.pow_pos (by decide)
  have hbPos : 0 < 2 ^ (7 - shift) := Nat.pow_pos (by decide)
  have hmul : 2 ^ shift * 2 ^ (7 - shift) = 128 := by
    rw [← Nat.pow_add, show shift + (7 - shift) = 7 from by omega]
  have h256 : 2 ^ (7 - shift) * (2 * 2 ^ shift) = 256 := by
    calc
      2 ^ (7 - shift) * (2 * 2 ^ shift) = 2 * (2 ^ shift * 2 ^ (7 - shift)) := by ac_rfl
      _ = 256 := by rw [hmul]
  have hblkLt : k / 2 ^ shift < 2 ^ (7 - shift) :=
    Nat.div_lt_of_lt_mul
      (by
        rw [hmul]
        exact hk)
  have hoffLt : k % 2 ^ shift < 2 ^ shift := Nat.mod_lt _ hhPos
  have hi1Lt : (k / 2 ^ shift) * (2 * 2 ^ shift) + (k % 2 ^ shift) + 2 ^ shift < 256 := by
    have hp1 : k / 2 ^ shift * (2 * 2 ^ shift) ≤ (2 ^ (7 - shift) - 1) * (2 * 2 ^ shift) :=
      Nat.mul_le_mul_right _ (by omega)
    have h2 : (2 ^ (7 - shift) - 1) * (2 * 2 ^ shift) + 2 * 2 ^ shift = 256 := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel hbPos, h256]
    omega
  have hbLe : 2 ^ (7 - shift) ≤ 128 := @Nat.pow_le_pow_right 2 (by decide) _ 7 (by omega)
  have hhLe : 2 ^ shift ≤ 128 := @Nat.pow_le_pow_right 2 (by decide) _ 7 hs
  have hsm : 256 < sizeMax := by
    unfold sizeMax
    decide
  have hkp := mkLayerIdx_kOf_parity shift k
  dsimp only at hkp
  exact
    ⟨hhPos, by omega, by omega, by omega, hi1Lt, by omega, by omega,
      Nat.lt_of_le_of_lt (Nat.sub_le _ _) (by omega), Nat.sub_pos_of_lt (by omega), hblkLt, hkp.1,
      hkp.2.1, hkp.2.2.1, hkp.2.2.2.1, hkp.2.2.2.2.1, hkp.2.2.2.2.2, by omega, fun j _ hjk =>
      mkLayerIdx_uniq shift k j hjk, ⟨2 ^ (7 - shift), hbPos, h256⟩⟩

private theorem layer_at_k {step : Nat → (Nat → Nat) → Nat → Nat} {a a' : Arr UInt64 256}
    {shift blocks halfLen k : Nat} (lf : LayerIdx shift blocks halfLen k)
    (hinv : LayerInv step a a' shift halfLen k) :
    (a'[k / halfLen * (2 * halfLen) + k % halfLen]'lf.hi0).toNat =
        (a[k / halfLen * (2 * halfLen) + k % halfLen]'lf.hi0).toNat ∧
      (a'[k / halfLen * (2 * halfLen) + k % halfLen + halfLen]'lf.hi1).toNat =
        (a[k / halfLen * (2 * halfLen) + k % halfLen + halfLen]'lf.hi1).toNat := by
  have h0 := hinv.1 _ lf.hi0
  have h1 := hinv.1 _ lf.hi1
  simp only [lf.hk0, lf.hk1, Nat.lt_irrefl, ↓reduceIte] at h0 h1
  exact ⟨h0, h1⟩

/-- Output pair and specification proofs for one butterfly step in `layer_step_ok`. -/
private structure LayerStepOut (step : Nat → (Nat → Nat) → Nat → Nat) (a : Arr UInt64 256)
    (shift halfLen k : Nat) where
  /-- Updated coefficient at the even butterfly index. -/
  v0 : UInt64
  /-- Updated coefficient at the odd butterfly index. -/
  v1 : UInt64
  /-- Even output is canonical modulo `q`. -/
  hv0Lt : v0.toNat < qNat
  /-- Even output matches the layer specification. -/
  hv0Eq : v0.toNat = step (7 - shift) (polyArrFn a) (k / halfLen * (2 * halfLen) + k % halfLen)
  /-- Odd output is canonical modulo `q`. -/
  hv1Lt : v1.toNat < qNat
  /-- Odd output matches the layer specification. -/
  hv1Eq :
    v1.toNat = step (7 - shift) (polyArrFn a) (k / halfLen * (2 * halfLen) + k % halfLen + halfLen)

private theorem layer_step_ok {step : Nat → (Nat → Nat) → Nat → Nat} {a a' : Arr UInt64 256}
    {shift blocks halfLen k : Nat} (lf : LayerIdx shift blocks halfLen k)
    (hinv : LayerInv step a a' shift halfLen k) (out : LayerStepOut step a shift halfLen k) :
    LayerInv step a
      ((a'.set (k / halfLen * (2 * halfLen) + k % halfLen) out.v0 lf.hi0).set
        (k / halfLen * (2 * halfLen) + k % halfLen + halfLen) out.v1 lf.hi1)
      shift halfLen (k + 1) := by
  let i0 := k / halfLen * (2 * halfLen) + k % halfLen
  let i1 := i0 + halfLen
  constructor
  · intro j hj
    by_cases hji1 : j = i1
    · subst j
      rw [Vector.getElem_set_self]
      simp only [i1, i0, lf.hk1, Nat.lt_add_one, ↓reduceIte]
      exact out.hv1Eq
    · rw [Vector.getElem_set_ne _ _ (Ne.symm hji1)]
      by_cases hji0 : j = i0
      · subst j
        rw [Vector.getElem_set_self]
        simp only [i0, lf.hk0, Nat.lt_add_one, ↓reduceIte]
        exact out.hv0Eq
      · rw [Vector.getElem_set_ne _ _ (Ne.symm hji0)]
        have hkneq : kOf halfLen j ≠ k := fun h => by
          rcases lf.huniq j hj h with rfl | rfl <;> contradiction
        simp only [show (kOf halfLen j < k + 1) ↔ (kOf halfLen j < k) by omega]
        exact hinv.1 j hj
  · intro j hj
    by_cases hji1 : j = i1
    · subst j
      rw [Vector.getElem_set_self]
      exact out.hv1Lt
    · rw [Vector.getElem_set_ne _ _ (Ne.symm hji1)]
      by_cases hji0 : j = i0
      · subst j
        rw [Vector.getElem_set_self]
        exact out.hv0Lt
      · rw [Vector.getElem_set_ne _ _ (Ne.symm hji0)]
        exact hinv.2 j hj

@[expose]
public def PolyMapInv (f : Nat → Nat) (dst' dst : Arr UInt64 256) (n : Nat) : Prop :=
  ∀ j, (hj : j < 256) → (dst'[j]'hj).toNat = if j < n then f j else (dst[j]'hj).toNat

private theorem polyMap_step {f : Nat → Nat} {dst' dst : Arr UInt64 256} {v : UInt64} (i : Fin 256)
    (hinv : PolyMapInv f dst' dst i.1) (hv : v.toNat = f i.1) :
    PolyMapInv f (dst'.set i.1 v i.2) dst (i.1 + 1) := by
  intro j hj
  by_cases hji : j = i.1
  · subst j
    rw [Vector.getElem_set_self]
    simp only [Nat.lt_add_one, ↓reduceIte]
    exact hv
  · rw [Vector.getElem_set_ne _ _ (Ne.symm hji)]
    by_cases hlt : j < i.1 + 1
    · have : j < i.1 := by omega
      simpa [hlt, this] using hinv j hj
    · have : ¬(j < i.1) := by omega
      simpa [hlt, this] using hinv j hj

private theorem polyMap_exit {f : Nat → Nat} {dst' dst : Arr UInt64 256}
    (hinv : PolyMapInv f dst' dst 256) (hbnd : ∀ j < 256, f j < qNat) :
    (∀ j, (hj : j < 256) → (dst'[j]'hj).toNat = f j) ∧ PolyValid dst' :=
  ⟨fun j hj => by simpa [hj] using hinv j hj, fun j hj => by
    have heq : (dst'[j]'hj).toNat = f j := (by simpa [hj] using hinv j hj)
    rw [heq]
    exact hbnd j hj⟩

private theorem polyMap_exit_polyArrFn {f : Nat → Nat} {dst' dst : Arr UInt64 256}
    (hinv : PolyMapInv f dst' dst 256) (hbnd : ∀ j < 256, f j < qNat) :
    PolyValid dst' ∧ (∀ j < 256, polyArrFn dst' j = f j) :=
  let h := polyMap_exit hinv hbnd
  ⟨h.2, fun j hj => by simp [polyArrFn, hj, h.1 j hj]⟩

private theorem polyMap_exit_lt {bound : Nat} {f : Nat → Nat} {dst' dst : Arr UInt64 256}
    (hinv : PolyMapInv f dst' dst 256) (hbnd : ∀ j < 256, f j < bound) :
    (∀ j, (hj : j < 256) → (dst'[j]'hj).toNat < bound) ∧ (∀ j < 256, polyArrFn dst' j = f j) :=
  ⟨fun j hj => by
    have heq : (dst'[j]'hj).toNat = f j := by simpa [hj] using hinv j hj
    rw [heq]
    exact hbnd j hj, fun j hj => by simp [polyArrFn, hj, hinv j hj]⟩

@[expose]
public def NttPost (a a' : Arr UInt64 256) : Prop :=
  (∀ j, (hj : j < 256) → (a'[j]'hj).toNat = nttSpec (polyArrFn a) j) ∧ PolyValid a'

@[expose]
public def InvNttPost (a a' : Arr UInt64 256) : Prop :=
  (∀ j, (hj : j < 256) → (a'[j]'hj).toNat = invNttSpec (polyArrFn a) j) ∧ PolyValid a'

/-- Constant-time infinity-norm failure bit (`0` iff `min(r, q - r) < bound`). -/
private def normFailBit (r bound : UInt64) : UInt64 :=
  (((r - bound) ||| ((q - bound) - r)) >>> 63) ^^^ 1

private theorem u64_sub_toNat_cases (x y : UInt64) :
    (x - y).toNat =
      if y.toNat ≤ x.toNat then x.toNat - y.toNat else 2 ^ 64 - y.toNat + x.toNat := by
  have hx := x.toNat_lt
  have hy := y.toNat_lt
  by_cases hle : y.toNat ≤ x.toNat
  · rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hle)]
    simp [hle]
  · rw [UInt64.toNat_sub, Nat.mod_eq_of_lt (by omega)]
    simp [hle]

private theorem norm_ok_bit_val (r bound : UInt64) (hr : r.toNat < qNat)
    (hb : bound.toNat ≤ 4190208) :
    (((r - bound) ||| ((q - bound) - r)) >>> 63).toNat =
      if r.toNat < bound.toNat ∨ qNat - bound.toNat < r.toNat then 1 else 0 := by
  unfold q qNat at *
  have hqbNat : ((8380417 : UInt64) - bound).toNat = 8380417 - bound.toNat := by
    rw [UInt64.toNat_sub_of_le _ _
        (UInt64.le_iff_toNat_le.mpr
          (by
            rw [show (8380417 : UInt64).toNat = 8380417 from rfl]
            omega)),
      show (8380417 : UInt64).toNat = 8380417 from rfl]
  have hb1 := u64_sub_toNat_cases r bound
  have hb2 :
    (((8380417 : UInt64) - bound) - r).toNat =
      if r.toNat ≤ 8380417 - bound.toNat then 8380417 - bound.toNat - r.toNat
      else 2 ^ 64 - r.toNat + (8380417 - bound.toNat) := by
    simpa only [hqbNat] using u64_sub_toNat_cases ((8380417 : UInt64) - bound) r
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
      have hge :
        2 ^ 63 ≤ (r.toNat - bound.toNat) ||| (2 ^ 64 - r.toNat + (8380417 - bound.toNat)) :=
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

private theorem norm_bit_ok (r bound : UInt64) (hr : r.toNat < qNat) (hb : bound.toNat ≤ 4190208) :
    ((normFailBit r bound).toNat = 0 ∨ (normFailBit r bound).toNat = 1) ∧
      ((normFailBit r bound).toNat = 0 ↔ min r.toNat (qNat - r.toNat) < bound.toNat) := by
  have hok := norm_ok_bit_val r bound hr hb
  unfold normFailBit qNat at *
  have hfail :
    ((((r - bound) ||| ((q - bound) - r)) >>> 63) ^^^ 1).toNat =
      if r.toNat < bound.toNat ∨ 8380417 - bound.toNat < r.toNat then 0 else 1 := by
    rw [UInt64.toNat_xor, hok, show (1 : UInt64).toNat = 1 from rfl]
    split <;> decide
  rw [hfail]
  refine ⟨by split <;> simp, ?_⟩
  split <;> omega

/-- Proof-only NTT butterfly layer configuration: valid shape bounds and twiddle table. -/
private structure NttLayerCfg (zetas : Vector UInt64 256) (shift blocks halfLen : Nat) : Prop where
  /-- Layer shift is at most 7. -/
  hshift : shift ≤ 7
  /-- Butterfly half-length equals `2^shift`. -/
  hhalf : halfLen = 2 ^ shift
  /-- Block count equals `2^(7 - shift)`. -/
  hblocks : blocks = 2 ^ (7 - shift)
  /-- Twiddle table equals `zetasTab`. -/
  hzetas : zetas = zetasTab

private theorem NttLayerCfg.toLayerIdx {zetas : Vector UInt64 256} {shift blocks halfLen : Nat}
    (h : NttLayerCfg zetas shift blocks halfLen) (k : Nat) (hk : k < 128) :
    LayerIdx shift blocks halfLen k :=
  mkLayerIdx k ⟨h.hshift, h.hhalf, h.hblocks, hk⟩

/-- Proof-only evidence for one Cooley-Tukey butterfly step in `nttLayer`. -/
private structure NttLayerStepHyps (a a' : Vector UInt64 256) (zetas : Vector UInt64 256)
    (shift blocks halfLen k : Nat) (t u1 v1 : UInt64) : Prop where
  /-- Layer configuration (shape parameters and twiddle table) is valid. -/
  hcfg : NttLayerCfg zetas shift blocks halfLen
  /-- Butterfly index `k` is below 128. -/
  hk : k < 128
  /-- Current layer invariant holds through `k`. -/
  hinv : NttLayerInv a a' shift halfLen k
  /-- Montgomery product `t = montMul v z` postcondition. -/
  hmont :
    let lf := hcfg.toLayerIdx k hk
    montMul.Post (a'[k / halfLen * (2 * halfLen) + k % halfLen + halfLen]'lf.hi1)
      (zetas[blocks + k / halfLen]'lf.hFwdZ) t
  /-- Modular addition `u1 = modAdd u t` postcondition. -/
  hadd :
    let lf := hcfg.toLayerIdx k hk
    modAdd.Post (a'[k / halfLen * (2 * halfLen) + k % halfLen]'lf.hi0) t u1
  /-- Modular subtraction `v1 = modSub u t` postcondition. -/
  hsub :
    let lf := hcfg.toLayerIdx k hk
    modSub.Post (a'[k / halfLen * (2 * halfLen) + k % halfLen]'lf.hi0) t v1

private theorem nttLayer_step_ok {a a' zetas : Vector UInt64 256} {shift blocks halfLen k : Nat}
    {t u1 v1 : UInt64} (h : NttLayerStepHyps a a' zetas shift blocks halfLen k t u1 v1) :
    let lf := h.hcfg.toLayerIdx k h.hk
    NttLayerInv a
      ((a'.set (k / halfLen * (2 * halfLen) + k % halfLen) u1 lf.hi0).set
        (k / halfLen * (2 * halfLen) + k % halfLen + halfLen) v1 lf.hi1)
      shift halfLen (k + 1) := by
  have hcfg := h.hcfg
  have lf := hcfg.toLayerIdx k h.hk
  have hmont := h.hmont
  have hadd := h.hadd
  have hsub := h.hsub
  simp only [montMul.Post, modAdd.Post, modSub.Post] at hmont hadd hsub
  simp only [hcfg.hzetas] at hmont
  rw [zetasTab_get _ lf.hFwdZ] at hmont
  simp only [hcfg.hblocks] at hmont
  have htEq :=
    montMul_std_eq t.toNat _ _ _ hmont.2
      (by
        unfold zetaMont rNat
        rfl)
      hmont.1
  have ha01 := layer_at_k lf h.hinv
  have hss : 7 - (7 - shift) = shift := by
    have := hcfg.hshift
    omega
  refine layer_step_ok lf h.hinv ⟨_, _, hadd.2, ?_, hsub.2, ?_⟩
  · unfold nttLayerSpec polyArrFn
    have hev := lf.heven0
    have hbl := lf.hblk0
    have hi0 := lf.hi0
    have hi1 := lf.hi1
    rw [hss, ← hcfg.hhalf]
    simp only [hev, ↓reduceIte, hbl, hi0, hi1, dite_true]
    rw [hadd.1, ha01.1, htEq, ha01.2, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
      Nat.mul_comm (a[k / halfLen * (2 * halfLen) + k % halfLen + halfLen]'hi1).toNat]
  · unfold nttLayerSpec polyArrFn
    have hod := lf.hodd1
    have hbl := lf.hblk1
    have hsb := lf.hsub1
    have hi0 := lf.hi0
    have hi1 := lf.hi1
    rw [hss, ← hcfg.hhalf]
    simp only [hod, show ¬(1 = 0) from by decide, ↓reduceIte, hbl, hsb, hi0, hi1, dite_true]
    rw [hsub.1, ha01.1, htEq, ha01.2,
      Nat.mul_comm (a[k / halfLen * (2 * halfLen) + k % halfLen + halfLen]'hi1).toNat]

section

variable {ℓ : Secrecy}

-- Single constant-time NTT Cooley-Tukey butterfly layer over `128` disjoint pairs.
mp def nttLayer (a : &mut Arr (Labeled ℓ UInt64) 256) (zetas : &Arr UInt64 256)
  (shift blocks halfLen : usize) requires
  PolyValid a ∧ NttLayerCfg zetas shift blocks halfLen ensures
  (∀ j, (hj : j < 256) → (a'[j]'hj).toNat = nttLayerSpec (7 - shift) (polyArrFn a) j) ∧
    PolyValid a' :
  Unit := do
  for k in 0...<128
      invariant pref _ => NttLayerInv a a' shift halfLen pref.length do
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
  all_goals
    try
      simp only [nttLayer.Pre, nttLayer.Post, LayerInv, PolyValid, Scalar.toNat_usize,
        Scalar.bound_usize, sizeMax, Millipede.length_range_usize, List.length_nil,
        List.length_append, List.length_singleton] at *
  all_goals
    try
      mp_case obligation.loop_step.k =>
        exfalso
        have lf := h_pre.2.1.toLayerIdx k (by omega)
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
    have lf := h_pre.2.1.toLayerIdx k (by omega)
    refine ⟨hinv.2 _ lf.hi1, ?_⟩
    rw [h_pre.2.1.hzetas, zetasTab_get _ lf.hFwdZ]
    exact Nat.mod_lt _ (by decide)
  mp_case pre.Millipede.Lib.Crypto.MlDsa.modAdd =>
    simp only [modAdd.Pre, montMul.Post] at *
    have lf := h_pre.2.1.toLayerIdx k (by omega)
    exact ⟨hinv.2 _ lf.hi0, h_montMul.2⟩
  mp_case pre.Millipede.Lib.Crypto.MlDsa.modSub =>
    simp only [modSub.Pre, montMul.Post] at *
    have lf := h_pre.2.1.toLayerIdx k (by omega)
    exact ⟨hinv.2 _ lf.hi0, h_montMul.2⟩
  mp_case loop_step.k =>
    obtain ⟨rfl, _⟩ := hsp
    exact nttLayer_step_ok ⟨h_pre.2.1, by omega, hinv, h_montMul, h_modAdd, h_modSub⟩
  mp_case loop_exit.k =>
    have lf := h_pre.2.1.toLayerIdx 0 (by decide)
    refine ⟨fun j hj => ?_, hinv.2⟩
    have hkl := kOf_lt halfLen j lf.hhPos lf.hex hj
    have hinvj := hinv.1 j hj
    simp only [hkl, ↓reduceIte] at hinvj
    exact hinvj

-- Constant-time 256-point FIPS 204 forward `NTT` (in-place, outputs reduced mod `q`).
public mp def ntt (a : &mut Arr (Labeled ℓ UInt64) 256) requires PolyValid a ensures NttPost a a' :
  Unit := do
  let zetas := zetasTab.make ()
  let mut shift : usize := 7
  let mut blocks : usize := 1
  let mut halfLen : usize := 128
  for _s in 0...<8
      invariant pref _ =>
      (pref.length < 8 →
          shift' = 7 - pref.length ∧ blocks' = 2 ^ pref.length ∧ halfLen' = 2 ^ (7 - pref.length)) ∧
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
  all_goals
    try
      simp only [ntt.Pre, ntt.Post, NttPost, nttSpec, PolyValid, zetasTab.make.Post,
        Scalar.toNat_usize, Scalar.bound_usize, sizeMax, Millipede.length_range_usize,
        List.length_nil, List.length_append, List.length_singleton] at *
  all_goals
    try
      mp_case obligation.loop_step._s
        obligation.loop_step._s.then =>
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
    refine ⟨hinv.2.2, ⟨by omega, ?_, ?_, h_make⟩, by omega, by omega, by omega⟩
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
      | ( exfalso
          omega)
      |
        exact
          ⟨by omega, by rw [hb.2.1, Nat.pow_succ], by
            rw [hb.2.2, show 7 - pref.length = (7 - (pref.length + 1)) + 1 by omega, Nat.pow_succ,
              Nat.mul_div_left _ (by decide)]⟩
    · rw [h_nttLayer.1 j hj, h7]
      unfold nttFrom
      exact
        nttLayer_congr pref.length j (by omega) hj
          (fun i hi => by
            simp [polyArrFn, hi]
            exact hinv.2.1 i hi)
  mp_case loop_exit._s => exact hinv.2

/-- Proof-only evidence for one Gentleman-Sande butterfly step in `invNttLayer`. -/
private structure InvNttLayerStepHyps (a a' zetas : Vector UInt64 256)
    (shift blocks halfLen k : Nat) (diff u1 v1 : UInt64) : Prop where
  /-- Layer configuration (shape parameters and twiddle table) is valid. -/
  hcfg : NttLayerCfg zetas shift blocks halfLen
  /-- Butterfly index `k` is below 128. -/
  hk : k < 128
  /-- Current layer invariant holds through `k`. -/
  hinv : InvNttLayerInv a a' shift halfLen k
  /-- Modular subtraction `diff = modSub v u` postcondition. -/
  hsub :
    let lf := hcfg.toLayerIdx k hk
    modSub.Post (a'[k / halfLen * (2 * halfLen) + k % halfLen + halfLen]'lf.hi1)
      (a'[k / halfLen * (2 * halfLen) + k % halfLen]'lf.hi0) diff
  /-- Modular addition `u1 = modAdd u v` postcondition. -/
  hadd :
    let lf := hcfg.toLayerIdx k hk
    modAdd.Post (a'[k / halfLen * (2 * halfLen) + k % halfLen]'lf.hi0)
      (a'[k / halfLen * (2 * halfLen) + k % halfLen + halfLen]'lf.hi1) u1
  /-- Montgomery product `v1 = montMul diff z` postcondition. -/
  hmont :
    let lf := hcfg.toLayerIdx k hk
    montMul.Post diff (zetas[2 * blocks - 1 - k / halfLen]'lf.hInvZ) v1

private theorem invNttLayer_step_ok {a a' zetas : Vector UInt64 256} {shift blocks halfLen k : Nat}
    {diff u1 v1 : UInt64} (h : InvNttLayerStepHyps a a' zetas shift blocks halfLen k diff u1 v1) :
    let lf := h.hcfg.toLayerIdx k h.hk
    InvNttLayerInv a
      ((a'.set (k / halfLen * (2 * halfLen) + k % halfLen) u1 lf.hi0).set
        (k / halfLen * (2 * halfLen) + k % halfLen + halfLen) v1 lf.hi1)
      shift halfLen (k + 1) := by
  have hcfg := h.hcfg
  have lf := hcfg.toLayerIdx k h.hk
  have hsub := h.hsub
  have hadd := h.hadd
  have hmont := h.hmont
  simp only [modSub.Post, modAdd.Post, montMul.Post] at hsub hadd hmont
  simp only [hcfg.hzetas] at hmont
  rw [zetasTab_get _ lf.hInvZ] at hmont
  simp only [hcfg.hblocks] at hmont
  have hmEq :=
    montMul_std_eq v1.toNat _ _ _ hmont.2
      (by
        unfold zetaMont rNat
        rfl)
      hmont.1
  rw [hsub.1, Nat.mul_comm] at hmEq
  have ha01 := layer_at_k lf h.hinv
  have hss : 7 - (7 - shift) = shift := by
    have := hcfg.hshift
    omega
  refine layer_step_ok lf h.hinv ⟨_, _, hadd.2, ?_, hmont.2, ?_⟩
  · unfold invNttLayerSpec polyArrFn
    have hev := lf.heven0
    have hi0 := lf.hi0
    have hi1 := lf.hi1
    rw [hss, ← hcfg.hhalf]
    simp only [hev, ↓reduceIte, hi0, hi1, dite_true]
    rw [hadd.1, ha01.1, ha01.2]
  · unfold invNttLayerSpec polyArrFn
    have hod := lf.hodd1
    have hbl := lf.hblk1
    have hsb := lf.hsub1
    have hi0 := lf.hi0
    have hi1 := lf.hi1
    rw [hss, ← hcfg.hhalf]
    simp only [hod, show ¬(1 = 0) from by decide, ↓reduceIte, hbl, hsb, hi0, hi1, dite_true]
    rw [hmEq, ha01.1, ha01.2, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

-- Single constant-time FIPS 204 `InvNTT` Gentleman-Sande butterfly layer (without `1/256` scaling).
mp def invNttLayer (a : &mut Arr (Labeled ℓ UInt64) 256) (zetas : &Arr UInt64 256)
  (shift blocks halfLen : usize) requires
  PolyValid a ∧ NttLayerCfg zetas shift blocks halfLen ensures
  (∀ j, (hj : j < 256) → (a'[j]'hj).toNat = invNttLayerSpec (7 - shift) (polyArrFn a) j) ∧
    PolyValid a' :
  Unit := do
  for k in 0...<128
      invariant pref _ => InvNttLayerInv a a' shift halfLen pref.length do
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
  all_goals
    try
      simp only [invNttLayer.Pre, invNttLayer.Post, LayerInv, PolyValid, Scalar.toNat_usize,
        Scalar.bound_usize, sizeMax, Millipede.length_range_usize, List.length_nil,
        List.length_append, List.length_singleton] at *
  all_goals
    try
      mp_case obligation.loop_step.k =>
        exfalso
        have hcfg := h_pre.2.1
        have lf := hcfg.toLayerIdx k (by omega)
        have _ := lf.hhPos
        have _ := lf.h2h
        have _ := lf.hb2h
        have _ := lf.hi0
        have _ := lf.hi1
        have _ := lf.hInvZ
        have _ := lf.hInvPos
        have _ : 1 ≤ blocks := by
          rw [hcfg.hblocks]
          exact Nat.pow_pos (by decide)
        have _ : blocks ≤ 128 := by
          rw [hcfg.hblocks]
          have := hcfg.hshift
          exact @Nat.pow_le_pow_right 2 (by decide) _ 7 (by omega)
        omega
  mp_case loop_entry.k => refine ⟨fun j hj => by simp [kOf], h_pre.1⟩
  mp_case pre.Millipede.Lib.Crypto.MlDsa.modSub =>
    simp only [modSub.Pre]
    have lf := h_pre.2.1.toLayerIdx k (by omega)
    exact ⟨hinv.2 _ lf.hi1, hinv.2 _ lf.hi0⟩
  mp_case pre.Millipede.Lib.Crypto.MlDsa.modAdd =>
    simp only [modAdd.Pre]
    have lf := h_pre.2.1.toLayerIdx k (by omega)
    exact ⟨hinv.2 _ lf.hi0, hinv.2 _ lf.hi1⟩
  mp_case pre.Millipede.Lib.Crypto.MlDsa.montMul =>
    simp only [montMul.Pre, modSub.Post] at *
    have lf := h_pre.2.1.toLayerIdx k (by omega)
    refine ⟨h_modSub.2, ?_⟩
    rw [h_pre.2.1.hzetas, zetasTab_get _ lf.hInvZ]
    exact Nat.mod_lt _ (by decide)
  mp_case loop_step.k =>
    obtain ⟨rfl, _⟩ := hsp
    exact invNttLayer_step_ok ⟨h_pre.2.1, by omega, hinv, h_modSub, h_modAdd, h_montMul⟩
  mp_case loop_exit.k =>
    have lf := h_pre.2.1.toLayerIdx 0 (by decide)
    refine ⟨fun j hj => ?_, hinv.2⟩
    have hkl := kOf_lt halfLen j lf.hhPos lf.hex hj
    have hinvj := hinv.1 j hj
    simp only [hkl, ↓reduceIte] at hinvj
    exact hinvj

-- Unscaled `InvNTT` Gentleman-Sande 8-layer pass.
mp def invNttRaw (a : &mut Arr (Labeled ℓ UInt64) 256) requires PolyValid a ensures
  (∀ j, (hj : j < 256) → (a'[j]'hj).toNat = invNttLoops 8 (polyArrFn a) j) ∧ PolyValid a' : Unit :=
  do
  let zetas := zetasTab.make ()
  let mut shift : usize := 0
  let mut blocks : usize := 128
  let mut halfLen : usize := 1
  for _s in 0...<8
      invariant pref _ =>
      (pref.length < 8 →
          shift' = pref.length ∧ blocks' = 2 ^ (7 - pref.length) ∧ halfLen' = 2 ^ pref.length) ∧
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
  all_goals
    try
      simp only [invNttRaw.Pre, invNttRaw.Post, PolyValid, zetasTab.make.Post, Scalar.toNat_usize,
        Scalar.bound_usize, sizeMax, Millipede.length_range_usize, List.length_nil,
        List.length_append, List.length_singleton] at *
  all_goals
    try
      mp_case obligation.loop_step._s
        obligation.loop_step._s.then =>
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
    refine ⟨hinv.2.2, ⟨by omega, ?_, ?_, h_make⟩, by omega, by omega, by omega⟩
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
      | ( exfalso
          omega)
      |
        exact
          ⟨by omega, by
            rw [hb.2.1, show 7 - pref.length = (7 - (pref.length + 1)) + 1 by omega, Nat.pow_succ,
              Nat.mul_div_left _ (by decide)],
            by rw [hb.2.2, Nat.pow_succ]⟩
    · rw [h_invNttLayer.1 j hj, h7]
      unfold invNttLoops
      exact
        invNttLayer_congr (7 - pref.length) j (by omega) hj
          (fun i hi => by
            simp [polyArrFn, hi]
            exact hinv.2.1 i hi)
  mp_case loop_exit._s => exact hinv.2

-- Constant-time `256⁻¹` normalization pass for `InvNTT`.
mp def invNttScale (a : &mut Arr (Labeled ℓ UInt64) 256) requires PolyValid a ensures
  (∀ j, (hj : j < 256) → (a'[j]'hj).toNat = ((a[j]'hj).toNat * inv256Nat) % qNat) ∧ PolyValid a' :
  Unit := do
  for i in 0...<256
      invariant pref _ =>
      PolyMapInv (fun j => if hj : j < 256 then ((a[j]'hj).toNat * inv256Nat) % qNat else 0) a' a
        pref.length do
    let v := a[i]
    a[i] := montMul v inv256Mont

mp prove invNttScale by
  intro a
  mp_vcgen
  all_goals try have _hsp := Range.split_usize hsplit
  all_goals
    try
      simp only [invNttScale.Pre, invNttScale.Post, PolyValid, Millipede.length_range_usize,
        List.length_nil, List.length_append, List.length_singleton] at *
  all_goals
    try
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
    exact
      ⟨by
        rw [haeq]
        exact h_pre i hi, by decide⟩
  mp_case loop_step.i =>
    simp only [montMul.Post] at *
    obtain ⟨rfl, _⟩ := _hsp
    have hi : pref.length < 256 := by omega
    have hEq := montMul_std_eq r.toNat _ inv256Nat _ h_montMul.2 (by decide) h_montMul.1
    have haeq := hinv pref.length hi
    simp only [Nat.lt_irrefl, ↓reduceIte] at haeq
    rw [haeq] at hEq
    exact
      polyMap_step ⟨pref.length, hi⟩ hinv
        (by
          simp only [hi, dite_true]
          exact hEq)
  mp_case
    loop_exit.i =>
    have h :=
      polyMap_exit hinv
        (fun j hj => by
          simp [hj]
          exact Nat.mod_lt _ (by decide))
    exact ⟨fun j hj => by simpa [hj] using h.1 j hj, h.2⟩

-- Constant-time 256-point FIPS 204 `InvNTT` with `256⁻¹` Montgomery normalization.
public mp def invNtt (a : &mut Arr (Labeled ℓ UInt64) 256) requires PolyValid a ensures
  InvNttPost a a' : Unit := do
  invNttRaw (&mut a)
  invNttScale (&mut a)

mp prove invNtt by
  intro a
  mp_vcgen
  all_goals
    simp only [invNtt.Pre, invNtt.Post, InvNttPost, invNttRaw.Pre, invNttRaw.Post, invNttScale.Pre,
      invNttScale.Post, invNttSpec] at *
  all_goals
    first
    | exact h_pre
    | exact h_invNttRaw.2
    | exact ⟨fun j hj => by rw [h_invNttScale.1 j hj, h_invNttRaw.1 j hj], h_invNttScale.2⟩

-- Constant-time pointwise polynomial addition `dst := a + b mod q`.
public mp def polyAdd (dst : &mut Arr (Labeled ℓ UInt64) 256)
  (a b : &Arr (Labeled ℓ UInt64) 256) requires PolyValid a ∧ PolyValid b ensures
  (∀ j, (hj : j < 256) → (dst'[j]'hj).toNat = ((a[j]'hj).toNat + (b[j]'hj).toNat) % qNat) ∧
    PolyValid dst' :
  Unit := do
  for i in 0...<256
      invariant pref _ =>
      PolyMapInv (fun j => if hj : j < 256 then ((a[j]'hj).toNat + (b[j]'hj).toNat) % qNat else 0)
        dst' dst pref.length do
    let x := a[i]
    let y := b[i]
    dst[i] := modAdd x y

mp prove polyAdd by
  intro dst a b
  mp_vcgen
  all_goals try have _hsp := Range.split_usize hsplit
  all_goals
    try
      simp only [polyAdd.Pre, polyAdd.Post, PolyValid, Millipede.length_range_usize,
        List.length_nil, List.length_append, List.length_singleton] at *
  all_goals
    try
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
    exact
      polyMap_step ⟨pref.length, hi⟩ hinv
        (by
          simp only [hi, dite_true]
          exact h_modAdd.1)
  mp_case
    loop_exit.i =>
    have h :=
      polyMap_exit hinv
        (fun j hj => by
          simp [hj]
          exact Nat.mod_lt _ (by decide))
    exact ⟨fun j hj => by simpa [hj] using h.1 j hj, h.2⟩

-- Constant-time pointwise polynomial subtraction `dst := a - b mod q`.
public mp def polySub (dst : &mut Arr (Labeled ℓ UInt64) 256)
  (a b : &Arr (Labeled ℓ UInt64) 256) requires PolyValid a ∧ PolyValid b ensures
  (∀ j, (hj : j < 256) → (dst'[j]'hj).toNat = ((a[j]'hj).toNat + qNat - (b[j]'hj).toNat) % qNat) ∧
    PolyValid dst' :
  Unit := do
  for i in 0...<256
      invariant pref _ =>
      PolyMapInv
        (fun j => if hj : j < 256 then ((a[j]'hj).toNat + qNat - (b[j]'hj).toNat) % qNat else 0)
        dst' dst pref.length do
    let x := a[i]
    let y := b[i]
    dst[i] := modSub x y

mp prove polySub by
  intro dst a b
  mp_vcgen
  all_goals try have _hsp := Range.split_usize hsplit
  all_goals
    try
      simp only [polySub.Pre, polySub.Post, PolyValid, Millipede.length_range_usize,
        List.length_nil, List.length_append, List.length_singleton] at *
  all_goals
    try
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
    exact
      polyMap_step ⟨pref.length, hi⟩ hinv
        (by
          simp only [hi, dite_true]
          exact h_modSub.1)
  mp_case
    loop_exit.i =>
    have h :=
      polyMap_exit hinv
        (fun j hj => by
          simp [hj]
          exact Nat.mod_lt _ (by decide))
    exact ⟨fun j hj => by simpa [hj] using h.1 j hj, h.2⟩

-- Constant-time pointwise NTT-domain polynomial multiplication `dst := a ∘ b mod q`.
public mp def polyMulPointwise (dst : &mut Arr (Labeled ℓ UInt64) 256)
  (a b : &Arr (Labeled ℓ UInt64) 256) requires PolyValid a ∧ PolyValid b ensures
  (∀ j, (hj : j < 256) → (dst'[j]'hj).toNat = ((a[j]'hj).toNat * (b[j]'hj).toNat) % qNat) ∧
    PolyValid dst' :
  Unit := do
  for i in 0...<256
      invariant pref _ =>
      PolyMapInv (fun j => if hj : j < 256 then ((a[j]'hj).toNat * (b[j]'hj).toNat) % qNat else 0)
        dst' dst pref.length do
    let x := a[i]
    let y := b[i]
    let m := montMul x y
    dst[i] := montMul m r2ModQ

mp prove polyMulPointwise by
  intro dst a b
  mp_vcgen
  all_goals try have _hsp := Range.split_usize hsplit
  all_goals
    try
      simp only [polyMulPointwise.Pre, polyMulPointwise.Post, PolyValid,
        Millipede.length_range_usize, List.length_nil, List.length_append,
        List.length_singleton] at *
  all_goals
    try
      mp_case obligation.loop_step.i =>
        exfalso
        omega
  mp_case loop_entry.i =>
    unfold PolyMapInv
    exact fun j hj => by simp
  mp_case pre.Millipede.Lib.Crypto.MlDsa.montMul =>
    simp only [montMul.Pre] at *
    first
    | exact ⟨h_pre.1 _ (by omega), h_pre.2 _ (by omega)⟩
    | exact ⟨h_montMul.2, by decide⟩
  mp_case loop_step.i =>
    simp only [montMul.Post] at *
    obtain ⟨rfl, _⟩ := _hsp
    have hi : pref.length < 256 := by omega
    exact
      polyMap_step ⟨pref.length, hi⟩ hinv
        (by
          simp only [hi, dite_true]
          exact
            montMul_r2_eq r.toNat _ (a[pref.length]'hi).toNat (b[pref.length]'hi).toNat
              h_montMul_2.2 h_montMul.1 h_montMul_2.1)
  mp_case
    loop_exit.i =>
    have h :=
      polyMap_exit hinv
        (fun j hj => by
          simp [hj]
          exact Nat.mod_lt _ (by decide))
    exact ⟨fun j hj => by simpa [hj] using h.1 j hj, h.2⟩

-- Constant-time infinity norm check returning `1` iff every centered residue satisfies `|c| <
-- bound`.
public mp def polyCheckNorm (a : &Arr (Labeled ℓ UInt64) 256) (bound : UInt64) requires
  PolyValid a ∧ bound ≤ 4190208 ensures
  (result = 0 ∨ result = 1) ∧ (result = 1 ↔ polyNormOkSpec (polyArrFn a) bound) :
  Labeled ℓ UInt64 := do
  let mut bad : Labeled ℓ UInt64 := a[0] ^^^ a[0]
  for i in 0...<256
      invariant pref _ =>
      (bad'.toNat = 0 ∨ bad'.toNat = 1) ∧
        (bad'.toNat = 0 ↔
          ∀ j < pref.length, min (polyArrFn a j) (qNat - polyArrFn a j) < bound.toNat) do
    let r := a[i]
    let okBit := ((r -% bound) ||| ((q -% bound) -% r)) >>> 63
    bad := bad ||| (okBit ^^^ 1)
  1 -% bad

private theorem polyCheckNorm_exit {a : Vector UInt64 256} {bound bad' : UInt64}
    (h01 : bad'.toNat = 0 ∨ bad'.toNat = 1)
    (hiff :
      bad'.toNat = 0 ↔
        ∀ j < 256,
          min (if h : j < 256 then a[j].toNat else 0)
              (qNat - if h : j < 256 then a[j].toNat else 0) <
            bound.toNat) :
    ((1 - bad').toNat = 0 ∨ (1 - bad').toNat = 1) ∧
      ((1 - bad').toNat = 1 ↔
        ∀ j < 256,
          min (if h : j < 256 then a[j].toNat else 0)
              (qNat - if h : j < 256 then a[j].toNat else 0) <
            bound.toNat) := by
  have hle : bad'.toNat ≤ 1 := by rcases h01 with h0 | h1 <;> omega
  have h1sub : (1 - bad').toNat = 1 - bad'.toNat := by
    rw [UInt64.toNat_sub_of_le _ _
        (UInt64.le_iff_toNat_le.mpr
          (by
            rw [show (1 : UInt64).toNat = 1 from rfl]
            omega)),
      show (1 : UInt64).toNat = 1 from rfl]
  refine ⟨?_, ?_⟩
  · rw [h1sub]
    rcases h01 with h0 | h1 <;> (try rw [h0]) <;> (try rw [h1]) <;> simp
  · rw [h1sub]
    constructor
    · intro h j hj
      have hbad0 : bad'.toNat = 0 := by rcases h01 with h0 | h1 <;> omega
      exact hiff.mp hbad0 j hj
    · intro hall
      have hbad0 : bad'.toNat = 0 := hiff.mpr hall
      omega

mp prove polyCheckNorm by
  intro a bound
  mp_vcgen
  all_goals try have _hsp := Range.split_usize hsplit
  all_goals
    try
      simp only [polyCheckNorm.Pre, polyCheckNorm.Post, PolyValid, polyNormOkSpec, polyArrFn,
        Scalar.toNat, Millipede.length_range_usize, List.length_nil, List.length_append,
        List.length_singleton] at *
  all_goals
    try
      mp_case obligation obligation.loop_step.i =>
        exfalso
        first
        | omega
        | exact absurd (by decide : UInt64.toNat 63 < 64) ‹_›
  mp_case loop_entry.i => refine ⟨Or.inl (by simp), ⟨fun _ j hj => by omega, fun _ => by simp⟩⟩
  mp_case loop_step.i =>
    have hi : i < 256 := by omega
    have _hb := norm_bit_ok (a[i]'hi) bound (h_pre.1 i hi) h_pre.2
    unfold normFailBit at _hb
    have hor :
      ((bad' ||| (((a[i]'hi - bound ||| ((q - bound) - a[i]'hi)) >>> 63) ^^^ 1)).toNat = 0 ∨
          (bad' ||| (((a[i]'hi - bound ||| ((q - bound) - a[i]'hi)) >>> 63) ^^^ 1)).toNat = 1) ∧
        ((bad' ||| (((a[i]'hi - bound ||| ((q - bound) - a[i]'hi)) >>> 63) ^^^ 1)).toNat = 0 ↔
          bad'.toNat = 0 ∧
            (((a[i]'hi - bound ||| ((q - bound) - a[i]'hi)) >>> 63) ^^^ 1).toNat = 0) := by
      rw [UInt64.toNat_or]
      rcases hinv.1 with h0 | h1 <;> rcases _hb.1 with f0 | f1 <;> (try rw [h0]) <;>
        (try rw [h1]) <;>
        (try rw [f0]) <;>
        (try rw [f1]) <;>
        simp
    refine ⟨hor.1, ⟨fun hzero j hj => ?_, fun hall => ?_⟩⟩
    · have hboth := hor.2.mp hzero
      by_cases hji : j = i
      · subst j
        simpa [hi] using _hb.2.mp hboth.2
      · exact (hinv.2.mp hboth.1) j (by omega)
    · apply hor.2.mpr
      refine ⟨hinv.2.mpr fun j hj => hall j (by omega), _hb.2.mpr ?_⟩
      simpa [hi] using hall i (by omega)
  mp_case loop_exit.i => exact polyCheckNorm_exit hinv.1 hinv.2

end

/-! ## Variable-width bit packing, Keccak/SHAKE, sampling and hint codecs -/

/-- Upper bound for sponge slice lengths to keep loop ranges statically bounded. -/
public abbrev maxMsgLen : Nat :=
  65536

/-- Little-endian natural number encoded by packing `n` `w`-bit coefficients from `c`. -/
@[expose]
public def bitStream (w : Nat) (c : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => bitStream w c n + (c n % 2 ^ w) * 2 ^ (n * w)

/-- Little-endian natural number encoded by `k` bytes from `b`. -/
@[expose]
public def bytesVal (b : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => bytesVal b k + (b k % 256) * 2 ^ (8 * k)

/-- Byte `k` of a byte list, defaulting to `0` out of bounds. -/
@[expose]
public def byteAt (bs : List UInt8) (k : Nat) : Nat :=
  (bs.getD k 0).toNat

/-- Mathematical specification of byte `k` produced by FIPS 204 `SimpleBitPack`/`BitPack`. -/
@[expose]
public def packBitsSpec (w : Nat) (c : Nat → Nat) (k : Nat) : Nat :=
  (bitStream w c 256 / 2 ^ (8 * k)) % 256

/-- Mathematical specification of coefficient `j` decoded by FIPS 204
  `SimpleBitUnpack`/`BitUnpack`. -/
@[expose]
public def unpackBitsSpec (w : Nat) (b : Nat → Nat) (j : Nat) : Nat :=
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
        Nat.mul_div_cancel _ (Nat.two_pow_pos i), show k - i = (k - i - 1) + 1 by omega,
        Nat.pow_succ, ← Nat.mul_assoc]
      simp
    have hsum : (a + b * 2 ^ k).testBit i = a.testBit i := by
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]
      rw [show k = (k - i) + i by omega, Nat.pow_add, ← Nat.mul_assoc,
        Nat.add_mul_div_right _ _ (Nat.two_pow_pos i), show k - i = (k - i - 1) + 1 by omega,
        Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm _ 2]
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
    calc
      bitStream w c (n + 1) = bitStream w c n + (c n % 2 ^ w) * 2 ^ (n * w) := rfl
      _ < 2 ^ (n * w) + (c n % 2 ^ w) * 2 ^ (n * w) := by omega
      _ = (c n % 2 ^ w + 1) * 2 ^ (n * w) := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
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
    have hq :
      x =
        x % 2 ^ (8 * k) + ((x / 2 ^ (8 * k)) % 256) * 2 ^ (8 * k) +
          (x / 2 ^ (8 * k) / 256) * (2 ^ (8 * k) * 256) := by
      calc
        x = 2 ^ (8 * k) * (x / 2 ^ (8 * k)) + x % 2 ^ (8 * k) := h1.symm
        _ =
            2 ^ (8 * k) * (256 * (x / 2 ^ (8 * k) / 256) + (x / 2 ^ (8 * k)) % 256) +
              x % 2 ^ (8 * k) :=
          by rw [h2]
        _ =
            (x / 2 ^ (8 * k) / 256) * (2 ^ (8 * k) * 256) +
              (x % 2 ^ (8 * k) + ((x / 2 ^ (8 * k)) % 256) * 2 ^ (8 * k)) :=
          by
          rw [Nat.mul_add, Nat.mul_comm (2 ^ (8 * k)) (256 * _), Nat.mul_comm 256, Nat.mul_assoc,
            Nat.mul_comm (2 ^ (8 * k)) 256, Nat.mul_comm (2 ^ (8 * k)) (_ % 256), Nat.add_assoc,
            Nat.add_comm _ (x % 2 ^ (8 * k))]
        _ = _ := Nat.add_comm _ _
    have hm := Nat.mul_le_mul_right (2 ^ (8 * k)) hmod2
    rw [Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul, Nat.mul_comm 256] at hm
    have hlt : x % 2 ^ (8 * k) + ((x / 2 ^ (8 * k)) % 256) * 2 ^ (8 * k) < 2 ^ (8 * k) * 256 := by
      omega
    have hr :
      x % (2 ^ (8 * k) * 256) = x % 2 ^ (8 * k) + ((x / 2 ^ (8 * k)) % 256) * 2 ^ (8 * k) := by
      calc
        x % (2 ^ (8 * k) * 256) =
            ((x % 2 ^ (8 * k) + ((x / 2 ^ (8 * k)) % 256) * 2 ^ (8 * k)) +
                (x / 2 ^ (8 * k) / 256) * (2 ^ (8 * k) * 256)) %
              (2 ^ (8 * k) * 256) :=
          by rw [← hq]
        _ = (x % 2 ^ (8 * k) + ((x / 2 ^ (8 * k)) % 256) * 2 ^ (8 * k)) % (2 ^ (8 * k) * 256) := by
          rw [Nat.add_mul_mod_self_right]
        _ = x % 2 ^ (8 * k) + ((x / 2 ^ (8 * k)) % 256) * 2 ^ (8 * k) := Nat.mod_eq_of_lt hlt
    exact hr.symm

private theorem bitStream_split (w : Nat) (c : Nat → Nat) (j : Nat) :
    ∀ n,
      j < n →
        ∃ hi,
          bitStream w c n = bitStream w c j + (c j % 2 ^ w) * 2 ^ (j * w) + hi * 2 ^ ((j + 1) * w)
  | 0, hj => by omega
  | n + 1, hj => by
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hjn | rfl
    · obtain ⟨hi, h⟩ := bitStream_split w c j n hjn
      have hd : n * w = (j + 1) * w + (n - j - 1) * w := by
        have : n = (j + 1) + (n - j - 1) := by omega
        calc
          n * w = ((j + 1) + (n - j - 1)) * w := by rw [← this]
          _ = (j + 1) * w + (n - j - 1) * w := Nat.add_mul _ _ _
      refine ⟨hi + (c n % 2 ^ w) * 2 ^ ((n - j - 1) * w), ?_⟩
      simp only [bitStream, h]
      rw [hd, Nat.pow_add, Nat.mul_comm (2 ^ ((j + 1) * w)), ← Nat.mul_assoc, Nat.add_assoc, ←
        Nat.add_mul]
    · exact ⟨0, by simp [bitStream]⟩

/-- Mathematical round-trip theorem: unpacking packed `w`-bit coefficients recovers the
  original values. -/
-- readability-allow: binders (pre-existing public signature called by Tests/CryptoMlDsa.lean:283)
public theorem unpackBitsSpec_packBitsSpec (w : Nat) (c : Nat → Nat) (hc : ∀ j < 256, c j < 2 ^ w)
    (j : Nat) (hj : j < 256) : unpackBitsSpec w (packBitsSpec w c) j = c j := by
  unfold unpackBitsSpec packBitsSpec
  rw [bytesVal_div_pow2 (bitStream w c 256) (32 * w)]
  have hlt := bitStream_lt w c 256
  rw [show 8 * (32 * w) = 256 * w by omega, Nat.mod_eq_of_lt hlt]
  obtain ⟨hi, hsp⟩ := bitStream_split w c j 256 hj
  rw [hsp, Nat.add_assoc,
    show (j + 1) * w = w + j * w by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm], Nat.pow_add]
  have hp : 0 < 2 ^ (j * w) := Nat.two_pow_pos _
  have hlow := bitStream_lt w c j
  have hcomb :
    bitStream w c j + (c j % 2 ^ w * 2 ^ (j * w) + hi * (2 ^ w * 2 ^ (j * w))) =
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
      have hm1 :
        b n % 256 * (2 ^ (8 * m) * 2 ^ (8 * (n - m))) =
          (b n % 256 * 2 ^ (8 * (n - m))) * 2 ^ (8 * m) := by
        rw [Nat.mul_comm (2 ^ (8 * m)), Nat.mul_assoc]
      have hm2 :
        (hi + b n % 256 * 2 ^ (8 * (n - m))) * 2 ^ (8 * m) =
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
  simp only [bytesVal, bytesVal_set_ge xs n n v (Nat.le_refl _), byteAt, List.getD_eq_getElem?_getD,
    List.getElem?_set_self hn, Option.getD_some, Nat.mod_eq_of_lt v.toNat_lt]

private theorem polyValid_set {a : Arr UInt64 256} {idx : Nat} {v : UInt64} (h : PolyValid a)
    (hi : idx < 256) (hv : v.toNat < qNat) : PolyValid (a.set idx v hi) := by
  intro j hj
  by_cases hji : j = idx
  · subst hji
    simpa [Vector.getElem_set_self] using hv
  · simpa [Vector.getElem_set_ne _ _ (Ne.symm hji)] using h j hj

private theorem byteAt_set_le_one {xs : List UInt8} {k lim : Nat} {v : UInt8} (hv : v.toNat ≤ 1)
    (hx : ∀ p < lim, byteAt xs p ≤ 1) : ∀ p < lim, byteAt (xs.set k v) p ≤ 1 := by
  intro p hp
  by_cases hpk : p = k
  · subst hpk
    simp only [byteAt, List.getD_eq_getElem?_getD]
    by_cases hk : p < xs.length
    · simp [List.getElem?_set_self hk, hv]
    · have : (xs.set p v)[p]? = none :=
        List.getElem?_eq_none
          (by
            simp
            omega)
      simp [this]
  · simp only [byteAt, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hpk)]
    exact hx p hp

private theorem slice_u8_toNat_lt (s : Slice UInt8) (i : Nat) (h : i < s.toList.length) :
    (s.toVector[i]'(by
            simp only [Slice.len]
            exact h)).toNat <
      256 :=
  UInt8.toNat_lt _

private theorem nat_and_255_lt (x : Nat) : x &&& 255 < 256 := by
  rw [show (255 : Nat) = 2 ^ 8 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (by decide)

/-- Proof-only outer bit-buffer invariant for `packBits` after `n` coefficients. -/
private structure PackOuterState (a : Vector UInt64 256) (outLen w n outIdx' bits' : Nat)
    (outList : List UInt8) (acc' : UInt64) : Prop where
  /-- Buffered bit count is below 8. -/
  hbits : bits' < 8
  /-- Emitted bytes plus buffered bits equal `n * w`. -/
  h8 : 8 * outIdx' + bits' = n * w
  /-- Accumulator holds only `bits'` active bits. -/
  hacc : acc'.toNat < 2 ^ bits'
  /-- Output list length is preserved. -/
  hlen : outList.length = outLen
  /-- Emitted bytes plus shifted accumulator equal `bitStream w (polyArrFn a) n`. -/
  hval :
    bytesVal (byteAt outList) outIdx' + acc'.toNat * 2 ^ (8 * outIdx') = bitStream w (polyArrFn a) n

/-- Proof-only inner bit-buffer invariant for `packBits` after pushing coefficient `i`. -/
private structure PackInnerState (a : Vector UInt64 256) (out0 : List UInt8)
    (w i klen outIdx' bits' : Nat) (outList : List UInt8) (acc' : UInt64) : Prop where
  /-- Buffered bits fit below `8 + 8 * (3 - klen)`. -/
  hbits : bits' < 8 + 8 * (3 - klen)
  /-- Emitted bytes plus buffered bits equal `(i + 1) * w`. -/
  h8 : 8 * outIdx' + bits' = (i + 1) * w
  /-- Accumulator holds only `bits'` active bits. -/
  hacc : acc'.toNat < 2 ^ bits'
  /-- Output list length is preserved. -/
  hlen : outList.length = out0.length
  /-- Emitted bytes plus shifted accumulator equal `bitStream w (polyArrFn a) (i + 1)`. -/
  hval :
    bytesVal (byteAt outList) outIdx' + acc'.toNat * 2 ^ (8 * outIdx') =
      bitStream w (polyArrFn a) (i + 1)

section

variable {ℓ : Secrecy}

-- Constant-time variable-width bit packing (`1 ≤ w ≤ 20`) from 256 coefficients to `32 * w` bytes.
public mp def packBits (a : &Arr (Labeled ℓ UInt64) 256) (out : &mut [Labeled ℓ UInt8])
  (w : usize) requires
  1 ≤ w ∧ w ≤ 20 ∧ 32 * w ≤ out.len ∧ ∀ j, (hj : j < 256) → (a[j]'hj).toNat < 2 ^ w ensures
  bytesVal (byteAt out'.toList) (32 * w) = bitStream w (polyArrFn a) 256 ∧
    out'.toList.length = out.toList.length :
  Unit := do
  let mut acc : Labeled ℓ UInt64 := 0
  let mut bits : usize := 0
  let mut outIdx : usize := 0
  for i in 0...<256
      invariant pref _ =>
      PackOuterState a out.toList.length w pref.length outIdx' bits' out'.toList acc' do
    acc := acc ||| (a[i] <<< bits.toUInt64)
    bits := bits + w
    for _k in 0...<3
        invariant kpref _ =>
        PackInnerState a out.toList w i kpref.length outIdx' bits' out'.toList acc' do
      if 8 ≤ bits then
        out[outIdx] := (acc &&& 255).toUInt8
        acc := acc >>> 8
        bits := bits - 8
        outIdx := outIdx + 1

/-- Proof-only evidence for pushing coefficient `i` into the `packBits` bit buffer. -/
private structure PackPushHyps (a : Vector UInt64 256) (outLen w i outIdx' bits' : Nat)
    (outList : List UInt8) (acc' : UInt64) : Prop where
  /-- Coefficient index is below 256. -/
  hi : i < 256
  /-- Bit width `w` is at most 20. -/
  hw : w ≤ 20
  /-- Coefficient `a[i]` fits in `w` bits. -/
  ha_lt : (a[i]'hi).toNat < 2 ^ w
  /-- Buffered bit count before pushing is below 8. -/
  hbits : bits' < 8
  /-- Total bits emitted so far equals `i * w`. -/
  h8 : 8 * outIdx' + bits' = i * w
  /-- Accumulator holds only `bits'` active bits. -/
  hacc : acc'.toNat < 2 ^ bits'
  /-- Output list length is preserved. -/
  hlen : outList.length = outLen
  /-- Emitted bytes plus shifted accumulator equal `bitStream w (polyArrFn a) i`. -/
  hval :
    bytesVal (byteAt outList) outIdx' + acc'.toNat * 2 ^ (8 * outIdx') = bitStream w (polyArrFn a) i

private theorem packBits_push_coeff {a : Vector UInt64 256} {w i outIdx' bits' : Nat}
    {out0 outList : List UInt8} {acc' : UInt64}
    (h : PackPushHyps a out0.length w i outIdx' bits' outList acc') :
    PackInnerState a out0 w i 0 outIdx' (bits' + w) outList
      (acc' ||| (a[i]'h.hi) <<< UInt64.ofNat bits') := by
  have hi := h.hi
  have hw := h.hw
  have ha_lt := h.ha_lt
  have hbits := h.hbits
  have h8 := h.h8
  have hacc := h.hacc
  have hbw : UInt64.toNat (UInt64.ofNat bits') % 64 = bits' := by
    simp
    omega
  have hsh_lt : (a[i]'hi).toNat * 2 ^ bits' < 2 ^ (bits' + w) := by
    have hm := Nat.mul_lt_mul_of_pos_right ha_lt (Nat.two_pow_pos bits')
    rwa [← Nat.pow_add, Nat.add_comm w bits'] at hm
  have hpow_le : 2 ^ (bits' + w) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
  have hsh_eq : ((a[i]'hi) <<< UInt64.ofNat bits').toNat = (a[i]'hi).toNat * 2 ^ bits' := by
    rw [UInt64.toNat_shiftLeft, hbw, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  have hacc_eq :
    (acc' ||| (a[i]'hi) <<< UInt64.ofNat bits').toNat =
      acc'.toNat + (a[i]'hi).toNat * 2 ^ bits' := by
    rw [UInt64.toNat_or, hsh_eq, nat_lor_disjoint _ _ _ hacc]
  have hpow : 2 ^ (bits' + w) = 2 ^ w * 2 ^ bits' := by rw [Nat.add_comm bits' w, Nat.pow_add]
  have hmul : (a[i]'hi).toNat * 2 ^ bits' + 2 ^ bits' ≤ 2 ^ w * 2 ^ bits' := by
    have := Nat.mul_le_mul_right (2 ^ bits') ha_lt
    rwa [Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul] at this
  have hp_eq : 2 ^ bits' * 2 ^ (8 * outIdx') = 2 ^ (i * w) := by
    rw [← Nat.pow_add, Nat.add_comm bits', h8]
  refine
    ⟨by omega, by
      rw [Nat.add_mul, Nat.one_mul]
      omega, by
      rw [hacc_eq]
      omega, h.hlen, ?_⟩
  rw [hacc_eq, Nat.add_mul, Nat.mul_assoc, hp_eq, ← Nat.add_assoc, h.hval]
  simp only [bitStream, polyArrFn, dite_eq_left hi, Nat.mod_eq_of_lt ha_lt]

private theorem packBits_emit_byte {a : Vector UInt64 256} {w i klen outIdx' bits' : Nat}
    {out0 outList : List UInt8} {acc' : UInt64} (hbounds : 8 ≤ bits' ∧ outIdx' < outList.length)
    (h : PackInnerState a out0 w i klen outIdx' bits' outList acc') :
    PackInnerState a out0 w i (klen + 1) (outIdx' + 1) (bits' - 8)
      (outList.set outIdx' (acc' &&& 255).toUInt8) (acc' >>> 8) := by
  have ⟨h8le, hidx⟩ := hbounds
  have hbits := h.hbits
  have h8 := h.h8
  have hacc := h.hacc
  have hlt : acc'.toNat / 2 ^ 8 < 2 ^ (bits' - 8) := by
    rw [Nat.div_lt_iff_lt_mul (by decide), ← Nat.pow_add, show bits' - 8 + 8 = bits' by omega]
    exact hacc
  have h256 : (2 ^ 8 : Nat) = 256 := by decide
  have hm8 : UInt64.toNat 8 % 64 = 8 := by decide
  have hbyte : ((acc' &&& 255).toUInt8).toNat = acc'.toNat % 256 := by
    rw [UInt64.toNat_toUInt8, UInt64.toNat_and, show (255 : UInt64).toNat = 2 ^ 8 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod, h256, Nat.mod_mod]
  have hsum : acc'.toNat % 256 + 256 * (acc'.toNat / 256) = acc'.toNat := by omega
  have hm :
    acc'.toNat / 256 * (2 ^ (8 * outIdx') * 256) =
      (256 * (acc'.toNat / 256)) * 2 ^ (8 * outIdx') := by
    rw [Nat.mul_comm (2 ^ (8 * outIdx')) 256, ← Nat.mul_assoc, Nat.mul_comm _ 256]
  refine
    ⟨by omega, by omega, by
      simpa only [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow, hm8] using hlt, by
      simpa only [List.length_set] using h.hlen, ?_⟩
  rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow, hm8, h256, bytesVal_set_eq _ _ _ hidx,
    hbyte, show 8 * (outIdx' + 1) = 8 * outIdx' + 8 by omega, Nat.pow_add, h256, hm,
    Nat.add_assoc (bytesVal (byteAt outList) outIdx'), ← Nat.add_mul, hsum]
  exact h.hval

private theorem packBits_pre_coeff {a : Vector UInt64 256} {out : Slice UInt8} {w : usize}
    (h : packBits.Pre a out w) {j : Nat} (hj : j < 256) : (a[j]'hj).toNat < 2 ^ w := by
  dsimp only [packBits.Pre] at h
  grind

private theorem packBits_outer_len {a : Vector UInt64 256} {outLen w i n klen oi bi o0 b0 : Nat}
    {l l0 : List UInt8} {acc acc0 : UInt64} (_hinner : PackInnerState a l0 w i klen oi bi l acc)
    (houter : PackOuterState a outLen w n o0 b0 l0 acc0) : l0.length = outLen :=
  houter.hlen

private theorem packBits_inner_exit {a : Vector UInt64 256} {outLen w i outIdx' bits' o0 b0 : Nat}
    {outList out0 : List UInt8} {acc' a0 : UInt64}
    (houter : PackOuterState a outLen w i o0 b0 out0 a0)
    (hinner : PackInnerState a out0 w i 3 outIdx' bits' outList acc') :
    PackOuterState a outLen w (i + 1) outIdx' bits' outList acc' := by
  have _ := hinner.hbits
  exact ⟨by omega, hinner.h8, hinner.hacc, hinner.hlen.trans houter.hlen, hinner.hval⟩

mp prove packBits by
  intro a out w
  mp_vcgen
  mp_case obligation =>
    exfalso
    have := out.bounded
    try have _ := hinv.hbits
    try have _ := hinv.h8
    try have _ := hinv.hlen
    try have _ := packBits_outer_len hinv (by assumption)
    simp_all [packBits.Pre, Slice.len, sizeMax, Scalar.toNat_usize, Scalar.toNat_u64,
      Scalar.bound_usize]
    all_goals try omega
    all_goals
      ( try (have _hsp := Range.split_usize hsplit)
        try (have hmw : (i + 1) * w ≤ 256 * w := Nat.mul_le_mul_right w (by omega))
        try (have hand : acc'.toNat &&& 255 < 256 := nat_and_255_lt _)
        omega)
  mp_case loop_entry.i => exact ⟨by decide, by simp, by simp, rfl, by simp [bytesVal, bitStream]⟩
  mp_case loop_entry._k =>
    obtain ⟨rfl, _⟩ := Range.split_usize hsplit
    have hcoeff := packBits_pre_coeff h_pre (j := pref.length) (by omega)
    simp only [packBits.Pre, Scalar.toNat_usize, Scalar.toNat_u64, List.length_nil] at *
    exact
      packBits_push_coeff ⟨‹_›, by omega, hcoeff, hinv.hbits, hinv.h8, hinv.hacc, rfl, hinv.hval⟩
  mp_case loop_step._k.then =>
    obtain ⟨_, _⟩ := Range.split_usize hsplit
    have _ := hinv.hbits
    have _ := hinv.h8
    have _ := hinv.hlen
    have _ := packBits_outer_len hinv (by assumption)
    simp only [packBits.Pre, Slice.len, Scalar.toNat_usize, Scalar.toNat_u64, Vector.toList_set,
      List.length_append, List.length_singleton, decide_eq_true_eq, Nat.zero_add] at *
    exact packBits_emit_byte ⟨by omega, by omega⟩ hinv
  mp_case loop_step._k.else =>
    obtain ⟨_, _⟩ := Range.split_usize hsplit
    have _ := hinv.hbits
    simp only [List.length_append, List.length_singleton, decide_eq_true_eq] at *
    exact ⟨by omega, hinv.h8, hinv.hacc, hinv.hlen, hinv.hval⟩
  mp_case loop_exit._k =>
    simp only [length_range_usize] at hinv
    obtain ⟨rfl, _⟩ := Range.split_usize hsplit
    simp only [List.length_append, List.length_singleton]
    exact packBits_inner_exit (by assumption) hinv
  mp_case loop_exit.i =>
    simp only [packBits.Post, length_range_usize] at *
    have hbits := hinv.hbits
    have h8 := hinv.h8
    have hacc := hinv.hacc
    have hval := hinv.hval
    have hw0 : bits' = 0 ∧ outIdx' = 32 * w := by omega
    rw [hw0.1] at hacc
    have ha0 : acc'.toNat = 0 := by simpa using hacc
    rw [hw0.2, ha0, Nat.zero_mul, Nat.add_zero] at hval
    exact ⟨hval, hinv.hlen⟩

/-- Proof-only outer loop invariant of `unpackBits` after emitting `n` coefficients. -/
private structure UnpackOuterState (inp : Slice UInt8) (out outNew : Vector UInt64 256)
    (w n inIdx' bitsNew : Nat) (accNew : UInt64) : Prop where
  /-- Remaining buffered bit count is below 8. -/
  hbits : bitsNew < 8
  /-- Byte cursor does not exceed `32 * w`. -/
  hin_le : inIdx' ≤ 32 * w
  /-- Total bits consumed matches `n * w + bitsNew`. -/
  h8 : 8 * inIdx' = n * w + bitsNew
  /-- Shifted accumulator holds at most `bitsNew` active bits. -/
  hacc_lt : accNew.toNat < 2 ^ bitsNew
  /-- Shifted accumulator matches the remaining `bytesVal` suffix. -/
  hacc_eq : accNew.toNat = bytesVal (byteAt inp.toList) inIdx' / 2 ^ (n * w)
  /-- Emitted prefix of `outNew` matches `unpackBitsSpec`. -/
  hout :
    ∀ j (hj : j < 256),
      (outNew[j]'hj).toNat =
        if j < n then unpackBitsSpec w (byteAt inp.toList) j else (out[j]'hj).toNat

/-- Proof-only evidence capturing the inner bit-buffer refill invariant of `unpackBits`. -/
private structure UnpackInnerInv (inp : Slice UInt8) (w i inIdx' bits' klen : Nat) (acc' : UInt64) :
    Prop where
  /-- Outer coefficient index is below 256. -/
  hi : i < 256
  /-- Buffered bit count stays below `w + 8`. -/
  hbits : bits' < w + 8
  /-- Either `w` bits are ready or at least `8 * klen` bits have been loaded. -/
  hk_or : w ≤ bits' ∨ 8 * klen ≤ bits'
  /-- Byte cursor does not exceed `32 * w`. -/
  hin_le : inIdx' ≤ 32 * w
  /-- Total bits consumed equals `i * w + bits'`. -/
  h8 : 8 * inIdx' = i * w + bits'
  /-- Accumulator holds only `bits'` active bits. -/
  hacc_lt : acc'.toNat < 2 ^ bits'
  /-- Accumulator equals the shifted prefix of `bytesVal`. -/
  hacc_eq : acc'.toNat = bytesVal (byteAt inp.toList) inIdx' / 2 ^ (i * w)

-- Constant-time variable-width bit unpacking (`1 ≤ w ≤ 20`) from `32 * w` bytes to 256
-- coefficients.
public mp def unpackBits (inp : &[Labeled ℓ UInt8]) (out : &mut Arr (Labeled ℓ UInt64) 256)
  (w : usize) requires 1 ≤ w ∧ w ≤ 20 ∧ 32 * w ≤ inp.len ensures
  (∀ j, (hj : j < 256) → (out'[j]'hj).toNat = unpackBitsSpec w (byteAt inp.toList) j) ∧
    ∀ j, (hj : j < 256) → (out'[j]'hj).toNat < 2 ^ w :
  Unit := do
  let mask : UInt64 := (1 <<< w.toUInt64) -% 1
  let mut acc : Labeled ℓ UInt64 := 0
  let mut bits : usize := 0
  let mut inIdx : usize := 0
  for i in 0...<256
      invariant pref _ => UnpackOuterState inp out out' w pref.length inIdx' bits' acc' do
    for _k in 0...<3
        invariant kpref _ => UnpackInnerInv inp w i inIdx' bits' kpref.length acc' do
      if bits < w then
        acc := acc ||| (inp[inIdx].toUInt64 <<< bits.toUInt64)
        bits := bits + 8
        inIdx := inIdx + 1
    out[i] := acc &&& mask
    acc := acc >>> w.toUInt64
    bits := bits - w

/-- Proof-only evidence for absorbing one input byte in `unpackBits`. -/
private structure UnpackAbsorbHyps (inp : Slice UInt8) (w inIdx' bits' : Nat) : Prop where
  /-- Byte cursor is inside `inp`. -/
  hin_lt : inIdx' < inp.toList.length
  /-- Refill guard: fewer than `w` bits are buffered. -/
  hbits_lt : bits' < w
  /-- Buffered bit count fits in a 64-bit word. -/
  hbits_le : bits' ≤ 64
  /-- Bit width `w` is at most 20. -/
  hw_le : w ≤ 20

private theorem unpackBits_absorb_byte {inp : Slice UInt8} {w i inIdx' bits' klen : Nat}
    {acc' : UInt64} (hinv : UnpackInnerInv inp w i inIdx' bits' klen acc')
    (hstep : UnpackAbsorbHyps inp w inIdx' bits') :
    UnpackInnerInv inp w i (inIdx' + 1) (bits' + 8) (klen + 1)
      (acc' |||
        (inp.toVector[0 + inIdx']'(by simpa [Slice.len] using hstep.hin_lt)).toUInt64 <<<
          UInt64.ofNat bits') := by
  have hi := hinv.hi
  have hk_or := hinv.hk_or
  have hin_le := hinv.hin_le
  have h8 := hinv.h8
  have hacc_lt := hinv.hacc_lt
  have hacc_eq := hinv.hacc_eq
  have hin_lt := hstep.hin_lt
  have hbits_lt := hstep.hbits_lt
  have hbits_le := hstep.hbits_le
  have hw_le := hstep.hw_le
  have hin_v : 0 + inIdx' < inp.len := by simpa [Slice.len] using hin_lt
  have hbmod : UInt64.toNat (UInt64.ofNat bits') % 64 = bits' := by
    simp
    omega
  have hb_lt : (inp.toList[inIdx']).toNat < 256 := UInt8.toNat_lt _
  have hpow_le : 2 ^ (bits' + 8) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
  have hbat : byteAt inp.toList inIdx' = (inp.toList[inIdx']).toNat := by
    simp [byteAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hin_lt]
  have hv : (inp.toVector[0 + inIdx']'hin_v) = inp.toList[inIdx'] := by simp [Slice.toVector]
  have hsh :
    (inp.toVector[0 + inIdx']'hin_v).toNat * 2 ^ ((UInt64.ofNat bits').toNat % 64) % 2 ^ 64 =
      byteAt inp.toList inIdx' * 2 ^ bits' := by
    have hm := Nat.mul_lt_mul_of_pos_right hb_lt (Nat.two_pow_pos bits')
    rw [show 256 = 2 ^ 8 by decide, ← Nat.pow_add, Nat.add_comm 8 bits'] at hm
    rw [hv, hbmod, Nat.mod_eq_of_lt (by omega), hbat]
  have hsum_eq :
    acc'.toNat ||| byteAt inp.toList inIdx' * 2 ^ bits' =
      acc'.toNat + byteAt inp.toList inIdx' * 2 ^ bits' :=
    nat_lor_disjoint _ _ _ hacc_lt
  have hbat2 : byteAt inp.toList inIdx' < 2 ^ 8 := by
    rw [hbat]
    exact hb_lt
  have hm2 := Nat.mul_le_mul_right (2 ^ bits') hbat2
  rw [Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul,
    show 2 ^ 8 * 2 ^ bits' = 2 ^ (bits' + 8) by rw [Nat.add_comm bits' 8, Nat.pow_add]] at hm2
  have hlt_acc :
    (acc' ||| (inp.toVector[0 + inIdx']'hin_v).toUInt64 <<< UInt64.ofNat bits').toNat <
      2 ^ (bits' + 8) := by
    rw [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt8.toNat_toUInt64, Nat.shiftLeft_eq, hsh,
      hsum_eq]
    omega
  have hp : 2 ^ (8 * inIdx') = 2 ^ bits' * 2 ^ (i * w) := by rw [h8, Nat.add_comm, Nat.pow_add]
  have hacc_eq' :
    (acc' ||| (inp.toVector[0 + inIdx']'hin_v).toUInt64 <<< UInt64.ofNat bits').toNat =
      bytesVal (byteAt inp.toList) (inIdx' + 1) / 2 ^ (i * w) := by
    rw [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt8.toNat_toUInt64, Nat.shiftLeft_eq, hsh,
      hsum_eq, bytesVal, byteAt, Nat.mod_eq_of_lt (UInt8.toNat_lt _), hp, ← Nat.mul_assoc,
      Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), hacc_eq]
  have hk_or' : w ≤ bits' + 8 ∨ 8 * (klen + 1) ≤ bits' + 8 := by rcases hk_or with hw | hk <;> omega
  have _hmw : (i + 1) * w ≤ 256 * w := Nat.mul_le_mul_right w (by omega)
  have _haddw : (i + 1) * w = i * w + 1 * w := Nat.add_mul i 1 w
  refine ⟨hi, by omega, hk_or', by omega, by omega, hlt_acc, hacc_eq'⟩

/-- Proof-only evidence for emitting one unpacked coefficient in `unpackBits`. -/
private structure UnpackEmitHyps (inp : Slice UInt8) (out out' : Vector UInt64 256)
    (w plen inIdx' bits' klen : Nat) (acc' : UInt64) : Prop where
  /-- Inner refill loop invariant holds at exit. -/
  hinv : UnpackInnerInv inp w plen inIdx' bits' klen acc'
  /-- Previously emitted coefficients match `unpackBitsSpec`. -/
  hprev :
    ∀ j (hj : j < 256),
      (out'[j]'hj).toNat =
        if j < plen then unpackBitsSpec w (byteAt inp.toList) j else (out[j]'hj).toNat
  /-- Bit width is at least 1. -/
  hw_pos : 1 ≤ w
  /-- Bit width is at most 20. -/
  hw_le : w ≤ 20
  /-- At least 3 refill iterations ran. -/
  hklen : 3 ≤ klen
  /-- Buffered bit count fits in a 64-bit word. -/
  hbits_le : bits' ≤ 64

private theorem unpackBits_emit_coeff {inp : Slice UInt8} {out out' : Vector UInt64 256}
    {w plen inIdx' bits' klen : Nat} {acc' : UInt64}
    (h : UnpackEmitHyps inp out out' w plen inIdx' bits' klen acc') :
    UnpackOuterState inp out (out'.set plen (acc' &&& (1 <<< UInt64.ofNat w - 1)) h.hinv.hi) w
      (plen + 1) inIdx' (bits' - w) (acc' >>> UInt64.ofNat w) := by
  have hplen := h.hinv.hi
  have hbits_lt := h.hinv.hbits
  have hk_or := h.hinv.hk_or
  have hin_le := h.hinv.hin_le
  have h8 := h.hinv.h8
  have hacc_lt := h.hinv.hacc_lt
  have hacc_eq := h.hinv.hacc_eq
  have hprev := h.hprev
  have hw_pos := h.hw_pos
  have hw_le := h.hw_le
  have hklen := h.hklen
  have hbits_le := h.hbits_le
  have _hw_le : w ≤ bits' := by rcases hk_or with _hw | _hk <;> omega
  have hwm : UInt64.toNat (UInt64.ofNat w) % 64 = w := by
    simp
    omega
  have h1lt : 2 ^ w ≤ 2 ^ 20 := Nat.pow_le_pow_right (by decide) hw_le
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
  have hsplit_b :
    bytesVal (byteAt inp.toList) (32 * w) / 2 ^ (plen * w) % 2 ^ w = acc'.toNat % 2 ^ w := by
    obtain ⟨hi, hsp⟩ := bytesVal_split (byteAt inp.toList) inIdx' (32 * w) hin_le
    have hexp : 2 ^ (8 * inIdx') = 2 ^ (bits' - w) * 2 ^ w * 2 ^ (plen * w) := by
      rw [h8, show plen * w + bits' = (bits' - w) + w + plen * w by omega, Nat.pow_add, Nat.pow_add]
    rw [hsp, hexp, ← Nat.mul_assoc hi _ _, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), ← hacc_eq,
      ← Nat.mul_assoc hi _ _, Nat.add_mul_mod_self_right]
  have hdiv_w :
    (acc' >>> UInt64.ofNat w).toNat =
      bytesVal (byteAt inp.toList) inIdx' / 2 ^ ((plen + 1) * w) := by
    rw [UInt64.toNat_shiftRight, hwm, Nat.shiftRight_eq_div_pow, hacc_eq, Nat.div_div_eq_div_mul, ←
      Nat.pow_add, show plen * w + w = (plen + 1) * w by rw [Nat.add_mul, Nat.one_mul]]
  have hacc_lt' : (acc' >>> UInt64.ofNat w).toNat < 2 ^ (bits' - w) := by
    rw [UInt64.toNat_shiftRight, hwm, Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul hpos, ←
      Nat.pow_add, show bits' - w + w = bits' by omega]
    exact hacc_lt
  refine ⟨by omega, hin_le, ?_, hacc_lt', hdiv_w, ?_⟩
  · rw [Nat.add_mul, Nat.one_mul]
    omega
  · intro j hj
    by_cases hjp : j = plen
    · subst hjp
      simp only [Vector.getElem_set_self, hand_eq, hsplit_b, unpackBitsSpec]
      simp
    · simp only [Vector.getElem_set_ne _ _ (by omega : plen ≠ j), hprev j hj]
      have : (j < plen + 1) = (j < plen) := propext ⟨fun _ => by omega, fun _ => by omega⟩
      simp [this]

private theorem one_le_shl_u64 {w : Nat} (hw : w ≤ 20) : (1 : UInt64) ≤ 1 <<< UInt64.ofNat w := by
  have hsh : ((1 : UInt64) <<< UInt64.ofNat w).toNat = 2 ^ w := by
    have _ := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hw
    rw [UInt64.toNat_shiftLeft,
      show (UInt64.ofNat w).toNat % 64 = w from by
        simp
        omega,
      show (1 : UInt64).toNat = 1 by decide, Nat.shiftLeft_eq, Nat.one_mul,
      Nat.mod_eq_of_lt (by omega)]
  have hpos : 0 < 2 ^ w := Nat.two_pow_pos w
  simp [UInt64.le_iff_toNat_le, hsh]
  omega

private theorem unpackBits_exit_post {inp : Slice UInt8} {out out' : Vector UInt64 256}
    {w inIdx' bits' : Nat} {acc' : UInt64}
    (hinv : UnpackOuterState inp out out' w 256 inIdx' bits' acc') :
    (∀ j, (hj : j < 256) → (out'[j]'hj).toNat = unpackBitsSpec w (byteAt inp.toList) j) ∧
      ∀ j, (hj : j < 256) → (out'[j]'hj).toNat < 2 ^ w := by
  refine ⟨fun j hj => by simpa [hj] using hinv.hout j hj, fun j hj => ?_⟩
  have heq := hinv.hout j hj
  simp only [hj, ↓reduceIte, unpackBitsSpec] at heq
  rw [heq]
  exact Nat.mod_lt _ (Nat.two_pow_pos w)

mp prove unpackBits by
  intro inp out w
  mp_vcgen
  mp_case obligation =>
    exfalso
    have := inp.bounded
    try have _ := hinv.hi
    try have _ := hinv.hbits
    try have _ := hinv.hk_or
    try have _ := hinv.hin_le
    try have _ := hinv.h8
    simp_all [unpackBits.Pre, Slice.len, sizeMax, Scalar.toNat_usize, Scalar.toNat_u64,
      Scalar.bound_usize, length_range_usize]
    all_goals
      (first
        | exact h_pre.2.1
        | omega
        | ( have _hmw : (i + 1) * w ≤ 256 * w := Nat.mul_le_mul_right w (by omega)
            have _ := Nat.add_mul i 1 w
            omega)
        | ( have _ := one_le_shl_u64 h_pre.2.1
            omega))
  mp_case loop_entry.i =>
    exact ⟨by decide, by omega, by simp, by simp, by simp [bytesVal], fun j hj => by simp⟩
  mp_case loop_entry._k =>
    obtain ⟨rfl, _⟩ := Range.split_usize hsplit
    have _ := hinv.hbits
    exact ⟨by omega, by omega, Or.inr (by simp), hinv.hin_le, hinv.h8, hinv.hacc_lt, hinv.hacc_eq⟩
  mp_case loop_step._k.then =>
    obtain ⟨_, _⟩ := Range.split_usize hsplit
    have _ := hinv.hi
    have _ := hinv.hbits
    have _ := hinv.hin_le
    have _ := hinv.h8
    simp only [unpackBits.Pre, Slice.len, Scalar.toNat_usize, Scalar.toNat_u64, List.length_append,
      List.length_singleton, decide_eq_true_eq] at *
    exact unpackBits_absorb_byte hinv ⟨by omega, by assumption, by omega, h_pre.2.1⟩
  mp_case loop_step._k.else =>
    obtain ⟨_, _⟩ := Range.split_usize hsplit
    simp only [List.length_append, List.length_singleton, decide_eq_true_eq] at *
    exact ⟨hinv.hi, hinv.hbits, Or.inl (by omega), hinv.hin_le, hinv.h8, hinv.hacc_lt, hinv.hacc_eq⟩
  mp_case loop_exit._k =>
    obtain ⟨rfl, _⟩ := Range.split_usize hsplit
    have houter := ‹UnpackOuterState inp out out' w pref.length _ _ _›
    have _ := hinv.hbits
    simp only [unpackBits.Pre, Scalar.toNat_usize, Scalar.toNat_u64, List.length_append,
      List.length_singleton, length_range_usize] at *
    exact unpackBits_emit_coeff ⟨hinv, houter.hout, h_pre.1, h_pre.2.1, by decide, by omega⟩
  mp_case loop_exit.i =>
    simp only [unpackBits.Post, length_range_usize] at *
    exact unpackBits_exit_post hinv

/-- Re-exported 24-round Keccak-f[1600] permutation specification from `Sha3`. -/
public abbrev keccakF1600Spec :=
  Sha3.keccakF1600Spec

/-- Re-exported incremental SHAKE sponge state from `Sha3`. -/
public abbrev ShakeState :=
  Sha3.ShakeState

/-- Re-exported initial incremental SHAKE sponge state from `Sha3`. -/
public abbrev ShakeState.init :=
  Sha3.ShakeState.init

/-- Re-exported single-byte SHAKE absorb specification from `Sha3`. -/
public abbrev shakeAbsorbByteSpec :=
  Sha3.shakeAbsorbByteSpec

/-- Re-exported slice SHAKE absorb specification from `Sha3`. -/
public abbrev shakeAbsorbSliceSpec :=
  Sha3.shakeAbsorbSliceSpec

/-- Re-exported SHAKE finalization specification from `Sha3`. -/
public abbrev shakeFinalSpec :=
  Sha3.shakeFinalSpec

/-- Re-exported single-byte SHAKE squeeze specification from `Sha3`. -/
public abbrev shakeSqueezeByteSpec :=
  Sha3.shakeSqueezeByteSpec

/-- Re-exported multi-byte SHAKE squeeze specification from `Sha3`. -/
public abbrev shakeSqueezeSpec :=
  Sha3.shakeSqueezeSpec

/-- Re-exported streaming SHAKE XOF specification from `Sha3`. -/
public abbrev shakeXofSpec :=
  Sha3.shakeXofSpec

/-- Re-exported FIPS 202 SHAKE128 specification from `Sha3`. -/
public abbrev shake128Spec :=
  Sha3.shake128Spec

/-- Re-exported FIPS 202 SHAKE256 specification from `Sha3`. -/
public abbrev shake256Spec :=
  Sha3.shake256Spec

private theorem vec_getD_eq {α : Type} {n : Nat} (v : Vector α n) (i : Nat) (hi : i < n) (d : α) :
    v.toList.getD i d = v[i]'hi := by simp [List.getD_eq_getElem?_getD, hi]

private theorem list_take_succ_eq_append {α : Type} (xs : List α) (n : Nat) (h : n < xs.length) :
    xs.take (n + 1) = xs.take n ++ [xs[n]] := by
  induction n generalizing xs with
  | zero =>
    cases xs with
    | nil => simp at h
    | cons _ _ => simp
  | succ n ih =>
    cases xs with
    | nil => simp at h
    | cons x xs =>
      simp only [List.take_succ_cons, List.getElem_cons_succ, List.cons_append]
      have h' : n < xs.length := by
        simp at h
        omega
      rw [ih xs h']

private theorem list_take_set_eq_take_append {α : Type} (xs : List α) (n : Nat) (v : α)
    (h : n < xs.length) : (xs.set n v).take (n + 1) = xs.take n ++ [v] := by
  induction n generalizing xs with
  | zero =>
    cases xs with
    | nil => simp at h
    | cons _ _ => simp
  | succ n ih =>
    cases xs with
    | nil => simp at h
    | cons x xs =>
      simp only [List.set_cons_succ, List.take_succ_cons, List.cons_append]
      have h' : n < xs.length := by
        simp at h
        omega
      rw [ih xs h']

-- Full 24-round Keccak-f[1600] state permutation delegating to `Sha3.keccakF1600`.
public mp def keccakPermute (st : &mut Arr (Labeled ℓ UInt64) 25) requires True ensures
  st'.toList = keccakF1600Spec st.toList : Unit := Sha3.keccakF1600 (&mut st)

mp prove keccakPermute by
  intro st
  mp_vcgen
  all_goals
    simp_all [keccakPermute.Pre, keccakPermute.Post, Sha3.keccakF1600.Pre, Sha3.keccakF1600.Post,
      keccakF1600Spec]

-- FIPS 202 SHAKE128 over byte slices of at most `maxMsgLen` bytes delegating to `Sha3.shake128`.
public mp def shake128 (inp : &[Labeled ℓ UInt8]) (out : &mut [Labeled ℓ UInt8]) requires
  inp.len ≤ maxMsgLen ∧ out.len ≤ maxMsgLen ensures
  out'.toList.length = out.toList.length ∧ out'.toList = shake128Spec inp.toList out.len : Unit :=
  Sha3.shake128 inp (&mut out)

mp prove shake128 by
  intro inp out
  mp_vcgen
  all_goals have := inp.bounded
  all_goals have := out.bounded
  all_goals
    simp_all [shake128.Pre, shake128.Post, Sha3.shake128.Pre, Sha3.shake128.Post, shake128Spec,
      Slice.len, sizeMax, maxMsgLen, Sha3.maxMsgLen, Sha3.maxOutLen, Vector.length_toList,
      Slice.toList_ofVector]
  all_goals
    ( have hblen := congrArg List.length ‹_ = Sha3.shake128Spec inp.toList out.toList.length›
      simp only [Vector.length_toList, ‹_ = out.toList›] at hblen
      exact hblen.symm)

-- FIPS 202 SHAKE256 over byte slices of at most `maxMsgLen` bytes delegating to `Sha3.shake256`.
public mp def shake256 (inp : &[Labeled ℓ UInt8]) (out : &mut [Labeled ℓ UInt8]) requires
  inp.len ≤ maxMsgLen ∧ out.len ≤ maxMsgLen ensures
  out'.toList.length = out.toList.length ∧ out'.toList = shake256Spec inp.toList out.len : Unit :=
  Sha3.shake256 inp (&mut out)

mp prove shake256 by
  intro inp out
  mp_vcgen
  all_goals have := inp.bounded
  all_goals have := out.bounded
  all_goals
    simp_all [shake256.Pre, shake256.Post, Sha3.shake256.Pre, Sha3.shake256.Post, shake256Spec,
      Slice.len, sizeMax, maxMsgLen, Sha3.maxMsgLen, Sha3.maxOutLen, Vector.length_toList,
      Slice.toList_ofVector]
  all_goals
    ( have hblen := congrArg List.length ‹_ = Sha3.shake256Spec inp.toList out.toList.length›
      simp only [Vector.length_toList, ‹_ = out.toList›] at hblen
      exact hblen.symm)

/-- `n`-fold left-associated iteration (`iterateN f (n + 1) x = f (iterateN f n x)`). -/
public def iterateN {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => f (iterateN f n x)

private theorem iterateN_succ {α : Type _} (f : α → α) (n : Nat) (x : α) :
    iterateN f (n + 1) x = f (iterateN f n x) :=
  rfl

def rejNTTPolyStep (acc : List UInt64 × Nat × ShakeState) : List UInt64 × Nat × ShakeState :=
  let (coeffs, cnt, s) := acc
  if cnt < 256 then
    let (b0, s1) := shakeSqueezeByteSpec 168 s
    let (b1, s2) := shakeSqueezeByteSpec 168 s1
    let (b2, s3) := shakeSqueezeByteSpec 168 s2
    let t := b0.toUInt64 ||| (b1.toUInt64 <<< 8) ||| ((b2 &&& 0x7f).toUInt64 <<< 16)
    if t < q then (coeffs.set cnt t, cnt + 1, s3) else (coeffs, cnt, s3)
  else (coeffs, cnt, s)

/-- Three-byte 23-bit sample candidate assembled by `RejNTTPoly`. -/
private def rejSampleWord (b0 b1 b2 : UInt8) : UInt64 :=
  b0.toUInt64 ||| b1.toUInt64 <<< 8 ||| (b2 &&& 0x7f).toUInt64 <<< 16

/-- Proof-only evidence that three consecutive SHAKE128 squeezes yield `(b0, b1, b2)`. -/
private structure RejSqueeze3 (s s1 s2 s3 : ShakeState) (b0 b1 b2 : UInt8) : Prop where
  /-- First squeezed byte and successor state. -/
  h0 : shakeSqueezeByteSpec 168 s = (b0, s1)
  /-- Second squeezed byte and successor state. -/
  h1 : shakeSqueezeByteSpec 168 s1 = (b1, s2)
  /-- Third squeezed byte and successor state. -/
  h2 : shakeSqueezeByteSpec 168 s2 = (b2, s3)

private theorem rejNTTPolyStep_lt {coeffs : List UInt64} {cnt : Nat} {s s1 s2 s3 : ShakeState}
    {b0 b1 b2 : UInt8} (hcnt : cnt < 256) (hsq : RejSqueeze3 s s1 s2 s3 b0 b1 b2) :
    rejNTTPolyStep (coeffs, cnt, s) =
      if rejSampleWord b0 b1 b2 < q then (coeffs.set cnt (rejSampleWord b0 b1 b2), cnt + 1, s3)
      else (coeffs, cnt, s3) := by
  simp [rejNTTPolyStep, rejSampleWord, hcnt, hsq.h0, hsq.h1, hsq.h2]

/-- Pure FIPS 204 Algorithm 30 (`RejNTTPoly`) specification. -/
public def rejNTTPolySpec (rho : List UInt8) (col row : Nat) : (Nat → Nat) × Bool :=
  let s0 :=
    shakeFinalSpec 168
      (shakeAbsorbByteSpec 168
        (shakeAbsorbByteSpec 168 (shakeAbsorbSliceSpec 168 ShakeState.init rho) (UInt8.ofNat col))
        (UInt8.ofNat row))
  let res := iterateN rejNTTPolyStep 1024 (List.replicate 256 0, 0, s0)
  (fun j => if j < 256 then (res.1.getD j 0).toNat else 0, res.2.1 == 256)

/-- Proof-only loop invariant for the rejection-sampling loop of `rejNTTPoly`. -/
private structure RejLoopInv (rho : Slice UInt8) (col row : UInt8) (out' : Vector UInt64 256)
    (st' : Vector UInt64 25) (cnt' pos' step : Nat) : Prop where
  /-- Accepted coefficient count does not exceed 256. -/
  hcnt : cnt' ≤ 256
  /-- Sponge byte position does not exceed the SHAKE128 rate 168. -/
  hpos : pos' ≤ 168
  /-- Output polynomial entries stay canonical modulo `q`. -/
  hvalid : PolyValid out'
  /-- Concrete state equals `iterateN rejNTTPolyStep step`. -/
  hstate :
    (out'.toList, cnt', ({ st := st'.toList, pos := pos' } : ShakeState)) =
      iterateN rejNTTPolyStep step
        (List.replicate 256 0, 0,
          shakeFinalSpec 168
            (shakeAbsorbByteSpec 168
              (shakeAbsorbByteSpec 168 (shakeAbsorbSliceSpec 168 ShakeState.init rho.toList) col)
              row))

-- FIPS 204 Algorithm 30 `RejNTTPoly`: rejection-sample an NTT polynomial from `rho || col || row`.
public mp def rejNTTPoly (rho : &[UInt8]) (col row : UInt8) (out : &mut Arr UInt64 256) requires
  rho.len = 32 ensures
  PolyValid out' ∧
    polyArrFn out' = (rejNTTPolySpec rho.toList col row).1 ∧
    result = (rejNTTPolySpec rho.toList col row).2 :
  Bool := do
  for p in 0...<256
      invariant pref _ =>
      (∀ j, (hj : j < 256) → j < pref.length → (out'[j]'hj).toNat < qNat) ∧
        out'.toList.take pref.length = List.replicate pref.length 0 do
    out[p] := 0
  let mut st : Arr UInt64 25 := .replicate _ 0
  let mut pos : usize := 0
  Sha3.shakeAbsorbSlice (&mut st) (&mut pos) 168 rho
  Sha3.shakeAbsorbByte (&mut st) (&mut pos) 168 col
  Sha3.shakeAbsorbByte (&mut st) (&mut pos) 168 row
  Sha3.shakeFinal (&mut st) (&mut pos) 168
  let mut cnt : usize := 0
  for _s in 0...<1024
      invariant pref _ => RejLoopInv rho col row out' st' cnt' pos' pref.length do
    if cnt < 256 then
      let b0 := Sha3.shakeSqueezeByte (&mut st) (&mut pos) 168
      let b1 := Sha3.shakeSqueezeByte (&mut st) (&mut pos) 168
      let b2 := Sha3.shakeSqueezeByte (&mut st) (&mut pos) 168
      let t := b0.toUInt64 ||| (b1.toUInt64 <<< 8) ||| ((b2 &&& 0x7f).toUInt64 <<< 16)
      if t < q then
        out[cnt] := t
        cnt := cnt + 1
  cnt == 256

/-- Proof-only evidence for one active iteration of `rejNTTPoly`. -/
private structure RejStepHyps (out' : Vector UInt64 256) (cnt' step : Nat)
    (s0 s1 s2 s3 : ShakeState) (b0 b1 b2 : UInt8) (init : List UInt64 × Nat × ShakeState) :
    Prop where
  /-- Current coefficient count is below 256. -/
  hlt : cnt' < 256
  /-- Loop state matches `iterateN rejNTTPolyStep step init`. -/
  hst : (out'.toList, cnt', s0) = iterateN rejNTTPolyStep step init
  /-- First squeezed byte from `s0`. -/
  hsb0 : (b0, s1) = shakeSqueezeByteSpec 168 s0
  /-- Second squeezed byte from `s1`. -/
  hsb1 : (b1, s2) = shakeSqueezeByteSpec 168 s1
  /-- Third squeezed byte from `s2`. -/
  hsb2 : (b2, s3) = shakeSqueezeByteSpec 168 s2

private theorem rejNTTPoly_step_lt {out' : Vector UInt64 256} {cnt' step : Nat}
    {s0 s1 s2 s3 : ShakeState} {b0 b1 b2 : UInt8} {init : List UInt64 × Nat × ShakeState}
    (h : RejStepHyps out' cnt' step s0 s1 s2 s3 b0 b1 b2 init) :
    (if (rejSampleWord b0 b1 b2).toNat < qNat then
          (out'.set cnt' (rejSampleWord b0 b1 b2) h.hlt).toList
        else out'.toList,
        if (rejSampleWord b0 b1 b2).toNat < qNat then cnt' + 1 else cnt', s3) =
      iterateN rejNTTPolyStep (step + 1) init := by
  rw [iterateN_succ]
  have hstEq : s0 = (iterateN rejNTTPolyStep step init).2.2 := congrArg (fun x => x.2.2) h.hst
  have hcntEq : cnt' = (iterateN rejNTTPolyStep step init).2.1 := congrArg (fun x => x.2.1) h.hst
  have houtEq : out'.toList = (iterateN rejNTTPolyStep step init).1 := congrArg Prod.fst h.hst
  have hsb0 := h.hsb0
  rw [hstEq] at hsb0
  have hcntLt : (iterateN rejNTTPolyStep step init).2.1 < 256 := by
    rw [← hcntEq]
    exact h.hlt
  rw [rejNTTPolyStep_lt hcntLt ⟨hsb0.symm, h.hsb1.symm, h.hsb2.symm⟩]
  by_cases ht : (rejSampleWord b0 b1 b2).toNat < qNat
  · have ht' : rejSampleWord b0 b1 b2 < q :=
      UInt64.lt_iff_toNat_lt.mpr (by simpa [qNat, q] using ht)
    rw [ite_eq_left ht, ite_eq_left ht, ite_eq_left ht', ← hcntEq, Vector.toList_set, ← houtEq]
  · have ht' : ¬rejSampleWord b0 b1 b2 < q :=
      mt UInt64.lt_iff_toNat_lt.mp (by simpa [qNat, q] using ht)
    rw [ite_eq_right ht, ite_eq_right ht, ite_eq_right ht', ← hcntEq, ← houtEq]

private theorem zero_poly_init_step {out' : Vector UInt64 256} {k : Nat} (hk : k < 256)
    (hval : ∀ j, (hj : j < 256) → j < k → (out'[j]'hj).toNat < qNat)
    (htake : out'.toList.take k = List.replicate k 0) :
    (∀ j, (hj : j < 256) → j < k + 1 → ((out'.set k 0 hk)[j]'hj).toNat < qNat) ∧
      (out'.set k 0 hk).toList.take (k + 1) = List.replicate (k + 1) 0 := by
  refine ⟨fun j hj hlt => ?_, ?_⟩
  · by_cases hjp : j = k
    · subst hjp
      simp only [Vector.getElem_set_self]
      decide
    · simp only [Vector.getElem_set_ne _ _ (by omega : k ≠ j)]
      exact hval j hj (by omega)
  · rw [Vector.toList_set,
      list_take_set_eq_take_append _ _ _
        (by
          simp [Vector.length_toList]
          omega),
      htake, ← List.replicate_succ']

private theorem rejNTTPoly_step_done {out' : Vector UInt64 256} {cnt' step : Nat} {s : ShakeState}
    {init : List UInt64 × Nat × ShakeState} (hge : ¬cnt' < 256)
    (hstate : (out'.toList, cnt', s) = iterateN rejNTTPolyStep step init) :
    (out'.toList, cnt', s) = iterateN rejNTTPolyStep (step + 1) init := by
  rw [iterateN_succ]
  have hcntEq : cnt' = (iterateN rejNTTPolyStep step init).2.1 := congrArg (fun x => x.2.1) hstate
  rw [rejNTTPolyStep, ← hcntEq, ite_eq_right hge]
  simp only [Prod.mk.injEq]
  exact ⟨congrArg Prod.fst hstate, trivial, congrArg (fun x => x.2.2) hstate⟩

private theorem rejNTTPoly_exit_eq {out' : Vector UInt64 256} {cnt' : Nat} {s : ShakeState}
    {rho : List UInt8} {col row : UInt8}
    (hstate :
      (out'.toList, cnt', s) =
        iterateN rejNTTPolyStep 1024
          (List.replicate 256 0, 0,
            shakeFinalSpec 168
              (shakeAbsorbByteSpec 168
                (shakeAbsorbByteSpec 168 (shakeAbsorbSliceSpec 168 ShakeState.init rho) col)
                row))) :
    polyArrFn out' = (rejNTTPolySpec rho col.toNat row.toNat).1 ∧
      (cnt' == 256) = (rejNTTPolySpec rho col.toNat row.toNat).2 := by
  refine ⟨?_, ?_⟩
  · have hres1 : out'.toList = (iterateN rejNTTPolyStep 1024 _).1 := congrArg Prod.fst hstate
    unfold rejNTTPolySpec
    simp only [UInt8.ofNat_toNat]
    generalize iterateN rejNTTPolyStep 1024 _ = res at hres1 ⊢
    funext j
    by_cases hj : j < 256
    · simp only [polyArrFn, hj, ↓reduceDIte, ↓reduceIte]
      rw [← hres1, vec_getD_eq]
    · simp only [polyArrFn, hj, ↓reduceDIte, ↓reduceIte]
  · have hres2 : cnt' = (iterateN rejNTTPolyStep 1024 _).2.1 := congrArg (fun x => x.2.1) hstate
    unfold rejNTTPolySpec
    simp only [UInt8.ofNat_toNat]
    generalize iterateN rejNTTPolyStep 1024 _ = res at hres2 ⊢
    rw [← hres2]

/-- Proof-only evidence for an accepted sampling step of `rejNTTPoly`. -/
private structure RejStepAcceptHyps (out' : Vector UInt64 256) (cnt' step : Nat) (b0 b1 b2 : UInt8)
    (s0 s1 s2 s3 : ShakeState) (init : List UInt64 × Nat × ShakeState) : Prop where
  /-- Current coefficient count is below 256. -/
  hcnt : cnt' < 256
  /-- Current output entries are canonical modulo `q`. -/
  hvalid : PolyValid out'
  /-- State tuple matches `step` iterations of `rejNTTPolyStep`. -/
  hstate : (out'.toList, cnt', s0) = iterateN rejNTTPolyStep step init
  /-- First squeezed byte matches `shakeSqueezeByteSpec`. -/
  hsb0 : (b0, s1) = shakeSqueezeByteSpec 168 s0
  /-- Second squeezed byte matches `shakeSqueezeByteSpec`. -/
  hsb1 : (b1, s2) = shakeSqueezeByteSpec 168 s1
  /-- Third squeezed byte matches `shakeSqueezeByteSpec`. -/
  hsb2 : (b2, s3) = shakeSqueezeByteSpec 168 s2
  /-- Sampled 23-bit word is strictly below `q = 8380417`. -/
  hlt : (rejSampleWord b0 b1 b2).toNat < (8380417 : UInt64).toNat

/-- Proof-only evidence for a rejected sampling step of `rejNTTPoly`. -/
private structure RejStepRejectHyps (out' : Vector UInt64 256) (cnt' step : Nat) (b0 b1 b2 : UInt8)
    (s0 s1 s2 s3 : ShakeState) (init : List UInt64 × Nat × ShakeState) : Prop where
  /-- Current coefficient count is below 256. -/
  hcnt : cnt' < 256
  /-- State tuple matches `step` iterations of `rejNTTPolyStep`. -/
  hstate : (out'.toList, cnt', s0) = iterateN rejNTTPolyStep step init
  /-- First squeezed byte matches `shakeSqueezeByteSpec`. -/
  hsb0 : (b0, s1) = shakeSqueezeByteSpec 168 s0
  /-- Second squeezed byte matches `shakeSqueezeByteSpec`. -/
  hsb1 : (b1, s2) = shakeSqueezeByteSpec 168 s1
  /-- Third squeezed byte matches `shakeSqueezeByteSpec`. -/
  hsb2 : (b2, s3) = shakeSqueezeByteSpec 168 s2
  /-- Sampled 23-bit word is at least `q = 8380417`. -/
  hge : ¬(rejSampleWord b0 b1 b2).toNat < (8380417 : UInt64).toNat

private theorem rejNTTPoly_step_accept {out' : Vector UInt64 256} {cnt' step : Nat}
    {b0 b1 b2 : UInt8} {s0 s1 s2 s3 : ShakeState} {init : List UInt64 × Nat × ShakeState}
    (h : RejStepAcceptHyps out' cnt' step b0 b1 b2 s0 s1 s2 s3 init) :
    PolyValid (out'.set cnt' (rejSampleWord b0 b1 b2) h.hcnt) ∧
      ((out'.set cnt' (rejSampleWord b0 b1 b2) h.hcnt).toList, cnt' + 1, s3) =
        iterateN rejNTTPolyStep (step + 1) init := by
  have hlt : (rejSampleWord b0 b1 b2).toNat < qNat := by
    have hq838 : (8380417 : UInt64).toNat = qNat := by decide
    simpa only [hq838] using h.hlt
  have hstep :=
    rejNTTPoly_step_lt (out' := out') (cnt' := cnt') (step := step)
      ⟨h.hcnt, h.hstate, h.hsb0, h.hsb1, h.hsb2⟩
  rw [ite_eq_left hlt, ite_eq_left hlt] at hstep
  exact ⟨polyValid_set h.hvalid h.hcnt hlt, hstep⟩

private theorem rejNTTPoly_step_reject {out' : Vector UInt64 256} {cnt' step : Nat}
    {b0 b1 b2 : UInt8} {s0 s1 s2 s3 : ShakeState} {init : List UInt64 × Nat × ShakeState}
    (h : RejStepRejectHyps out' cnt' step b0 b1 b2 s0 s1 s2 s3 init) :
    (out'.toList, cnt', s3) = iterateN rejNTTPolyStep (step + 1) init := by
  have hge : ¬(rejSampleWord b0 b1 b2).toNat < qNat := by
    have hq838 : (8380417 : UInt64).toNat = qNat := by decide
    simpa only [hq838] using h.hge
  have hstep :=
    rejNTTPoly_step_lt (out' := out') (cnt' := cnt') (step := step)
      ⟨h.hcnt, h.hstate, h.hsb0, h.hsb1, h.hsb2⟩
  rw [ite_eq_right hge, ite_eq_right hge] at hstep
  exact hstep

private theorem slice_len_of_vec_eq {n : Nat} {s : Slice UInt8} {v : Vector UInt8 n}
    (h : s.toList = Vector.toList v) : s.toList.length = n := by
  simpa only [Vector.length_toList] using congrArg List.length h

/-- Proof-only evidence for entering the rejection loop of `rejNTTPoly`. -/
private structure RejEntrySHyps (out' : Vector UInt64 256) (s0 s1 s2 s3 s4 : ShakeState)
    (rho x : Slice UInt8) (col row : UInt8) : Prop where
  /-- Zero-initialization loop produced `256` zero bytes. -/
  hzero : out'.toList.take 256 = List.replicate 256 0
  /-- Borrowed seed slice equals `rho`. -/
  hx : x.toList = rho.toList
  /-- Sponge absorbed `x`. -/
  habs : s1 = shakeAbsorbSliceSpec 168 s0 x.toList
  /-- Sponge absorbed `col`. -/
  hb1 : s2 = shakeAbsorbByteSpec 168 s1 col
  /-- Sponge absorbed `row`. -/
  hb2 : s3 = shakeAbsorbByteSpec 168 s2 row
  /-- Sponge finalized to `s4`. -/
  hfin : s4 = shakeFinalSpec 168 s3

private theorem rejNTTPoly_entry_s {out' : Vector UInt64 256} {s1 s2 s3 s4 : ShakeState}
    {rho x : Slice UInt8} {col row : UInt8}
    (h :
      RejEntrySHyps out' { st := (Vector.replicate 25 0).toList, pos := 0 } s1 s2 s3 s4 rho x col
        row) :
    (out'.toList, 0, s4) =
      (List.replicate 256 0, 0,
        shakeFinalSpec 168
          (shakeAbsorbByteSpec 168
            (shakeAbsorbByteSpec 168 (shakeAbsorbSliceSpec 168 ShakeState.init rho.toList) col)
            row)) := by
  have hzero : out'.toList = List.replicate 256 0 := by
    have hz := h.hzero
    rwa [List.take_of_length_le (by simp [Vector.length_toList])] at hz
  rw [hzero, h.hfin, h.hb2, h.hb1, h.habs, h.hx]
  rfl

mp prove rejNTTPoly by
  intro rho col row out
  mp_vcgen
  all_goals
    ( have := rho.bounded
      try have hinvS := ‹RejLoopInv rho col row out' st' cnt' pos' _›
      try have _ := hinvS.hcnt
      try have _ := hinvS.hpos
      simp only [rejNTTPoly.Pre, rejNTTPoly.Post, Sha3.shakeAbsorbSlice.Pre,
        Sha3.shakeAbsorbSlice.Post, Sha3.shakeAbsorbByte.Pre, Sha3.shakeAbsorbByte.Post,
        Sha3.shakeFinal.Pre, Sha3.shakeFinal.Post, Sha3.shakeSqueezeByte.Pre,
        Sha3.shakeSqueezeByte.Post, Sha3.shake128Rate, Sha3.shake256Rate, Sha3.maxMsgLen, Slice.len,
        sizeMax, Scalar.toNat_usize, Scalar.toNat_u64, Scalar.bound_usize, UInt64.lt_iff_toNat_lt,
        UInt8.ofNat_toNat, Nat.zero_add, List.length_nil, length_range_usize] at *
      try obtain ⟨rfl, _⟩ := Range.split_usize hsplit
      try simp only [List.length_append, List.length_singleton, decide_eq_true_eq] at *)
  mp_case obligation =>
    exfalso
    first
    | exact ‹¬_ < _› (by decide)
    | omega
  mp_case loop_entry.p => try simp
  mp_case loop_step.p => exact zero_poly_init_step (by omega) hinv.1 hinv.2
  mp_case
    pre.Millipede.Lib.Crypto.Sha3.shakeAbsorbSlice =>
    rw [(by assumption : x.toList = Vector.toList rho.toVector)]
    simp only [Vector.length_toList, Slice.len]
    exact ⟨Or.inl trivial, by omega, by omega⟩
  mp_case loop_entry._s =>
    exact
      ⟨by omega, by omega, fun j hj => hinv.1 j hj (by omega),
        rejNTTPoly_entry_s
          ⟨hinv.2, by assumption, h_shakeAbsorbSlice.2, h_shakeAbsorbByte.2, h_shakeAbsorbByte_2.2,
            h_shakeFinal.2⟩⟩
  mp_case
    loop_step._s.then.then =>
    have hres :=
      rejNTTPoly_step_accept
        ⟨‹cnt' < 256›, hinvS.hvalid, hinvS.hstate, h_shakeSqueezeByte.2, h_shakeSqueezeByte_2.2,
          h_shakeSqueezeByte_3.2, h_then_2⟩
    simpa only [rejSampleWord] using (⟨by omega, by omega, hres.1, hres.2⟩ : RejLoopInv ..)
  mp_case loop_step._s.then.else =>
    exact
      ⟨by omega, by omega, hinvS.hvalid,
        rejNTTPoly_step_reject
          ⟨‹cnt' < 256›, hinvS.hstate, h_shakeSqueezeByte.2, h_shakeSqueezeByte_2.2,
            h_shakeSqueezeByte_3.2, h_else⟩⟩
  mp_case loop_step._s.else =>
    exact ⟨by omega, by omega, hinvS.hvalid, rejNTTPoly_step_done ‹¬cnt' < 256› hinvS.hstate⟩
  mp_case loop_exit._s =>
    have hres := rejNTTPoly_exit_eq hinvS.hstate
    exact ⟨hinvS.hvalid, hres.1, hres.2⟩
  all_goals
    ( repeat' refine And.intro ?_ ?_
      all_goals
        first
        | exact trivial
        | exact Or.inl trivial
        | omega)

def sampleInBallSignsStep (acc : UInt64 × ShakeState × Nat) : UInt64 × ShakeState × Nat :=
  let (signs, s, k) := acc
  let (b, s1) := shakeSqueezeByteSpec 136 s
  (signs ||| (b.toUInt64 <<< UInt64.ofNat (k * 8)), s1, k + 1)

def sampleInBallStep (acc : List UInt64 × Nat × UInt64 × ShakeState) :
    List UInt64 × Nat × UInt64 × ShakeState :=
  let (coeffs, idx, signs, s) := acc
  if idx < 256 then
    let (b, s1) := shakeSqueezeByteSpec 136 s
    let j := b.toNat
    if j ≤ idx then
      let c1 := coeffs.set idx (coeffs.getD j 0)
      let c2 := c1.set j (if (signs &&& 1) == 1 then q -% 1 else 1)
      (c2, idx + 1, signs >>> 1, s1)
    else (coeffs, idx, signs, s1)
  else (coeffs, idx, signs, s)

/-- Proof-only evidence that `sampleInBallStep` is active and squeezes `(b, s')`. -/
private structure SampleStepLtHyps (idx : Nat) (s s' : ShakeState) (b : UInt8) : Prop where
  /-- Current index is below 256. -/
  hidx : idx < 256
  /-- Next SHAKE256 squeeze produces `(b, s')`. -/
  hsb : shakeSqueezeByteSpec 136 s = (b, s')

private theorem sampleInBallStep_lt {coeffs : List UInt64} {idx : Nat} {signs : UInt64}
    {s s' : ShakeState} {b : UInt8} (h : SampleStepLtHyps idx s s' b) :
    sampleInBallStep (coeffs, idx, signs, s) =
      if b.toNat ≤ idx then
        ((coeffs.set idx (coeffs.getD b.toNat 0)).set b.toNat
            (if (signs &&& 1) == 1 then q -% 1 else 1),
          idx + 1, signs >>> 1, s')
      else (coeffs, idx, signs, s') := by
  simp [sampleInBallStep, h.hidx, h.hsb]

/-- Pure FIPS 204 Algorithm 29 (`SampleInBall`) specification. -/
public def sampleInBallSpec (cTilde : List UInt8) (tau : Nat) : (Nat → Nat) × Bool :=
  let s0 := shakeFinalSpec 136 (shakeAbsorbSliceSpec 136 ShakeState.init cTilde)
  let sr := iterateN sampleInBallSignsStep 8 (0, s0, 0)
  let res := iterateN sampleInBallStep 512 (List.replicate 256 0, 256 - tau, sr.1, sr.2.1)
  (fun j => if j < 256 then (res.1.getD j 0).toNat else 0, res.2.1 == 256)

/-- Proof-only loop invariant for the Fisher-Yates sampling loop of `sampleInBall`. -/
private structure SampleLoopInv (cTilde : Slice UInt8) (tau : Nat) (out' : Vector UInt64 256)
    (st' : Vector UInt64 25) (idx' pos' step : Nat) (signs' : UInt64) : Prop where
  /-- Current fill index does not exceed 256. -/
  hidx : idx' ≤ 256
  /-- Sponge byte position does not exceed the SHAKE256 rate 136. -/
  hpos : pos' ≤ 136
  /-- Output polynomial entries stay canonical modulo `q`. -/
  hvalid : PolyValid out'
  /-- Concrete state equals `iterateN sampleInBallStep step`. -/
  hstate :
    (out'.toList, idx', signs', ({ st := st'.toList, pos := pos' } : ShakeState)) =
      iterateN sampleInBallStep step
        (List.replicate 256 0, 256 - tau,
          (iterateN sampleInBallSignsStep 8
              (0, shakeFinalSpec 136 (shakeAbsorbSliceSpec 136 ShakeState.init cTilde.toList),
                0)).1,
          (iterateN sampleInBallSignsStep 8
              (0, shakeFinalSpec 136 (shakeAbsorbSliceSpec 136 ShakeState.init cTilde.toList),
                0)).2.1)

-- FIPS 204 Algorithm 29 `SampleInBall`: sample challenge polynomial `c` of weight `tau ≤ 60`.
public mp def sampleInBall (cTilde : &[UInt8]) (tau : usize) (out : &mut Arr UInt64 256) requires
  tau ≤ 60 ∧ cTilde.len ≤ 64 ensures
  PolyValid out' ∧
    polyArrFn out' = (sampleInBallSpec cTilde.toList tau).1 ∧
    result = (sampleInBallSpec cTilde.toList tau).2 :
  Bool := do
  for p in 0...<256
      invariant pref _ =>
      (∀ j, (hj : j < 256) → j < pref.length → (out'[j]'hj).toNat < qNat) ∧
        out'.toList.take pref.length = List.replicate pref.length 0 do
    out[p] := 0
  let mut st : Arr UInt64 25 := .replicate _ 0
  let mut pos : usize := 0
  Sha3.shakeAbsorbSlice (&mut st) (&mut pos) 136 cTilde
  Sha3.shakeFinal (&mut st) (&mut pos) 136
  let mut signs : UInt64 := 0
  for k in 0...<8
      invariant pref _ =>
      pos' ≤ 136 ∧
        (signs', ({ st := st'.toList, pos := pos' } : ShakeState), pref.length) =
          iterateN sampleInBallSignsStep pref.length
            (0, shakeFinalSpec 136 (shakeAbsorbSliceSpec 136 ShakeState.init cTilde.toList), 0) do
    let b := Sha3.shakeSqueezeByte (&mut st) (&mut pos) 136
    signs := signs ||| (b.toUInt64 <<< (k * 8).toUInt64)
  let mut idx : usize := 256 - tau
  for _s in 0...<512
      invariant pref _ => SampleLoopInv cTilde tau out' st' idx' pos' pref.length signs' do
    if idx < 256 then
      let b := Sha3.shakeSqueezeByte (&mut st) (&mut pos) 136
      let j := b.toUsize
      if j ≤ idx then
        out[idx] := out[j]
        out[j] := if (signs &&& 1) == 1 then q -% 1 else 1
        signs := signs >>> 1
        idx := idx + 1
  idx == 256

/-- Signed challenge coefficient (`q - 1` for `-1` when bit 0 of `signs` is set, else `1`). -/
private def sampleSignCoeff (signs : UInt64) : UInt64 :=
  if (signs &&& 1 == 1) = true then 8380416 else 1

/-- Proof-only evidence for one swap iteration of `sampleInBall`. -/
private structure SampleSwapHyps (out' : Vector UInt64 256) (idx' : Nat) (s0 s1 : ShakeState)
    (b : UInt8) : Prop where
  /-- Current index is below 256. -/
  hidx : idx' < 256
  /-- Sampled byte `b` is at most `idx'`. -/
  hble : b.toNat ≤ idx'
  /-- Current polynomial entries are canonical modulo `q`. -/
  hvalid : PolyValid out'
  /-- SHAKE256 squeeze from `s0` produces `(b, s1)`. -/
  hsb : (b, s1) = shakeSqueezeByteSpec 136 s0

private theorem sampleInBall_step_swap {out' : Vector UInt64 256} {idx' : Nat} {signs' : UInt64}
    {s0 s1 : ShakeState} {b : UInt8} (h : SampleSwapHyps out' idx' s0 s1 b) :
    idx' + 1 ≤ 256 ∧
      PolyValid
        ((out'.set idx' (out'[b.toNat]'(Nat.lt_of_le_of_lt h.hble h.hidx)) h.hidx).set b.toNat
          (sampleSignCoeff signs') (Nat.lt_of_le_of_lt h.hble h.hidx)) ∧
      (((out'.set idx' (out'[b.toNat]'(Nat.lt_of_le_of_lt h.hble h.hidx)) h.hidx).set b.toNat
              (sampleSignCoeff signs') (Nat.lt_of_le_of_lt h.hble h.hidx)).toList,
          idx' + 1, signs' >>> 1, s1) =
        sampleInBallStep (out'.toList, idx', signs', s0) := by
  have hblt : b.toNat < 256 := Nat.lt_of_le_of_lt h.hble h.hidx
  have hidx := h.hidx
  refine ⟨by omega, ?_, ?_⟩
  · unfold sampleSignCoeff
    exact
      polyValid_set (polyValid_set h.hvalid h.hidx (h.hvalid _ hblt)) hblt
        (by split <;> simp [qNat])
  · rw [sampleInBallStep_lt ⟨h.hidx, h.hsb.symm⟩, ite_eq_left h.hble, Vector.toList_set,
      Vector.toList_set, vec_getD_eq out' b.toNat hblt 0]
    unfold sampleSignCoeff
    split
    · rw [show (8380416 : UInt64) = q - 1 from by decide]
    · rfl

/-- Proof-only evidence for one sign-byte squeeze step of `sampleInBall`. -/
private structure SampleSignsStepHyps (signs' : UInt64) (s0 s1 : ShakeState) (b : UInt8) (k : Nat)
    (init : UInt64 × ShakeState × Nat) : Prop where
  /-- Accumulated sign-state tuple matches `k` iterations. -/
  hst : (signs', s0, k) = iterateN sampleInBallSignsStep k init
  /-- Next SHAKE256 squeeze produces `(b, s1)`. -/
  hsb : (b, s1) = shakeSqueezeByteSpec 136 s0

private theorem sampleInBall_signs_step {signs' : UInt64} {s0 s1 : ShakeState} {b : UInt8} {k : Nat}
    {init : UInt64 × ShakeState × Nat} (h : SampleSignsStepHyps signs' s0 s1 b k init) :
    (signs' ||| b.toUInt64 <<< UInt64.ofNat (k * 8), s1, k + 1) =
      iterateN sampleInBallSignsStep (k + 1) init := by
  rw [iterateN_succ]
  have hstEq : s0 = (iterateN sampleInBallSignsStep k init).2.1 := congrArg (fun x => x.2.1) h.hst
  have hsb := h.hsb
  rw [hstEq] at hsb
  simp only [sampleInBallSignsStep, shakeSqueezeByteSpec] at hsb ⊢
  rw [← congrArg Prod.fst h.hst, ← congrArg (fun x => x.2.2) h.hst, ← hsb]

/-- Proof-only evidence for a rejected byte step (`b > idx'`) of `sampleInBall`. -/
private structure SampleSkipHyps (coeffs : List UInt64) (idx' step : Nat) (signs' : UInt64)
    (s0 s1 : ShakeState) (init : List UInt64 × Nat × UInt64 × ShakeState) : Prop where
  /-- Current index is below 256. -/
  hidx : idx' < 256
  /-- Current state tuple matches `step` iterations. -/
  hst : (coeffs, idx', signs', s0) = iterateN sampleInBallStep step init
  /-- Squeezed byte exceeds `idx'`. -/
  hskip : ∃ b : UInt8, ¬b.toNat ≤ idx' ∧ (b, s1) = shakeSqueezeByteSpec 136 s0

private theorem sampleInBall_step_skip {coeffs : List UInt64} {idx' step : Nat} {signs' : UInt64}
    {s0 s1 : ShakeState} {init : List UInt64 × Nat × UInt64 × ShakeState}
    (h : SampleSkipHyps coeffs idx' step signs' s0 s1 init) :
    (coeffs, idx', signs', s1) = iterateN sampleInBallStep (step + 1) init := by
  obtain ⟨b, hgt, hsb⟩ := h.hskip
  rw [iterateN_succ, ← h.hst, sampleInBallStep_lt ⟨h.hidx, hsb.symm⟩, ite_eq_right hgt]

/-- Proof-only evidence for an idle step (`idx' ≥ 256`) of `sampleInBall`. -/
private structure SampleDoneHyps (coeffs : List UInt64) (idx' step : Nat) (signs' : UInt64)
    (s0 : ShakeState) (init : List UInt64 × Nat × UInt64 × ShakeState) : Prop where
  /-- Current index has reached 256. -/
  hge : ¬idx' < 256
  /-- Current state tuple matches `step` iterations. -/
  hst : (coeffs, idx', signs', s0) = iterateN sampleInBallStep step init

private theorem sampleInBall_step_done {coeffs : List UInt64} {idx' step : Nat} {signs' : UInt64}
    {s0 : ShakeState} {init : List UInt64 × Nat × UInt64 × ShakeState}
    (h : SampleDoneHyps coeffs idx' step signs' s0 init) :
    (coeffs, idx', signs', s0) = iterateN sampleInBallStep (step + 1) init := by
  rw [iterateN_succ, ← h.hst, sampleInBallStep, ite_eq_right h.hge]

private theorem sampleInBall_exit_eq {out' : Vector UInt64 256} {idx' tau : Nat} {signs' : UInt64}
    {s0 : ShakeState} {cTilde : List UInt8}
    (hst :
      (out'.toList, idx', signs', s0) =
        iterateN sampleInBallStep 512
          (List.replicate 256 0, 256 - tau,
            (iterateN sampleInBallSignsStep 8
                (0, shakeFinalSpec 136 (shakeAbsorbSliceSpec 136 ShakeState.init cTilde), 0)).1,
            (iterateN sampleInBallSignsStep 8
                (0, shakeFinalSpec 136 (shakeAbsorbSliceSpec 136 ShakeState.init cTilde),
                  0)).2.1)) :
    polyArrFn out' = (sampleInBallSpec cTilde tau).1 ∧
      (idx' == 256) = (sampleInBallSpec cTilde tau).2 := by
  refine ⟨?_, ?_⟩
  · have hres1 : out'.toList = (iterateN sampleInBallStep 512 _).1 := congrArg Prod.fst hst
    unfold sampleInBallSpec
    dsimp only
    generalize iterateN sampleInBallStep 512 _ = res at hres1 ⊢
    funext j
    by_cases hj : j < 256
    · simp only [polyArrFn, hj, ↓reduceDIte, ↓reduceIte]
      rw [← hres1, vec_getD_eq]
    · simp only [polyArrFn, hj, ↓reduceDIte, ↓reduceIte]
  · have hres2 : idx' = (iterateN sampleInBallStep 512 _).2.1 := congrArg (fun x => x.2.1) hst
    unfold sampleInBallSpec
    dsimp only
    generalize iterateN sampleInBallStep 512 _ = res at hres2 ⊢
    rw [← hres2]

private theorem vec_eq_replicate_256 {v : Vector UInt64 256}
    (h : v.toList.take 256 = List.replicate 256 0) : v.toList = List.replicate 256 0 := by
  rwa [List.take_of_length_le (by simp [Vector.length_toList])] at h

private theorem u64_mul8_lt_64 {k : Nat} (hk : k < 8) : (UInt64.ofNat (k * 8)).toNat < 64 := by
  simp
  omega

/-- Proof-only evidence for one swap branch (`signs' &&& 1 == 1` true or false) in `sampleInBall`. -/
private structure SampleSwapBranchHyps (out' : Vector UInt64 256) (idx' step : Nat)
    (signs' coeff : UInt64) (bs : UInt8 × ShakeState)
    (init : List UInt64 × Nat × UInt64 × ShakeState) : Prop where
  /-- Current index is below 256. -/
  hidx : idx' < 256
  /-- Current polynomial entries are canonical modulo `q`. -/
  hvalid : PolyValid out'
  /-- There exists a prior sponge state matching `step` iterations and squeezing `bs`. -/
  hstep :
    ∃ s0,
      bs = shakeSqueezeByteSpec 136 s0 ∧
        (out'.toList, idx', signs', s0) = iterateN sampleInBallStep step init
  /-- Sampled byte `bs.1` is at most `idx'`. -/
  hble : bs.1.toNat ≤ idx'
  /-- Branch coefficient matches `sampleSignCoeff signs'`. -/
  hcoeff : coeff = sampleSignCoeff signs'

private theorem sampleInBall_swap_branch {out' : Vector UInt64 256} {idx' step : Nat}
    {signs' coeff : UInt64} {bs : UInt8 × ShakeState}
    {init : List UInt64 × Nat × UInt64 × ShakeState}
    (h : SampleSwapBranchHyps out' idx' step signs' coeff bs init) :
    let out1 :=
      (out'.set idx' (out'[bs.1.toNat]'(Nat.lt_of_le_of_lt h.hble h.hidx)) h.hidx).set bs.1.toNat
        coeff (Nat.lt_of_le_of_lt h.hble h.hidx)
    PolyValid out1 ∧
      (out1.toList, idx' + 1, signs' >>> 1, bs.2) = iterateN sampleInBallStep (step + 1) init := by
  obtain ⟨s0, hsb, hst⟩ := h.hstep
  have hs := sampleInBall_step_swap (signs' := signs') ⟨h.hidx, h.hble, h.hvalid, hsb⟩
  rw [← h.hcoeff] at hs
  refine ⟨hs.2.1, ?_⟩
  rw [iterateN_succ, ← hst]
  exact hs.2.2

private theorem sampleInBall_entry_s {out' : Vector UInt64 256} {tau : Nat} {signs' : UInt64}
    {s0 : ShakeState} {init : UInt64 × ShakeState × Nat}
    (h :
      out'.toList.take 256 = List.replicate 256 0 ∧
        (signs', s0, 8) = iterateN sampleInBallSignsStep 8 init) :
    (out'.toList, 256 - tau, signs', s0) =
      (List.replicate 256 0, 256 - tau, (iterateN sampleInBallSignsStep 8 init).1,
        (iterateN sampleInBallSignsStep 8 init).2.1) := by
  rw [vec_eq_replicate_256 h.1, ← congrArg Prod.fst h.2, ← congrArg (fun x => x.2.1) h.2]

private theorem sampleSignCoeff_branch {signs' coeff : UInt64}
    (h :
      ((signs' &&& 1 == 1) = true ∧ coeff = 8380416) ∨ (¬(signs' &&& 1 == 1) = true ∧ coeff = 1)) :
    coeff = sampleSignCoeff signs' := by
  unfold sampleSignCoeff
  rcases h with ⟨ht, rfl⟩ | ⟨hf, rfl⟩
  · rw [ite_eq_left ht]
  · rw [ite_eq_right hf]

private theorem sampleInBall_entry_k {s1 s2 : ShakeState} {cTilde x : Slice UInt8}
    (hx : x.toList = cTilde.toList)
    (habs :
      s1 = shakeAbsorbSliceSpec 136 { st := (Vector.replicate 25 0).toList, pos := 0 } x.toList)
    (hfin : s2 = shakeFinalSpec 136 s1) :
    ((0 : UInt64), s2, 0) =
      ((0 : UInt64), shakeFinalSpec 136 (shakeAbsorbSliceSpec 136 ShakeState.init cTilde.toList),
        0) := by
  rw [hfin, habs, hx]
  rfl

/-- Proof-only evidence for entering the `sampleInBall` rejection loop. -/
private structure SampleLoopEntryHyps (cTilde : Slice UInt8) (tau pos' : Nat)
    (out' : Vector UInt64 256) (st' : Vector UInt64 25) (signs' : UInt64) : Prop where
  /-- Initial index `256 - tau` does not exceed 256. -/
  hidx : 256 - tau ≤ 256
  /-- Sponge position is at most 136. -/
  hpos : pos' ≤ 136
  /-- Output polynomial is zero-initialized and valid modulo `q`. -/
  hpoly :
    (∀ j (hj : j < 256), j < 256 → (out'[j]'hj).toNat < qNat) ∧
      out'.toList.take 256 = List.replicate 256 0
  /-- Sign-extraction loop completed 8 iterations. -/
  hsigns :
    (signs', { st := st'.toList, pos := pos' }, 8) =
      iterateN sampleInBallSignsStep 8
        (0, shakeFinalSpec 136 (shakeAbsorbSliceSpec 136 ShakeState.init cTilde.toList), 0)

private theorem sampleLoopInv_entry {cTilde : Slice UInt8} {tau pos' : Nat}
    {out' : Vector UInt64 256} {st' : Vector UInt64 25} {signs' : UInt64}
    (h : SampleLoopEntryHyps cTilde tau pos' out' st' signs') :
    SampleLoopInv cTilde tau out' st' (256 - tau) pos' 0 signs' :=
  ⟨h.hidx, h.hpos, fun j hj => h.hpoly.1 j hj (by omega),
    sampleInBall_entry_s ⟨h.hpoly.2, h.hsigns⟩⟩

/-- Data bundle of sponge states and squeezed byte for one `sampleInBall` iteration. -/
private structure SampleSqueezeData where
  /-- Sponge state words before squeezing. -/
  st : Vector UInt64 25
  /-- Sponge state words after squeezing. -/
  st' : Vector UInt64 25
  /-- Sponge position before squeezing. -/
  pos : Nat
  /-- Sponge position after squeezing. -/
  pos' : Nat
  /-- Squeezed byte. -/
  b : UInt8

/-- Proof-only evidence for one accepting swap step of `sampleInBall`. -/
private structure SampleLoopSwapHyps (cTilde : Slice UInt8) (tau idx' step : Nat)
    (out' : Vector UInt64 256) (sq : SampleSqueezeData) (signs' coeff : UInt64) : Prop where
  /-- Loop invariant before this step. -/
  hinv : SampleLoopInv cTilde tau out' sq.st idx' sq.pos step signs'
  /-- Current index is below 256. -/
  hidx : idx' < 256
  /-- Next sponge position is at most 136. -/
  hpos : sq.pos' ≤ 136
  /-- Squeezed byte matches `shakeSqueezeByteSpec`. -/
  hsb :
    (sq.b, { st := sq.st'.toList, pos := sq.pos' }) =
      shakeSqueezeByteSpec 136 { st := sq.st.toList, pos := sq.pos }
  /-- Sampled byte is within `[0, idx']`. -/
  hble : sq.b.toNat ≤ idx'
  /-- Branch coefficient matches the low sign bit of `signs'`. -/
  hc : ((signs' &&& 1 == 1) = true ∧ coeff = 8380416) ∨ (¬(signs' &&& 1 == 1) = true ∧ coeff = 1)

private theorem sampleLoopInv_swap {cTilde : Slice UInt8} {tau idx' step : Nat}
    {out' : Vector UInt64 256} {sq : SampleSqueezeData} {signs' coeff : UInt64}
    (h : SampleLoopSwapHyps cTilde tau idx' step out' sq signs' coeff) :
    SampleLoopInv cTilde tau
      ((out'.set idx' (out'[sq.b.toNat]'(Nat.lt_of_le_of_lt h.hble h.hidx)) h.hidx).set sq.b.toNat
        coeff (Nat.lt_of_le_of_lt h.hble h.hidx))
      sq.st' (idx' + 1) sq.pos' (step + 1) (signs' >>> 1) := by
  have hidx := h.hidx
  have hs :=
    sampleInBall_swap_branch
      ⟨h.hidx, h.hinv.hvalid, ⟨_, h.hsb, h.hinv.hstate⟩, h.hble, sampleSignCoeff_branch h.hc⟩
  exact ⟨by omega, h.hpos, hs.1, hs.2⟩

/-- Proof-only evidence for one rejecting skip step of `sampleInBall`. -/
private structure SampleLoopSkipHyps (cTilde : Slice UInt8) (tau idx' step : Nat)
    (out' : Vector UInt64 256) (sq : SampleSqueezeData) (signs' : UInt64) : Prop where
  /-- Loop invariant before this step. -/
  hinv : SampleLoopInv cTilde tau out' sq.st idx' sq.pos step signs'
  /-- Current index is below 256. -/
  hidx : idx' < 256
  /-- Next sponge position is at most 136. -/
  hpos : sq.pos' ≤ 136
  /-- Sampled byte exceeds `idx'`. -/
  hgt : ¬sq.b.toNat ≤ idx'
  /-- Squeezed byte matches `shakeSqueezeByteSpec`. -/
  hsb :
    (sq.b, { st := sq.st'.toList, pos := sq.pos' }) =
      shakeSqueezeByteSpec 136 { st := sq.st.toList, pos := sq.pos }

private theorem sampleLoopInv_skip {cTilde : Slice UInt8} {tau idx' step : Nat}
    {out' : Vector UInt64 256} {sq : SampleSqueezeData} {signs' : UInt64}
    (h : SampleLoopSkipHyps cTilde tau idx' step out' sq signs') :
    SampleLoopInv cTilde tau out' sq.st' idx' sq.pos' (step + 1) signs' := by
  have hidx := h.hidx
  exact
    ⟨by omega, h.hpos, h.hinv.hvalid,
      sampleInBall_step_skip ⟨h.hidx, h.hinv.hstate, ⟨_, h.hgt, h.hsb⟩⟩⟩

private theorem sampleLoopInv_bounds {cTilde : Slice UInt8} {tau idx' pos' step : Nat}
    {out' : Vector UInt64 256} {st' : Vector UInt64 25} {signs' : UInt64}
    (h : SampleLoopInv cTilde tau out' st' idx' pos' step signs') : idx' ≤ 256 ∧ pos' ≤ 136 :=
  ⟨h.hidx, h.hpos⟩

private theorem sampleLoopInv_exit {cTilde : Slice UInt8} {tau idx' pos' : Nat}
    {out out' : Vector UInt64 256} {st' : Vector UInt64 25} {signs' : UInt64}
    (h : SampleLoopInv cTilde tau out' st' idx' pos' 512 signs') :
    sampleInBall.Post cTilde tau out (idx' == 256) out' := by
  have hres := sampleInBall_exit_eq h.hstate
  exact ⟨h.hvalid, hres.1, hres.2⟩

mp prove sampleInBall by
  intro cTilde tau out
  mp_vcgen
  all_goals
    ( have := cTilde.bounded
      try have hinvS := ‹SampleLoopInv cTilde tau out' st' idx' pos' _ signs'›
      try have _ := sampleLoopInv_bounds hinvS
      simp only [sampleInBall.Pre, sampleInBall.Post, Sha3.shakeAbsorbSlice.Pre,
        Sha3.shakeAbsorbSlice.Post, Sha3.shakeFinal.Pre, Sha3.shakeFinal.Post,
        Sha3.shakeSqueezeByte.Pre, Sha3.shakeSqueezeByte.Post, Sha3.shake128Rate, Sha3.shake256Rate,
        Sha3.maxMsgLen, Slice.len, sizeMax, Scalar.toNat_usize, Scalar.toNat_u64,
        Scalar.bound_usize, UInt8.ofNat_toNat, Nat.zero_add, List.length_nil,
        length_range_usize] at *
      try obtain ⟨rfl, _⟩ := Range.split_usize hsplit
      try simp only [List.length_append, List.length_singleton, decide_eq_true_eq] at *)
  mp_case obligation =>
    exfalso
    first
    | exact ‹¬_ < _› (by decide)
    | exact ‹¬(UInt64.ofNat (pref.length * 8)).toNat < 64› (u64_mul8_lt_64 (by omega))
    | ( have := UInt8.toNat_lt ‹UInt8›
        omega)
    | omega
  mp_case loop_entry.p => try simp
  mp_case loop_step.p => exact zero_poly_init_step (by omega) hinv.1 hinv.2
  mp_case
    pre.Millipede.Lib.Crypto.Sha3.shakeAbsorbSlice =>
    have _ := slice_len_of_vec_eq (by assumption)
    exact ⟨Or.inr trivial, by omega, by omega⟩
  mp_case loop_entry.k =>
    exact ⟨by omega, sampleInBall_entry_k (by assumption) h_shakeAbsorbSlice.2 h_shakeFinal.2⟩
  mp_case loop_step.k =>
    exact ⟨by omega, sampleInBall_signs_step ⟨‹pos' ≤ 136 ∧ _›.2, h_shakeSqueezeByte.2⟩⟩
  mp_case loop_entry._s =>
    exact
      sampleLoopInv_entry
        ⟨by omega, by omega, ‹(∀ (j : Nat) (hj : j < 256), j < 256 → _) ∧ _›, ‹pos' ≤ 136 ∧ _›.2⟩
  mp_case loop_step._s.then.then.then =>
    exact
      sampleLoopInv_swap (sq := ⟨st', _, pos', _, _⟩)
        ⟨hinvS, ‹idx' < 256›, h_shakeSqueezeByte.1, h_shakeSqueezeByte.2, h_then_2,
          Or.inl ⟨h_then_3, rfl⟩⟩
  mp_case loop_step._s.then.then.else =>
    exact
      sampleLoopInv_swap (sq := ⟨st', _, pos', _, _⟩)
        ⟨hinvS, ‹idx' < 256›, h_shakeSqueezeByte.1, h_shakeSqueezeByte.2, h_then_2,
          Or.inr ⟨h_else, rfl⟩⟩
  mp_case loop_step._s.then.else =>
    exact
      sampleLoopInv_skip (sq := ⟨st', _, pos', _, _⟩)
        ⟨hinvS, ‹idx' < 256›, h_shakeSqueezeByte.1, ‹¬UInt8.toNat _ ≤ idx'›, h_shakeSqueezeByte.2⟩
  mp_case loop_step._s.else =>
    exact ⟨by omega, by omega, hinvS.hvalid, sampleInBall_step_done ⟨‹¬idx' < 256›, hinvS.hstate⟩⟩
  mp_case loop_exit._s => exact sampleLoopInv_exit (out := out) hinvS
  all_goals
    ( repeat' refine And.intro ?_ ?_
      all_goals
        first
        | exact trivial
        | exact Or.inr trivial
        | omega)

/-- Valid FIPS 204 hint codec dimensions: `1 ≤ k ≤ 8` rows and hint budget `omega ≤ 80`. -/
public abbrev HintDimsValid (k omega : Nat) : Prop :=
  1 ≤ k ∧ k ≤ 8 ∧ omega ≤ 80

-- FIPS 204 Algorithm 20 `HintBitPack`: encode `k` hint polynomials into `omega + k` bytes.
public mp def hintBitPack (h : &[UInt8]) (out : &mut [UInt8]) (k omega : usize) requires
  HintDimsValid k omega ∧ k * 256 ≤ h.len ∧ omega + k ≤ out.len ensures
  out'.toList.length = out.toList.length : Bool := do
  for p in 0...<min (omega + k) 128
      invariant _ _ => out'.toList.length = out.toList.length do
    out[p] := 0
  let mut idx : usize := 0
  let mut ok : Bool := true
  for i in 0...<min k 8
      invariant _ _ => idx' ≤ omega ∧ out'.toList.length = out.toList.length do
    for j in 0...<256
        invariant _ _ => idx' ≤ omega ∧ out'.toList.length = out.toList.length do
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
  all_goals
    try (
        have := h.bounded
        have := out.bounded
        simp_all [hintBitPack.Pre, hintBitPack.Post, HintDimsValid, Slice.len, sizeMax,
          Scalar.toNat_usize, Scalar.bound_usize, Vector.toList_set]
        all_goals try (have := Range.split_usize ‹_ = _ ++ _ :: _›)
        all_goals omega)

-- FIPS 204 Algorithm 21 `HintBitUnpack`: decode and validate `k` canonical hint polynomials.
public mp def hintBitUnpack (inp : &[UInt8]) (h : &mut [UInt8]) (k omega : usize) requires
  HintDimsValid k omega ∧ omega + k ≤ inp.len ∧ k * 256 ≤ h.len ensures
  (∀ p < k * 256, byteAt h'.toList p ≤ 1) ∧ h'.toList.length = h.toList.length : Bool := do
  for p in 0...<2048
      invariant pref _ => ∀ q < k * 256, q < pref.length → byteAt h'.toList q ≤ 1 do
    if p < k * 256 then
      h[p] := 0
  let mut idx : usize := 0
  let mut ok : Bool := true
  for i in 0...<min k 8
      invariant _ _ => idx' ≤ omega ∧ ∀ q < k * 256, byteAt h'.toList q ≤ 1 do
    let lim := inp[omega + i].toUsize
    if idx ≤ lim && lim ≤ omega then
      let mut prev : usize := 0
      let mut first : Bool := true
      for t in 0...<min omega 80
          invariant _ _ => ∀ q < k * 256, byteAt h'.toList q ≤ 1 do
        if idx ≤ t && t < lim then
          let pos := inp[t].toUsize
          ok := ok && (first || prev < pos)
          prev := pos
          first := false
          h[i * 256 + pos] := 1
      idx := lim
    else
      ok := false
  for t in 0...<min omega 80
      invariant _ _ => True do
    ok := ok && !(idx ≤ t && inp[t] != 0)
  ok

mp prove hintBitUnpack by
  intro inp h k omega
  mp_vcgen
  try all_goals try exact trivial
  try
    all_goals
      try (
          have := inp.bounded
          have := h.bounded
          simp only [hintBitUnpack.Pre, hintBitUnpack.Post, HintDimsValid, Slice.len, sizeMax,
            Scalar.toNat_usize, Scalar.bound_usize, Nat.zero_add, List.length_append,
            List.length_singleton, List.length_nil, length_range_usize, Vector.toList_set] at *)
  try all_goals try (obtain ⟨rfl, _⟩ := Range.split_usize hsplit)
  try all_goals try (simp only [decide_eq_true_eq, Bool.false_eq_true] at *)
  try all_goals try omega
  try
    (mp_case obligation =>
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
  mp_case loop_entry.i => refine ⟨Nat.zero_le _, fun q hqk => hinv q hqk (by omega)⟩
  try all_goals try assumption
  try all_goals try exact (‹_ ∧ ∀ q < k * 256, byteAt h'.toList q ≤ 1›).2 _ ‹_›
  try all_goals try exact (byteAt_set_le_one (by decide) ‹∀ q < k * 256, byteAt h'.toList q ≤ 1›)
  try all_goals try exact ⟨by assumption, ‹∀ q < k * 256, byteAt h'.toList q ≤ 1›⟩
  try all_goals try exact ⟨(‹_ ∧ ∀ q < k * 256, byteAt h'.toList q ≤ 1›).2, h'.length_toList⟩
  try all_goals try exact (‹_ ∧ ∀ q < k * 256, byteAt h'.toList q ≤ 1›).2

/-- Row `i` start offset in a packed FIPS 204 hint byte array. -/
public def hintBitRowStart (b : List UInt8) (omega i : Nat) : Nat :=
  if i = 0 then 0 else byteAt b (omega + i - 1)

/-- Pure FIPS 204 Algorithm 21 (`HintBitUnpack`) canonical hint-encoding validity predicate. -/
public def hintBitValid (b : List UInt8) (k omega : Nat) : Prop :=
  (∀ i < k, hintBitRowStart b omega i ≤ byteAt b (omega + i) ∧ byteAt b (omega + i) ≤ omega) ∧
    (∀ i < k,
      ∀ t₁ t₂,
        hintBitRowStart b omega i ≤ t₁ →
          t₁ < t₂ → t₂ < byteAt b (omega + i) → byteAt b t₁ < byteAt b t₂) ∧
    (∀ t, byteAt b (omega + (k - 1)) ≤ t → t < omega → byteAt b t = 0)

/-- Predicate asserting the first `n` hint rows have valid monotone bounds and strictly increasing
indices. -/
private def HintRowsValid (b : List UInt8) (omega n : Nat) : Prop :=
  (∀ r < n, hintBitRowStart b omega r ≤ byteAt b (omega + r) ∧ byteAt b (omega + r) ≤ omega) ∧
    (∀ r < n,
      ∀ t₁ t₂,
        hintBitRowStart b omega r ≤ t₁ →
          t₁ < t₂ → t₂ < byteAt b (omega + r) → byteAt b t₁ < byteAt b t₂)

-- Validate canonical FIPS 204 hint encoding in `inp` without materializing a `k * 256` buffer.
mp def hintBitCheck (inp : &[UInt8]) (k omega : usize) requires
  1 ≤ k ∧ k ≤ 8 ∧ omega ≤ 80 ∧ omega + k ≤ inp.len ensures
  result = true ↔ hintBitValid inp.toList k omega : Bool := do
  let mut idx : usize := 0
  let mut ok : Bool := true
  for i in 0...<min k 8
      invariant pref _ =>
      idx' ≤ omega ∧
        (ok' = true → idx' = hintBitRowStart inp.toList omega (min pref.length k)) ∧
        (ok' = true ↔ HintRowsValid inp.toList omega (min pref.length k)) do
    let lim := inp[omega + i].toUsize
    if idx ≤ lim && lim ≤ omega then
      let mut prev : usize := 0
      let mut first : Bool := true
      for t in 0...<min omega 80
          invariant pref_t _ =>
          (first' = true ↔ min lim (min pref_t.length omega) ≤ idx) ∧
            (first' = false →
              idx < min lim (min pref_t.length omega) ∧
                prev' = byteAt inp.toList (min lim (min pref_t.length omega) - 1)) ∧
            (ok' = true ↔
              HintRowsValid inp.toList omega i ∧
                ∀ t₁ t₂,
                  idx ≤ t₁ →
                    t₁ < t₂ →
                    t₂ < min lim (min pref_t.length omega) →
                    byteAt inp.toList t₁ < byteAt inp.toList t₂) do
        if idx ≤ t && t < lim then
          let pos := inp[t].toUsize
          ok := ok && (first || prev < pos)
          prev := pos
          first := false
      idx := lim
    else
      ok := false
  for u in 0...<min omega 80
      invariant pref_t _ =>
      ok' = true ↔
        HintRowsValid inp.toList omega k ∧
          ∀ v < min pref_t.length omega, idx ≤ v → byteAt inp.toList v = 0 do
    ok := ok && !(idx ≤ u && inp[u] != 0)
  ok

/-- Proof-only outcome capturing the inner loop invariant of `hintBitCheck` after one active
step. -/
private structure HintCheckTOutcome (inp : Slice UInt8) (omega i plen idx_start : Nat)
    (okNext : Bool) (hpv : plen < inp.len) (hiv : omega + i < inp.len) : Prop where
  /-- Flag `first'` is cleared once an active element is visited. -/
  hfirst : false = true ↔ min (inp.toVector[omega + i]'hiv).toNat (min (plen + 1) omega) ≤ idx_start
  /-- Last visited position equals the byte at `min lim (plen + 1) - 1`. -/
  hprev :
    false = false →
      idx_start < min (inp.toVector[omega + i]'hiv).toNat (min (plen + 1) omega) ∧
        (inp.toVector[plen]'hpv).toNat =
          byteAt inp.toList (min (inp.toVector[omega + i]'hiv).toNat (min (plen + 1) omega) - 1)
  /-- Strict monotonicity invariant holds up to `plen + 1`. -/
  hok :
    okNext = true ↔
      HintRowsValid inp.toList omega i ∧
        ∀ t₁ t₂,
          idx_start ≤ t₁ →
            t₁ < t₂ →
            t₂ < min (inp.toVector[omega + i]'hiv).toNat (min (plen + 1) omega) →
            byteAt inp.toList t₁ < byteAt inp.toList t₂

/-- Proof-only evidence for the first active element of a row in `hintBitCheck`. -/
private structure HintCheckTFirstHyps (inp : Slice UInt8) (omega i plen idx_start : Nat)
    (first' ok' : Bool) : Prop where
  /-- Current index is below `omega`. -/
  hplen : plen < omega
  /-- Row limit index is inside `inp`. -/
  hi_len : omega + i < inp.toList.length
  /-- Current element index is inside `inp`. -/
  hplen_len : plen < inp.toList.length
  /-- Current index is strictly below the row limit byte. -/
  hlim : plen < (inp.toVector[omega + i]'(by simpa [Slice.len] using hi_len)).toNat
  /-- Current index is at least the row start. -/
  hidx_le : idx_start ≤ plen
  /-- Flag `first'` is currently true. -/
  hfirst : first' = true
  /-- Accumulator `ok'` is currently true. -/
  hok : ok' = true
  /-- Loop invariant relating `first'` to `idx_start`. -/
  hinv1 :
    first' = true ↔
      min (inp.toVector[omega + i]'(by simpa [Slice.len] using hi_len)).toNat (min plen omega) ≤
        idx_start
  /-- Loop invariant relating `ok'` to prior rows and strict ordering. -/
  hinvU :
    ok' = true ↔
      HintRowsValid inp.toList omega i ∧
        ∀ t₁ t₂,
          idx_start ≤ t₁ →
            t₁ < t₂ →
            t₂ <
              min (inp.toVector[omega + i]'(by simpa [Slice.len] using hi_len)).toNat
                (min plen omega) →
            byteAt inp.toList t₁ < byteAt inp.toList t₂

private theorem hintBitCheck_t_first {inp : Slice UInt8} {omega i plen idx_start : Nat}
    {first' ok' : Bool} (h : HintCheckTFirstHyps inp omega i plen idx_start first' ok') :
    HintCheckTOutcome inp omega i plen idx_start true (by simpa [Slice.len] using h.hplen_len)
      (by simpa [Slice.len] using h.hi_len) := by
  have hplen := h.hplen
  have hi_len := h.hi_len
  have hplen_len := h.hplen_len
  have hlim := h.hlim
  have hidx_le := h.hidx_le
  have hpv : plen < inp.len := by simpa [Slice.len] using hplen_len
  have hiv : omega + i < inp.len := by simpa [Slice.len] using hi_len
  have hpos : (inp.toVector[plen]'hpv).toNat = byteAt inp.toList plen := by
    simp [byteAt, List.getD_eq_getElem?_getD, hplen_len]
    rfl
  have hmin_next : min (inp.toVector[omega + i]'hiv).toNat (min (plen + 1) omega) = plen + 1 := by
    omega
  have hinvU := h.hinvU
  simp only [h.hok, true_iff] at hinvU
  have hle1 : plen ≤ idx_start := by
    have := h.hinv1.mp h.hfirst
    omega
  refine ⟨?_, fun _ => ⟨by omega, ?_⟩, ?_⟩
  · simp only [Bool.false_eq_true, false_iff, hmin_next]
    omega
  · rw [hmin_next, hpos]
    rfl
  · simp only [hmin_next, true_iff]
    exact ⟨hinvU.1, fun t₁ t₂ ht1 ht12 ht2 => by omega⟩

/-- Proof-only evidence for a subsequent active element of a row in `hintBitCheck`. -/
private structure HintCheckTNextHyps (inp : Slice UInt8) (omega i plen idx_start prev' : Nat)
    (first' ok' : Bool) : Prop where
  /-- Current index is below `omega`. -/
  hplen : plen < omega
  /-- Row limit index is inside `inp`. -/
  hi_len : omega + i < inp.toList.length
  /-- Current element index is inside `inp`. -/
  hplen_len : plen < inp.toList.length
  /-- Current index is strictly below the row limit byte. -/
  hlim : plen < (inp.toVector[omega + i]'(by simpa [Slice.len] using hi_len)).toNat
  /-- Flag `first'` is already cleared. -/
  hfirst : ¬first' = true
  /-- Accumulator `ok'` is currently true. -/
  hok : ok' = true
  /-- Loop invariant giving the previous visited byte `prev'`. -/
  hinv2 :
    first' = false →
      idx_start <
          min (inp.toVector[omega + i]'(by simpa [Slice.len] using hi_len)).toNat (min plen omega) ∧
        prev' =
          byteAt inp.toList
            (min (inp.toVector[omega + i]'(by simpa [Slice.len] using hi_len)).toNat
                (min plen omega) -
              1)
  /-- Loop invariant relating `ok'` to prior rows and strict ordering. -/
  hinvU :
    ok' = true ↔
      HintRowsValid inp.toList omega i ∧
        ∀ t₁ t₂,
          idx_start ≤ t₁ →
            t₁ < t₂ →
            t₂ <
              min (inp.toVector[omega + i]'(by simpa [Slice.len] using hi_len)).toNat
                (min plen omega) →
            byteAt inp.toList t₁ < byteAt inp.toList t₂

private theorem hintBitCheck_t_next {inp : Slice UInt8} {omega i plen idx_start prev' : Nat}
    {first' ok' : Bool} (h : HintCheckTNextHyps inp omega i plen idx_start prev' first' ok') :
    HintCheckTOutcome inp omega i plen idx_start
      (decide (prev' < (inp.toVector[plen]'(by simpa [Slice.len] using h.hplen_len)).toNat))
      (by simpa [Slice.len] using h.hplen_len) (by simpa [Slice.len] using h.hi_len) := by
  have hplen := h.hplen
  have hi_len := h.hi_len
  have hplen_len := h.hplen_len
  have hlim := h.hlim
  have hpv : plen < inp.len := by simpa [Slice.len] using hplen_len
  have hiv : omega + i < inp.len := by simpa [Slice.len] using hi_len
  have hpos : (inp.toVector[plen]'hpv).toNat = byteAt inp.toList plen := by
    simp [byteAt, List.getD_eq_getElem?_getD, hplen_len]
    rfl
  have hmin_cur : min (inp.toVector[omega + i]'hiv).toNat (min plen omega) = plen := by omega
  have hmin_next : min (inp.toVector[omega + i]'hiv).toNat (min (plen + 1) omega) = plen + 1 := by
    omega
  have hinvU := h.hinvU
  simp only [h.hok, true_iff, hmin_cur] at hinvU
  have hprev := h.hinv2 (Bool.eq_false_iff.mpr h.hfirst)
  rw [hmin_cur] at hprev
  refine ⟨?_, fun _ => ⟨by omega, ?_⟩, ?_⟩
  · simp only [Bool.false_eq_true, false_iff, hmin_next]
    omega
  · rw [hmin_next, hpos]
    rfl
  · rw [hmin_next, hpos, hprev.2, decide_eq_true_eq]
    constructor
    · rintro hltPrev
      refine ⟨hinvU.1, fun t₁ t₂ ht1 ht12 ht2 => ?_⟩
      by_cases ht2' : t₂ < plen
      · exact hinvU.2 t₁ t₂ ht1 ht12 ht2'
      · have ht2eq : t₂ = plen := by omega
        by_cases ht1eq : t₁ = plen - 1
        · rw [ht1eq, ht2eq]
          exact hltPrev
        · have hprev1 := hinvU.2 t₁ (plen - 1) ht1 (by omega) (by omega)
          rw [ht2eq]
          omega
    · rintro ⟨_, hstrict⟩
      exact hstrict (plen - 1) plen (by omega) (by omega) (by omega)

/-- Proof-only outcome capturing the outer row-loop invariant of `hintBitCheck`. -/
private structure HintCheckIOutcome (inp : Slice UInt8) (k omega plen idxNext : Nat)
    (okNext : Bool) : Prop where
  /-- Next cursor does not exceed `omega`. -/
  hidx_le : idxNext ≤ omega
  /-- When valid, the cursor equals `hintBitRowStart` for the next row. -/
  hstart : okNext = true → idxNext = hintBitRowStart inp.toList omega (min (plen + 1) k)
  /-- Validity flag matches `HintRowsValid` through `min (plen + 1) k`. -/
  hrows : okNext = true ↔ HintRowsValid inp.toList omega (min (plen + 1) k)

/-- Proof-only evidence for a failing row-limit check in `hintBitCheck`. -/
private structure HintCheckIFailHyps (inp : Slice UInt8) (k omega plen idx' : Nat) (ok' : Bool) :
    Prop where
  /-- Row index is below `k`. -/
  hplen : plen < k
  /-- Row limit byte index is inside `inp`. -/
  hlen : omega + plen < inp.toList.length
  /-- Current cursor does not exceed `omega`. -/
  hinv1 : idx' ≤ omega
  /-- Prior row-start invariant. -/
  hinv2 : ok' = true → idx' = hintBitRowStart inp.toList omega plen
  /-- Prior row-validity invariant. -/
  hinv3 : ok' = true ↔ HintRowsValid inp.toList omega plen
  /-- Current row limit fails monotonicity or `≤ omega`. -/
  hfail :
    ¬(idx' ≤ (inp.toVector[omega + plen]'(by simpa [Slice.len] using hlen)).toNat ∧
        (inp.toVector[omega + plen]'(by simpa [Slice.len] using hlen)).toNat ≤ omega)

private theorem hintBitCheck_i_fail {inp : Slice UInt8} {k omega plen idx' : Nat} {ok' : Bool}
    (h : HintCheckIFailHyps inp k omega plen idx' ok') :
    HintCheckIOutcome inp k omega plen idx' false := by
  have hplen := h.hplen
  have hlen := h.hlen
  have hlim :
    (inp.toVector[omega + plen]'(by simpa [Slice.len] using hlen)).toNat =
      byteAt inp.toList (omega + plen) := by
    simp [byteAt, List.getD_eq_getElem?_getD, hlen]
    rfl
  have hmin_next : min (plen + 1) k = plen + 1 := by omega
  refine ⟨h.hinv1, fun hf => absurd hf (by decide), ?_⟩
  simp only [Bool.false_eq_true, false_iff, HintRowsValid, not_and, hmin_next]
  intro hb hs
  have hok : ok' = true := h.hinv3.mpr ⟨fun r hr => hb r (by omega), fun r hr => hs r (by omega)⟩
  have hidx := h.hinv2 hok
  have hpr := hb plen (by omega)
  have hpr1 :
    hintBitRowStart inp.toList omega plen ≤
      (inp.toVector[omega + plen]'(by simpa [Slice.len] using hlen)).toNat := by
    simpa only [hlim] using hpr.1
  have hpr2 : (inp.toVector[omega + plen]'(by simpa [Slice.len] using hlen)).toNat ≤ omega := by
    simpa only [hlim] using hpr.2
  have _ := h.hfail
  omega

/-- Proof-only evidence for completing one row's inner loop in `hintBitCheck`. -/
private structure HintCheckIExitHyps (inp : Slice UInt8) (k omega plen idx' : Nat)
    (ok' ok_t : Bool) : Prop where
  /-- Row index is below `k`. -/
  hplen : plen < k
  /-- Row limit byte index is inside `inp`. -/
  hlen : omega + plen < inp.toList.length
  /-- Parameter `omega` is at most 80. -/
  homega : omega ≤ 80
  /-- Prior row-start invariant. -/
  hinv2 : ok' = true → idx' = hintBitRowStart inp.toList omega plen
  /-- Prior row-validity invariant. -/
  hinv3 : ok' = true ↔ HintRowsValid inp.toList omega plen
  /-- Inner loop exit invariant for `ok_t`. -/
  ht :
    ok_t = true ↔
      HintRowsValid inp.toList omega plen ∧
        ∀ t₁ t₂,
          idx' ≤ t₁ →
            t₁ < t₂ →
            t₂ <
              min (inp.toVector[omega + plen]'(by simpa [Slice.len] using hlen)).toNat
                (min 80 omega) →
            byteAt inp.toList t₁ < byteAt inp.toList t₂
  /-- Row limit is at least `idx'`. -/
  hle_idx : idx' ≤ (inp.toVector[omega + plen]'(by simpa [Slice.len] using hlen)).toNat
  /-- Row limit does not exceed `omega`. -/
  hle_lim : (inp.toVector[omega + plen]'(by simpa [Slice.len] using hlen)).toNat ≤ omega

private theorem hintBitCheck_i_exit {inp : Slice UInt8} {k omega plen idx' : Nat} {ok' ok_t : Bool}
    (h : HintCheckIExitHyps inp k omega plen idx' ok' ok_t) :
    HintCheckIOutcome inp k omega plen
      (inp.toVector[omega + plen]'(by simpa [Slice.len] using h.hlen)).toNat ok_t := by
  have hplen := h.hplen
  have hlen := h.hlen
  have homega := h.homega
  have hle_idx := h.hle_idx
  have hle_lim := h.hle_lim
  have hlv : omega + plen < inp.len := by simpa [Slice.len] using hlen
  have hlim : (inp.toVector[omega + plen]'hlv).toNat = byteAt inp.toList (omega + plen) := by
    simp [byteAt, List.getD_eq_getElem?_getD, hlen]
    rfl
  have hmin_next : min (plen + 1) k = plen + 1 := by omega
  have hmin_t :
    min (inp.toVector[omega + plen]'hlv).toNat (min 80 omega) =
      (inp.toVector[omega + plen]'hlv).toNat := by
    omega
  refine ⟨hle_lim, fun _ => by simp [hmin_next, hintBitRowStart, hlim], ?_⟩
  rw [h.ht, hmin_t, hmin_next]
  constructor
  · rintro ⟨⟨hb, hs⟩, hrow⟩
    refine ⟨fun r hr => ?_, fun r hr => ?_⟩
    · by_cases hrp : r = plen
      · subst r
        have hidx := h.hinv2 (h.hinv3.mpr ⟨hb, hs⟩)
        refine ⟨?_, ?_⟩
        · rw [← hidx, ← hlim]
          exact hle_idx
        · rw [← hlim]
          exact hle_lim
      · exact hb r (by omega)
    · by_cases hrp : r = plen
      · subst r
        have hidx := h.hinv2 (h.hinv3.mpr ⟨hb, hs⟩)
        intro t₁ t₂ ht1 ht12 ht2
        rw [← hidx] at ht1
        exact hrow t₁ t₂ ht1 ht12 (by simpa only [hlim] using ht2)
      · exact hs r (by omega)
  · rintro ⟨hb, hs⟩
    have hbok := h.hinv3.mpr ⟨fun r hr => hb r (by omega), fun r hr => hs r (by omega)⟩
    refine
      ⟨⟨fun r hr => hb r (by omega), fun r hr => hs r (by omega)⟩, fun t₁ t₂ ht1 ht12 ht2 => ?_⟩
    have hidx := h.hinv2 hbok
    rw [hidx] at ht1
    exact hs plen (by omega) t₁ t₂ ht1 ht12 (by simpa only [← hlim] using ht2)

/-- Proof-only evidence for one zero-padding check iteration of `hintBitCheck`. -/
private structure HintCheckUStepHyps (inp : Slice UInt8) (k omega plen idx' : Nat) (ok' : Bool) :
    Prop where
  /-- Current index is below `omega`. -/
  hplen : plen < omega
  /-- Current index is inside `inp`. -/
  hlt : plen < inp.toList.length
  /-- Current index is in the trailing padding region `≥ idx'`. -/
  hidx_gt : idx' ≤ plen
  /-- Validity flag `ok'` is currently true. -/
  hok : ok' = true
  /-- Loop invariant through `plen`. -/
  hinvU :
    ok' = true ↔
      HintRowsValid inp.toList omega k ∧ ∀ u < min plen omega, idx' ≤ u → byteAt inp.toList u = 0

private theorem hintBitCheck_u_step {inp : Slice UInt8} {k omega plen idx' : Nat} {ok' : Bool}
    (h : HintCheckUStepHyps inp k omega plen idx' ok') :
    ((!(inp.toVector[plen]'(by simpa [Slice.len] using h.hlt) != 0)) = true ↔
      HintRowsValid inp.toList omega k ∧
        ∀ u < min (plen + 1) omega, idx' ≤ u → byteAt inp.toList u = 0) := by
  have hplen := h.hplen
  have hlt := h.hlt
  have hidx_gt := h.hidx_gt
  have hbt :
    (inp.toVector[plen]'(by simpa [Slice.len] using hlt)).toNat = byteAt inp.toList plen := by
    simp [byteAt, List.getD_eq_getElem?_getD, hlt]
    rfl
  have hinvU := h.hinvU
  simp only [h.hok, true_iff] at hinvU
  simp only [show min (plen + 1) omega = plen + 1 by omega]
  constructor
  · rintro hzero
    rw [Bool.not_eq_true', bne_eq_false_iff_eq] at hzero
    refine ⟨hinvU.1, fun u hu_lt hidx => ?_⟩
    by_cases hueq : u = plen
    · subst hueq
      rw [← hbt]
      exact congrArg UInt8.toNat hzero
    · exact hinvU.2 u (by omega) hidx
  · rintro ⟨_, hu⟩
    have h0 := hu plen (by omega) (by omega)
    rw [← hbt] at h0
    rw [Bool.not_eq_true', bne_eq_false_iff_eq]
    exact UInt8.toNat_inj.mp h0

/-- Proof-only evidence for exiting the zero-padding loop of `hintBitCheck`. -/
private structure HintCheckUExitHyps (inp : Slice UInt8) (k omega idx' : Nat)
    (ok' ok_outer : Bool) : Prop where
  /-- Parameter `k` is at least 1. -/
  hk1 : 1 ≤ k
  /-- Parameter `k` is at most 8. -/
  hk8 : k ≤ 8
  /-- Parameter `omega` is at most 80. -/
  homega : omega ≤ 80
  /-- Padding loop exit invariant for `ok'`. -/
  hinvU :
    ok' = true ↔
      HintRowsValid inp.toList omega k ∧ ∀ u < min 80 omega, idx' ≤ u → byteAt inp.toList u = 0
  /-- Outer loop cursor invariant. -/
  houter1 :
    ok_outer = true → idx' = if min 8 k = 0 then 0 else byteAt inp.toList (omega + min 8 k - 1)
  /-- Outer loop row-validity invariant. -/
  houter2 : ok_outer = true ↔ HintRowsValid inp.toList omega (min 8 k)

private theorem hintBitCheck_u_exit {inp : Slice UInt8} {k omega idx' : Nat} {ok' ok_outer : Bool}
    (h : HintCheckUExitHyps inp k omega idx' ok' ok_outer) :
    ok' = true ↔ hintBitValid inp.toList k omega := by
  have hk1 := h.hk1
  have hk8 := h.hk8
  have homega := h.homega
  have hinvU := h.hinvU
  have houter1 := h.houter1
  have houter2 := h.houter2
  rw [Nat.min_eq_right homega] at hinvU
  rw [hinvU, hintBitValid, HintRowsValid]
  rw [Nat.min_eq_right hk8] at houter1 houter2
  have hne0 : k ≠ 0 := by omega
  constructor
  · rintro ⟨⟨hb, hs⟩, hz⟩
    have hidx := houter1 (houter2.mpr ⟨hb, hs⟩)
    simp only [hne0, ↓reduceIte] at hidx
    try rw [Nat.add_sub_assoc hk1] at hidx
    refine ⟨hb, hs, fun t ht_a ht_b => ?_⟩
    try simp only [hne0, ↓reduceIte] at ht_a
    try rw [← hidx] at ht_a
    exact hz t ht_b ht_a
  · rintro ⟨hb, hs, hz⟩
    have hidx := houter1 (houter2.mpr ⟨hb, hs⟩)
    simp only [hne0, ↓reduceIte] at hidx
    try rw [Nat.add_sub_assoc hk1] at hidx
    refine ⟨⟨hb, hs⟩, fun u hu_a hu_b => ?_⟩
    try simp only [hne0, ↓reduceIte] at hz
    try rw [← hidx] at hz
    exact hz u hu_b hu_a

/-- Proof-only inner-loop invariant of `hintBitCheck` through index `plen`. -/
private abbrev HintCheckTInv (inp : Slice UInt8) (omega i plen idx' prev' : Nat) (first' ok' : Bool)
    (hlim : omega + i < inp.len) : Prop :=
  let hi := min (inp.toVector[omega + i]'hlim).toNat (min plen omega)
  (first' = true ↔ hi ≤ idx') ∧
    (first' = false → idx' < hi ∧ prev' = byteAt inp.toList (hi - 1)) ∧
    (ok' = true ↔
      HintRowsValid inp.toList omega i ∧
        ∀ t₁ t₂, idx' ≤ t₁ → t₁ < t₂ → t₂ < hi → byteAt inp.toList t₁ < byteAt inp.toList t₂)

/-- Proof-only evidence for the already-failed `t`-step branch of `hintBitCheck`. -/
private structure HintCheckTBadHyps (inp : Slice UInt8) (omega i plen idx' prev' : Nat)
    (first' ok' : Bool) (hlim : omega + i < inp.len) : Prop where
  /-- Current index is below `omega`. -/
  hplen_om : plen < omega
  /-- Current index is below row limit. -/
  hplen_lim : plen < (inp.toVector[omega + i]'hlim).toNat
  /-- Current index is at least `idx'`. -/
  hidx_le : idx' ≤ plen
  /-- Current index is inside `inp`. -/
  hlt : plen < inp.toList.length
  /-- Validity flag `ok'` is already false. -/
  hnok : ¬ok' = true
  /-- Current inner invariant holds at `plen`. -/
  hinv : HintCheckTInv inp omega i plen idx' prev' first' ok' hlim

private theorem hintBitCheck_t_bad {inp : Slice UInt8} {omega i plen idx' prev' : Nat}
    {first' ok' : Bool} {hlim : omega + i < inp.len}
    (h : HintCheckTBadHyps inp omega i plen idx' prev' first' ok' hlim) :
    HintCheckTInv inp omega i (plen + 1) idx'
      (inp.toVector[plen]'(by simpa [Slice.len] using h.hlt)).toNat false false hlim := by
  have hplen_om := h.hplen_om
  have hplen_lim := h.hplen_lim
  have hidx_le := h.hidx_le
  have hlt := h.hlt
  have hpos :
    (inp.toVector[plen]'(by simpa [Slice.len] using hlt)).toNat = byteAt inp.toList plen := by
    simp [byteAt, List.getD_eq_getElem?_getD, hlt]
    rfl
  have hmin_next : min (inp.toVector[omega + i]'hlim).toNat (min (plen + 1) omega) = plen + 1 := by
    omega
  have hinvU := h.hinv
  dsimp only [HintCheckTInv] at hinvU ⊢
  rw [eq_false h.hnok, false_iff] at hinvU
  refine
    ⟨by
      simp only [Bool.false_eq_true, false_iff, hmin_next]
      omega, fun _ =>
      ⟨by omega, by
        rw [hmin_next, hpos]
        rfl⟩,
      ?_⟩
  simp only [Bool.false_eq_true, false_iff, hmin_next]
  rintro ⟨hrows, hstrict⟩
  exact hinvU.2.2 ⟨hrows, fun t₁ t₂ ht1 ht12 ht2 => hstrict t₁ t₂ ht1 ht12 (by omega)⟩

/-- Proof-only evidence for the pre-start `t`-step branch of `hintBitCheck`. -/
private structure HintCheckTBeforeHyps (inp : Slice UInt8) (omega i plen idx' prev' : Nat)
    (first' ok' : Bool) (hlim : omega + i < inp.len) : Prop where
  /-- Current clamped end equals `plen`. -/
  hcur : min (inp.toVector[omega + i]'hlim).toNat (min plen omega) = plen
  /-- Next clamped end equals `plen + 1`. -/
  hnext : min (inp.toVector[omega + i]'hlim).toNat (min (plen + 1) omega) = plen + 1
  /-- Current index is strictly before `idx'`. -/
  hgt : ¬idx' ≤ plen
  /-- Inner invariant holds at `plen`. -/
  hinv : HintCheckTInv inp omega i plen idx' prev' first' ok' hlim

private theorem hintBitCheck_t_before {inp : Slice UInt8} {omega i plen idx' prev' : Nat}
    {first' ok' : Bool} {hlim : omega + i < inp.len}
    (h : HintCheckTBeforeHyps inp omega i plen idx' prev' first' ok' hlim) :
    HintCheckTInv inp omega i (plen + 1) idx' prev' first' ok' hlim := by
  have hcur := h.hcur
  have hnext := h.hnext
  have hgt := h.hgt
  have hinv := h.hinv
  dsimp only [HintCheckTInv] at hinv ⊢
  refine ⟨?_, ?_, ?_⟩
  · rw [hnext]
    exact
      ⟨fun _ => by omega, fun _ => by
        rw [hcur] at hinv
        exact hinv.1.mpr (by omega)⟩
  · intro hf
    rw [hcur] at hinv
    have hle := hinv.1.mpr (by omega)
    rw [hle] at hf
    cases hf
  · rw [hnext, hinv.2.2, hcur]
    constructor <;> rintro ⟨hrows, _⟩ <;> exact ⟨hrows, fun t₁ t₂ ht1 ht12 ht2 => by omega⟩

/-- Proof-only evidence for the pre-padding `u`-step branch of `hintBitCheck`. -/
private structure HintCheckUSkipHyps (inp : Slice UInt8) (k omega plen idx' : Nat) (ok' : Bool) :
    Prop where
  /-- Current index is below `omega`. -/
  hplen : plen < omega
  /-- Current index is strictly below `idx'`. -/
  hgt : ¬idx' ≤ plen
  /-- Validity flag `ok'` is currently true. -/
  hok : ok' = true
  /-- Padding-loop invariant holds at `plen`. -/
  hinvU :
    ok' = true ↔
      HintRowsValid inp.toList omega k ∧ ∀ u < min plen omega, idx' ≤ u → byteAt inp.toList u = 0

private theorem hintBitCheck_u_skip {inp : Slice UInt8} {k omega plen idx' : Nat} {ok' : Bool}
    (h : HintCheckUSkipHyps inp k omega plen idx' ok') :
    (!(false : Bool)) = true ↔
      HintRowsValid inp.toList omega k ∧
        ∀ u < min (plen + 1) omega, idx' ≤ u → byteAt inp.toList u = 0 := by
  have hplen := h.hplen
  have hgt := h.hgt
  have hinvU := h.hinvU
  simp only [h.hok, true_iff] at hinvU
  simp only [show min (plen + 1) omega = plen + 1 by omega, Bool.not_false, true_iff]
  exact ⟨hinvU.1, fun u hu_lt hidx => hinvU.2 u (by omega) hidx⟩

private theorem hintBitCheck_u_bad {inp : Slice UInt8} {k omega plen idx' : Nat} {ok' : Bool}
    (hplen : plen < omega) (hnok : ¬ok' = true)
    (hinvU :
      ok' = true ↔
        HintRowsValid inp.toList omega k ∧
          ∀ u < min plen omega, idx' ≤ u → byteAt inp.toList u = 0) :
    false = true ↔
      HintRowsValid inp.toList omega k ∧
        ∀ u < min (plen + 1) omega, idx' ≤ u → byteAt inp.toList u = 0 := by
  rw [eq_false hnok, false_iff, not_and] at hinvU
  simp only [show min (plen + 1) omega = plen + 1 by omega, Bool.false_eq_true, false_iff, not_and]
  exact fun hrows hu => hinvU hrows (fun u hu_lt hidx => hu u (by omega) hidx)

private theorem hintBitCheck_t_first_inv {inp : Slice UInt8} {omega i plen idx_start : Nat}
    {first' ok' : Bool} (h : HintCheckTFirstHyps inp omega i plen idx_start first' ok') :
    HintCheckTInv inp omega i (plen + 1) idx_start
      (inp.toVector[plen]'(by simpa [Slice.len] using h.hplen_len)).toNat false ok'
      (by simpa [Slice.len] using h.hi_len) := by
  have hres := hintBitCheck_t_first h
  simpa only [HintCheckTInv, h.hok, eq_self_iff_true] using
    And.intro hres.hfirst (And.intro hres.hprev hres.hok)

private theorem hintBitCheck_t_next_inv {inp : Slice UInt8} {omega i plen idx_start prev' : Nat}
    {first' ok' : Bool} (h : HintCheckTNextHyps inp omega i plen idx_start prev' first' ok') :
    HintCheckTInv inp omega i (plen + 1) idx_start
      (inp.toVector[plen]'(by simpa [Slice.len] using h.hplen_len)).toNat false
      (decide (prev' < (inp.toVector[plen]'(by simpa [Slice.len] using h.hplen_len)).toNat))
      (by simpa [Slice.len] using h.hi_len) := by
  have hres := hintBitCheck_t_next h
  simpa only [HintCheckTInv, eq_self_iff_true, decide_eq_true_eq] using
    And.intro hres.hfirst (And.intro hres.hprev hres.hok)

private abbrev HintCheckIInv (inp : Slice UInt8) (k omega n idx' : Nat) (ok' : Bool) : Prop :=
  idx' ≤ omega ∧
    (ok' = true → idx' = if min n k = 0 then 0 else byteAt inp.toList (omega + min n k - 1)) ∧
    (ok' = true ↔ HintRowsValid inp.toList omega (min n k))

private theorem hintBitCheck_i_exit_inv {inp : Slice UInt8} {k omega plen idx' : Nat}
    {ok_outer ok_t : Bool} (h : HintCheckIExitHyps inp k omega plen idx' ok_outer ok_t) :
    HintCheckIInv inp k omega (plen + 1)
      (inp.toVector[omega + plen]'(by simpa [Slice.len] using h.hlen)).toNat ok_t := by
  have hres := hintBitCheck_i_exit h
  simpa only [HintCheckIInv, hintBitRowStart] using
    And.intro hres.hidx_le (And.intro hres.hstart hres.hrows)

private theorem hintBitCheck_i_fail_inv {inp : Slice UInt8} {k omega plen idx' : Nat} {ok' : Bool}
    (h : HintCheckIFailHyps inp k omega plen idx' ok') :
    HintCheckIInv inp k omega (plen + 1) idx' false := by
  have hres := hintBitCheck_i_fail h
  simpa only [HintCheckIInv, hintBitRowStart] using
    And.intro hres.hidx_le (And.intro hres.hstart hres.hrows)

/-- Proof-only evidence for exiting the inner `t` loop into `HintCheckIInv`. -/
private structure HintCheckIExitFromInvHyps (inp : Slice UInt8) (k omega plen idx' : Nat)
    (ok_outer ok_t : Bool) : Prop where
  /-- Row index is below `k`. -/
  hplen : plen < k
  /-- Limit byte index `omega + plen` is inside `inp`. -/
  hlim_lt : omega + plen < inp.toList.length
  /-- Parameter `omega` is at most 80. -/
  homega : omega ≤ 80
  /-- Prior cursor does not exceed row limit. -/
  hlim_ge : idx' ≤ (inp.toVector[omega + plen]'(by simpa [Slice.len] using hlim_lt)).toNat
  /-- Row limit does not exceed `omega`. -/
  hlim_le : (inp.toVector[omega + plen]'(by simpa [Slice.len] using hlim_lt)).toNat ≤ omega
  /-- Outer invariant holds at `plen`. -/
  houter : HintCheckIInv inp k omega plen idx' ok_outer
  /-- Inner loop exit validity equivalence. -/
  ht :
    ok_t = true ↔
      HintRowsValid inp.toList omega plen ∧
        ∀ t₁ t₂,
          idx' ≤ t₁ →
            t₁ < t₂ →
            t₂ <
              min (inp.toVector[omega + plen]'(by simpa [Slice.len] using hlim_lt)).toNat
                (min 80 omega) →
            byteAt inp.toList t₁ < byteAt inp.toList t₂

private theorem hintBitCheck_i_exit_from_inv {inp : Slice UInt8} {k omega plen idx' : Nat}
    {ok_outer ok_t : Bool} (h : HintCheckIExitFromInvHyps inp k omega plen idx' ok_outer ok_t) :
    HintCheckIInv inp k omega (plen + 1)
      (inp.toVector[omega + plen]'(by simpa [Slice.len] using h.hlim_lt)).toNat ok_t := by
  have houter' := h.houter
  have hplen := h.hplen
  simp only [HintCheckIInv, Nat.min_eq_left (by omega : plen ≤ k)] at houter'
  exact
    hintBitCheck_i_exit_inv
      ⟨h.hplen, h.hlim_lt, h.homega, by simpa only [hintBitRowStart] using houter'.2.1, houter'.2.2,
        h.ht, h.hlim_ge, h.hlim_le⟩

private theorem hintBitCheck_i_fail_from_inv {inp : Slice UInt8} {k omega plen idx' : Nat}
    {ok' : Bool} (hbounds : plen < k ∧ omega + plen < inp.toList.length)
    (hfail :
      ¬(idx' ≤ (inp.toVector[omega + plen]'(by simpa [Slice.len] using hbounds.2)).toNat ∧
          (inp.toVector[omega + plen]'(by simpa [Slice.len] using hbounds.2)).toNat ≤ omega))
    (houter : HintCheckIInv inp k omega plen idx' ok') :
    HintCheckIInv inp k omega (plen + 1) idx' false := by
  have houter' := houter
  simp only [HintCheckIInv, Nat.min_eq_left (by omega : plen ≤ k)] at houter'
  exact
    hintBitCheck_i_fail_inv
      ⟨hbounds.1, hbounds.2, houter'.1, by simpa only [hintBitRowStart] using houter'.2.1,
        houter'.2.2, hfail⟩

private theorem hintBitCheck_t_entry {inp : Slice UInt8} {k omega plen idx' : Nat} {ok' : Bool}
    {hlim : omega + plen < inp.len} (hplen : plen < k)
    (houter : HintCheckIInv inp k omega plen idx' ok') :
    HintCheckTInv inp omega plen 0 idx' 0 true ok' hlim := by
  refine ⟨by simp, by simp, ?_⟩
  rw [houter.2.2]
  simp [Nat.min_eq_right (Nat.zero_le _), Nat.min_eq_left (by omega : plen ≤ k)]

private theorem hintBitCheck_u_entry {inp : Slice UInt8} {k omega idx' : Nat} {ok' : Bool}
    (hk8 : k ≤ 8) (houter : HintCheckIInv inp k omega 8 idx' ok') :
    ok' = true ↔
      HintRowsValid inp.toList omega k ∧ ∀ u < min 0 omega, idx' ≤ u → byteAt inp.toList u = 0 := by
  have h2 := houter.2.2
  rw [Nat.min_eq_right hk8] at h2
  rw [h2]
  simp

private theorem hintBitCheck_t_nop {inp : Slice UInt8} {omega i plen idx' prev' : Nat}
    {first' ok' : Bool} {hlim : omega + i < inp.len}
    (hge : (inp.toVector[omega + i]'hlim).toNat ≤ plen)
    (hinv : HintCheckTInv inp omega i plen idx' prev' first' ok' hlim) :
    HintCheckTInv inp omega i (plen + 1) idx' prev' first' ok' hlim := by
  have heq :
    min (inp.toVector[omega + i]'hlim).toNat (min (plen + 1) omega) =
      min (inp.toVector[omega + i]'hlim).toNat (min plen omega) := by
    omega
  simpa only [HintCheckTInv, heq] using hinv

private theorem hintBitCheck_i_done {inp : Slice UInt8} {k omega plen idx' : Nat} {ok' : Bool}
    (hge : k ≤ plen ∧ k ≤ 8) (hinv : HintCheckIInv inp k omega plen idx' ok') :
    HintCheckIInv inp k omega 8 idx' ok' := by
  simpa only [HintCheckIInv, Nat.min_eq_right hge.1, Nat.min_eq_right hge.2] using hinv

private theorem hintBitCheck_t_done {inp : Slice UInt8} {omega i plen idx' prev' : Nat}
    {first' ok' : Bool} {hlim : omega + i < inp.len} (hge : omega ≤ plen ∧ omega ≤ 80)
    (hinv : HintCheckTInv inp omega i plen idx' prev' first' ok' hlim) :
    HintCheckTInv inp omega i 80 idx' prev' first' ok' hlim := by
  simpa only [HintCheckTInv, Nat.min_eq_right hge.1, Nat.min_eq_right hge.2] using hinv

private theorem hintBitCheck_u_done {b : List UInt8} {k omega plen idx' : Nat} {ok' : Bool}
    (hge : omega ≤ plen ∧ omega ≤ 80)
    (hinv :
      ok' = true ↔ HintRowsValid b omega k ∧ ∀ v < min plen omega, idx' ≤ v → byteAt b v = 0) :
    ok' = true ↔ HintRowsValid b omega k ∧ ∀ v < min 80 omega, idx' ≤ v → byteAt b v = 0 := by
  simpa only [Nat.min_eq_right hge.1, Nat.min_eq_right hge.2] using hinv

mp prove hintBitCheck by
  intro inp k omega
  mp_vcgen
  all_goals
    try (
        have := inp.bounded
        simp only [hintBitCheck.Pre, hintBitCheck.Post, hintBitValid, hintBitRowStart, Slice.len,
          sizeMax, Scalar.toNat_usize, Scalar.bound_usize, Nat.zero_add, List.length_nil,
          length_range_usize] at *
        all_goals try obtain ⟨rfl, _⟩ := Range.split_usize hsplit
        all_goals try simp only [List.length_append, List.length_singleton, decide_eq_true_eq] at *)
  all_goals try cases ‹false = true›
  all_goals
    try (
        exfalso
        omega)
  mp_case loop_entry.i => exact ⟨by omega, fun _ => rfl, by simp [HintRowsValid]⟩
  mp_case loop_step.i.then => exact hintBitCheck_i_done ⟨by omega, by omega⟩ hinv
  mp_case loop_entry.t =>
    simpa only [HintCheckTInv, eq_self_iff_true] using hintBitCheck_t_entry (by omega) hinv
  mp_case loop_step.t.else.then.then.then => exact hintBitCheck_t_done ⟨by omega, by omega⟩ hinv
  mp_case loop_step.t.else.then.then.else.then.then.then.then =>
    simpa only [HintCheckTInv, ‹ok' = true›, eq_self_iff_true] using
      hintBitCheck_t_first_inv
        ⟨by omega, by omega, by omega, by omega, by omega, ‹first' = true›, ‹ok' = true›, hinv.1,
          hinv.2.2⟩
  mp_case loop_step.t.else.then.then.else.then.then.then.else =>
    simpa only [HintCheckTInv, eq_self_iff_true, decide_eq_true_eq] using
      hintBitCheck_t_next_inv
        ⟨by omega, by omega, by omega, by omega, ‹¬first' = true›, ‹ok' = true›, hinv.2.1, hinv.2.2⟩
  mp_case loop_step.t.else.then.then.else.then.then.else =>
    simpa only [HintCheckTInv, eq_self_iff_true] using
      hintBitCheck_t_bad ⟨by omega, by omega, by omega, by omega, ‹¬ok' = true›, hinv⟩
  mp_case loop_step.t.else.then.then.else.then.else => exact hintBitCheck_t_nop (by omega) hinv
  mp_case loop_step.t.else.then.then.else.else.else =>
    exact hintBitCheck_t_before ⟨by omega, by omega, by omega, hinv⟩
  mp_case loop_exit.t.else.then.then =>
    exact
      hintBitCheck_i_exit_from_inv
        ⟨by omega, by omega, by omega, by omega, by omega, ‹idx' ≤ omega ∧ _›, hinv.2.2⟩
  mp_case loop_step.i.else.then.else loop_step.i.else.else.else =>
    exact hintBitCheck_i_fail_from_inv ⟨by omega, by omega⟩ (by omega) hinv
  mp_case loop_entry.u => exact hintBitCheck_u_entry (by omega) hinv
  mp_case loop_step.u.then =>
    exact hintBitCheck_u_done ⟨by omega, by omega⟩ ‹ok' = true ↔ HintRowsValid _ _ k ∧ _›
  mp_case loop_step.u.else.then.then =>
    exact hintBitCheck_u_step ⟨by omega, by omega, by omega, ‹ok' = true›, ‹ok' = true ↔ _›⟩
  mp_case loop_step.u.else.then.else =>
    exact hintBitCheck_u_skip ⟨by omega, by omega, ‹ok' = true›, ‹ok' = true ↔ _›⟩
  mp_case loop_step.u.else.else =>
    exact hintBitCheck_u_bad (by omega) ‹¬ok' = true› ‹ok' = true ↔ _›
  mp_case loop_exit.u =>
    have hinvOuter := ‹idx' ≤ omega ∧ _›
    exact
      hintBitCheck_u_exit
        ⟨by omega, by omega, by omega, ‹ok' = true ↔ _›, hinvOuter.2.1, hinvOuter.2.2⟩

/-- Iterative helper for `hintRowUnpackSpec`. -/
public def hintRowUnpackAux (start lim : Nat) (b : List UInt8) : Nat → Nat → Nat
  | 0, _ => 0
  | t + 1, p => if start ≤ t ∧ t < lim ∧ byteAt b t = p then 1 else hintRowUnpackAux start lim b t p

/-- Pure FIPS 204 hint-row unpacking specification. -/
public def hintRowUnpackSpec (b : List UInt8) (omega rowIdx p : Nat) : Nat :=
  let rawStart := if rowIdx > 0 then byteAt b (omega + rowIdx - 1) else 0
  let rawLim := byteAt b (omega + rowIdx)
  let start := if rawStart ≤ omega then rawStart else omega
  let lim := if rawLim ≤ omega then rawLim else omega
  hintRowUnpackAux start lim b omega p

-- Unpack row `rowIdx` from FIPS 204 hint bytes into `hRow` (`0`/`1` entries).
mp def hintRowUnpack (inp : &[UInt8]) (omega rowIdx : usize) (hRow : &mut Arr UInt64 256) requires
  rowIdx < 8 ∧ omega ≤ 80 ∧ omega + rowIdx < inp.len ensures
  (∀ p, (hp : p < 256) → (hRow'[p]'hp).toNat ≤ 1) ∧
    polyArrFn hRow' = hintRowUnpackSpec inp.toList omega rowIdx :
  Unit := do
  for p in 0...<256
      invariant pref _ =>
      (∀ j, (hj : j < 256) → j < pref.length → (hRow'[j]'hj).toNat ≤ 1) ∧
        (∀ j, (hj : j < 256) → j < pref.length → (hRow'[j]'hj).toNat = 0) do
    hRow[p] := 0
  let mut rawStart : usize := 0
  if rowIdx > 0 then
    rawStart := inp[omega + rowIdx - 1].toUsize
  let rawLim : usize := inp[omega + rowIdx].toUsize
  let start : usize := if rawStart ≤ omega then rawStart else omega
  let lim : usize := if rawLim ≤ omega then rawLim else omega
  for t in 0...<min omega 80
      invariant pref _ =>
      (∀ j, (hj : j < 256) → (hRow'[j]'hj).toNat ≤ 1) ∧
        (∀ j,
          (hj : j < 256) →
            (hRow'[j]'hj).toNat = hintRowUnpackAux start lim inp.toList pref.length j) do
    if start ≤ t && t < lim then
      let pos := inp[t].toUsize
      hRow[pos] := 1

private theorem hintRowUnpackAux_eq_of_le {start lim : Nat} {b : List UInt8} (k t p : Nat)
    (hlim : lim ≤ k) (hle : k ≤ t) :
    hintRowUnpackAux start lim b t p = hintRowUnpackAux start lim b k p := by
  induction t with
  | zero =>
    have hk : k = 0 := by omega
    subst hk
    rfl
  | succ t ih =>
    by_cases hkt : k = t + 1
    · subst hkt
      rfl
    · have hle' : k ≤ t := by omega
      simp only [hintRowUnpackAux]
      have hne : ¬(start ≤ t ∧ t < lim ∧ byteAt b t = p) := by
        intro h
        omega
      rw [ite_eq_right hne]
      exact ih hle'

/-- Loop invariant for the row-unpacking loop of `hintRowUnpack`. -/
private abbrev HintRowUnpackInv (hRow' : Vector UInt64 256) (start lim : Nat) (b : List UInt8)
    (t : Nat) : Prop :=
  (∀ j, (hj : j < 256) → (hRow'[j]'hj).toNat ≤ 1) ∧
    ∀ j, (hj : j < 256) → (hRow'[j]'hj).toNat = hintRowUnpackAux start lim b t j

private theorem hintRowUnpack_zero_step {hRow' : Vector UInt64 256} {k : Nat} (hk : k < 256)
    (h1 : ∀ j, (hj : j < 256) → j < k → (hRow'[j]'hj).toNat ≤ 1)
    (h2 : ∀ j, (hj : j < 256) → j < k → (hRow'[j]'hj).toNat = 0) :
    (∀ j, (hj : j < 256) → j < k + 1 → ((hRow'.set k 0 hk)[j]'hj).toNat ≤ 1) ∧
      ∀ j, (hj : j < 256) → j < k + 1 → ((hRow'.set k 0 hk)[j]'hj).toNat = 0 := by
  refine ⟨fun j hj hlt => ?_, fun j hj hlt => ?_⟩
  · by_cases hjp : j = k
    · subst hjp
      simp only [Vector.getElem_set_self]
      decide
    · simp only [Vector.getElem_set_ne _ _ (by omega : k ≠ j)]
      exact h1 j hj (by omega)
  · by_cases hjp : j = k
    · subst hjp
      simp only [Vector.getElem_set_self]
      rfl
    · simp only [Vector.getElem_set_ne _ _ (by omega : k ≠ j)]
      exact h2 j hj (by omega)

/-- Proof-only evidence for setting one hint entry in `hintRowUnpack`. -/
private structure HintRowSetHyps (inp : Slice UInt8) (hRow' : Vector UInt64 256)
    (start lim t : Nat) : Prop where
  /-- Current index is at least `start`. -/
  hge : start ≤ t
  /-- Current index is strictly below `lim`. -/
  htl : t < lim
  /-- Current index is inside `inp`. -/
  hlt : t < inp.toList.length
  /-- Loop invariant holds at `t`. -/
  hinv : HintRowUnpackInv hRow' start lim inp.toList t

private theorem hintRowUnpack_t_set {inp : Slice UInt8} {hRow' : Vector UInt64 256}
    {start lim t : Nat} (h : HintRowSetHyps inp hRow' start lim t) :
    let pos := (inp.toVector[t]'(by simpa [Slice.len] using h.hlt)).toNat
    HintRowUnpackInv (hRow'.set pos 1 (UInt8.toNat_lt _)) start lim inp.toList (t + 1) := by
  have hge := h.hge
  have htl := h.htl
  have hlt := h.hlt
  have hinv := h.hinv
  have hpos : (inp.toVector[t]'(by simpa [Slice.len] using hlt)).toNat = byteAt inp.toList t := by
    simp only [byteAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
    exact congrArg UInt8.toNat (Vector.getElem_toList ..).symm
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · by_cases hjp : j = (inp.toVector[t]'(by simpa [Slice.len] using hlt)).toNat
    · subst hjp
      rw [Vector.getElem_set, ite_eq_left rfl]
      decide
    · rw [Vector.getElem_set_ne]
      · exact hinv.1 j hj
      · intro heq
        apply hjp
        rw [← heq]
  · rw [hintRowUnpackAux]
    simp only [hpos]
    by_cases hjp : j = byteAt inp.toList t
    · rw [ite_eq_left ⟨hge, htl, hjp.symm⟩, Vector.getElem_set, ite_eq_left hjp.symm]
      decide
    · rw [Vector.getElem_set_ne,
        ite_eq_right
          (by
            intro h
            exact hjp h.2.2.symm)]
      · exact hinv.2 j hj
      · intro heq
        exact hjp heq.symm

/-- Proof-only evidence for exiting `hintRowUnpack`. -/
private structure HintRowExitHyps (inp : Slice UInt8) (hRow' : Vector UInt64 256)
    (omega rowIdx start lim : Nat) : Prop where
  /-- Parameter `omega` is at most 80. -/
  hom : omega ≤ 80
  /-- Clamped limit does not exceed `omega`. -/
  hlim_le : lim ≤ omega
  /-- Clamped start matches specification. -/
  hs :
    start =
      if (if 0 < rowIdx then byteAt inp.toList (omega + rowIdx - 1) else 0) ≤ omega then
        if 0 < rowIdx then byteAt inp.toList (omega + rowIdx - 1) else 0
      else omega
  /-- Clamped limit matches specification. -/
  hl :
    lim =
      if byteAt inp.toList (omega + rowIdx) ≤ omega then byteAt inp.toList (omega + rowIdx)
      else omega
  /-- Loop invariant holds after all 80 iterations. -/
  hinv : HintRowUnpackInv hRow' start lim inp.toList 80

private theorem hintRowUnpack_exit {inp : Slice UInt8} {hRow' : Vector UInt64 256}
    {omega rowIdx start lim : Nat} (h : HintRowExitHyps inp hRow' omega rowIdx start lim) :
    (∀ p, (hp : p < 256) → (hRow'[p]'hp).toNat ≤ 1) ∧
      polyArrFn hRow' = hintRowUnpackSpec inp.toList omega rowIdx := by
  refine ⟨h.hinv.1, funext fun p => ?_⟩
  by_cases hp : p < 256
  · simp only [polyArrFn, hp, ↓reduceDIte, hintRowUnpackSpec]
    rw [h.hinv.2 p hp, hintRowUnpackAux_eq_of_le omega 80 p h.hlim_le h.hom, h.hs, h.hl]
  · have hzero : ∀ s l t, hintRowUnpackAux s l inp.toList t p = 0 := by
      intro s l t
      induction t with
      | zero => rfl
      | succ t ih =>
        simp only [hintRowUnpackAux]
        have hlt : byteAt inp.toList t < 256 := UInt8.toNat_lt _
        rw [ite_eq_right_iff.mpr (by omega)]
        exact ih
    simp only [polyArrFn, hp, ↓reduceDIte, hintRowUnpackSpec]
    exact (hzero _ _ _).symm

private theorem slice_byteAt_eq {inp : Slice UInt8} {idx : Nat} (h : idx < inp.toList.length) :
    (inp.toVector[idx]'(by simpa [Slice.len] using h)).toNat = byteAt inp.toList idx := by
  simp only [byteAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  exact congrArg UInt8.toNat (Vector.getElem_toList ..).symm

private theorem hintRowUnpack_clamp_eq {x y omega : Nat} (hxy : x = y ∨ (¬x ≤ omega ∧ y = omega))
    (hle : y ≤ omega) : y = if x ≤ omega then x else omega := by
  split
  · rcases hxy with rfl | ⟨hn, _⟩
    · rfl
    · omega
  · rcases hxy with rfl | ⟨_, rfl⟩
    · omega
    · rfl

private theorem hintRowUnpack_t_nop {hRow' : Vector UInt64 256} {b : List UInt8} {start lim t : Nat}
    (hskip : ¬(start ≤ t ∧ t < lim)) (hinv : HintRowUnpackInv hRow' start lim b t) :
    HintRowUnpackInv hRow' start lim b (t + 1) := by
  refine ⟨hinv.1, fun j hj => ?_⟩
  rw [hintRowUnpackAux,
    ite_eq_right
      (by
        rintro ⟨h1, h2, _⟩
        exact hskip ⟨h1, h2⟩)]
  exact hinv.2 j hj

private theorem hintRowUnpack_t_done {hRow' : Vector UInt64 256} {b : List UInt8}
    {start lim t : Nat} (hle : lim ≤ t ∧ t ≤ 80) (hinv : HintRowUnpackInv hRow' start lim b t) :
    HintRowUnpackInv hRow' start lim b 80 :=
  ⟨hinv.1, fun j hj => by
    rw [hintRowUnpackAux_eq_of_le t 80 j hle.1 hle.2]
    exact hinv.2 j hj⟩

private theorem hintRowUnpack_start_clamp {inp : Slice UInt8} {omega rowIdx start : Nat}
    (hlen : omega + rowIdx < inp.toList.length) (hle : start ≤ omega)
    (hs :
      (0 < rowIdx →
          (inp.toVector[omega + rowIdx -
                    1]'(by
                    simpa [Slice.len] using Nat.lt_of_le_of_lt (Nat.sub_le _ _) hlen)).toNat =
              start ∨
            (¬(inp.toVector[omega + rowIdx -
                        1]'(by
                        simpa [Slice.len] using Nat.lt_of_le_of_lt (Nat.sub_le _ _) hlen)).toNat ≤
                  omega ∧
              start = omega)) ∧
        (¬0 < rowIdx → start = 0)) :
    start =
      if (if 0 < rowIdx then byteAt inp.toList (omega + rowIdx - 1) else 0) ≤ omega then
        if 0 < rowIdx then byteAt inp.toList (omega + rowIdx - 1) else 0
      else omega := by
  by_cases hr : 0 < rowIdx
  · have hst := slice_byteAt_eq (inp := inp) (idx := omega + rowIdx - 1) (by omega)
    simp only [hr, ↓reduceIte, ← hst]
    exact hintRowUnpack_clamp_eq (hs.1 hr) hle
  · simp only [hr, ↓reduceIte]
    exact hintRowUnpack_clamp_eq (Or.inl (hs.2 hr).symm) hle

mp prove hintRowUnpack by
  intro inp omega rowIdx hRow
  mp_vcgen
  all_goals
    ( have := inp.bounded
      simp only [hintRowUnpack.Pre, hintRowUnpack.Post, Slice.len, sizeMax, Scalar.toNat_usize,
        Scalar.bound_usize, Nat.zero_add, List.length_append, List.length_singleton,
        List.length_nil, length_range_usize, decide_eq_true_eq] at *
      try obtain ⟨rfl, _⟩ := Range.split_usize hsplit
      try (
          have := UInt8.toNat_lt (inp.toVector[pref.length]'‹_›)
          omega))
  all_goals try cases ‹false = true›
  all_goals try omega
  mp_case loop_entry.p => refine ⟨fun j hj hlt => by omega, fun j hj hlt => by omega⟩
  mp_case loop_step.p => exact hintRowUnpack_zero_step (by omega) hinv.1 hinv.2
  mp_case
    loop_entry.t =>
    have h1st :=
      ‹(∀ j, (hj : j < 256) → j < 256 → (hRow'[j]'hj).toNat ≤ 1) ∧
          (∀ j, (hj : j < 256) → j < 256 → (hRow'[j]'hj).toNat = 0)›
    exact
      ⟨fun j hj => h1st.1 j hj (by omega), fun j hj => by
        simp [hintRowUnpackAux, h1st.2 j hj (by omega)]⟩
  mp_case
    loop_step.t =>
    have h2nd :=
      ‹(∀ j, (hj : j < 256) → (hRow'[j]'hj).toNat ≤ 1) ∧
          ∀ j, (hj : j < 256) → (hRow'[j]'hj).toNat = hintRowUnpackAux _ _ inp.toList pref.length j›
    first
    | exact hintRowUnpack_t_done ⟨by omega, by omega⟩ h2nd
    | exact hintRowUnpack_t_nop (by omega) h2nd
    | exact hintRowUnpack_t_set ⟨by omega, by omega, by omega, h2nd⟩
  mp_case
    loop_exit.t =>
    have h2nd :=
      ‹(∀ j, (hj : j < 256) → (hRow'[j]'hj).toNat ≤ 1) ∧
          ∀ j, (hj : j < 256) → (hRow'[j]'hj).toNat = hintRowUnpackAux _ _ inp.toList 80 j›
    have hlim := slice_byteAt_eq (inp := inp) (idx := omega + rowIdx) (by omega)
    refine
      hintRowUnpack_exit
        ⟨by omega, by omega,
          hintRowUnpack_start_clamp (by omega) (by omega) ⟨fun _ => by omega, fun _ => by omega⟩,
          ?_, h2nd⟩
    rw [← hlim]
    exact hintRowUnpack_clamp_eq (by omega) (by omega)
  all_goals
    exfalso
    omega

/-- Proof-only evidence for the length of a conditionally full sub-slice `[lo, hi)`. -/
private structure SliceLenIfHyps (P : Prop) [Decidable P] (xs : List UInt8) (n lo hi : Nat)
    (v : Vector UInt8 n) : Prop where
  /-- Slice bytes equal either the full vector or the `[lo, hi)` slice. -/
  heq :
    if P then xs = Vector.toList v else xs = List.take (hi - lo) (List.drop lo (Vector.toList v))
  /-- Full-slice guard implies `hi - lo = n`. -/
  hfull : P → hi - lo = n
  /-- Start offset does not exceed end offset. -/
  hle : lo ≤ hi
  /-- End offset does not exceed vector length `n`. -/
  hhi : hi ≤ n

private theorem slice_len_if {P : Prop} [Decidable P] {xs : List UInt8} {n lo hi : Nat}
    {v : Vector UInt8 n} (h : SliceLenIfHyps P xs n lo hi v) : xs.length = hi - lo := by
  have h1 := h.heq
  have hle := h.hle
  have hhi := h.hhi
  by_cases hp : P
  · simp only [hp, ↓reduceIte] at h1
    rw [h1, Vector.length_toList, h.hfull hp]
  · simp only [hp, ↓reduceIte] at h1
    rw [h1, List.length_take, List.length_drop, Vector.length_toList]
    omega

/-- Proof-only evidence for the length of a conditionally full prefix slice `[0, hi)`. -/
private structure SliceLenPrefixHyps (P : Prop) [Decidable P] (xs : List UInt8) (n hi : Nat)
    (v : Vector UInt8 n) : Prop where
  /-- Slice bytes equal either the full vector or the `[0, hi)` prefix. -/
  heq : if P then xs = Vector.toList v else xs = List.take hi (List.drop 0 (Vector.toList v))
  /-- Full-slice guard implies `hi = n`. -/
  hfull : P → hi = n
  /-- Prefix length does not exceed vector length `n`. -/
  hhi : hi ≤ n

private theorem slice_len_prefix {P : Prop} [Decidable P] {xs : List UInt8} {n hi : Nat}
    {v : Vector UInt8 n} (h : SliceLenPrefixHyps P xs n hi v) : xs.length = hi := by
  have :=
    @slice_len_if P _ xs n 0 hi v
      ⟨by simpa using h.heq, by simpa using h.hfull, Nat.zero_le hi, h.hhi⟩
  simpa using this

/-- Proof-only evidence for the length of a prefix slice when the full-slice guard is false. -/
private structure IteLenFalseHyps (P : Prop) (d : Decidable P) (xs : List UInt8) (n hi : Nat)
    (v : Vector UInt8 n) : Prop where
  /-- Full-slice guard does not hold. -/
  hnp : ¬P
  /-- Conditional slice equation over decidable instance `d`. -/
  heq : @ite _ P d (xs = v.toList) (xs = List.take hi (List.drop 0 v.toList))
  /-- Prefix length does not exceed vector length `n`. -/
  hhi : hi ≤ n

private theorem ite_len_false {P : Prop} {d : Decidable P} {xs : List UInt8} {n hi : Nat}
    {v : Vector UInt8 n} (h : IteLenFalseHyps P d xs n hi v) : xs.length = hi := by
  cases d with
  | isTrue hp => exact absurd hp h.hnp
  | isFalse _ =>
    have h2 : xs = List.take hi (List.drop 0 v.toList) := h.heq
    have hhi := h.hhi
    rw [h2, List.length_take, List.length_drop, Vector.length_toList]
    omega

end

-- Zero-initialized polynomial and small output byte workspace used by verification.
mp table zeroPoly : Arr UInt64 256 := Vector.replicate 256 0

mp table zeroU8_192 : Arr UInt8 192 := Vector.replicate 192 0

private theorem zeroPoly_valid : PolyValid zeroPoly := by
  intro j hj
  simp [zeroPoly]

/-- Predicate asserting all 256 coefficients of a polynomial array are strictly below `bound`. -/
@[expose]
public def PolyLt (bound : Nat) (a : Arr UInt64 256) : Prop :=
  ∀ j, (hj : j < 256) → (a[j]'hj).toNat < bound

section

variable {ℓ : Secrecy}

-- Constant-time in-place polynomial addition modulo `q`.
public mp def polyAddInPlace (acc : &mut Arr (Labeled ℓ UInt64) 256)
  (b : &Arr (Labeled ℓ UInt64) 256) requires PolyValid acc ∧ PolyValid b ensures
  PolyValid acc' ∧ (∀ j < 256, polyArrFn acc' j = (polyArrFn acc j + polyArrFn b j) % qNat) :
  Unit := do
  for i in 0...<256
      invariant pref _ =>
      PolyMapInv (fun j => (polyArrFn acc j + polyArrFn b j) % qNat) acc' acc pref.length do
    acc[i] := modAdd acc[i] b[i]

mp prove polyAddInPlace by
  intro acc b
  mp_vcgen
  all_goals
    try
      simp only [polyAddInPlace.Pre, polyAddInPlace.Post, modAdd.Pre, modAdd.Post, PolyValid,
        List.length_append, List.length_singleton, List.length_nil, length_range_usize] at *
  all_goals
    try (
        obtain ⟨rfl, _⟩ := Range.split_usize ‹_ = _ ++ _ :: _›
        try omega)
  all_goals try omega
  mp_case loop_entry.i => exact fun j hj => by simp
  mp_case pre.Millipede.Lib.Crypto.MlDsa.modAdd =>
    have hi : pref.length < 256 := by omega
    have hcur := hinv pref.length hi
    simp only [Nat.lt_irrefl, ↓reduceIte] at hcur
    rw [hcur]
    exact ⟨h_pre.1 pref.length hi, h_pre.2 pref.length hi⟩
  mp_case loop_step.i =>
    have hi : pref.length < 256 := by omega
    have hcur := hinv pref.length hi
    simp only [Nat.lt_irrefl, ↓reduceIte] at hcur
    exact polyMap_step ⟨pref.length, hi⟩ hinv (by simp [polyArrFn, hi, h_modAdd.1, hcur])
  mp_case loop_exit.i => exact polyMap_exit_polyArrFn hinv (fun _ _ => Nat.mod_lt _ (by decide))

-- Constant-time in-place polynomial subtraction modulo `q`.
public mp def polySubInPlace (acc : &mut Arr (Labeled ℓ UInt64) 256)
  (b : &Arr (Labeled ℓ UInt64) 256) requires PolyValid acc ∧ PolyValid b ensures
  PolyValid acc' ∧ (∀ j < 256, polyArrFn acc' j = (polyArrFn acc j + qNat - polyArrFn b j) % qNat) :
  Unit := do
  for i in 0...<256
      invariant pref _ =>
      PolyMapInv (fun j => (polyArrFn acc j + qNat - polyArrFn b j) % qNat) acc' acc pref.length do
    acc[i] := modSub acc[i] b[i]

mp prove polySubInPlace by
  intro acc b
  mp_vcgen
  all_goals
    try
      simp only [polySubInPlace.Pre, polySubInPlace.Post, modSub.Pre, modSub.Post, PolyValid,
        List.length_append, List.length_singleton, List.length_nil, length_range_usize] at *
  all_goals
    try (
        obtain ⟨rfl, _⟩ := Range.split_usize ‹_ = _ ++ _ :: _›
        try omega)
  all_goals try omega
  mp_case loop_entry.i => exact fun j hj => by simp
  mp_case pre.Millipede.Lib.Crypto.MlDsa.modSub =>
    have hi : pref.length < 256 := by omega
    have hcur := hinv pref.length hi
    simp only [Nat.lt_irrefl, ↓reduceIte] at hcur
    rw [hcur]
    exact ⟨h_pre.1 pref.length hi, h_pre.2 pref.length hi⟩
  mp_case loop_step.i =>
    have hi : pref.length < 256 := by omega
    have hcur := hinv pref.length hi
    simp only [Nat.lt_irrefl, ↓reduceIte] at hcur
    exact polyMap_step ⟨pref.length, hi⟩ hinv (by simp [polyArrFn, hi, h_modSub.1, hcur])
  mp_case loop_exit.i => exact polyMap_exit_polyArrFn hinv (fun _ _ => Nat.mod_lt _ (by decide))

-- Constant-time in-place multiplication by `2^13` modulo `q` for `t1` (`< 1024`).
public mp def polyShiftL (a : &mut Arr (Labeled ℓ UInt64) 256) requires PolyLt 1024 a ensures
  PolyValid a' ∧ (∀ j < 256, polyArrFn a' j = (polyArrFn a j * 2 ^ 13) % qNat) : Unit := do
  for i in 0...<256
      invariant pref _ => PolyMapInv (fun j => (polyArrFn a j * 2 ^ 13) % qNat) a' a pref.length do
    a[i] := ctCondSubQ (a[i] <<< (13 : UInt64))

mp prove polyShiftL by
  intro a
  mp_vcgen
  all_goals
    try
      simp only [polyShiftL.Pre, polyShiftL.Post, ctCondSubQ.Pre, ctCondSubQ.Post, PolyLt,
        PolyValid, Scalar.toNat_u64, List.length_append, List.length_singleton, List.length_nil,
        length_range_usize] at *
  all_goals
    try (
        obtain ⟨rfl, _⟩ := Range.split_usize ‹_ = _ ++ _ :: _›
        try omega)
  all_goals
    try (
        exfalso
        exact ‹¬UInt64.toNat _ < 64› (by decide))
  all_goals try omega
  mp_case loop_entry.i => exact fun j hj => by simp
  mp_case pre.Millipede.Lib.Crypto.MlDsa.ctCondSubQ =>
    have hi : pref.length < 256 := by omega
    have hcur := hinv pref.length hi
    simp only [Nat.lt_irrefl, ↓reduceIte] at hcur
    rw [UInt64.toNat_shiftLeft, show (13 : UInt64).toNat % 64 = 13 by decide, Nat.shiftLeft_eq,
      hcur]
    have hlt := h_pre pref.length hi
    have : (a[pref.length]'hi).toNat * 2 ^ 13 < 1024 * 2 ^ 13 :=
      Nat.mul_lt_mul_of_pos_right hlt (by decide)
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  mp_case loop_step.i =>
    have hi : pref.length < 256 := by omega
    have hcur := hinv pref.length hi
    simp only [Nat.lt_irrefl, ↓reduceIte] at hcur
    have hlt := h_pre pref.length hi
    have _ : (a[pref.length]'hi).toNat * 2 ^ 13 < 1024 * 2 ^ 13 :=
      Nat.mul_lt_mul_of_pos_right hlt (by decide)
    refine polyMap_step ⟨pref.length, hi⟩ hinv ?_
    rw [h_ctCondSubQ.1, UInt64.toNat_shiftLeft, show (13 : UInt64).toNat % 64 = 13 by decide,
      Nat.shiftLeft_eq, hcur, Nat.mod_eq_of_lt (by omega)]
    simp only [polyArrFn, hi, ↓reduceDIte, condSubQSpec]
    by_cases hq : (a[pref.length]'hi).toNat * 2 ^ 13 < qNat
    · simp only [hq, ↓reduceIte, Nat.mod_eq_of_lt hq]
    · have hsub : (a[pref.length]'hi).toNat * 2 ^ 13 - qNat < qNat := by
        unfold qNat at *
        omega
      rw [ite_eq_right hq,
        Nat.mod_eq_sub_mod
          (by
            unfold qNat at *
            omega),
        Nat.mod_eq_of_lt hsub]
  mp_case loop_exit.i => exact polyMap_exit_polyArrFn hinv (fun _ _ => Nat.mod_lt _ (by decide))

-- Constant-time variable-width signed/offset unpacking (`b - packed mod q`).
public mp def unpackOffsetPoly (b : UInt64) (w : usize) (inp : &[Labeled ℓ UInt8])
  (out : &mut Arr (Labeled ℓ UInt64) 256) requires
  1 ≤ w ∧ w ≤ 20 ∧ b < qNat ∧ 32 * w ≤ inp.len ensures
  PolyValid out' ∧
    (∀ j < 256, polyArrFn out' j = (b + qNat - unpackBitsSpec w (byteAt inp.toList) j) % qNat) :
  Unit := do
  unpackBits inp (&mut out) w
  for i in 0...<256
      invariant pref _ =>
      PolyMapInv (fun j => (b.toNat + qNat - unpackBitsSpec w (byteAt inp.toList) j) % qNat) out'
        out pref.length do
    out[i] := modSub b out[i]

mp prove unpackOffsetPoly by
  intro b w inp out
  mp_vcgen
  all_goals
    try (
        have := inp.bounded
        simp only [unpackOffsetPoly.Pre, unpackOffsetPoly.Post, unpackBits.Pre, unpackBits.Post,
          modSub.Pre, modSub.Post, PolyValid, Slice.len, sizeMax, qNat, List.length_append,
          List.length_singleton, List.length_nil, length_range_usize] at *
        all_goals
          try (
              obtain ⟨rfl, _⟩ := Range.split_usize ‹_ = _ ++ _ :: _›
              try omega)
        all_goals try omega)
  all_goals try exact trivial
  mp_case
    pre.Millipede.Lib.Crypto.MlDsa.unpackBits =>
    have hxl : x.toList.length = inp.toList.length := congrArg List.length ‹x.toList = inp.toList›
    omega
  mp_case loop_entry.i => exact fun j hj => by simp
  mp_case pre.Millipede.Lib.Crypto.MlDsa.modSub =>
    have hi : pref.length < 256 := by omega
    have hcur := hinv pref.length hi
    simp only [Nat.lt_irrefl, ↓reduceIte] at hcur
    have h2w := h_unpackBits.2 pref.length hi
    have h20 : 2 ^ w ≤ 2 ^ 20 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  mp_case loop_step.i =>
    have hi : pref.length < 256 := by omega
    have hcur := hinv pref.length hi
    simp only [Nat.lt_irrefl, ↓reduceIte] at hcur
    have hxu : x.toList = inp.toList := by assumption
    rw [hxu] at h_unpackBits
    exact
      polyMap_step ⟨pref.length, hi⟩ hinv (by rw [h_modSub.1, hcur, h_unpackBits.1 pref.length hi])
  mp_case loop_exit.i => exact polyMap_exit_polyArrFn hinv (fun _ _ => Nat.mod_lt _ (by decide))

end

-- Recover `w1` polynomial from unpacked `0`/`1` hint array `hRow` and `r`.
public mp def useHintPoly (hRow : &Arr UInt64 256) (r : &Arr UInt64 256) (gamma2 : UInt64)
  (w1 : &mut Arr UInt64 256) requires
  (∀ p, (hp : p < 256) → (hRow[p]'hp).toNat ≤ 1) ∧
    PolyValid r ∧ (gamma2 = 95232 ∨ gamma2 = 261888) ensures
  PolyLt ((qNat - 1) / (2 * gamma2)) w1' ∧
    (∀ j < 256, polyArrFn w1' j = useHintSpec (polyArrFn hRow j) (polyArrFn r j) gamma2) :
  Unit := do
  for i in 0...<256
      invariant pref _ =>
      PolyMapInv (fun j => useHintSpec (polyArrFn hRow j) (polyArrFn r j) gamma2.toNat) w1' w1
        pref.length do
    w1[i] := useHint hRow[i] r[i] gamma2

mp prove useHintPoly by
  intro hRow r gamma2 w1
  mp_vcgen
  all_goals
    try
      simp only [useHintPoly.Pre, useHintPoly.Post, useHint.Pre, useHint.Post, PolyLt, PolyValid,
        List.length_append, List.length_singleton, List.length_nil, length_range_usize] at *
  all_goals
    try (
        obtain ⟨rfl, _⟩ := Range.split_usize ‹_ = _ ++ _ :: _›
        try omega)
  all_goals try omega
  mp_case loop_entry.i => exact fun j hj => by simp
  mp_case pre.Millipede.Lib.Crypto.MlDsa.useHint =>
    exact ⟨h_pre.1 pref.length ‹_›, h_pre.2.1 pref.length ‹_›, h_pre.2.2⟩
  mp_case loop_step.i =>
    have hi : pref.length < 256 := by omega
    exact polyMap_step ⟨pref.length, hi⟩ hinv (by simp [polyArrFn, hi, h_useHint.1])
  mp_case loop_exit.i =>
    exact
      polyMap_exit_lt hinv
        (fun j hj => by
          have hh : (hRow[j]'hj).toNat ≤ 1 := h_pre.1 j hj
          have hr : (r[j]'hj).toNat < qNat := h_pre.2.1 j hj
          simp only [polyArrFn, hj, ↓reduceDIte, useHintSpec]
          have hd := (decompose_correct _ _ hr h_pre.2.2).1
          rcases h_pre.2.2 with hg | hg <;> simp only [hg, qNat] at hd ⊢ <;> split <;>
            (try split) <;>
            first
            | exact hd
            | exact Nat.mod_lt _ (by decide))

private theorem bytesVal_congr {b1 b2 : Nat → Nat} (n : Nat) (h : ∀ k < n, b1 k = b2 k) :
    bytesVal b1 n = bytesVal b2 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [bytesVal]
    rw [ih (fun k hk => h k (by omega)), h n (by omega)]

private theorem unpackBitsSpec_take (w : Nat) (xs : List UInt8) (j : Nat) :
    unpackBitsSpec w (byteAt (xs.take (32 * w))) j = unpackBitsSpec w (byteAt xs) j := by
  simp only [unpackBitsSpec]
  exact
    congrArg (fun x => (x / 2 ^ (j * w)) % 2 ^ w)
      (bytesVal_congr (32 * w) (fun k hk => by simp [byteAt, hk]))

private theorem bytesVal_lt_pow {b : Nat → Nat} (hb : ∀ k, b k < 256) (n : Nat) :
    bytesVal b n < 2 ^ (8 * n) := by
  induction n with
  | zero => simp [bytesVal]
  | succ n ih =>
    simp only [bytesVal]
    rw [Nat.mod_eq_of_lt (hb n), Nat.mul_succ, Nat.pow_add]
    have hbn : 1 + b n ≤ 2 ^ 8 := by
      have := hb n
      omega
    calc
      bytesVal b n + b n * 2 ^ (8 * n) < 2 ^ (8 * n) + b n * 2 ^ (8 * n) :=
        Nat.add_lt_add_right ih _
      _ = (1 + b n) * 2 ^ (8 * n) := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ 2 ^ 8 * 2 ^ (8 * n) := Nat.mul_le_mul_right _ hbn
      _ = 2 ^ (8 * n) * 2 ^ 8 := Nat.mul_comm _ _

private theorem byteAt_lt_256 (xs : List UInt8) (k : Nat) : byteAt xs k < 256 :=
  UInt8.toNat_lt (xs.getD k 0)

private theorem byteAt_eq_bytesVal_div (xs : List UInt8) {n k : Nat} (hk : k < n) :
    byteAt xs k = (bytesVal (byteAt xs) n / 2 ^ (8 * k)) % 256 := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [bytesVal]
    by_cases hkn : k = n
    · subst hkn
      have hlt : bytesVal (byteAt xs) k < 2 ^ (8 * k) := bytesVal_lt_pow (byteAt_lt_256 xs) k
      have hpos : 0 < 2 ^ (8 * k) := Nat.pow_pos (by decide)
      rw [Nat.mod_eq_of_lt (byteAt_lt_256 xs k), Nat.add_mul_div_right _ _ hpos,
        Nat.div_eq_of_lt hlt, Nat.zero_add, Nat.mod_eq_of_lt (byteAt_lt_256 xs k)]
    · have hklt : k < n := by omega
      have hpow : 2 ^ (8 * n) = 2 ^ (8 * k) * 2 ^ (8 * (n - k)) := by
        rw [← Nat.pow_add, ← Nat.mul_add]
        congr 1
        omega
      have hpow2 : 2 ^ (8 * (n - k)) = 256 * 2 ^ (8 * (n - k - 1)) := by
        have hpos : 1 ≤ n - k := by omega
        calc
          2 ^ (8 * (n - k)) = 2 ^ (8 + 8 * (n - k - 1)) := by
            congr 1
            omega
          _ = 2 ^ 8 * 2 ^ (8 * (n - k - 1)) := by rw [Nat.pow_add]
          _ = 256 * 2 ^ (8 * (n - k - 1)) := rfl
      rw [Nat.mod_eq_of_lt (byteAt_lt_256 xs n), hpow, ← Nat.mul_assoc, Nat.mul_comm (byteAt xs n),
        Nat.mul_assoc, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)), hpow2, ← Nat.mul_assoc,
        Nat.mul_comm (byteAt xs n), Nat.mul_assoc, Nat.add_mul_mod_self_left, ← ih hklt]

private theorem list_take_eq_of_bytesVal {xs : List UInt8} {w : Nat} (hlen : 32 * w ≤ xs.length)
    {c : Nat → Nat} (hv : bytesVal (byteAt xs) (32 * w) = bitStream w c 256) :
    xs.take (32 * w) = List.ofFn (fun i : Fin (32 * w) => UInt8.ofNat (packBitsSpec w c i)) := by
  apply List.ext_getElem
  · simp [List.length_take, hlen]
  · intro i hi1 hi2
    simp only [List.length_take] at hi1
    have hi : i < 32 * w := by omega
    have hbyte : (xs[i]'(by omega)).toNat = packBitsSpec w c i := by
      have h1 : (xs[i]'(by omega)).toNat = byteAt xs i := by
        simp [byteAt, List.getD_eq_getElem?_getD, show i < xs.length by omega]
      rw [h1, byteAt_eq_bytesVal_div xs hi, hv]
      rfl
    simp [List.getElem_take, List.getElem_ofFn, ← hbyte, UInt8.ofNat_toNat]

/-- Pure FIPS 204 `μ = H(tr || [0, |ctx|, ctx] || m, 64)` (or `H(tr || m, 64)` when `useDomain = false`). -/
public def mlDsaComputeMuSpec (pk m ctx : List UInt8) (useDomain : Bool) : List UInt8 :=
  let tr := shake256Spec pk 64
  let dom := if useDomain then [0, UInt8.ofNat ctx.length] ++ ctx else []
  shake256Spec (tr ++ dom ++ m) 64

-- FIPS 204 `tr = H(pk, 64)` and `mu = H(tr || [0, |ctx|, ctx] || m, 64)`.
public mp def mlDsaComputeMu (pk m ctx : &[UInt8]) (useDomain : Bool)
  (mu : &mut Arr UInt8 64) requires pk.len ≤ maxMsgLen ∧ m.len ≤ maxMsgLen ∧ ctx.len ≤ 255 ensures
  mu'.toList = mlDsaComputeMuSpec pk.toList m.toList ctx.toList useDomain : Unit := do
  let mut tr : Arr UInt8 64 := .replicate _ 0
  Sha3.shake256 pk (&mut tr[0...<64])
  let mut st : Arr UInt64 25 := .replicate _ 0
  let mut pos : usize := 0
  Sha3.shakeAbsorbSlice (&mut st) (&mut pos) 136 (&tr[0...<64])
  if useDomain then
    Sha3.shakeAbsorbByte (&mut st) (&mut pos) 136 0
    Sha3.shakeAbsorbByte (&mut st) (&mut pos) 136 ctx.len.toUInt8
    Sha3.shakeAbsorbSlice (&mut st) (&mut pos) 136 ctx
  Sha3.shakeAbsorbSlice (&mut st) (&mut pos) 136 m
  Sha3.shakeFinal (&mut st) (&mut pos) 136
  Sha3.shakeSqueezeSlice (&mut st) (&mut pos) 136 (&mut mu[0...<64])

mp prove mlDsaComputeMu by
  intro pk m ctx useDomain mu
  mp_vcgen
  all_goals
    try (
        have := pk.bounded
        have := m.bounded
        have := ctx.bounded
        simp_all [mlDsaComputeMu.Pre, mlDsaComputeMu.Post, Sha3.shake256.Pre, Sha3.shake256.Post,
          Sha3.shakeAbsorbSlice.Pre, Sha3.shakeAbsorbSlice.Post, Sha3.shakeAbsorbByte.Pre,
          Sha3.shakeAbsorbByte.Post, Sha3.shakeFinal.Pre, Sha3.shakeFinal.Post,
          Sha3.shakeSqueezeSlice.Pre, Sha3.shakeSqueezeSlice.Post, Sha3.shake128Rate,
          Sha3.shake256Rate, Sha3.maxMsgLen, Sha3.maxOutLen, Slice.len, sizeMax, length_range_usize,
          Slice.toList_ofVector]
        all_goals try omega)
  all_goals try exact trivial
  all_goals
    try (
        have htr : tr.toList.length = 64 := Vector.length_toList _
        rw [‹_ = _›] at *
        simp only [Vector.length_toList, htr, Slice.len]
        omega)
  all_goals
    try (
        simp only [shake256Spec_length]
        try omega)
  all_goals try exact Sha3.shakeSqueezeSpec_length 136 64 _
  mp_case post.then =>
    have hsf := h_shakeFinal.2
    rw [h_shakeFinal.1] at hsf
    simp only [mlDsaComputeMuSpec, shake256Spec, ← Sha3.shakeXofSpec_256, Sha3.shakeXofSpec,
      Sha3.shake256Rate, ShakeState.init, Sha3.ShakeState.init, Sha3.stateWords, ↓reduceIte] at *
    have hrep :
      ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List UInt64) =
        List.replicate 25 0 :=
      rfl
    try rw [hrep] at hsf
    rw [hsf]
    simp only [shakeAbsorbSliceSpec_append]
    rw [Nat.mod_eq_of_lt (by omega : ctx.toList.length < 256)]
    have hpair :
      ∀ s a b,
        Sha3.shakeAbsorbSliceSpec 136 s [a, b] =
          Sha3.shakeAbsorbByteSpec 136 (Sha3.shakeAbsorbByteSpec 136 s a) b :=
      fun _ _ _ => rfl
    rw [hpair]
  mp_case post.else =>
    have hsf := h_shakeFinal.2
    rw [h_shakeFinal.1] at hsf
    simp only [mlDsaComputeMuSpec, shake256Spec, ← Sha3.shakeXofSpec_256, Sha3.shakeXofSpec,
      Sha3.shake256Rate, ShakeState.init, Sha3.ShakeState.init, Sha3.stateWords, Bool.false_eq_true,
      ↓reduceIte, List.append_nil] at *
    have hrep :
      ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List UInt64) =
        List.replicate 25 0 :=
      rfl
    try rw [hrep] at hsf
    rw [hsf]
    simp only [shakeAbsorbSliceSpec_append]

private theorem slice_take_drop_stride (x zBytes : Slice UInt8) (idx stride : Nat)
    (ha :
      if idx * stride = 0 ∧ (idx + 1) * stride - idx * stride = zBytes.toList.length then
        x.toList = Vector.toList zBytes.toVector
      else
        x.toList =
          List.take ((idx + 1) * stride - idx * stride)
            (List.drop (idx * stride) (Vector.toList zBytes.toVector))) :
    x.toList = List.take stride (List.drop (idx * stride) zBytes.toList) := by
  have hsub : (idx + 1) * stride - idx * stride = stride := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  rw [hsub] at ha
  split at ha
  · rename_i hif
    rw [ha, hif.1, List.drop_zero]
    exact (List.take_of_length_le (Nat.le_of_eq hif.2.symm)).symm
  · exact ha

/-- Proof-only evidence for the length of a strided chunk `[idx * stride, (idx + 1) * stride)`. -/
private structure StrideSliceHyps (x zBytes : Slice UInt8) (idx l stride : Nat) : Prop where
  /-- Total buffer length equals `l * stride`. -/
  hlen : l * stride = zBytes.toList.length
  /-- Chunk index is strictly below `l`. -/
  hidx : idx < l
  /-- Sub-slice equation produced by slice indexing. -/
  ha :
    if idx * stride = 0 ∧ (idx + 1) * stride - idx * stride = zBytes.toList.length then
      x.toList = Vector.toList zBytes.toVector
    else
      x.toList =
        List.take ((idx + 1) * stride - idx * stride)
          (List.drop (idx * stride) (Vector.toList zBytes.toVector))

private theorem slice_take_drop_stride_len (x zBytes : Slice UInt8) (idx l stride : Nat)
    (h : StrideSliceHyps x zBytes idx l stride) : x.toList.length = stride := by
  have h1 := h.hlen
  have h2 := h.hidx
  rw [slice_take_drop_stride x zBytes idx stride h.ha, List.length_take, List.length_drop, ← h1]
  have hm := Nat.mul_le_mul_right stride (by omega : idx + 1 ≤ l)
  rw [Nat.add_mul, Nat.one_mul] at hm
  omega

/-- Pure infinity-norm check for `l` packed `z` polynomials (`‖z_j‖∞ < bound`). -/
public def mlDsaZNormOkSpec (zBytes : List UInt8) (l zBits gamma1 bound : Nat) : Prop :=
  ∀ j < l,
    polyNormOkSpec
      (fun idx =>
        (gamma1 + qNat - unpackBitsSpec zBits (byteAt (zBytes.drop (j * (32 * zBits)))) idx) % qNat)
      bound

/-- Proof-only valid parameters for `mlDsaCheckZNorm`. -/
private structure ZNormParams (l zBits gamma1 bound : Nat) : Prop where
  /-- Column dimension `l ≥ 1`. -/
  hl1 : 1 ≤ l
  /-- Column dimension `l ≤ 7`. -/
  hl7 : l ≤ 7
  /-- `z` bit width is 18 or 20. -/
  hzBits : zBits = 18 ∨ zBits = 20
  /-- `γ₁ < q`. -/
  hgamma1 : gamma1 < qNat
  /-- Norm bound does not exceed `(q - 1) / 2`. -/
  hbound : bound ≤ 4190208

-- Check infinity norm bound `‖z_j‖∞ < bound` over `l` packed `z` polynomials.
mp def mlDsaCheckZNorm (zBytes : &[UInt8]) (l zBits : usize) (gamma1 bound : UInt64) requires
  ZNormParams l zBits gamma1 bound ∧ zBytes.len = l * (32 * zBits) ensures
  result = true ↔ mlDsaZNormOkSpec zBytes.toList l zBits gamma1 bound : Bool := do
  let mut ok : Bool := true
  let mut zj := zeroPoly.make ()
  let stride := 32 * zBits
  for j in 0...<min l 7
      invariant pref _ =>
      ok' = true ↔
        ∀ idx < min pref.length l,
          polyNormOkSpec
            (fun p =>
              (gamma1.toNat + qNat -
                  unpackBitsSpec zBits (byteAt (zBytes.toList.drop (idx * stride))) p) %
                qNat)
            bound.toNat do
    unpackOffsetPoly gamma1 zBits (&zBytes[j * stride...<(j + 1) * stride]) (&mut zj)
    if polyCheckNorm (&zj) bound == 0 then
      ok := false
  ok

/-- Loop invariant for `mlDsaCheckZNorm` after `n` polynomials. -/
private abbrev ZNormLoopInv (zBytes : Slice UInt8) (l zBits : Nat) (gamma1 bound : UInt64)
    (ok' : Bool) (n : Nat) : Prop :=
  ok' = true ↔
    ∀ idx < min n l,
      polyNormOkSpec
        (fun p =>
          (gamma1.toNat + qNat -
              unpackBitsSpec zBits (byteAt (zBytes.toList.drop (idx * (32 * zBits)))) p) %
            qNat)
        bound.toNat

/-- Proof-only evidence for the norm-violation branch of `mlDsaCheckZNorm`. -/
private structure ZNormStepFailHyps (x zBytes : Slice UInt8) (zj : Vector UInt64 256)
    (l zBits plen : Nat) (gamma1 bound r : UInt64) : Prop where
  /-- Current polynomial index is below `l`. -/
  hplen : plen < l
  /-- Borrowed sub-slice matches chunk `plen` of `zBytes`. -/
  hx : x.toList = List.take (32 * zBits) (List.drop (plen * (32 * zBits)) zBytes.toList)
  /-- `unpackOffsetPoly` pointwise postcondition on `zj`. -/
  huz :
    ∀ p < 256,
      polyArrFn zj p = (gamma1.toNat + qNat - unpackBitsSpec zBits (byteAt x.toList) p) % qNat
  /-- `polyCheckNorm` postcondition on `zj`. -/
  hchk : r.toNat = 1 ↔ polyNormOkSpec (polyArrFn zj) bound.toNat
  /-- Check returned `0` (norm bound exceeded). -/
  hr0 : r.toNat = 0

private theorem mlDsaCheckZNorm_step_fail {x zBytes : Slice UInt8} {zj : Vector UInt64 256}
    {l zBits plen : Nat} {gamma1 bound r : UInt64}
    (h : ZNormStepFailHyps x zBytes zj l zBits plen gamma1 bound r) :
    ZNormLoopInv zBytes l zBits gamma1 bound false (plen + 1) := by
  have hplen := h.hplen
  have hr0 := h.hr0
  have hfalse :
    ¬polyNormOkSpec
        (fun p =>
          (gamma1.toNat + qNat -
              unpackBitsSpec zBits (byteAt (zBytes.toList.drop (plen * (32 * zBits)))) p) %
            qNat)
        bound.toNat := by
    intro hnorm
    have h1 :=
      h.hchk.mpr
        (fun p hp => by
          have h0 := hnorm p hp
          rw [h.huz p hp, h.hx, unpackBitsSpec_take]
          exact h0)
    omega
  have h2 : min (plen + 1) l = plen + 1 := Nat.min_eq_left (by omega)
  simp only [ZNormLoopInv, h2, Bool.false_eq_true, false_iff]
  intro hall
  exact hfalse (hall plen (by omega))

/-- Proof-only evidence for the norm-passing branch of `mlDsaCheckZNorm`. -/
private structure ZNormStepOkHyps (x zBytes : Slice UInt8) (zj : Vector UInt64 256)
    (l zBits plen : Nat) (gamma1 bound r : UInt64) (ok' : Bool) : Prop where
  /-- Current polynomial index is below `l`. -/
  hplen : plen < l
  /-- Borrowed sub-slice matches chunk `plen` of `zBytes`. -/
  hx : x.toList = List.take (32 * zBits) (List.drop (plen * (32 * zBits)) zBytes.toList)
  /-- `unpackOffsetPoly` pointwise postcondition on `zj`. -/
  huz :
    ∀ p < 256,
      polyArrFn zj p = (gamma1.toNat + qNat - unpackBitsSpec zBits (byteAt x.toList) p) % qNat
  /-- `polyCheckNorm` returns `0` or `1`. -/
  h01 : r.toNat = 0 ∨ r.toNat = 1
  /-- `polyCheckNorm` postcondition on `zj`. -/
  hchk : r.toNat = 1 ↔ polyNormOkSpec (polyArrFn zj) bound.toNat
  /-- Check returned nonzero (`1`). -/
  hrne : r.toNat ≠ 0
  /-- Loop invariant holds through `plen`. -/
  hinv : ZNormLoopInv zBytes l zBits gamma1 bound ok' plen

private theorem mlDsaCheckZNorm_step_ok {x zBytes : Slice UInt8} {zj : Vector UInt64 256}
    {l zBits plen : Nat} {gamma1 bound r : UInt64} {ok' : Bool}
    (h : ZNormStepOkHyps x zBytes zj l zBits plen gamma1 bound r ok') :
    ZNormLoopInv zBytes l zBits gamma1 bound ok' (plen + 1) := by
  have hplen := h.hplen
  have hr1 : r.toNat = 1 := by
    have hne := h.hrne
    rcases h.h01 with h0 | h1
    · omega
    · exact h1
  have htrue :
    polyNormOkSpec
      (fun p =>
        (gamma1.toNat + qNat -
            unpackBitsSpec zBits (byteAt (zBytes.toList.drop (plen * (32 * zBits)))) p) %
          qNat)
      bound.toNat := by
    have hnorm' := h.hchk.mp hr1
    intro p hp
    have h0 := hnorm' p hp
    rw [h.huz p hp, h.hx, unpackBitsSpec_take] at h0
    exact h0
  have h1 : min plen l = plen := Nat.min_eq_left (by omega)
  have h2 : min (plen + 1) l = plen + 1 := Nat.min_eq_left (by omega)
  have hinv := h.hinv
  simp only [ZNormLoopInv, h1, h2] at hinv ⊢
  rw [hinv]
  constructor
  · intro hall idx hidx
    by_cases hi : idx = plen
    · subst hi
      exact htrue
    · exact hall idx (by omega)
  · intro hall idx hidx
    exact hall idx (by omega)

private theorem stride_range_bounds {plen l stride n : Nat} (hplen : plen < l)
    (hn : n = l * stride) : plen * stride ≤ (plen + 1) * stride ∧ (plen + 1) * stride ≤ n := by
  refine ⟨Nat.mul_le_mul_right stride (Nat.le_succ plen), ?_⟩
  rw [hn]
  exact Nat.mul_le_mul_right stride (by omega)

mp prove mlDsaCheckZNorm by
  intro zBytes l zBits gamma1 bound
  mp_vcgen
  all_goals try exact trivial
  all_goals
    try (
        have := zBytes.bounded
        have hzp := h_pre.1
        have _ := hzp.hl1
        have _ := hzp.hl7
        have _ := hzp.hzBits
        have _ := hzp.hgamma1
        have _ := hzp.hbound
        simp only [mlDsaCheckZNorm.Pre, mlDsaCheckZNorm.Post, mlDsaZNormOkSpec,
          unpackOffsetPoly.Pre, unpackOffsetPoly.Post, polyCheckNorm.Pre, polyCheckNorm.Post,
          zeroPoly.make.Post, Slice.len, sizeMax, Nat.zero_add, Scalar.toNat_usize,
          Scalar.bound_usize, decide_eq_true_eq, length_range_usize] at *)
  all_goals try obtain ⟨rfl, _⟩ := Range.split_usize ‹_ = _ ++ _ :: _›
  mp_case loop_entry.j =>
    simp only [List.length_nil, Nat.zero_min, Nat.not_lt_zero, false_implies, implies_true]
  mp_case loop_step.j.then =>
    simpa only [Nat.min_eq_right (by omega : l ≤ pref.length),
      Nat.min_eq_right (by omega : l ≤ 7)] using hinv
  mp_case
    loop_step.j.else.then =>
    have hx :=
      slice_take_drop_stride x zBytes pref.length (32 * zBits)
        ‹if _ then x.toList = _ else x.toList = _›
    simp only [List.length_append, List.length_singleton]
    exact
      mlDsaCheckZNorm_step_fail
        ⟨by omega, hx, h_unpackOffsetPoly.2, h_polyCheckNorm.2, beq_iff_eq.mp ‹(_ == 0) = true›⟩
  mp_case
    loop_step.j.else.else =>
    have hx :=
      slice_take_drop_stride x zBytes pref.length (32 * zBits)
        ‹if _ then x.toList = _ else x.toList = _›
    simp only [List.length_append, List.length_singleton]
    exact
      mlDsaCheckZNorm_step_ok
        ⟨by omega, hx, h_unpackOffsetPoly.2, h_polyCheckNorm.1, h_polyCheckNorm.2, fun h =>
          ‹¬(_ == 0) = true› (beq_iff_eq.mpr h), hinv⟩
  mp_case loop_exit.j => rwa [Nat.min_eq_right (by omega : l ≤ 7)] at hinv
  mp_case pre.Millipede.Lib.Crypto.MlDsa.unpackOffsetPoly =>
    have hzp := h_pre.1
    have _hlen :=
      slice_take_drop_stride_len x zBytes pref.length l (32 * zBits)
        ⟨h_pre.2.1.symm, by omega, ‹if _ then x.toList = _ else x.toList = _›⟩
    refine ⟨?_, ?_, hzp.hgamma1, ?_⟩ <;> rcases hzp.hzBits with rfl | rfl <;> omega
  mp_case pre.Millipede.Lib.Crypto.MlDsa.polyCheckNorm => exact ⟨h_unpackOffsetPoly.1, by omega⟩
  all_goals try (repeat' refine And.intro ?_ ?_)
  all_goals try omega
  all_goals
    ( have hsr := stride_range_bounds (by omega : pref.length < l) h_pre.2.1
      try exact hsr.1
      try exact hsr.2
      try exact absurd hsr.1 (by assumption)
      try exact absurd hsr (by assumption)
      try omega)

private theorem nttSpec_congr (p1 p2 : Nat → Nat) (hp : ∀ k < 256, p1 k = p2 k) (j : Nat)
    (hj : j < 256) : nttSpec p1 j = nttSpec p2 j := by
  have h : ∀ s ≤ 8, ∀ i < 256, nttFrom s p1 i = nttFrom s p2 i := by
    intro s hs
    induction s with
    | zero => exact fun i hi => hp i hi
    | succ s ih =>
      intro i hi
      exact nttLayer_congr s i (by omega) hi (ih (by omega))
  exact h 8 (by decide) j hj

private theorem invNttSpec_congr (p1 p2 : Nat → Nat) (hp : ∀ k < 256, p1 k = p2 k) (j : Nat)
    (hj : j < 256) : invNttSpec p1 j = invNttSpec p2 j := by
  have h : ∀ s ≤ 8, ∀ i < 256, invNttLoops s p1 i = invNttLoops s p2 i := by
    intro s hs
    induction s with
    | zero => exact fun i hi => hp i hi
    | succ s ih =>
      intro i hi
      exact invNttLayer_congr (7 - s) i (by omega) hi (ih (by omega))
  simp only [invNttSpec]
  rw [h 8 (by decide) j hj]

private theorem bitStream_congr (w : Nat) (c1 c2 : Nat → Nat) (n : Nat) (h : ∀ k < n, c1 k = c2 k) :
    bitStream w c1 n = bitStream w c2 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [bitStream]
    rw [ih (fun k hk => h k (by omega)), h n (by omega)]

private theorem list_beq_append_singleton {α : Type} [BEq α] [LawfulBEq α] {xs ys : List α}
    {a b : α} (_hlen : xs.length = ys.length) :
    ((xs ++ [a]) == (ys ++ [b])) = ((xs == ys) && (a == b)) := by
  by_cases h1 : xs = ys <;> by_cases h2 : a = b <;> simp [h1, h2]

/-- Pure FIPS 204 ML-DSA single-row `w'₁` reconstruction and packing specification. -/
public def mlDsaVerifyRowSpec (rho pkRow zBytes : List UInt8) (cHat : Nat → Nat)
    (hBytes : List UInt8) (l zBits gamma1 gamma2 omega rowIdx : Nat) : List UInt8 :=
  let acc :=
    Nat.rec (motive := fun _ => Nat → Nat) (fun _ => 0)
      (fun j acc_j idx =>
        let aij := (rejNTTPolySpec rho j rowIdx).1
        let zj :=
          nttSpec
            (fun p =>
              (gamma1 + qNat - unpackBitsSpec zBits (byteAt (zBytes.drop (j * (32 * zBits)))) p) %
                qNat)
        (acc_j idx + (aij idx * zj idx) % qNat) % qNat)
      l
  let t1 := nttSpec (fun p => (unpackBitsSpec 10 (byteAt pkRow) p * 2 ^ 13) % qNat)
  let r := invNttSpec (fun idx => (acc idx + qNat - (cHat idx * t1 idx) % qNat) % qNat)
  let hRow := hintRowUnpackSpec hBytes omega rowIdx
  let w1Bits := if gamma2 == 95232 then 6 else 4
  let w1 := fun idx => useHintSpec (hRow idx) (r idx) gamma2
  List.ofFn (fun i : Fin (32 * w1Bits) => UInt8.ofNat (packBitsSpec w1Bits w1 i))

/-- Proof-only valid dimension and buffer bounds for `mlDsaVerifyRow`. -/
private structure VerifyRowParams
    (rhoLen pkRowLen zLen hLen w1Len l zBits gamma1 gamma2 omega rowIdx : Nat) : Prop where
  /-- Seed `ρ` is 32 bytes. -/
  hrho : rhoLen = 32
  /-- Packed `t₁` row is 320 bytes. -/
  hpkRow : pkRowLen = 320
  /-- Dimension `l ≥ 1`. -/
  hl1 : 1 ≤ l
  /-- Dimension `l ≤ 7`. -/
  hl7 : l ≤ 7
  /-- Bit width `zBits` is 18 or 20. -/
  hzBits : zBits = 18 ∨ zBits = 20
  /-- Packed `z` length equals `l * (32 * zBits)`. -/
  hzLen : zLen = l * (32 * zBits)
  /-- `γ₁ < q`. -/
  hgamma1 : gamma1 < qNat
  /-- `γ₂` is 95232 or 261888. -/
  hgamma2 : gamma2 = 95232 ∨ gamma2 = 261888
  /-- Row index `< 8`. -/
  hrowIdx : rowIdx < 8
  /-- Hint budget `ω ≤ 80`. -/
  homega : omega ≤ 80
  /-- Hint buffer contains byte `ω + rowIdx`. -/
  hhLen : omega + rowIdx < hLen
  /-- Output buffer holds 192 or 128 bytes matching `γ₂`. -/
  hw1Len : (gamma2 = 95232 ∧ 192 ≤ w1Len) ∨ (gamma2 = 261888 ∧ 128 ≤ w1Len)

-- Reconstruct one row `i` of `w'₁ = UseHint(hᵢ, NTT⁻¹(Aᵢ·ẑ - ĉ·(t₁ᵢ·2^13)^))` and pack it.
mp def mlDsaVerifyRow (rho pkRow zBytes : &[UInt8]) (cHat : &Arr UInt64 256) (hBytes : &[UInt8])
  (l zBits : usize) (gamma1 gamma2 : UInt64) (omega rowIdx : usize) (w1Out : &mut [UInt8]) requires
  VerifyRowParams rho.len pkRow.len zBytes.len hBytes.len w1Out.len l zBits gamma1 gamma2 omega
      rowIdx ∧
    PolyValid cHat ensures
  w1Out'.toList.length = w1Out.toList.length ∧
    w1Out'.toList.take (if gamma2 == 95232 then 192 else 128) =
      mlDsaVerifyRowSpec rho.toList pkRow.toList zBytes.toList (polyArrFn cHat) hBytes.toList l
        zBits gamma1 gamma2 omega rowIdx :
  Unit := do
  let mut acc := zeroPoly.make ()
  let mut aij := zeroPoly.make ()
  let mut zj := zeroPoly.make ()
  let mut prod := zeroPoly.make ()
  let stride := 32 * zBits
  for j in 0...<min l 7
      invariant pref _ =>
      PolyValid acc' ∧
        ∀ idx < 256,
          polyArrFn acc' idx =
            Nat.rec (motive := fun _ => Nat → Nat) (fun _ => 0)
              (fun m acc_m p =>
                let aij_m := (rejNTTPolySpec rho.toList m rowIdx).1
                let zj_m :=
                  nttSpec
                    (fun q =>
                      (gamma1.toNat + qNat -
                          unpackBitsSpec zBits (byteAt (zBytes.toList.drop (m * stride))) q) %
                        qNat)
                (acc_m p + (aij_m p * zj_m p) % qNat) % qNat)
              (min pref.length l) idx do
    let _ := rejNTTPoly rho j.toUInt8 rowIdx.toUInt8 (&mut aij)
    unpackOffsetPoly gamma1 zBits (&zBytes[j * stride...<(j + 1) * stride]) (&mut zj)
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

/-- Proof-only evidence bundling intermediate polynomial postconditions for `mlDsaVerifyRow_exit`. -/
private structure RowExitHyps (rho pkRow zBytes hBytes s_h s_pk : Slice UInt8)
    (cHat w_acc w_sub w_inv w_uh w_t1 w_t1s w_t1n w_ct1 w_hr : Vector UInt64 256)
    (l zBits omega rowIdx w1Bits : Nat) (gamma1 gamma2 : UInt64) (aList bList : List UInt8) :
    Prop where
  /-- `useHintPoly` pointwise postcondition. -/
  h_uh :
    ∀ idx < 256,
      polyArrFn w_uh idx = useHintSpec (polyArrFn w_hr idx) (polyArrFn w_inv idx) gamma2.toNat
  /-- `hintRowUnpack` postcondition. -/
  h_hr : polyArrFn w_hr = hintRowUnpackSpec s_h.toList omega rowIdx
  /-- Hint slice equals `hBytes`. -/
  hs_h : s_h.toList = Vector.toList hBytes.toVector
  /-- `invNtt` pointwise postcondition. -/
  h_invNtt : ∀ idx (hidx : idx < 256), (w_inv[idx]'hidx).toNat = invNttSpec (polyArrFn w_sub) idx
  /-- `polySubInPlace` pointwise postcondition. -/
  h_sub : ∀ p < 256, polyArrFn w_sub p = (polyArrFn w_acc p + qNat - polyArrFn w_ct1 p) % qNat
  /-- Row dot-product loop exit invariant for `A_i · ẑ`. -/
  h_acc :
    ∀ p < 256,
      polyArrFn w_acc p =
        (Nat.rec (motive := fun _ => Nat → Nat) (fun _ => 0)
            (fun j acc_j q =>
              let aij_j := (rejNTTPolySpec rho.toList j rowIdx).1
              let zj_j :=
                nttSpec
                  (fun s =>
                    (gamma1.toNat + qNat -
                        unpackBitsSpec zBits (byteAt (zBytes.toList.drop (j * (32 * zBits)))) s) %
                      qNat)
              (acc_j q + (aij_j q * zj_j q) % qNat) % qNat)
            l)
          p
  /-- Pointwise multiplication `ĉ · (t1 · 2^13)^` postcondition. -/
  h_mul :
    ∀ p (hp : p < 256), (w_ct1[p]'hp).toNat = ((cHat[p]'hp).toNat * (w_t1n[p]'hp).toNat) % qNat
  /-- Forward NTT on shifted `t1` postcondition. -/
  h_ntt : ∀ p (hp : p < 256), (w_t1n[p]'hp).toNat = nttSpec (polyArrFn w_t1s) p
  /-- Left shift by `2^13` on `t1` postcondition. -/
  h_sh : ∀ q < 256, polyArrFn w_t1s q = (polyArrFn w_t1 q * 2 ^ 13) % qNat
  /-- 10-bit unpack of `pkRow` postcondition. -/
  h_up : ∀ q (hq : q < 256), (w_t1[q]'hq).toNat = unpackBitsSpec 10 (byteAt s_pk.toList) q
  /-- Public-key row slice equals `pkRow`. -/
  hs_pk : s_pk.toList = Vector.toList pkRow.toVector
  /-- Output buffer holds at least `32 * w1Bits` bytes. -/
  ha_len : 32 * w1Bits ≤ aList.length
  /-- Output list equals packed buffer list. -/
  ha_eq : aList = bList
  /-- `packBits` byte-stream postcondition. -/
  h_pb : bytesVal (byteAt bList) (32 * w1Bits) = bitStream w1Bits (polyArrFn w_uh) 256
  /-- `γ₂` and packed width `w1Bits` match `(95232, 6)` or `(261888, 4)`. -/
  hw1 : gamma2.toNat = 95232 ∧ w1Bits = 6 ∨ gamma2.toNat = 261888 ∧ w1Bits = 4

private theorem mlDsaVerifyRow_poly_eq {rho pkRow zBytes hBytes s_h s_pk : Slice UInt8}
    {cHat w_acc w_sub w_inv w_uh w_t1 w_t1s w_t1n w_ct1 w_hr : Vector UInt64 256}
    {l zBits omega rowIdx w1Bits : Nat} {gamma1 gamma2 : UInt64} {aList bList : List UInt8}
    (h :
      RowExitHyps rho pkRow zBytes hBytes s_h s_pk cHat w_acc w_sub w_inv w_uh w_t1 w_t1s w_t1n
        w_ct1 w_hr l zBits omega rowIdx w1Bits gamma1 gamma2 aList bList) :
    ∀ idx < 256,
      polyArrFn w_uh idx =
        useHintSpec (hintRowUnpackSpec hBytes.toList omega rowIdx idx)
          (invNttSpec
            (fun p =>
              (Nat.rec (motive := fun _ => Nat → Nat) (fun _ => 0)
                      (fun j acc_j q =>
                        let aij_j := (rejNTTPolySpec rho.toList j rowIdx).1
                        let zj_j :=
                          nttSpec
                            (fun s =>
                              (gamma1.toNat + qNat -
                                  unpackBitsSpec zBits
                                    (byteAt (zBytes.toList.drop (j * (32 * zBits)))) s) %
                                qNat)
                        (acc_j q + (aij_j q * zj_j q) % qNat) % qNat)
                      l p +
                    qNat -
                  (polyArrFn cHat p *
                      nttSpec (fun s => (unpackBitsSpec 10 (byteAt pkRow.toList) s * 2 ^ 13) % qNat)
                        p) %
                    qNat) %
                qNat)
            idx)
          gamma2.toNat := by
  intro idx hidx
  rw [h.h_uh idx hidx, h.h_hr, h.hs_h]
  congr 1
  simp only [polyArrFn, hidx, ↓reduceDIte]
  rw [h.h_invNtt idx hidx]
  exact
    invNttSpec_congr _ _
      (fun p hp => by
        rw [h.h_sub p hp, h.h_acc p hp]
        simp only [polyArrFn, hp, ↓reduceDIte, qNat]
        rw [h.h_mul p hp]
        congr 4
        rw [h.h_ntt p hp]
        exact
          nttSpec_congr _ _
            (fun q hq => by
              rw [h.h_sh q hq]
              simp only [polyArrFn, hq, ↓reduceDIte]
              rw [h.h_up q hq, h.hs_pk]
              rfl)
            p hp)
      idx hidx

private theorem mlDsaVerifyRow_exit {rho pkRow zBytes hBytes s_h s_pk : Slice UInt8}
    {cHat w_acc w_sub w_inv w_uh w_t1 w_t1s w_t1n w_ct1 w_hr : Vector UInt64 256}
    {l zBits omega rowIdx w1Bits : Nat} {gamma1 gamma2 : UInt64} {aList bList : List UInt8}
    (h :
      RowExitHyps rho pkRow zBytes hBytes s_h s_pk cHat w_acc w_sub w_inv w_uh w_t1 w_t1s w_t1n
        w_ct1 w_hr l zBits omega rowIdx w1Bits gamma1 gamma2 aList bList) :
    List.take (if (gamma2.toNat == 95232) = true then 192 else 128) aList =
      mlDsaVerifyRowSpec rho.toList pkRow.toList zBytes.toList (polyArrFn cHat) hBytes.toList l
        zBits gamma1.toNat gamma2.toNat omega rowIdx := by
  have hb :=
    (congrArg (fun l => bytesVal (byteAt l) (32 * w1Bits)) h.ha_eq).trans
      (h.h_pb.trans (bitStream_congr w1Bits _ _ 256 (mlDsaVerifyRow_poly_eq h)))
  have heq := list_take_eq_of_bytesVal h.ha_len hb
  rcases h.hw1 with ⟨hg, rfl⟩ | ⟨hg, rfl⟩
  · rw [hg] at heq ⊢
    dsimp only [mlDsaVerifyRowSpec]
    simp only [show (95232 == 95232) = true from by decide, ↓reduceIte]
    exact heq
  · rw [hg] at heq ⊢
    dsimp only [mlDsaVerifyRowSpec]
    simp only [show (261888 == 95232) = false from by decide, Bool.false_eq_true, ↓reduceIte]
    exact heq

/-- Proof-only evidence for one dot-product accumulation step of `mlDsaVerifyRow`. -/
private structure RowStepJHyps (rho zBytes s_rho s_z : Slice UInt8)
    (aij zj zjN prod acc acc' : Vector UInt64 256) (l zBits rowIdx plen : Nat) (gamma1 : UInt64) :
    Prop where
  /-- Current column index is below `l`. -/
  hplen : plen < l
  /-- Dimension `l ≤ 7`. -/
  hl7 : l ≤ 7
  /-- Row index `< 8`. -/
  hrow : rowIdx < 8
  /-- Borrowed `ρ` slice equals `rho`. -/
  hs_rho : s_rho.toList = Vector.toList rho.toVector
  /-- Borrowed `z` chunk equals slice `[plen * stride, (plen + 1) * stride)`. -/
  hs_z : s_z.toList = List.take (32 * zBits) (List.drop (plen * (32 * zBits)) zBytes.toList)
  /-- `rejNTTPoly` polynomial postcondition on `aij`. -/
  hrej :
    polyArrFn aij =
      (rejNTTPolySpec s_rho.toList (UInt8.ofNat plen).toNat (UInt8.ofNat rowIdx).toNat).1
  /-- `unpackOffsetPoly` pointwise postcondition on `zj`. -/
  hup :
    ∀ q < 256,
      polyArrFn zj q = (gamma1.toNat + qNat - unpackBitsSpec zBits (byteAt s_z.toList) q) % qNat
  /-- Forward NTT pointwise postcondition on `zjN`. -/
  hntt : ∀ idx (hidx : idx < 256), (zjN[idx]'hidx).toNat = nttSpec (polyArrFn zj) idx
  /-- Pointwise product postcondition on `prod`. -/
  hmul :
    ∀ idx (hidx : idx < 256),
      (prod[idx]'hidx).toNat = ((aij[idx]'hidx).toNat * (zjN[idx]'hidx).toNat) % qNat
  /-- In-place addition postcondition on `acc'`. -/
  hadd : ∀ idx < 256, polyArrFn acc' idx = (polyArrFn acc idx + polyArrFn prod idx) % qNat
  /-- Loop invariant holds through `plen`. -/
  hinv :
    ∀ idx < 256,
      polyArrFn acc idx =
        Nat.rec (motive := fun _ => Nat → Nat) (fun _ => 0)
          (fun m acc_m p =>
            let aij_m := (rejNTTPolySpec rho.toList m rowIdx).1
            let zj_m :=
              nttSpec
                (fun q =>
                  (gamma1.toNat + qNat -
                      unpackBitsSpec zBits (byteAt (zBytes.toList.drop (m * (32 * zBits)))) q) %
                    qNat)
            (acc_m p + (aij_m p * zj_m p) % qNat) % qNat)
          (min plen l) idx

private theorem mlDsaVerifyRow_step_j {rho zBytes s_rho s_z : Slice UInt8}
    {aij zj zjN prod acc acc' : Vector UInt64 256} {l zBits rowIdx plen : Nat} {gamma1 : UInt64}
    (h : RowStepJHyps rho zBytes s_rho s_z aij zj zjN prod acc acc' l zBits rowIdx plen gamma1) :
    ∀ idx < 256,
      polyArrFn acc' idx =
        Nat.rec (motive := fun _ => Nat → Nat) (fun _ => 0)
          (fun m acc_m p =>
            let aij_m := (rejNTTPolySpec rho.toList m rowIdx).1
            let zj_m :=
              nttSpec
                (fun q =>
                  (gamma1.toNat + qNat -
                      unpackBitsSpec zBits (byteAt (zBytes.toList.drop (m * (32 * zBits)))) q) %
                    qNat)
            (acc_m p + (aij_m p * zj_m p) % qNat) % qNat)
          (min (plen + 1) l) idx := by
  intro idx hidx
  have hplen := h.hplen
  have hl7 := h.hl7
  have hrow := h.hrow
  have h1 : min plen l = plen := Nat.min_eq_left (by omega)
  have h2 : min (plen + 1) l = plen + 1 := Nat.min_eq_left (by omega)
  have hrej := h.hrej
  rw [show (UInt8.ofNat plen).toNat = plen from Nat.mod_eq_of_lt (by omega),
    show (UInt8.ofNat rowIdx).toNat = rowIdx from Nat.mod_eq_of_lt (by omega), h.hs_rho] at hrej
  have haij := congrFun hrej idx
  simp only [polyArrFn, hidx, ↓reduceDIte] at haij
  have hinv := h.hinv idx hidx
  rw [h1] at hinv
  have hntt :
    nttSpec (polyArrFn zj) idx =
      nttSpec
        (fun q =>
          (gamma1.toNat + qNat -
              unpackBitsSpec zBits (byteAt (zBytes.toList.drop (plen * (32 * zBits)))) q) %
            qNat)
        idx :=
    nttSpec_congr _ _ (fun q hq => by rw [h.hup q hq, h.hs_z, unpackBitsSpec_take]) idx hidx
  rw [h2, h.hadd idx hidx, hinv]
  simp only [polyArrFn, hidx, ↓reduceDIte]
  rw [h.hmul idx hidx, haij, h.hntt idx hidx, hntt]
  rfl

private theorem verifyRow_w1_lt {w1 : Vector UInt64 256} {gamma2 : UInt64} {w1Bits : Nat}
    (hg : gamma2.toNat = 95232 ∧ w1Bits = 6 ∨ gamma2.toNat = 261888 ∧ w1Bits = 4)
    (h : PolyLt ((qNat - 1) / (2 * gamma2.toNat)) w1) :
    ∀ p, (hp : p < 256) → (w1[p]'hp).toNat < 2 ^ w1Bits := by
  intro p hp
  have hlt := h p hp
  rcases hg with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;> simp only [h1, qNat] at hlt ⊢ <;> omega

private theorem vec_list_len_ge {n m : Nat} {v : Vector UInt8 m} (h : n ≤ m) :
    n ≤ v.toList.length := by
  rw [Vector.length_toList]
  exact h

private theorem gamma2_eq_of_beq {gamma2 : UInt64} (h : (gamma2 == 95232) = true) :
    gamma2.toNat = 95232 :=
  (congrArg UInt64.toNat (beq_iff_eq.mp h)).trans (by decide)

private theorem gamma2_ne_of_not_beq {gamma2 : UInt64} (h : ¬(gamma2 == 95232) = true) :
    gamma2.toNat ≠ 95232 := fun heq =>
  h (beq_iff_eq.mpr (UInt64.toNat_inj.mp (heq.trans (by decide))))

private theorem verifyRow_gamma2_261 {gamma2 : UInt64}
    (hg : gamma2.toNat = 95232 ∨ gamma2.toNat = 261888) (hne : ¬(gamma2 == 95232) = true) :
    gamma2.toNat = 261888 := by
  have hne' := gamma2_ne_of_not_beq hne
  rcases hg with h1 | h2
  · exact absurd h1 hne'
  · exact h2

private theorem verifyRow_zBits_le {zBits : Nat} (hz : zBits = 18 ∨ zBits = 20) :
    1 ≤ zBits ∧ zBits ≤ 20 := by rcases hz with rfl | rfl <;> omega

private theorem verifyRow_w1_len_ge {gamma2 : UInt64} {w1Len : Nat}
    (hw1 : (gamma2.toNat = 95232 ∧ 192 ≤ w1Len) ∨ (gamma2.toNat = 261888 ∧ 128 ≤ w1Len)) :
    ((gamma2 == 95232) = true → 192 ≤ w1Len) ∧ (¬(gamma2 == 95232) = true → 128 ≤ w1Len) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hg := gamma2_eq_of_beq h
    rcases hw1 with ⟨_, hlen⟩ | ⟨hg2, _⟩ <;> omega
  · have hg := gamma2_ne_of_not_beq h
    rcases hw1 with ⟨hg1, _⟩ | ⟨_, hlen⟩
    · exact absurd hg1 hg
    · exact hlen

private theorem polyValid_of_fst {v : Vector UInt64 256} {P : Prop} (h : PolyValid v ∧ P) :
    ∀ j, (hj : j < 256) → (v[j]'hj).toNat < 8380417 :=
  h.1

private theorem polyValid_of_snd {v : Vector UInt64 256} {P : Prop} (h : P ∧ PolyValid v) :
    ∀ j, (hj : j < 256) → (v[j]'hj).toNat < 8380417 :=
  h.2

private theorem verifyRow_w1_lt_of_beq {w1 : Vector UInt64 256} {gamma2 : UInt64} {w1Bits : Nat}
    (hg : gamma2.toNat = 95232 ∨ gamma2.toNat = 261888)
    (hb : ((gamma2 == 95232) = true ∧ w1Bits = 6) ∨ (¬(gamma2 == 95232) = true ∧ w1Bits = 4))
    (h : PolyLt ((qNat - 1) / (2 * gamma2.toNat)) w1) :
    ∀ p, (hp : p < 256) → (w1[p]'hp).toNat < 2 ^ w1Bits := by
  rcases hb with ⟨ht, rfl⟩ | ⟨hf, rfl⟩
  · exact verifyRow_w1_lt (Or.inl ⟨gamma2_eq_of_beq ht, rfl⟩) h
  · exact verifyRow_w1_lt (Or.inr ⟨verifyRow_gamma2_261 hg hf, rfl⟩) h

private theorem verifyRow_zero_entry :
    PolyValid zeroPoly ∧ ∀ idx < 256, polyArrFn zeroPoly idx = 0 := by
  refine ⟨zeroPoly_valid, fun idx hidx => ?_⟩
  simp [polyArrFn, hidx, zeroPoly]

private theorem zStrideBounds {x zBytes : Slice UInt8} {l zBits plen : Nat}
    (h : StrideSliceHyps x zBytes plen l (32 * zBits)) :
    (plen + 1) * (32 * zBits) = plen * (32 * zBits) + 32 * zBits ∧ x.toList.length = 32 * zBits :=
  ⟨by rw [Nat.add_mul, Nat.one_mul], slice_take_drop_stride_len x zBytes plen l (32 * zBits) h⟩

private theorem unpackBits_10_valid {v : Vector UInt64 256}
    (h : ∀ j (hj : j < 256), (v[j]'hj).toNat < 2 ^ 10) :
    ∀ j, (hj : j < 256) → (v[j]'hj).toNat < 1024 := fun j hj =>
  Nat.lt_of_lt_of_eq (h j hj) (by decide)

private theorem verifyRow_loop_noop {acc : Vector UInt64 256} {step : Nat → (Nat → Nat) → Nat → Nat}
    {plen l : Nat} (hle : l ≤ plen ∧ l ≤ 7)
    (h : ∀ idx < 256, polyArrFn acc idx = Nat.rec (fun _ => 0) step (min plen l) idx) :
    ∀ idx < 256, polyArrFn acc idx = Nat.rec (fun _ => 0) step (min 7 l) idx := by
  simpa only [Nat.min_eq_right hle.1, Nat.min_eq_right hle.2] using h

private theorem verifyRow_exit_min {rho pkRow zBytes hBytes s_h s_pk : Slice UInt8}
    {cHat w_acc w_sub w_inv w_uh w_t1 w_t1s w_t1n w_ct1 w_hr : Vector UInt64 256}
    {l zBits omega rowIdx w1Bits : Nat} {gamma1 gamma2 : UInt64} {aList bList : List UInt8}
    (h :
      l ≤ 7 ∧
        RowExitHyps rho pkRow zBytes hBytes s_h s_pk cHat w_acc w_sub w_inv w_uh w_t1 w_t1s w_t1n
          w_ct1 w_hr (min 7 l) zBits omega rowIdx w1Bits gamma1 gamma2 aList bList) :
    aList.take (if (gamma2 == 95232) = true then 192 else 128) =
      mlDsaVerifyRowSpec rho.toList pkRow.toList zBytes.toList (polyArrFn cHat) hBytes.toList l
        zBits gamma1.toNat gamma2.toNat omega rowIdx := by
  have hr := h.2
  rw [Nat.min_eq_right h.1] at hr
  exact mlDsaVerifyRow_exit hr

mp prove
  mlDsaVerifyRow by
  intro rho pkRow zBytes cHat hBytes l zBits gamma1 gamma2 omega rowIdx w1Out
  mp_vcgen
  all_goals
    ( have := zBytes.bounded
      have := hBytes.bounded
      have := w1Out.bounded
      simp only [mlDsaVerifyRow.Pre, mlDsaVerifyRow.Post, rejNTTPoly.Pre, rejNTTPoly.Post,
        unpackOffsetPoly.Pre, unpackOffsetPoly.Post, ntt.Pre, ntt.Post, invNtt.Pre, invNtt.Post,
        NttPost, InvNttPost, polyMulPointwise.Pre, polyMulPointwise.Post, polyAddInPlace.Pre,
        polyAddInPlace.Post, polySubInPlace.Pre, polySubInPlace.Post, unpackBits.Pre,
        unpackBits.Post, polyShiftL.Pre, polyShiftL.Post, hintRowUnpack.Pre, hintRowUnpack.Post,
        useHintPoly.Pre, useHintPoly.Post, packBits.Pre, packBits.Post, zeroPoly.make.Post,
        PolyValid, PolyLt, Slice.len, Slice.ofVector, sizeMax, Scalar.toNat_usize,
        Scalar.bound_usize, qNat, Vector.length_toList, List.length_append, List.length_singleton,
        List.length_nil, Nat.zero_min, Nat.zero_add, Nat.sub_zero, true_and, ↓reduceIte,
        decide_eq_true_eq, length_range_usize] at *
      try obtain ⟨rfl, _⟩ := Range.split_usize ‹_ = _ ++ _ :: _›
      try subst_vars
      have hp := h_pre.1
      cases h_pre.1
      try have _ := (verifyRow_w1_len_ge hp.hw1Len).1 ‹(gamma2 == 95232) = true›
      try have _ := (verifyRow_w1_len_ge hp.hw1Len).2 ‹¬(gamma2 == 95232) = true›)
  mp_case loop_entry.j => exact verifyRow_zero_entry
  all_goals try (repeat' refine And.intro ?_ ?_)
  all_goals
    try
      first
      | exact trivial
      | assumption
      | exact h_pre.2.1
      | exact h_hintRowUnpack.1
      | exact verifyRow_loop_noop ⟨by omega, hp.hl7⟩ hinv.2
      | exact polyValid_of_fst (by assumption)
      | exact polyValid_of_snd (by assumption)
      | exact unpackBits_10_valid h_unpackBits.2
      | exact verifyRow_w1_lt_of_beq hp.hgamma2 (Or.inl ⟨by assumption, rfl⟩) h_useHintPoly.1
      | exact verifyRow_w1_lt_of_beq hp.hgamma2 (Or.inr ⟨by assumption, rfl⟩) h_useHintPoly.1
      | omega
      | ( try have _ := slice_len_of_vec_eq (by assumption)
          try have _ := zStrideBounds (plen := pref.length) ⟨hp.hzLen.symm, by omega, by assumption⟩
          try have _ := stride_range_bounds (by omega : pref.length < l) hp.hzLen
          omega)
  mp_case loop_exit.j.then.mk
    loop_exit.j.else.mk =>
    refine
      verifyRow_exit_min
        ⟨hp.hl7,
          ⟨h_useHintPoly.2, h_hintRowUnpack.2, by assumption, h_invNtt.1, h_polySubInPlace.2,
            hinv.2, h_polyMulPointwise.1, h_ntt.1, h_polyShiftL.2, h_unpackBits.1, by assumption,
            vec_list_len_ge (by omega), ‹a.toList = _›, h_packBits.1, ?_⟩⟩
    first
    | exact Or.inl ⟨gamma2_eq_of_beq (by assumption), rfl⟩
    | exact Or.inr ⟨verifyRow_gamma2_261 hp.hgamma2 (by assumption), rfl⟩
  mp_case loop_step.j.else.mk.refine_2 =>
    exact
      mlDsaVerifyRow_step_j (plen := pref.length)
        ⟨by omega, hp.hl7, hp.hrowIdx, by assumption,
          slice_take_drop_stride _ zBytes pref.length (32 * zBits) (by assumption),
          h_rejNTTPoly.2.1, h_unpackOffsetPoly.2, h_ntt.1, h_polyMulPointwise.1, h_polyAddInPlace.2,
          hinv.2⟩

/-- Pure FIPS 204 ML-DSA challenge-hash recomputation specification (`H(μ || w'₁) == c̃`). -/
public def mlDsaVerifyHashSpec (k cTildeBytes l zBits gamma1 gamma2 omega : Nat)
    (pk sig mu : List UInt8) (cHat : Nat → Nat) : Bool :=
  let zLen := l * (32 * zBits)
  let s0 := shakeAbsorbSliceSpec 136 ShakeState.init mu
  let sRows :=
    Nat.rec (motive := fun _ => ShakeState) s0
      (fun i s_i =>
        let row :=
          mlDsaVerifyRowSpec (pk.take 32) ((pk.drop (32 + i * 320)).take 320)
            ((sig.drop cTildeBytes).take zLen) cHat
            ((sig.drop (cTildeBytes + zLen)).take (omega + k)) l zBits gamma1 gamma2 omega i
        shakeAbsorbSliceSpec 136 s_i row)
      k
  let cTilde' := (shakeSqueezeSpec 136 cTildeBytes (shakeFinalSpec 136 sRows)).1
  cTilde' == sig.take cTildeBytes

/-- Proof-only valid parameter and buffer bounds for `mlDsaVerifyHash`. -/
private structure VerifyHashParams (k cTildeBytes l zBits gamma1 gamma2 omega pkLen sigLen : Nat) :
    Prop where
  /-- Row dimension `k ∈ {4, 6, 8}`. -/
  hk : k = 4 ∨ k = 6 ∨ k = 8
  /-- Column dimension `l ≥ 1`. -/
  hl1 : 1 ≤ l
  /-- Column dimension `l ≤ 7`. -/
  hl7 : l ≤ 7
  /-- Challenge length `≥ 1`. -/
  hc1 : 1 ≤ cTildeBytes
  /-- Challenge length `≤ 64`. -/
  hc64 : cTildeBytes ≤ 64
  /-- `z` bit width is 18 or 20. -/
  hzBits : zBits = 18 ∨ zBits = 20
  /-- `γ₁ < q`. -/
  hgamma1 : gamma1 < qNat
  /-- `γ₂` is 95232 or 261888. -/
  hgamma2 : gamma2 = 95232 ∨ gamma2 = 261888
  /-- Hint budget `ω ≤ 80`. -/
  homega : omega ≤ 80
  /-- Public key length equals `32 + 320 * k`. -/
  hpkLen : pkLen = 32 + 320 * k
  /-- Signature length equals `cTildeBytes + l * (32 * zBits) + omega + k`. -/
  hsigLen : sigLen = cTildeBytes + l * (32 * zBits) + omega + k

-- Absorb `mu` and `k` rows of `w'₁` into SHAKE256 and check the digest against `cTilde`.
mp def mlDsaVerifyHash (k cTildeBytes l zBits : usize) (gamma1 gamma2 : UInt64) (omega : usize)
  (pk sig : &[UInt8]) (mu : &Arr UInt8 64) (cPoly : &Arr UInt64 256) requires
  VerifyHashParams k cTildeBytes l zBits gamma1 gamma2 omega pk.len sig.len ∧
    PolyValid cPoly ensures
  result =
    mlDsaVerifyHashSpec k cTildeBytes l zBits gamma1 gamma2 omega pk.toList sig.toList mu.toList
      (polyArrFn cPoly) :
  Bool := do
  let zLen := l * (32 * zBits)
  let sigLen := cTildeBytes + zLen + omega + k
  let mut st2 : Arr UInt64 25 := .replicate _ 0
  let mut pos2 : usize := 0
  Sha3.shakeAbsorbSlice (&mut st2) (&mut pos2) 136 (&mu[0...<64])
  let w1Bytes : usize := if gamma2 == 95232 then 192 else 128
  let mut w1Buf := zeroU8_192.make ()
  for i in 0...<min k 8
      invariant pref _ =>
      pos2' < 136 ∧
        ({ st := st2'.toList, pos := pos2' } : ShakeState) =
          Nat.rec (motive := fun _ => ShakeState)
            (shakeAbsorbSliceSpec 136 ShakeState.init mu.toList)
            (fun r s_r =>
              let row :=
                mlDsaVerifyRowSpec (pk.toList.take 32) ((pk.toList.drop (32 + r * 320)).take 320)
                  ((sig.toList.drop cTildeBytes).take zLen) (polyArrFn cPoly)
                  ((sig.toList.drop (cTildeBytes + zLen)).take (omega + k)) l zBits gamma1.toNat
                  gamma2.toNat omega r
              shakeAbsorbSliceSpec 136 s_r row)
            (min pref.length k) do
    mlDsaVerifyRow (&pk[0...<32]) (&pk[32 + i * 320...<32 + (i + 1) * 320])
        (&sig[cTildeBytes...<cTildeBytes + zLen]) (&cPoly) (&sig[cTildeBytes + zLen...<sigLen]) l
        zBits gamma1 gamma2 omega i (&mut w1Buf[0...<w1Bytes])
    Sha3.shakeAbsorbSlice (&mut st2) (&mut pos2) 136 (&w1Buf[0...<w1Bytes])
  Sha3.shakeFinal (&mut st2) (&mut pos2) 136
  let mut ok : Bool := true
  for i in 0...<min cTildeBytes 64
      invariant pref _ =>
      pos2' ≤ 136 ∧
        ({ st := st2'.toList, pos := pos2' } : ShakeState) =
            (shakeSqueezeSpec 136 (min pref.length cTildeBytes)
                (shakeFinalSpec 136
                  (Nat.rec (motive := fun _ => ShakeState)
                    (shakeAbsorbSliceSpec 136 ShakeState.init mu.toList)
                    (fun r s_r =>
                      let row :=
                        mlDsaVerifyRowSpec (pk.toList.take 32)
                          ((pk.toList.drop (32 + r * 320)).take 320)
                          ((sig.toList.drop cTildeBytes).take zLen) (polyArrFn cPoly)
                          ((sig.toList.drop (cTildeBytes + zLen)).take (omega + k)) l zBits
                          gamma1.toNat gamma2.toNat omega r
                      shakeAbsorbSliceSpec 136 s_r row)
                    k))).2 ∧
          (ok' = true ↔
            ((shakeSqueezeSpec 136 (min pref.length cTildeBytes)
                    (shakeFinalSpec 136
                      (Nat.rec (motive := fun _ => ShakeState)
                        (shakeAbsorbSliceSpec 136 ShakeState.init mu.toList)
                        (fun r s_r =>
                          let row :=
                            mlDsaVerifyRowSpec (pk.toList.take 32)
                              ((pk.toList.drop (32 + r * 320)).take 320)
                              ((sig.toList.drop cTildeBytes).take zLen) (polyArrFn cPoly)
                              ((sig.toList.drop (cTildeBytes + zLen)).take (omega + k)) l zBits
                              gamma1.toNat gamma2.toNat omega r
                          shakeAbsorbSliceSpec 136 s_r row)
                        k))).1 ==
                sig.toList.take (min pref.length cTildeBytes)) =
              true) do
    let b := Sha3.shakeSqueezeByte (&mut st2) (&mut pos2) 136
    ok := ok && (b == sig[i])
  ok

/-- Proof-only evidence of slice-projection equations for `mlDsaVerifyHash_row_conv`. -/
private structure HashRowConvHyps (pk sig s0 s1 s2 s4 : Slice UInt8) (cPoly : Vector UInt64 256)
    (k cTildeBytes l zBits gamma1 gamma2 omega plen : Nat) (lhs : List UInt8) : Prop where
  /-- Public key byte length equals `32 + 320 * k`. -/
  hpk_len : pk.toList.length = 32 + 320 * k
  /-- Signature byte length equals `cTildeBytes + l * (32 * zBits) + omega + k`. -/
  hsig_len : sig.toList.length = cTildeBytes + l * (32 * zBits) + omega + k
  /-- Row index is strictly below `k`. -/
  hplen : plen < k
  /-- Challenge length `cTildeBytes` is at least 1. -/
  hc1 : 1 ≤ cTildeBytes
  /-- Row specification result for the four sub-slices. -/
  hr :
    lhs =
      mlDsaVerifyRowSpec s0.toList s1.toList s2.toList (polyArrFn cPoly) s4.toList l zBits gamma1
        gamma2 omega plen
  /-- Sub-slice equation for `ρ` from `pk`. -/
  hs0 :
    if 32 = pk.toList.length then s0.toList = Vector.toList pk.toVector
    else s0.toList = List.take 32 (List.drop 0 (Vector.toList pk.toVector))
  /-- Sub-slice equation for `t1` row `plen` from `pk`. -/
  hs1 :
    if 32 + plen * 320 = 0 ∧ 32 + (plen + 1) * 320 - (32 + plen * 320) = pk.toList.length then
      s1.toList = Vector.toList pk.toVector
    else
      s1.toList =
        List.take (32 + (plen + 1) * 320 - (32 + plen * 320))
          (List.drop (32 + plen * 320) (Vector.toList pk.toVector))
  /-- Sub-slice equation for `z` from `sig`. -/
  hs2 :
    if cTildeBytes = 0 ∧ cTildeBytes + l * (32 * zBits) - cTildeBytes = sig.toList.length then
      s2.toList = Vector.toList sig.toVector
    else
      s2.toList =
        List.take (cTildeBytes + l * (32 * zBits) - cTildeBytes)
          (List.drop cTildeBytes (Vector.toList sig.toVector))
  /-- Sub-slice equation for `h` from `sig`. -/
  hs4 :
    if
        cTildeBytes + l * (32 * zBits) = 0 ∧
          cTildeBytes + l * (32 * zBits) + omega + k - (cTildeBytes + l * (32 * zBits)) =
            sig.toList.length then
      s4.toList = Vector.toList sig.toVector
    else
      s4.toList =
        List.take (cTildeBytes + l * (32 * zBits) + omega + k - (cTildeBytes + l * (32 * zBits)))
          (List.drop (cTildeBytes + l * (32 * zBits)) (Vector.toList sig.toVector))

private theorem mlDsaVerifyHash_row_conv {pk sig s0 s1 s2 s4 : Slice UInt8}
    {cPoly : Vector UInt64 256} {k cTildeBytes l zBits gamma1 gamma2 omega plen : Nat}
    {lhs : List UInt8}
    (h :
      HashRowConvHyps pk sig s0 s1 s2 s4 cPoly k cTildeBytes l zBits gamma1 gamma2 omega plen lhs) :
    lhs =
      mlDsaVerifyRowSpec (pk.toList.take 32) ((pk.toList.drop (32 + plen * 320)).take 320)
        ((sig.toList.drop cTildeBytes).take (l * (32 * zBits))) (polyArrFn cPoly)
        ((sig.toList.drop (cTildeBytes + l * (32 * zBits))).take (omega + k)) l zBits gamma1 gamma2
        omega plen := by
  have hk_len := h.hpk_len
  have hsig_len := h.hsig_len
  have hplen := h.hplen
  have hc1 := h.hc1
  have h0 := h.hs0
  have h1 := h.hs1
  have h2 := h.hs2
  have h4 := h.hs4
  have hs0 : s0.toList = pk.toList.take 32 := by
    split at h0
    · omega
    · simp only [List.drop_zero] at h0
      exact h0
  have hs1 : s1.toList = (pk.toList.drop (32 + plen * 320)).take 320 := by
    have _hm1 := Nat.mul_le_mul_right 320 (by omega : plen + 1 ≤ k)
    have _ha1 := Nat.add_mul plen 1 320
    split at h1
    · omega
    · simp only [show 32 + (plen + 1) * 320 - (32 + plen * 320) = 320 by omega] at h1
      exact h1
  have hs2 : s2.toList = (sig.toList.drop cTildeBytes).take (l * (32 * zBits)) := by
    split at h2
    · omega
    · simp only [Nat.add_sub_cancel_left] at h2
      exact h2
  have hs4 : s4.toList = (sig.toList.drop (cTildeBytes + l * (32 * zBits))).take (omega + k) := by
    split at h4
    · omega
    · simp only [show
            cTildeBytes + l * (32 * zBits) + omega + k - (cTildeBytes + l * (32 * zBits)) =
              omega + k
            by omega] at h4
      exact h4
  rw [h.hr, hs0, hs1, hs2, hs4]

/-- Proof-only evidence of buffer-slicing equations for `mlDsaVerifyHash_absorb_row`. -/
private structure HashAbsorbRowHyps (n : Nat) (st0 st1 : ShakeState) (x s : Slice UInt8)
    (a w : Vector UInt8 192) (b rhs : List UInt8) : Prop where
  /-- Encoded row width is `192` or `128` bytes. -/
  hn : n = 192 ∨ n = 128
  /-- Sponge transition absorbed slice `x`. -/
  hst : st1 = shakeAbsorbSliceSpec 136 st0 x.toList
  /-- Row output length matches slice `s`. -/
  hb : b.length = s.toList.length
  /-- First `n` bytes of `b` equal `rhs`. -/
  hr : List.take n b = rhs
  /-- Absorbed slice `x` is the first `n` bytes of `a`. -/
  hx : if n = 192 then x.toList = a.toList else x.toList = List.take n (List.drop 0 a.toList)
  /-- Updated buffer `a` equals `w` with its first `n` bytes replaced by `b`. -/
  ha :
    if n = 192 then a.toList = b else a.toList = List.take 0 w.toList ++ b ++ List.drop n w.toList
  /-- Slice `s` is the first `n` bytes of `w`. -/
  hs : if n = 192 then s.toList = w.toList else s.toList = List.take n (List.drop 0 w.toList)

private theorem mlDsaVerifyHash_absorb_row {n : Nat} {st0 st1 : ShakeState} {x s : Slice UInt8}
    {a w : Vector UInt8 192} {b rhs : List UInt8} (h : HashAbsorbRowHyps n st0 st1 x s a w b rhs) :
    st1 = shakeAbsorbSliceSpec 136 st0 rhs := by
  have hb := h.hb
  have hr := h.hr
  have hx := h.hx
  have ha := h.ha
  have hs := h.hs
  rcases h.hn with rfl | rfl
  · simp only [↓reduceIte] at hx ha hs
    have hle : b.length ≤ 192 := by
      rw [hb, hs, Vector.length_toList]
      omega
    rw [h.hst, hx, ha, ← hr, List.take_of_length_le hle]
  · have hne : (128 : Nat) ≠ 192 := by decide
    simp only [hne, ↓reduceIte] at hx ha hs
    have hblen : b.length = 128 := by
      rw [hb, hs, List.length_take, List.length_drop, Vector.length_toList]
      omega
    rw [h.hst, hx, ha, List.drop_zero, List.take_zero, List.nil_append,
      List.take_append_of_le_length (by omega), List.take_of_length_le (by omega), ← hr,
      List.take_of_length_le (by omega)]

/-- Proof-only evidence of sponge-squeeze preconditions for `mlDsaVerifyHash_squeeze_step`. -/
private structure HashSqueezeStepHyps (s0 s1 stFinal : ShakeState) (sig : Slice UInt8)
    (plen cTildeBytes : Nat) (ok' : Bool) (b : UInt8) : Prop where
  /-- Current byte index is strictly below `cTildeBytes`. -/
  hplen : plen < cTildeBytes
  /-- Challenge length `cTildeBytes` does not exceed signature length. -/
  hsig : cTildeBytes ≤ sig.toList.length
  /-- Current sponge state matches `shakeSqueezeSpec 136 plen stFinal`. -/
  hinv1 : s0 = (shakeSqueezeSpec 136 plen stFinal).2
  /-- Current flag `ok'` tracks prefix agreement with `sig`. -/
  hinv2 : ok' = true ↔ ((shakeSqueezeSpec 136 plen stFinal).1 == sig.toList.take plen) = true
  /-- Single squeezed byte matches `shakeSqueezeByteSpec`. -/
  hsb : (b, s1) = shakeSqueezeByteSpec 136 s0

private theorem mlDsaVerifyHash_squeeze_step {s0 s1 stFinal : ShakeState} {sig : Slice UInt8}
    {plen cTildeBytes : Nat} {ok' : Bool} {b : UInt8}
    (h : HashSqueezeStepHyps s0 s1 stFinal sig plen cTildeBytes ok' b) :
    s1 = (shakeSqueezeSpec 136 (plen + 1) stFinal).2 ∧
      ((ok' &&
            (b ==
              (sig.toVector[plen]'(by
                  simpa [Slice.len] using Nat.lt_of_lt_of_le h.hplen h.hsig)))) =
          true ↔
        ((shakeSqueezeSpec 136 (plen + 1) stFinal).1 == sig.toList.take (plen + 1)) = true) := by
  have hplen := h.hplen
  have hsig := h.hsig
  have hsq := shakeSqueezeSpec_succ_right 136 plen stFinal
  have hsb2 := h.hsb
  rw [h.hinv1] at hsb2
  simp only [shakeSqueezeSpec, shakeSqueezeByteSpec] at *
  refine ⟨?_, ?_⟩
  · rw [hsq]
    exact congrArg Prod.snd hsb2
  · have hlen :
      (Sha3.shakeSqueezeSpec 136 plen stFinal).1.length = (sig.toList.take plen).length := by
      rw [shakeSqueezeSpec_length, List.length_take, Nat.min_eq_left (by omega)]
    rw [hsq, list_take_succ_eq_append sig.toList plen (by omega)]
    dsimp only
    rw [list_beq_append_singleton hlen]
    by_cases hokb : ok' = true
    · have hok : ((Sha3.shakeSqueezeSpec 136 plen stFinal).1 == sig.toList.take plen) = true :=
        h.hinv2.mp hokb
      have hbb := congrArg Prod.fst hsb2
      have hsig_v :
        (sig.toVector[plen]'(by simpa [Slice.len] using Nat.lt_of_lt_of_le hplen hsig)) =
          sig.toList[plen] := by
        simp [Slice.toVector]
      simp only [hokb, Bool.true_and, hok, hsig_v, ← hbb]
    · have hfalse : ¬((Sha3.shakeSqueezeSpec 136 plen stFinal).1 == sig.toList.take plen) = true :=
        fun hp => hokb (h.hinv2.mpr hp)
      have hokf : ok' = false := Bool.eq_false_iff.mpr hokb
      simp only [hokf, Bool.false_and, Bool.false_eq_true, Bool.and_eq_true, false_iff, not_and]
      exact fun hp => absurd hp hfalse

private abbrev mlDsaVerifyHashStepFn (pk sig : Slice UInt8) (cPoly : Vector UInt64 256)
    (k cTildeBytes l zBits gamma1 gamma2 omega : Nat) (r : Nat) (s_r : ShakeState) : ShakeState :=
  shakeAbsorbSliceSpec 136 s_r
    (mlDsaVerifyRowSpec (pk.toList.take 32) ((pk.toList.drop (32 + r * 320)).take 320)
      ((sig.toList.drop cTildeBytes).take (l * (32 * zBits))) (polyArrFn cPoly)
      ((sig.toList.drop (cTildeBytes + l * (32 * zBits))).take (omega + k)) l zBits gamma1 gamma2
      omega r)

/-- Proof-only slice hypotheses used to construct `VerifyRowParams` inside `mlDsaVerifyHash`. -/
private structure VerifyHashRowSlices (pk sig s0 s1 s2 s4 s : Slice UInt8) (w : Vector UInt8 192)
    (k cTildeBytes l zBits gamma2 omega plen n : Nat) : Prop where
  /-- Row index is below `k`. -/
  hplen : plen < k
  /-- Encoded row width matches `γ₂`: `(95232, 192)` or `(261888, 128)`. -/
  hgn : gamma2 = 95232 ∧ n = 192 ∨ gamma2 ≠ 95232 ∧ n = 128
  /-- Sub-slice `s0` equals `pk[0..32]`. -/
  hs0 :
    if 32 = pk.toList.length then s0.toList = Vector.toList pk.toVector
    else s0.toList = List.take 32 (List.drop 0 (Vector.toList pk.toVector))
  /-- Sub-slice `s1` equals `pk[32 + plen*320 ..]`. -/
  hs1 :
    if 32 + plen * 320 = 0 ∧ 32 + (plen + 1) * 320 - (32 + plen * 320) = pk.toList.length then
      s1.toList = Vector.toList pk.toVector
    else
      s1.toList =
        List.take (32 + (plen + 1) * 320 - (32 + plen * 320))
          (List.drop (32 + plen * 320) (Vector.toList pk.toVector))
  /-- Sub-slice `s2` equals `sig[cTildeBytes ..]`. -/
  hs2 :
    if cTildeBytes = 0 ∧ cTildeBytes + l * (32 * zBits) - cTildeBytes = sig.toList.length then
      s2.toList = Vector.toList sig.toVector
    else
      s2.toList =
        List.take (cTildeBytes + l * (32 * zBits) - cTildeBytes)
          (List.drop cTildeBytes (Vector.toList sig.toVector))
  /-- Sub-slice `s4` equals `sig[cTildeBytes + zLen ..]`. -/
  hs4 :
    if
        cTildeBytes + l * (32 * zBits) = 0 ∧
          cTildeBytes + l * (32 * zBits) + omega + k - (cTildeBytes + l * (32 * zBits)) =
            sig.toList.length then
      s4.toList = Vector.toList sig.toVector
    else
      s4.toList =
        List.take (cTildeBytes + l * (32 * zBits) + omega + k - (cTildeBytes + l * (32 * zBits)))
          (List.drop (cTildeBytes + l * (32 * zBits)) (Vector.toList sig.toVector))
  /-- Output slice `s` is the first `n` bytes of `w`. -/
  hs : if n = 192 then s.toList = w.toList else s.toList = List.take n (List.drop 0 w.toList)

private theorem verifyRowParams_of_hash {pk sig s0 s1 s2 s4 s : Slice UInt8} {w : Vector UInt8 192}
    {k cTildeBytes l zBits gamma1 gamma2 omega plen n : Nat}
    (hp :
      VerifyHashParams k cTildeBytes l zBits gamma1 gamma2 omega pk.toList.length sig.toList.length)
    (hs : VerifyHashRowSlices pk sig s0 s1 s2 s4 s w k cTildeBytes l zBits gamma2 omega plen n) :
    VerifyRowParams s0.toList.length s1.toList.length s2.toList.length s4.toList.length
      s.toList.length l zBits gamma1 gamma2 omega plen := by
  have hplen := hs.hplen
  have _ := hp.hk
  have _ := hp.hl1
  have _ := hp.hl7
  have _ := hp.hc1
  have _ := hp.hpkLen
  have _ := hp.hsigLen
  have _ : pk.len = pk.toList.length := rfl
  have _ : sig.len = sig.toList.length := rfl
  have _ := Nat.mul_le_mul_right 320 (by omega : plen + 1 ≤ k)
  have _ := Nat.add_mul plen 1 320
  have h0 := slice_len_prefix ⟨hs.hs0, fun _ => by omega, by omega⟩
  have h1 := slice_len_if ⟨hs.hs1, fun _ => by omega, by omega, by omega⟩
  have h2 := slice_len_if ⟨hs.hs2, fun _ => by omega, by omega, by omega⟩
  have h4 := slice_len_if ⟨hs.hs4, fun _ => by omega, by omega, by omega⟩
  have hw1 :
    (gamma2 = 95232 ∧ 192 ≤ s.toList.length) ∨ (gamma2 = 261888 ∧ 128 ≤ s.toList.length) := by
    rcases hs.hgn with ⟨hg, rfl⟩ | ⟨hg, rfl⟩
    · have hl := congrArg List.length (by simpa only [↓reduceIte] using hs.hs)
      rw [Vector.length_toList] at hl
      exact Or.inl ⟨hg, by omega⟩
    · have hl :=
        congrArg List.length
          (by simpa only [show ¬(128 = 192) from by decide, ↓reduceIte] using hs.hs)
      rw [List.length_take, List.length_drop, Vector.length_toList] at hl
      have hg2 : gamma2 = 261888 := by
        rcases hp.hgamma2 with h | h
        · exact absurd h hg
        · exact h
      exact Or.inr ⟨hg2, by omega⟩
  exact
    ⟨by omega, by omega, hp.hl1, hp.hl7, hp.hzBits, by omega, hp.hgamma1, hp.hgamma2, by omega,
      hp.homega, by omega, hw1⟩

private theorem mlDsaVerifyHash_init_mu {st : ShakeState} {st0 : List UInt64} {s : Slice UInt8}
    {mu : Vector UInt8 64} (heq : st0 = ShakeState.init.st ∧ s.toList = mu.toList)
    (habs : st = shakeAbsorbSliceSpec 136 { st := st0, pos := 0 } s.toList) :
    st = shakeAbsorbSliceSpec 136 ShakeState.init mu.toList := by
  rw [heq.2, heq.1] at habs
  exact habs

/-- Second-loop squeeze invariant for `mlDsaVerifyHash`. -/
private abbrev HashSqueezeInv (stFinal : ShakeState) (st : Vector UInt64 25) (pos : Nat)
    (sig : Slice UInt8) (cTildeBytes n : Nat) (ok' : Bool) : Prop :=
  pos ≤ 136 ∧
    ({ st := st.toList, pos := pos } : ShakeState) =
      (shakeSqueezeSpec 136 (min n cTildeBytes) stFinal).2 ∧
    (ok' = true ↔
      ((shakeSqueezeSpec 136 (min n cTildeBytes) stFinal).1 ==
          sig.toList.take (min n cTildeBytes)) =
        true)

/-- Proof-only evidence for the completed-prefix no-op branch of the `mlDsaVerifyHash` squeeze
loop. -/
private structure HashSqueezeNoopHyps (stFinal : ShakeState) (st : Vector UInt64 25) (pos : Nat)
    (sig : Slice UInt8) (cTildeBytes plen : Nat) (ok' : Bool) : Prop where
  /-- Squeeze invariant holds through `plen`. -/
  hinv : HashSqueezeInv stFinal st pos sig cTildeBytes plen ok'
  /-- Current index has reached or passed `cTildeBytes`. -/
  hge : cTildeBytes ≤ plen
  /-- Challenge length is at most 64 bytes. -/
  hc64 : cTildeBytes ≤ 64

private theorem mlDsaVerifyHash_squeeze_noop {stFinal : ShakeState} {st : Vector UInt64 25}
    {sig : Slice UInt8} {pos cTildeBytes plen : Nat} {ok' : Bool}
    (h : HashSqueezeNoopHyps stFinal st pos sig cTildeBytes plen ok') :
    HashSqueezeInv stFinal st pos sig cTildeBytes 64 ok' := by
  simpa only [HashSqueezeInv, Nat.min_eq_right h.hge, Nat.min_eq_right h.hc64] using h.hinv

/-- Data bundle of sponge states, positions, squeezed byte, and running match flag for one squeeze
step in `mlDsaVerifyHash`. -/
private structure HashSqueezeData where
  /-- Sponge state words before squeezing. -/
  st0 : Vector UInt64 25
  /-- Sponge state words after squeezing. -/
  st1 : Vector UInt64 25
  /-- Sponge position before squeezing. -/
  pos0 : Nat
  /-- Sponge position after squeezing. -/
  pos1 : Nat
  /-- Squeezed byte. -/
  b : UInt8
  /-- Running digest-match flag before this byte. -/
  ok : Bool

/-- Proof-only evidence for one byte-comparison step in `mlDsaVerifyHash`. -/
private structure HashSqueezeStepInvHyps (stFinal : ShakeState) (sq : HashSqueezeData)
    (sig : Slice UInt8) (plen cTildeBytes : Nat) : Prop where
  /-- Squeeze invariant holds through `plen`. -/
  hinv : HashSqueezeInv stFinal sq.st0 sq.pos0 sig cTildeBytes plen sq.ok
  /-- Next sponge position is at most 136 and single squeezed byte matches `shakeSqueezeByteSpec`. -/
  hsb :
    sq.pos1 ≤ 136 ∧
      (sq.b, { st := sq.st1.toList, pos := sq.pos1 }) =
        shakeSqueezeByteSpec 136 { st := sq.st0.toList, pos := sq.pos0 }
  /-- Current byte index is below `cTildeBytes`. -/
  hplen : plen < cTildeBytes
  /-- Challenge length does not exceed signature length. -/
  hsig : cTildeBytes ≤ sig.toList.length

private theorem mlDsaVerifyHash_squeeze_step_inv {stFinal : ShakeState} {sq : HashSqueezeData}
    {sig : Slice UInt8} {plen cTildeBytes : Nat}
    (h : HashSqueezeStepInvHyps stFinal sq sig plen cTildeBytes) :
    HashSqueezeInv stFinal sq.st1 sq.pos1 sig cTildeBytes (plen + 1)
      (sq.ok &&
        (sq.b ==
          sig.toVector[plen]'(by simpa [Slice.len] using Nat.lt_of_lt_of_le h.hplen h.hsig))) := by
  have hplen := h.hplen
  have h1 : min plen cTildeBytes = plen := Nat.min_eq_left (by omega)
  have h2 : min (plen + 1) cTildeBytes = plen + 1 := Nat.min_eq_left (by omega)
  have hinv := h.hinv
  simp only [HashSqueezeInv, h1, h2] at hinv ⊢
  have hs := mlDsaVerifyHash_squeeze_step ⟨hplen, h.hsig, hinv.2.1, hinv.2.2, h.hsb.2⟩
  exact ⟨h.hsb.1, hs.1, hs.2⟩

/-- Data bundle of the row output buffer states (`a`, `w`), encoded row bytes (`b`), and challenge
polynomial `cPoly` for `mlDsaVerifyHash`. -/
private structure HashRowBuf where
  /-- Updated 192-byte row buffer after `mlDsaVerifyRow`. -/
  a : Vector UInt8 192
  /-- Prior 192-byte row buffer before `mlDsaVerifyRow`. -/
  w : Vector UInt8 192
  /-- Encoded row bytes returned by `mlDsaVerifyRow`. -/
  b : List UInt8
  /-- NTT challenge polynomial `ĉ`. -/
  cPoly : Vector UInt64 256

/-- Proof-only evidence combining row-spec conversion and row absorption in `mlDsaVerifyHash`. -/
private structure HashRowStepAllHyps (pk sig s0 s1 s2 s4 x s : Slice UInt8)
    (cPoly : Vector UInt64 256) (buf : HashRowBuf) (st0 st1 : ShakeState)
    (k cTildeBytes l zBits gamma1 gamma2 omega plen n : Nat) : Prop where
  /-- Encoded row width matches `γ₂`: `(95232, 192)` or `(261888, 128)`. -/
  hgn : gamma2 = 95232 ∧ n = 192 ∨ gamma2 ≠ 95232 ∧ n = 128
  /-- Row index is below `k`. -/
  hplen : plen < k
  /-- Sponge transition absorbed `x`. -/
  hst : st1 = shakeAbsorbSliceSpec 136 st0 x.toList
  /-- Slice `x` is the first `n` bytes of `buf.a`. -/
  hx :
    if n = 192 then x.toList = buf.a.toList else x.toList = List.take n (List.drop 0 buf.a.toList)
  /-- Row output length matches slice `s` and encoded row prefix equals `mlDsaVerifyRowSpec`. -/
  hrow :
    buf.b.length = s.toList.length ∧
      List.take (if (gamma2 == 95232) = true then 192 else 128) buf.b =
        mlDsaVerifyRowSpec s0.toList s1.toList s2.toList (polyArrFn cPoly) s4.toList l zBits gamma1
          gamma2 omega plen
  /-- Buffer `buf.a` replaced the first `n` bytes of `buf.w` with `buf.b`. -/
  ha :
    if n = 192 then buf.a.toList = buf.b
    else buf.a.toList = List.take 0 buf.w.toList ++ buf.b ++ List.drop n buf.w.toList
  /-- Slice `s` is the first `n` bytes of `buf.w`. -/
  hs :
    if n = 192 then s.toList = buf.w.toList else s.toList = List.take n (List.drop 0 buf.w.toList)
  /-- Parameter and buffer length bounds for `mlDsaVerifyHash`. -/
  hp : VerifyHashParams k cTildeBytes l zBits gamma1 gamma2 omega pk.toList.length sig.toList.length
  /-- Sub-slice `s0` equals `pk[0..32]`. -/
  hs0 :
    if 32 = pk.toList.length then s0.toList = Vector.toList pk.toVector
    else s0.toList = List.take 32 (List.drop 0 (Vector.toList pk.toVector))
  /-- Sub-slice `s1` equals `pk[32 + plen*320 ..]`. -/
  hs1 :
    if 32 + plen * 320 = 0 ∧ 32 + (plen + 1) * 320 - (32 + plen * 320) = pk.toList.length then
      s1.toList = Vector.toList pk.toVector
    else
      s1.toList =
        List.take (32 + (plen + 1) * 320 - (32 + plen * 320))
          (List.drop (32 + plen * 320) (Vector.toList pk.toVector))
  /-- Sub-slice `s2` equals `sig[cTildeBytes ..]`. -/
  hs2 :
    if cTildeBytes = 0 ∧ cTildeBytes + l * (32 * zBits) - cTildeBytes = sig.toList.length then
      s2.toList = Vector.toList sig.toVector
    else
      s2.toList =
        List.take (cTildeBytes + l * (32 * zBits) - cTildeBytes)
          (List.drop cTildeBytes (Vector.toList sig.toVector))
  /-- Sub-slice `s4` equals `sig[cTildeBytes + zLen ..]`. -/
  hs4 :
    if
        cTildeBytes + l * (32 * zBits) = 0 ∧
          cTildeBytes + l * (32 * zBits) + omega + k - (cTildeBytes + l * (32 * zBits)) =
            sig.toList.length then
      s4.toList = Vector.toList sig.toVector
    else
      s4.toList =
        List.take (cTildeBytes + l * (32 * zBits) + omega + k - (cTildeBytes + l * (32 * zBits)))
          (List.drop (cTildeBytes + l * (32 * zBits)) (Vector.toList sig.toVector))

private theorem mlDsaVerifyHash_row_step {pk sig s0 s1 s2 s4 x s : Slice UInt8}
    {cPoly : Vector UInt64 256} {buf : HashRowBuf} {st0 st1 : ShakeState}
    {k cTildeBytes l zBits gamma1 gamma2 omega plen n : Nat}
    (h :
      HashRowStepAllHyps pk sig s0 s1 s2 s4 x s cPoly buf st0 st1 k cTildeBytes l zBits gamma1
        gamma2 omega plen n) :
    st1 =
      mlDsaVerifyHashStepFn pk sig cPoly k cTildeBytes l zBits gamma1 gamma2 omega plen st0 := by
  have hconv :=
    mlDsaVerifyHash_row_conv
      ⟨h.hp.hpkLen, h.hp.hsigLen, h.hplen, h.hp.hc1, h.hrow.2, h.hs0, h.hs1, h.hs2, h.hs4⟩
  rcases h.hgn with ⟨hg, rfl⟩ | ⟨hg, rfl⟩
  · simp only [beq_iff_eq.mpr hg, ↓reduceIte] at hconv
    exact mlDsaVerifyHash_absorb_row ⟨Or.inl rfl, h.hst, h.hrow.1, hconv, h.hx, h.ha, h.hs⟩
  · simp only [beq_false_of_ne hg, Bool.false_eq_true, ↓reduceIte] at hconv
    exact mlDsaVerifyHash_absorb_row ⟨Or.inr rfl, h.hst, h.hrow.1, hconv, h.hx, h.ha, h.hs⟩

private theorem slice_len_of_take_drop {n m lo : Nat} {s : Slice UInt8} {v : Vector UInt8 n}
    (h : s.toList = List.take m (List.drop lo (Vector.toList v))) :
    s.toList.length = min m (n - lo) := by
  simpa only [List.length_take, List.length_drop, Vector.length_toList] using congrArg List.length h

private theorem mlDsaVerifyHash_row_step_min {pk sig s0 s1 s2 s4 x s : Slice UInt8}
    {cPoly : Vector UInt64 256} {buf : HashRowBuf} {st0 st1 stInit : ShakeState}
    {k cTildeBytes l zBits gamma1 gamma2 omega plen n : Nat}
    (h :
      st0 =
          Nat.rec stInit
            (mlDsaVerifyHashStepFn pk sig cPoly k cTildeBytes l zBits gamma1 gamma2 omega)
            (min plen k) ∧
        HashRowStepAllHyps pk sig s0 s1 s2 s4 x s cPoly buf st0 st1 k cTildeBytes l zBits gamma1
          gamma2 omega plen n) :
    st1 =
      Nat.rec stInit (mlDsaVerifyHashStepFn pk sig cPoly k cTildeBytes l zBits gamma1 gamma2 omega)
        (min (plen + 1) k) := by
  have hplen := h.2.hplen
  have hinv := h.1
  rw [Nat.min_eq_left (by omega : plen + 1 ≤ k)]
  rw [Nat.min_eq_left (by omega : plen ≤ k)] at hinv
  simpa only [← hinv] using mlDsaVerifyHash_row_step h.2

private theorem mlDsaVerifyHash_final_eq {s0 s1 stInit : ShakeState}
    {stepFn : Nat → ShakeState → ShakeState} {k : Nat} (hk8 : k ≤ 8)
    (hinv : s0 = Nat.rec stInit stepFn (min 8 k)) (hfin : s1 = shakeFinalSpec 136 s0) :
    s1 = (shakeSqueezeSpec 136 0 (shakeFinalSpec 136 (Nat.rec stInit stepFn k))).2 := by
  rw [Nat.min_eq_right hk8] at hinv
  rw [hfin, hinv]
  rfl

private theorem mlDsaVerifyHash_squeeze_bool_t {ok' b : Bool} {P : Prop} (ht : ok' = true)
    (h : (ok' && b) = true ↔ P) : (b = true) ↔ P := by simpa only [ht, Bool.true_and] using h

private theorem mlDsaVerifyHash_squeeze_bool_f {ok' b : Bool} {P : Prop} (hf : ¬ok' = true)
    (h : (ok' && b) = true ↔ P) : false = true ↔ P := by
  simpa only [Bool.eq_false_iff.mpr hf, Bool.false_and] using h

private theorem mlDsaVerifyHash_exit_eq {stFinal : ShakeState} {sig : Slice UInt8}
    {cTildeBytes : Nat} {ok' : Bool} (hc64 : cTildeBytes ≤ 64)
    (h :
      ok' = true ↔
        ((shakeSqueezeSpec 136 (min 64 cTildeBytes) stFinal).1 ==
            sig.toList.take (min 64 cTildeBytes)) =
          true) :
    ok' = ((shakeSqueezeSpec 136 cTildeBytes stFinal).1 == sig.toList.take cTildeBytes) := by
  rw [Nat.min_eq_right hc64] at h
  exact Bool.eq_iff_iff.mpr h

private theorem verify_zlen_le {l zBits : Nat} (hl : l ≤ 7) (hz : zBits = 18 ∨ zBits = 20) :
    l * (32 * zBits) ≤ 4480 :=
  Nat.le_trans (Nat.mul_le_mul hl (Nat.mul_le_mul_left 32 (by omega : zBits ≤ 20))) (by decide)

private theorem verifyHash_row_noop {st stInit : ShakeState} {step : Nat → ShakeState → ShakeState}
    {k plen : Nat} (hk : k ≤ plen ∧ k ≤ 8) (h : st = Nat.rec stInit step (min plen k)) :
    st = Nat.rec stInit step (min 8 k) := by
  simpa only [Nat.min_eq_right hk.1, Nat.min_eq_right hk.2] using h

private theorem verifyHash_pk_row_bounds {plen k : Nat} (h : plen < k) :
    (plen + 1) * 320 ≤ k * 320 ∧ (plen + 1) * 320 = plen * 320 + 320 :=
  ⟨Nat.mul_le_mul_right 320 (by omega), by rw [Nat.add_mul, Nat.one_mul]⟩

private theorem ite_len_128_192 {s : Slice UInt8} {v : Vector UInt8 192}
    (h :
      if 128 = 192 then s.toList = v.toList else s.toList = List.take 128 (List.drop 0 v.toList)) :
    s.toList.length = 128 :=
  ite_len_false (P := 128 = 192) (v := v) ⟨by decide, h, by decide⟩

/-- Proof-only slice hypotheses for constructing `VerifyRowParams` at a fixed row width `n`. -/
private structure HashRowPreSlices (pk sig s0 s1 s2 s4 s : Slice UInt8) (w : Vector UInt8 192)
    (k cTildeBytes l zBits omega plen n : Nat) : Prop where
  /-- Row index is below `k`. -/
  hplen : plen < k
  /-- Sub-slice `s0` equals `pk[0..32]`. -/
  hs0 :
    if 32 = pk.toList.length then s0.toList = Vector.toList pk.toVector
    else s0.toList = List.take 32 (List.drop 0 (Vector.toList pk.toVector))
  /-- Sub-slice `s1` equals `pk[32 + plen*320 ..]`. -/
  hs1 :
    if 32 + plen * 320 = 0 ∧ 32 + (plen + 1) * 320 - (32 + plen * 320) = pk.toList.length then
      s1.toList = Vector.toList pk.toVector
    else
      s1.toList =
        List.take (32 + (plen + 1) * 320 - (32 + plen * 320))
          (List.drop (32 + plen * 320) (Vector.toList pk.toVector))
  /-- Sub-slice `s2` equals `sig[cTildeBytes ..]`. -/
  hs2 :
    if cTildeBytes = 0 ∧ cTildeBytes + l * (32 * zBits) - cTildeBytes = sig.toList.length then
      s2.toList = Vector.toList sig.toVector
    else
      s2.toList =
        List.take (cTildeBytes + l * (32 * zBits) - cTildeBytes)
          (List.drop cTildeBytes (Vector.toList sig.toVector))
  /-- Sub-slice `s4` equals `sig[cTildeBytes + zLen ..]`. -/
  hs4 :
    if
        cTildeBytes + l * (32 * zBits) = 0 ∧
          cTildeBytes + l * (32 * zBits) + omega + k - (cTildeBytes + l * (32 * zBits)) =
            sig.toList.length then
      s4.toList = Vector.toList sig.toVector
    else
      s4.toList =
        List.take (cTildeBytes + l * (32 * zBits) + omega + k - (cTildeBytes + l * (32 * zBits)))
          (List.drop (cTildeBytes + l * (32 * zBits)) (Vector.toList sig.toVector))
  /-- Sub-slice `s` equals the first `n` bytes of `w`. -/
  hs : if n = 192 then s.toList = w.toList else s.toList = List.take n (List.drop 0 w.toList)

private theorem verifyRowParams_of_hash_192 {pk sig s0 s1 s2 s4 s : Slice UInt8}
    {w : Vector UInt8 192} {k cTildeBytes l zBits gamma1 gamma2 omega plen : Nat}
    (hp :
      VerifyHashParams k cTildeBytes l zBits gamma1 gamma2 omega pk.toList.length sig.toList.length)
    (hg : gamma2 = 95232)
    (h : HashRowPreSlices pk sig s0 s1 s2 s4 s w k cTildeBytes l zBits omega plen 192) :
    VerifyRowParams s0.toList.length s1.toList.length s2.toList.length s4.toList.length
      s.toList.length l zBits gamma1 gamma2 omega plen :=
  verifyRowParams_of_hash hp ⟨h.hplen, Or.inl ⟨hg, rfl⟩, h.hs0, h.hs1, h.hs2, h.hs4, h.hs⟩

private theorem verifyRowParams_of_hash_128 {pk sig s0 s1 s2 s4 s : Slice UInt8}
    {w : Vector UInt8 192} {k cTildeBytes l zBits gamma1 gamma2 omega plen : Nat}
    (hp :
      VerifyHashParams k cTildeBytes l zBits gamma1 gamma2 omega pk.toList.length sig.toList.length)
    (hg : gamma2 ≠ 95232)
    (h : HashRowPreSlices pk sig s0 s1 s2 s4 s w k cTildeBytes l zBits omega plen 128) :
    VerifyRowParams s0.toList.length s1.toList.length s2.toList.length s4.toList.length
      s.toList.length l zBits gamma1 gamma2 omega plen :=
  verifyRowParams_of_hash hp ⟨h.hplen, Or.inr ⟨hg, rfl⟩, h.hs0, h.hs1, h.hs2, h.hs4, h.hs⟩

/-- Proof-only evidence for one row absorption step at a fixed row width `n`. -/
private structure HashRowStepBody (pk sig s0 s1 s2 s4 x s : Slice UInt8) (cPoly : Vector UInt64 256)
    (buf : HashRowBuf) (st0 st1 : ShakeState)
    (k cTildeBytes l zBits gamma1 gamma2 omega plen n : Nat) : Prop where
  /-- Row index is below `k`. -/
  hplen : plen < k
  /-- Sponge transition absorbed `x`. -/
  hst : st1 = shakeAbsorbSliceSpec 136 st0 x.toList
  /-- Slice `x` is the first `n` bytes of `buf.a`. -/
  hx :
    if n = 192 then x.toList = buf.a.toList else x.toList = List.take n (List.drop 0 buf.a.toList)
  /-- Row output length matches slice `s` and encoded row prefix equals `mlDsaVerifyRowSpec`. -/
  hrow :
    buf.b.length = s.toList.length ∧
      List.take (if (gamma2 == 95232) = true then 192 else 128) buf.b =
        mlDsaVerifyRowSpec s0.toList s1.toList s2.toList (polyArrFn cPoly) s4.toList l zBits gamma1
          gamma2 omega plen
  /-- Buffer `buf.a` replaced the first `n` bytes of `buf.w` with `buf.b`. -/
  ha :
    if n = 192 then buf.a.toList = buf.b
    else buf.a.toList = List.take 0 buf.w.toList ++ buf.b ++ List.drop n buf.w.toList
  /-- Slice `s` is the first `n` bytes of `buf.w`. -/
  hs :
    if n = 192 then s.toList = buf.w.toList else s.toList = List.take n (List.drop 0 buf.w.toList)
  /-- Parameter and buffer length bounds for `mlDsaVerifyHash`. -/
  hp : VerifyHashParams k cTildeBytes l zBits gamma1 gamma2 omega pk.toList.length sig.toList.length
  /-- Sub-slice `s0` equals `pk[0..32]`. -/
  hs0 :
    if 32 = pk.toList.length then s0.toList = Vector.toList pk.toVector
    else s0.toList = List.take 32 (List.drop 0 (Vector.toList pk.toVector))
  /-- Sub-slice `s1` equals `pk[32 + plen*320 ..]`. -/
  hs1 :
    if 32 + plen * 320 = 0 ∧ 32 + (plen + 1) * 320 - (32 + plen * 320) = pk.toList.length then
      s1.toList = Vector.toList pk.toVector
    else
      s1.toList =
        List.take (32 + (plen + 1) * 320 - (32 + plen * 320))
          (List.drop (32 + plen * 320) (Vector.toList pk.toVector))
  /-- Sub-slice `s2` equals `sig[cTildeBytes ..]`. -/
  hs2 :
    if cTildeBytes = 0 ∧ cTildeBytes + l * (32 * zBits) - cTildeBytes = sig.toList.length then
      s2.toList = Vector.toList sig.toVector
    else
      s2.toList =
        List.take (cTildeBytes + l * (32 * zBits) - cTildeBytes)
          (List.drop cTildeBytes (Vector.toList sig.toVector))
  /-- Sub-slice `s4` equals `sig[cTildeBytes + zLen ..]`. -/
  hs4 :
    if
        cTildeBytes + l * (32 * zBits) = 0 ∧
          cTildeBytes + l * (32 * zBits) + omega + k - (cTildeBytes + l * (32 * zBits)) =
            sig.toList.length then
      s4.toList = Vector.toList sig.toVector
    else
      s4.toList =
        List.take (cTildeBytes + l * (32 * zBits) + omega + k - (cTildeBytes + l * (32 * zBits)))
          (List.drop (cTildeBytes + l * (32 * zBits)) (Vector.toList sig.toVector))

private theorem hashSqueezeStepT {stFinal : ShakeState} {sq : HashSqueezeData} {sig : Slice UInt8}
    {plen cTildeBytes : Nat} (hok : sq.ok = true)
    (h : HashSqueezeStepInvHyps stFinal sq sig plen cTildeBytes) :
    HashSqueezeInv stFinal sq.st1 sq.pos1 sig cTildeBytes (plen + 1)
      (sq.b ==
        sig.toVector[plen]'(by simpa [Slice.len] using Nat.lt_of_lt_of_le h.hplen h.hsig)) := by
  have hs := mlDsaVerifyHash_squeeze_step_inv h
  simpa only [hok, Bool.true_and] using hs

private theorem hashSqueezeStepF {stFinal : ShakeState} {sq : HashSqueezeData} {sig : Slice UInt8}
    {plen cTildeBytes : Nat} (hok : ¬sq.ok = true)
    (h : HashSqueezeStepInvHyps stFinal sq sig plen cTildeBytes) :
    HashSqueezeInv stFinal sq.st1 sq.pos1 sig cTildeBytes (plen + 1) false := by
  have hs := mlDsaVerifyHash_squeeze_step_inv h
  simpa only [Bool.eq_false_iff.mpr hok, Bool.false_and] using hs

private theorem rowStep192 {pk sig s0 s1 s2 s4 x s : Slice UInt8} {buf : HashRowBuf}
    {st0 st1 stInit : ShakeState} {k cTildeBytes l zBits gamma1 gamma2 omega plen : Nat}
    (hg : gamma2 = 95232)
    (h :
      st0 =
          Nat.rec stInit
            (mlDsaVerifyHashStepFn pk sig buf.cPoly k cTildeBytes l zBits gamma1 gamma2 omega)
            (min plen k) ∧
        HashRowStepBody pk sig s0 s1 s2 s4 x s buf.cPoly buf st0 st1 k cTildeBytes l zBits gamma1
          gamma2 omega plen 192) :
    st1 =
      Nat.rec stInit
        (mlDsaVerifyHashStepFn pk sig buf.cPoly k cTildeBytes l zBits gamma1 gamma2 omega)
        (min (plen + 1) k) :=
  mlDsaVerifyHash_row_step_min
    ⟨h.1,
      ⟨Or.inl ⟨hg, rfl⟩, h.2.hplen, h.2.hst, h.2.hx, h.2.hrow, h.2.ha, h.2.hs, h.2.hp, h.2.hs0,
        h.2.hs1, h.2.hs2, h.2.hs4⟩⟩

private theorem rowStep128 {pk sig s0 s1 s2 s4 x s : Slice UInt8} {buf : HashRowBuf}
    {st0 st1 stInit : ShakeState} {k cTildeBytes l zBits gamma1 gamma2 omega plen : Nat}
    (hg : gamma2 ≠ 95232)
    (h :
      st0 =
          Nat.rec stInit
            (mlDsaVerifyHashStepFn pk sig buf.cPoly k cTildeBytes l zBits gamma1 gamma2 omega)
            (min plen k) ∧
        HashRowStepBody pk sig s0 s1 s2 s4 x s buf.cPoly buf st0 st1 k cTildeBytes l zBits gamma1
          gamma2 omega plen 128) :
    st1 =
      Nat.rec stInit
        (mlDsaVerifyHashStepFn pk sig buf.cPoly k cTildeBytes l zBits gamma1 gamma2 omega)
        (min (plen + 1) k) :=
  mlDsaVerifyHash_row_step_min
    ⟨h.1,
      ⟨Or.inr ⟨hg, rfl⟩, h.2.hplen, h.2.hst, h.2.hx, h.2.hrow, h.2.ha, h.2.hs, h.2.hp, h.2.hs0,
        h.2.hs1, h.2.hs2, h.2.hs4⟩⟩

mp prove mlDsaVerifyHash by
  intro k cTildeBytes l zBits gamma1 gamma2 omega pk sig mu cPoly
  mp_vcgen
  all_goals
    ( have := pk.bounded
      have := sig.bounded
      simp only [mlDsaVerifyHash.Pre, mlDsaVerifyHash.Post, Sha3.shakeAbsorbSlice.Pre,
        Sha3.shakeAbsorbSlice.Post, mlDsaVerifyRow.Pre, mlDsaVerifyRow.Post, Sha3.shakeFinal.Pre,
        Sha3.shakeFinal.Post, Sha3.shakeSqueezeByte.Pre, Sha3.shakeSqueezeByte.Post,
        Sha3.shake128Rate, Sha3.shake256Rate, Sha3.maxMsgLen, PolyValid, Slice.len, Slice.ofVector,
        sizeMax, Scalar.toNat_usize, Scalar.bound_usize, UInt8.ofNat_toNat, Vector.toList_mk,
        List.length_append, List.length_singleton, List.length_nil, Nat.zero_min, Nat.zero_add,
        Nat.sub_zero, true_and, ↓reduceIte, decide_eq_true_eq, length_range_usize] at *
      try obtain ⟨rfl, _⟩ := Range.split_usize ‹_ = _ ++ _ :: _›
      have hp := h_pre.1
      cases h_pre.1
      have _ := verify_zlen_le hp.hl7 hp.hzBits
      try have _ := gamma2_eq_of_beq ‹(gamma2 == 95232) = true›
      try have _ := gamma2_ne_of_not_beq ‹¬(gamma2 == 95232) = true›
      try have hsbRow := h_shakeAbsorbSlice_1.2
      try have hsbRow := h_shakeAbsorbSlice_2.2)
  all_goals
    try
      first
      | exact mlDsaVerifyHash_squeeze_noop ⟨‹pos2' ≤ 136 ∧ _›, by omega, hp.hc64⟩
      | ( first
          | apply hashSqueezeStepT (sq := ⟨st2', _, pos2', _, _, ok'⟩) ‹ok' = true›
          | apply hashSqueezeStepF (sq := ⟨st2', _, pos2', _, _, ok'⟩) ‹¬ok' = true›
          exact ⟨‹pos2' ≤ 136 ∧ _›, h_shakeSqueezeByte, by omega, by omega⟩)
  all_goals try (repeat' refine And.intro ?_ ?_)
  all_goals
    first
    | exact trivial
    | exact Or.inr trivial
    | assumption
    | exact h_pre.2.1
    | exact mlDsaVerifyHash_init_mu ⟨by decide, ‹_ = mu.toList›⟩ h_shakeAbsorbSlice.2
    | exact mlDsaVerifyHash_final_eq (by omega) hinv.2 h_shakeFinal.2
    | exact mlDsaVerifyHash_exit_eq hp.hc64 hinv.2.2
    | exact verifyHash_row_noop ⟨by omega, by omega⟩ hinv.2
    | ( simp [Sha3.shakeSqueezeSpec]
        done)
    | ( first
        | apply verifyRowParams_of_hash_192 hp ‹gamma2.toNat = 95232›
        | apply verifyRowParams_of_hash_128 hp ‹gamma2.toNat ≠ 95232›
        exact ⟨by omega, by assumption, by assumption, by assumption, by assumption, by assumption⟩)
    | ( first
        | apply rowStep192 (buf := ⟨_, _, _, cPoly⟩) (plen := pref.length) ‹gamma2.toNat = 95232›
        | apply rowStep128 (buf := ⟨_, _, _, cPoly⟩) (plen := pref.length) ‹gamma2.toNat ≠ 95232›
        exact
          ⟨hinv.2,
            ⟨by omega, hsbRow, by assumption, h_mlDsaVerifyRow, by assumption, by assumption, hp, by
              assumption, by assumption, by assumption, by assumption⟩⟩)
    | omega
    | ( try have _ := verifyHash_pk_row_bounds (by omega : pref.length < k)
        try have _ := slice_len_of_vec_eq (v := w1Buf') (by assumption)
        try have _ := slice_len_of_vec_eq (by assumption)
        try have _ := slice_len_of_take_drop (by assumption)
        try have _ := ite_len_128_192 (v := w1Buf') (by assumption)
        omega)

private theorem mlDsaVerifyRowSpec_congr_cHat {rho pkRow zBytes hBytes : List UInt8}
    {c1 c2 : Nat → Nat} {l zBits gamma1 gamma2 omega rowIdx : Nat} (hc : ∀ j < 256, c1 j = c2 j) :
    mlDsaVerifyRowSpec rho pkRow zBytes c1 hBytes l zBits gamma1 gamma2 omega rowIdx =
      mlDsaVerifyRowSpec rho pkRow zBytes c2 hBytes l zBits gamma1 gamma2 omega rowIdx := by
  let acc :=
    Nat.rec (motive := fun _ => Nat → Nat) (fun _ => 0)
      (fun j acc_j idx =>
        let aij := (rejNTTPolySpec rho j rowIdx).1
        let zj :=
          nttSpec
            (fun p =>
              (gamma1 + qNat - unpackBitsSpec zBits (byteAt (zBytes.drop (j * (32 * zBits)))) p) %
                qNat)
        (acc_j idx + (aij idx * zj idx) % qNat) % qNat)
      l
  let t1 := nttSpec (fun p => (unpackBitsSpec 10 (byteAt pkRow) p * 2 ^ 13) % qNat)
  have hinv :
    ∀ idx < 256,
      invNttSpec (fun p => (acc p + qNat - (c1 p * t1 p) % qNat) % qNat) idx =
        invNttSpec (fun p => (acc p + qNat - (c2 p * t1 p) % qNat) % qNat) idx :=
    invNttSpec_congr _ _ (fun p hp => by rw [hc p hp])
  unfold mlDsaVerifyRowSpec
  refine congrArg List.ofFn (funext fun i => congrArg UInt8.ofNat ?_)
  dsimp only
  simp only [packBitsSpec]
  have hbit :=
    bitStream_congr (if (gamma2 == 95232) = true then 6 else 4)
      (fun idx =>
        useHintSpec (hintRowUnpackSpec hBytes omega rowIdx idx)
          (invNttSpec (fun p => (acc p + qNat - (c1 p * t1 p) % qNat) % qNat) idx) gamma2)
      (fun idx =>
        useHintSpec (hintRowUnpackSpec hBytes omega rowIdx idx)
          (invNttSpec (fun p => (acc p + qNat - (c2 p * t1 p) % qNat) % qNat) idx) gamma2)
      256
      (fun idx hidx =>
        congrArg (fun x => useHintSpec (hintRowUnpackSpec hBytes omega rowIdx idx) x gamma2)
          (hinv idx hidx))
  dsimp only [acc, t1] at hbit
  rw [hbit]

private theorem mlDsaVerifyHashSpec_congr_cHat {k cTildeBytes l zBits gamma1 gamma2 omega : Nat}
    {pk sig mu : List UInt8} {c1 c2 : Nat → Nat} (hc : ∀ j < 256, c1 j = c2 j) :
    mlDsaVerifyHashSpec k cTildeBytes l zBits gamma1 gamma2 omega pk sig mu c1 =
      mlDsaVerifyHashSpec k cTildeBytes l zBits gamma1 gamma2 omega pk sig mu c2 := by
  simp only [mlDsaVerifyHashSpec]
  have hrows :
    ∀ n,
      Nat.rec (motive := fun _ => ShakeState) (shakeAbsorbSliceSpec 136 ShakeState.init mu)
          (fun i s_i =>
            shakeAbsorbSliceSpec 136 s_i
              (mlDsaVerifyRowSpec (pk.take 32) ((pk.drop (32 + i * 320)).take 320)
                ((sig.drop cTildeBytes).take (l * (32 * zBits))) c1
                ((sig.drop (cTildeBytes + l * (32 * zBits))).take (omega + k)) l zBits gamma1 gamma2
                omega i))
          n =
        Nat.rec (motive := fun _ => ShakeState) (shakeAbsorbSliceSpec 136 ShakeState.init mu)
          (fun i s_i =>
            shakeAbsorbSliceSpec 136 s_i
              (mlDsaVerifyRowSpec (pk.take 32) ((pk.drop (32 + i * 320)).take 320)
                ((sig.drop cTildeBytes).take (l * (32 * zBits))) c2
                ((sig.drop (cTildeBytes + l * (32 * zBits))).take (omega + k)) l zBits gamma1 gamma2
                omega i))
          n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only
      rw [ih, mlDsaVerifyRowSpec_congr_cHat hc]
  rw [hrows k]

/-- Specification bundle of FIPS 204 ML-DSA parameter set constants. -/
public structure MlDsaParams where
  /-- Matrix row dimension `k`. -/
  k : Nat
  /-- Matrix column dimension `l`. -/
  l : Nat
  /-- Challenge polynomial Hamming weight `τ`. -/
  tau : Nat
  /-- Challenge hash byte length `λ / 4`. -/
  cTildeBytes : Nat
  /-- Bit width per coefficient of `z` (`18` or `20`). -/
  zBits : Nat
  /-- Masking coefficient range `γ₁`. -/
  gamma1 : Nat
  /-- Low-order rounding range `γ₂`. -/
  gamma2 : Nat
  /-- Rejection bound `β = τ · η`. -/
  beta : Nat
  /-- Maximum total number of hint ones `ω`. -/
  omega : Nat

/-- FIPS 204 ML-DSA-44 parameter set. -/
public def mlDsa44Params : MlDsaParams :=
  { k := 4, l := 4, tau := 39, cTildeBytes := 32, zBits := 18, gamma1 := 131072, gamma2 := 95232,
    beta := 78, omega := 80 }

/-- FIPS 204 ML-DSA-65 parameter set. -/
public def mlDsa65Params : MlDsaParams :=
  { k := 6, l := 5, tau := 49, cTildeBytes := 48, zBits := 20, gamma1 := 524288, gamma2 := 261888,
    beta := 196, omega := 55 }

/-- FIPS 204 ML-DSA-87 parameter set. -/
public def mlDsa87Params : MlDsaParams :=
  { k := 8, l := 7, tau := 60, cTildeBytes := 64, zBits := 20, gamma1 := 524288, gamma2 := 261888,
    beta := 120, omega := 75 }

/-- Pure FIPS 204 ML-DSA signature verification specification (`useDomain = true` for `Verify`,
`false` for `Verify_internal`). -/
public def mlDsaVerifySpec (p : MlDsaParams) (pk m ctx sig : List UInt8) (useDomain : Bool) :
    Prop :=
  let pkLen := 32 + 320 * p.k
  let zLen := p.l * (32 * p.zBits)
  let sigLen := p.cTildeBytes + zLen + p.omega + p.k
  pk.length = pkLen ∧
    sig.length = sigLen ∧
    hintBitValid ((sig.drop (p.cTildeBytes + zLen)).take (p.omega + p.k)) p.k p.omega ∧
    mlDsaZNormOkSpec ((sig.drop p.cTildeBytes).take zLen) p.l p.zBits p.gamma1 (p.gamma1 - p.beta) ∧
    (sampleInBallSpec (sig.take p.cTildeBytes) p.tau).2 = true ∧
    mlDsaVerifyHashSpec p.k p.cTildeBytes p.l p.zBits p.gamma1 p.gamma2 p.omega pk sig
        (mlDsaComputeMuSpec pk m ctx useDomain)
        (nttSpec (sampleInBallSpec (sig.take p.cTildeBytes) p.tau).1) =
      true

/-- Valid FIPS 204 ML-DSA parameter bounds for `mlDsaVerify`. -/
public abbrev MlDsaVerifyParamsPre (k l tau cTildeBytes zBits gamma1 gamma2 beta omega : Nat) :
    Prop :=
  (k = 4 ∨ k = 6 ∨ k = 8) ∧
    1 ≤ l ∧
    l ≤ 7 ∧
    tau ≤ 60 ∧
    1 ≤ cTildeBytes ∧
    cTildeBytes ≤ 64 ∧
    (zBits = 18 ∨ zBits = 20) ∧
    gamma1 < qNat ∧
    (gamma2 = 95232 ∨ gamma2 = 261888) ∧ beta < gamma1 ∧ gamma1 - beta ≤ 4190208 ∧ omega ≤ 80

-- Parameterized FIPS 204 ML-DSA verification (`useDomain = true` for `Verify`, `false` for
-- `Verify_internal`).
public mp def mlDsaVerify (k l tau cTildeBytes zBits : usize) (gamma1 gamma2 beta : UInt64)
  (omega : usize) (pk m ctx sig : &[UInt8]) (useDomain : Bool) requires
  MlDsaVerifyParamsPre k l tau cTildeBytes zBits gamma1 gamma2 beta omega ∧
    m.len ≤ maxMsgLen ∧ ctx.len ≤ 255 ensures
  result = true ↔
    mlDsaVerifySpec ⟨k, l, tau, cTildeBytes, zBits, gamma1, gamma2, beta, omega⟩ pk.toList m.toList
      ctx.toList sig.toList useDomain :
  Bool := do
  let pkLen := 32 + 320 * k
  let zLen := l * (32 * zBits)
  let sigLen := cTildeBytes + zLen + omega + k
  if pk.len == pkLen && sig.len == sigLen then
    let hOk := hintBitCheck (&sig[cTildeBytes + zLen...<sigLen]) k omega
    let zOk :=
      mlDsaCheckZNorm (&sig[cTildeBytes...<cTildeBytes + zLen]) l zBits gamma1 (gamma1 - beta)
    let mut mu : Arr UInt8 64 := .replicate _ 0
    mlDsaComputeMu pk m ctx useDomain (&mut mu)
    let mut cPoly := zeroPoly.make ()
    let cOk := sampleInBall (&sig[0...<cTildeBytes]) tau (&mut cPoly)
    ntt (&mut cPoly)
    let hMatch := mlDsaVerifyHash k cTildeBytes l zBits gamma1 gamma2 omega pk sig (&mu) (&cPoly)
    hOk && zOk && cOk && hMatch
  else
    false

/-- Proof-only evidence converting the `hintBitCheck` sub-slice result in `mlDsaVerify`. -/
private structure VerifyHbHyps (s sig : Slice UInt8) (b : Bool)
    (cTildeBytes l zBits omega k : Nat) : Prop where
  /-- `hintBitCheck` postcondition on sub-slice `s`. -/
  hb : b = true ↔ hintBitValid s.toList k omega
  /-- Sub-slice equation for the hint segment of `sig`. -/
  hs :
    if
        cTildeBytes + l * (32 * zBits) = 0 ∧
          cTildeBytes + l * (32 * zBits) + omega + k - (cTildeBytes + l * (32 * zBits)) =
            sig.toList.length then
      s.toList = Vector.toList sig.toVector
    else
      s.toList =
        List.take (cTildeBytes + l * (32 * zBits) + omega + k - (cTildeBytes + l * (32 * zBits)))
          (List.drop (cTildeBytes + l * (32 * zBits)) (Vector.toList sig.toVector))
  /-- Challenge length `cTildeBytes` is at least 1. -/
  hc1 : 1 ≤ cTildeBytes

private theorem mlDsaVerify_hb {s sig : Slice UInt8} {b : Bool} {cTildeBytes l zBits omega k : Nat}
    (h : VerifyHbHyps s sig b cTildeBytes l zBits omega k) :
    b = true ↔
      hintBitValid ((sig.toList.drop (cTildeBytes + l * (32 * zBits))).take (omega + k)) k
        omega := by
  have hb := h.hb
  have hs := h.hs
  have hc1 := h.hc1
  split at hs
  · omega
  · rw [hs,
      show cTildeBytes + l * (32 * zBits) + omega + k - (cTildeBytes + l * (32 * zBits)) = omega + k
        by omega] at hb
    exact hb

/-- Proof-only evidence converting the `mlDsaCheckZNorm` sub-slice result in `mlDsaVerify`. -/
private structure VerifyZnHyps (s sig : Slice UInt8) (b : Bool) (cTildeBytes l zBits : Nat)
    (gamma1 beta : UInt64) : Prop where
  /-- `mlDsaCheckZNorm` postcondition on sub-slice `s`. -/
  hb : b = true ↔ mlDsaZNormOkSpec s.toList l zBits gamma1.toNat (gamma1 - beta).toNat
  /-- Sub-slice equation for the `z` segment of `sig`. -/
  hs :
    if cTildeBytes = 0 ∧ cTildeBytes + l * (32 * zBits) - cTildeBytes = sig.toList.length then
      s.toList = Vector.toList sig.toVector
    else
      s.toList =
        List.take (cTildeBytes + l * (32 * zBits) - cTildeBytes)
          (List.drop cTildeBytes (Vector.toList sig.toVector))
  /-- Challenge length `cTildeBytes` is at least 1. -/
  hc1 : 1 ≤ cTildeBytes
  /-- Bound `beta` is strictly below `gamma1`. -/
  hbg : beta.toNat < gamma1.toNat

private theorem mlDsaVerify_zn {s sig : Slice UInt8} {b : Bool} {cTildeBytes l zBits : Nat}
    {gamma1 beta : UInt64} (h : VerifyZnHyps s sig b cTildeBytes l zBits gamma1 beta) :
    b = true ↔
      mlDsaZNormOkSpec ((sig.toList.drop cTildeBytes).take (l * (32 * zBits))) l zBits gamma1.toNat
        (gamma1.toNat - beta.toNat) := by
  have hb := h.hb
  have hs := h.hs
  have hc1 := h.hc1
  have hbg := h.hbg
  split at hs
  · omega
  · rw [hs, Nat.add_sub_cancel_left,
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))] at hb
    exact hb

/-- Proof-only evidence converting the `sampleInBall` sub-slice result in `mlDsaVerify`. -/
private structure VerifyCbHyps (s sig : Slice UInt8) (b : Bool) (c0 : Vector UInt64 256)
    (cTildeBytes tau l zBits omega k : Nat) : Prop where
  /-- Sampled challenge polynomial matches `sampleInBallSpec`. -/
  hc_poly : polyArrFn c0 = (sampleInBallSpec s.toList tau).1
  /-- Return flag matches `sampleInBallSpec`. -/
  hb_spec : b = (sampleInBallSpec s.toList tau).2
  /-- Signature byte length matches parameter dimensions. -/
  hsz : sig.toList.length = cTildeBytes + l * (32 * zBits) + omega + k
  /-- Sub-slice equation for the challenge prefix of `sig`. -/
  hs :
    if cTildeBytes = sig.toList.length then s.toList = Vector.toList sig.toVector
    else s.toList = List.take cTildeBytes (List.drop 0 (Vector.toList sig.toVector))
  /-- Row dimension `k` is `4`, `6`, or `8`. -/
  hk : k = 4 ∨ k = 6 ∨ k = 8

private theorem mlDsaVerify_cb {s sig : Slice UInt8} {b : Bool} {c0 : Vector UInt64 256}
    {cTildeBytes tau l zBits omega k : Nat}
    (h : VerifyCbHyps s sig b c0 cTildeBytes tau l zBits omega k) :
    b = (sampleInBallSpec (sig.toList.take cTildeBytes) tau).2 ∧
      polyArrFn c0 = (sampleInBallSpec (sig.toList.take cTildeBytes) tau).1 := by
  have hsz := h.hsz
  have hs := h.hs
  have hk := h.hk
  have hsc : s.toList = sig.toList.take cTildeBytes := by
    split at hs
    · omega
    · rw [hs, List.drop_zero]
      rfl
  rw [← hsc]
  exact ⟨h.hb_spec, h.hc_poly⟩

/-- Proof-only evidence bundling postconditions for `mlDsaVerify_vh`. -/
private structure VerifyVhHyps (spk ssig smu_pk smu_m smu_ctx pk m ctx sig : Slice UInt8)
    (mu_v : Vector UInt8 64) (c0 c1 : Vector UInt64 256) (b useDomain : Bool)
    (k cTildeBytes l zBits gamma1 gamma2 omega tau : Nat) : Prop where
  /-- `mlDsaVerifyHash` postcondition on the passed slices. -/
  hhash_spec :
    b =
      mlDsaVerifyHashSpec k cTildeBytes l zBits gamma1 gamma2 omega spk.toList ssig.toList
        mu_v.toList (polyArrFn c1)
  /-- `mlDsaComputeMu` postcondition on the passed slices. -/
  hmu_spec : mu_v.toList = mlDsaComputeMuSpec smu_pk.toList smu_m.toList smu_ctx.toList useDomain
  /-- Forward NTT pointwise postcondition on `c1`. -/
  hntt_eq : ∀ (j : Nat) (hj : j < 256), c1[j].toNat = nttSpec (polyArrFn c0) j
  /-- `sampleInBall` polynomial postcondition on `c0`. -/
  hc0_spec : polyArrFn c0 = (sampleInBallSpec (sig.toList.take cTildeBytes) tau).1
  /-- Public key slice passed to `mlDsaVerifyHash` equals `pk`. -/
  hspk : spk.toList = Vector.toList pk.toVector
  /-- Signature slice passed to `mlDsaVerifyHash` equals `sig`. -/
  hssig : ssig.toList = Vector.toList sig.toVector
  /-- Public key slice passed to `mlDsaComputeMu` equals `pk`. -/
  hsmu_pk : smu_pk.toList = Vector.toList pk.toVector
  /-- Message slice passed to `mlDsaComputeMu` equals `m`. -/
  hsmu_m : smu_m.toList = Vector.toList m.toVector
  /-- Context slice passed to `mlDsaComputeMu` equals `ctx`. -/
  hsmu_ctx : smu_ctx.toList = Vector.toList ctx.toVector

private theorem mlDsaVerify_vh {spk ssig smu_pk smu_m smu_ctx pk m ctx sig : Slice UInt8}
    {mu_v : Vector UInt8 64} {c0 c1 : Vector UInt64 256} {b useDomain : Bool}
    {k cTildeBytes l zBits gamma1 gamma2 omega tau : Nat}
    (h :
      VerifyVhHyps spk ssig smu_pk smu_m smu_ctx pk m ctx sig mu_v c0 c1 b useDomain k cTildeBytes l
        zBits gamma1 gamma2 omega tau) :
    b =
      mlDsaVerifyHashSpec k cTildeBytes l zBits gamma1 gamma2 omega pk.toList sig.toList
        (mlDsaComputeMuSpec pk.toList m.toList ctx.toList useDomain)
        (nttSpec (sampleInBallSpec (sig.toList.take cTildeBytes) tau).1) := by
  have hcntt :
    ∀ j < 256,
      polyArrFn c1 j = nttSpec (sampleInBallSpec (sig.toList.take cTildeBytes) tau).1 j := by
    intro j hj
    have hnj := h.hntt_eq j hj
    simp only [polyArrFn, hj, ↓reduceDIte, hnj, h.hc0_spec]
  rw [h.hhash_spec, h.hspk, h.hssig, h.hmu_spec, h.hsmu_pk, h.hsmu_m, h.hsmu_ctx,
    mlDsaVerifyHashSpec_congr_cHat hcntt]
  rfl

/-- Proof-only evidence that a FIPS 204 parameter tuple satisfies the `mlDsaVerify` bounds. -/
private structure MlDsaParamsValid (k l tau cTildeBytes zBits : Nat) (gamma1 gamma2 beta : UInt64)
    (omega : Nat) : Prop where
  /-- Row dimension `k` is `4`, `6`, or `8`. -/
  hk : k = 4 ∨ k = 6 ∨ k = 8
  /-- Column dimension `l` is at least 1. -/
  hl1 : 1 ≤ l
  /-- Column dimension `l` is at most 7. -/
  hl7 : l ≤ 7
  /-- Challenge Hamming weight `τ` is at most 60. -/
  htau : tau ≤ 60
  /-- Challenge length `cTildeBytes` is at least 1. -/
  hc1 : 1 ≤ cTildeBytes
  /-- Challenge length `cTildeBytes` is at most 64. -/
  hc64 : cTildeBytes ≤ 64
  /-- `z` packing bit width is `18` or `20`. -/
  hz : zBits = 18 ∨ zBits = 20
  /-- `γ₁` is canonical modulo `q`. -/
  hg1 : gamma1.toNat < qNat
  /-- `γ₂` is `95232` or `261888`. -/
  hg2 : gamma2.toNat = 95232 ∨ gamma2.toNat = 261888
  /-- Bound `β` is strictly below `γ₁`. -/
  hbg : beta.toNat < gamma1.toNat
  /-- Norm threshold `γ₁ - β` is at most `(q - 1) / 2`. -/
  hdiff : gamma1.toNat - beta.toNat ≤ 4190208
  /-- Hint budget `ω` is at most 80. -/
  hom : omega ≤ 80

private theorem mlDsaParamsValid_of_pre {k l tau cTildeBytes zBits omega : Nat}
    {gamma1 gamma2 beta : UInt64}
    (h :
      MlDsaVerifyParamsPre k l tau cTildeBytes zBits gamma1.toNat gamma2.toNat beta.toNat omega) :
    MlDsaParamsValid k l tau cTildeBytes zBits gamma1 gamma2 beta omega := by
  dsimp only [MlDsaVerifyParamsPre] at h
  exact
    ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by
      omega, by omega, by omega⟩

private theorem zNormParams_of_mlDsaParams {k l tau cTildeBytes zBits omega : Nat}
    {gamma1 gamma2 beta : UInt64}
    (hp : MlDsaParamsValid k l tau cTildeBytes zBits gamma1 gamma2 beta omega) :
    ZNormParams l zBits gamma1.toNat (gamma1 - beta).toNat := by
  have hbg := hp.hbg
  refine ⟨hp.hl1, hp.hl7, hp.hz, hp.hg1, ?_⟩
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))]
  exact hp.hdiff

private theorem verifyHashParams_of_slices {k l tau cTildeBytes zBits omega : Nat}
    {gamma1 gamma2 beta : UInt64} {spk ssig pk sig : Slice UInt8}
    (hp : MlDsaParamsValid k l tau cTildeBytes zBits gamma1 gamma2 beta omega)
    (heq : spk.toList = Vector.toList pk.toVector ∧ ssig.toList = Vector.toList sig.toVector)
    (hlens :
      pk.toList.length = 32 + 320 * k ∧
        sig.toList.length = cTildeBytes + l * (32 * zBits) + omega + k) :
    VerifyHashParams k cTildeBytes l zBits gamma1.toNat gamma2.toNat omega spk.toList.length
      ssig.toList.length :=
  ⟨hp.hk, hp.hl1, hp.hl7, hp.hc1, hp.hc64, hp.hz, hp.hg1, hp.hg2, hp.hom,
    (slice_len_of_vec_eq heq.1).trans hlens.1, (slice_len_of_vec_eq heq.2).trans hlens.2⟩

private theorem mlDsaVerify_post_false_pk {P1 P2 : Prop} (h : ¬P1) : false = true ↔ P1 ∧ P2 := by
  simp only [Bool.false_eq_true, false_iff, not_and]
  exact fun h1 _ => absurd h1 h

private theorem mlDsaVerify_post_false_sig {P1 P2 P3 : Prop} (h : ¬P2) :
    false = true ↔ P1 ∧ P2 ∧ P3 := by
  simp only [Bool.false_eq_true, false_iff, not_and]
  exact fun _ h2 _ => absurd h2 h

private theorem slice_len_if_pos {n lo hi : Nat} {xs : List UInt8} {v : Vector UInt8 n}
    (h :
      if lo = 0 ∧ hi - lo = n then xs = Vector.toList v
      else xs = List.take (hi - lo) (List.drop lo (Vector.toList v)))
    (hlo : 1 ≤ lo) (hle : lo ≤ hi ∧ hi ≤ n) : xs.length = hi - lo :=
  slice_len_if ⟨h, fun _ => by omega, hle.1, hle.2⟩

private theorem slice_len_of_slice_eq {s orig : Slice UInt8}
    (h : s.toList = Vector.toList orig.toVector) : s.toList.length = orig.toList.length :=
  slice_len_of_vec_eq h

private theorem slice_len_prefix_lt {n hi : Nat} {xs : List UInt8} {v : Vector UInt8 n}
    (h : if hi = n then xs = Vector.toList v else xs = List.take hi (List.drop 0 (Vector.toList v)))
    (hlt : hi < n) : xs.length = hi :=
  slice_len_prefix ⟨h, fun _ => by omega, by omega⟩

private theorem slice_len_le_of_eq {s orig : Slice UInt8} {b : Nat}
    (heq : s.toList = Vector.toList orig.toVector) (hle : orig.toList.length ≤ b) :
    s.toList.length ≤ b := by
  rw [slice_len_of_slice_eq heq]
  exact hle

private theorem verify_z_slice_len {s sig : Slice UInt8} {cTildeBytes l zBits : Nat}
    (h :
      if cTildeBytes = 0 ∧ cTildeBytes + l * (32 * zBits) - cTildeBytes = sig.toList.length then
        s.toList = Vector.toList sig.toVector
      else
        s.toList =
          List.take (cTildeBytes + l * (32 * zBits) - cTildeBytes)
            (List.drop cTildeBytes (Vector.toList sig.toVector)))
    (hb : 1 ≤ cTildeBytes ∧ cTildeBytes + l * (32 * zBits) ≤ sig.toList.length) :
    s.toList.length = l * (32 * zBits) := by
  have := slice_len_if_pos h hb.1 ⟨by omega, hb.2⟩
  omega

private theorem verify_h_slice_len {s sig : Slice UInt8} {cTildeBytes l zBits omega k : Nat}
    (h :
      if
          cTildeBytes + l * (32 * zBits) = 0 ∧
            cTildeBytes + l * (32 * zBits) + omega + k - (cTildeBytes + l * (32 * zBits)) =
              sig.toList.length then
        s.toList = Vector.toList sig.toVector
      else
        s.toList =
          List.take (cTildeBytes + l * (32 * zBits) + omega + k - (cTildeBytes + l * (32 * zBits)))
            (List.drop (cTildeBytes + l * (32 * zBits)) (Vector.toList sig.toVector)))
    (hb : 1 ≤ cTildeBytes ∧ cTildeBytes + l * (32 * zBits) + omega + k ≤ sig.toList.length) :
    omega + k ≤ s.toList.length := by
  have := slice_len_if_pos h (by omega) ⟨by omega, hb.2⟩
  omega

mp prove
  mlDsaVerify by
  intro k l tau cTildeBytes zBits gamma1 gamma2 beta omega pk m ctx sig useDomain
  mp_vcgen
  all_goals try cases ‹false = true›
  all_goals
    ( have := pk.bounded
      have := m.bounded
      have := ctx.bounded
      have := sig.bounded
      simp only [mlDsaVerify.Pre, mlDsaVerify.Post, MlDsaVerifyParamsPre, mlDsaVerifySpec,
        hintBitCheck.Pre, hintBitCheck.Post, mlDsaCheckZNorm.Pre, mlDsaCheckZNorm.Post,
        mlDsaComputeMu.Pre, mlDsaComputeMu.Post, sampleInBall.Pre, sampleInBall.Post, ntt.Pre,
        ntt.Post, NttPost, mlDsaVerifyHash.Pre, mlDsaVerifyHash.Post, PolyValid, Slice.len, sizeMax,
        Scalar.toNat_usize, Scalar.toNat_u64, Scalar.bound_usize, Nat.zero_add, Nat.sub_zero,
        true_and, ↓reduceIte, beq_iff_eq] at *
      have hp := mlDsaParamsValid_of_pre h_pre.1
      have _ := verify_zlen_le hp.hl7 hp.hz)
  all_goals try (repeat' refine And.intro ?_ ?_)
  all_goals
    try
      first
      | exact trivial
      | assumption
      | exact zNormParams_of_mlDsaParams hp
      | exact verifyHashParams_of_slices hp ⟨by assumption, by assumption⟩ ⟨h_then, h_then_2⟩
      | exact verify_z_slice_len (by assumption) ⟨hp.hc1, by omega⟩
      | exact verify_h_slice_len (by assumption) ⟨hp.hc1, by omega⟩
      | exact slice_len_le_of_eq (by assumption) (by omega)
      | exact h_sampleInBall.1
      | exact h_ntt.2
      | omega
      | ( have _ := slice_len_prefix_lt (hi := cTildeBytes) (by assumption) (by omega)
          omega)
  mp_case
    post.then.then =>
    have h_hb :=
      mlDsaVerify_hb (sig := sig) (cTildeBytes := cTildeBytes) (l := l) (zBits := zBits)
        ⟨h_hintBitCheck, by assumption, hp.hc1⟩
    have h_zn :=
      mlDsaVerify_zn (sig := sig) (cTildeBytes := cTildeBytes)
        ⟨h_mlDsaCheckZNorm, by assumption, hp.hc1, hp.hbg⟩
    have h_cb :=
      mlDsaVerify_cb (sig := sig) (cTildeBytes := cTildeBytes) (l := l) (zBits := zBits) (omega :=
        omega) (k := k) ⟨h_sampleInBall.2.1, h_sampleInBall.2.2, h_then_2, by assumption, hp.hk⟩
    have h_vh :=
      mlDsaVerify_vh (pk := pk) (m := m) (ctx := ctx) (sig := sig)
        ⟨h_mlDsaVerifyHash, h_mlDsaComputeMu, h_ntt.1, h_cb.2, by assumption, by assumption, by
          assumption, by assumption, by assumption⟩
    rw [← h_hb, ← h_zn, ← h_cb.1, ← h_vh, h_then, h_then_2]
    clear h_hb h_zn h_cb h_vh h_mlDsaVerifyHash h_mlDsaComputeMu h_ntt h_sampleInBall
      h_mlDsaCheckZNorm h_hintBitCheck
    simp_all only [Bool.false_eq_true, eq_self, true_and, false_iff, iff_self, not_and]
    try exact False.elim
  mp_case post.then.else => exact mlDsaVerify_post_false_sig h_else
  mp_case post.else => exact mlDsaVerify_post_false_pk h_else

/-- Proof-only evidence that the four borrowed verify slices match `pk`, `m`, `ctx`, and `sig`. -/
private structure VerifySlicesEq (spk sm sctx ssig pk m ctx sig : Slice UInt8) : Prop where
  /-- Public key slice matches `pk`. -/
  hpk : spk.toList = Vector.toList pk.toVector
  /-- Message slice matches `m`. -/
  hm : sm.toList = Vector.toList m.toVector
  /-- Context slice matches `ctx`. -/
  hctx : sctx.toList = Vector.toList ctx.toVector
  /-- Signature slice matches `sig`. -/
  hsig : ssig.toList = Vector.toList sig.toVector

private theorem mlDsaVerify_post_congr {spk sm sctx ssig pk m ctx sig : Slice UInt8}
    {b useDomain : Bool} {p : MlDsaParams}
    (hp : b = true ↔ mlDsaVerifySpec p spk.toList sm.toList sctx.toList ssig.toList useDomain)
    (heq : VerifySlicesEq spk sm sctx ssig pk m ctx sig) :
    b = true ↔ mlDsaVerifySpec p pk.toList m.toList ctx.toList sig.toList useDomain := by
  rw [heq.hpk, heq.hm, heq.hctx, heq.hsig] at hp
  exact hp

/-- Proof-only evidence for message and context lengths and borrowed slices in `mlDsaVerify44/65/87`. -/
private structure VerifyInstMsgHyps (m ctx sm sctx : Slice UInt8) : Prop where
  /-- Message length does not exceed `maxMsgLen`. -/
  hm_len : m.len ≤ maxMsgLen
  /-- Context length does not exceed 255. -/
  hctx_len : ctx.len ≤ 255
  /-- Borrowed message slice equals `m`. -/
  hsm : sm.toList = Vector.toList m.toVector
  /-- Borrowed context slice equals `ctx`. -/
  hsctx : sctx.toList = Vector.toList ctx.toVector

private theorem mlDsaVerify_inst_pre {k l tau cTildeBytes zBits omega : Nat}
    {gamma1 gamma2 beta : UInt64} {m ctx spk sm sctx ssig : Slice UInt8} {useDomain : Bool}
    (hp : MlDsaParamsValid k l tau cTildeBytes zBits gamma1 gamma2 beta omega)
    (hm : VerifyInstMsgHyps m ctx sm sctx) :
    mlDsaVerify.Pre k l tau cTildeBytes zBits gamma1 gamma2 beta omega spk sm sctx ssig
      useDomain := by
  have hxm := congrArg List.length hm.hsm
  rw [Vector.length_toList, Slice.len] at hxm
  have hxctx := congrArg List.length hm.hsctx
  rw [Vector.length_toList, Slice.len] at hxctx
  have := m.bounded
  have := ctx.bounded
  have hm_len := hm.hm_len
  have hctx_len := hm.hctx_len
  have hk := hp.hk
  have hl7 := hp.hl7
  have htau := hp.htau
  have hc64 := hp.hc64
  have hz := hp.hz
  have hom := hp.hom
  simp only [mlDsaVerify.Pre, MlDsaVerifyParamsPre, Slice.len, sizeMax, maxMsgLen] at *
  exact
    ⟨⟨hp.hk, hp.hl1, hp.hl7, hp.htau, hp.hc1, hp.hc64, hp.hz, hp.hg1, hp.hg2, hp.hbg, hp.hdiff,
        hp.hom⟩,
      by omega, by omega, by omega⟩

public abbrev mlDsa44K : usize :=
  4

public abbrev mlDsa44L : usize :=
  4

public abbrev mlDsa44Tau : usize :=
  39

public abbrev mlDsa44CTildeBytes : usize :=
  32

public abbrev mlDsa44ZBits : usize :=
  18

public abbrev mlDsa44Gamma1 : UInt64 :=
  131072

public abbrev mlDsa44Beta : UInt64 :=
  78

public abbrev mlDsa44Omega : usize :=
  80

public abbrev mlDsa65K : usize :=
  6

public abbrev mlDsa65L : usize :=
  5

public abbrev mlDsa65Tau : usize :=
  49

public abbrev mlDsa65CTildeBytes : usize :=
  48

public abbrev mlDsa65ZBits : usize :=
  20

public abbrev mlDsa65Gamma1 : UInt64 :=
  524288

public abbrev mlDsa65Beta : UInt64 :=
  196

public abbrev mlDsa65Omega : usize :=
  55

public abbrev mlDsa87K : usize :=
  8

public abbrev mlDsa87L : usize :=
  7

public abbrev mlDsa87Tau : usize :=
  60

public abbrev mlDsa87CTildeBytes : usize :=
  64

public abbrev mlDsa87ZBits : usize :=
  20

public abbrev mlDsa87Gamma1 : UInt64 :=
  524288

public abbrev mlDsa87Beta : UInt64 :=
  120

public abbrev mlDsa87Omega : usize :=
  75

private theorem mlDsa44_params_valid :
    MlDsaParamsValid mlDsa44K mlDsa44L mlDsa44Tau mlDsa44CTildeBytes mlDsa44ZBits mlDsa44Gamma1
      gamma2Low mlDsa44Beta mlDsa44Omega :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by
    decide, by decide, by decide, by decide⟩

private theorem mlDsa65_params_valid :
    MlDsaParamsValid mlDsa65K mlDsa65L mlDsa65Tau mlDsa65CTildeBytes mlDsa65ZBits mlDsa65Gamma1
      gamma2High mlDsa65Beta mlDsa65Omega :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by
    decide, by decide, by decide, by decide⟩

private theorem mlDsa87_params_valid :
    MlDsaParamsValid mlDsa87K mlDsa87L mlDsa87Tau mlDsa87CTildeBytes mlDsa87ZBits mlDsa87Gamma1
      gamma2High mlDsa87Beta mlDsa87Omega :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by
    decide, by decide, by decide, by decide⟩

-- FIPS 204 ML-DSA-44 verification.
public mp def mlDsaVerify44 (pk m ctx sig : &[UInt8]) (useDomain : Bool) requires
  m.len ≤ maxMsgLen ∧ ctx.len ≤ 255 ensures
  result = true ↔ mlDsaVerifySpec mlDsa44Params pk.toList m.toList ctx.toList sig.toList useDomain :
  Bool :=
  mlDsaVerify mlDsa44K mlDsa44L mlDsa44Tau mlDsa44CTildeBytes mlDsa44ZBits mlDsa44Gamma1 gamma2Low
    mlDsa44Beta mlDsa44Omega pk m ctx sig useDomain

mp prove mlDsaVerify44 by
  intro pk m ctx sig useDomain
  mp_vcgen
  all_goals
    ( have := pk.bounded
      have := m.bounded
      have := ctx.bounded
      have := sig.bounded
      simp only [mlDsaVerify44.Pre, mlDsaVerify44.Post, mlDsaVerify.Post, mlDsa44Params, Slice.len,
        sizeMax, true_and, ↓reduceIte] at *
      try exact ⟨by omega, by omega⟩
      try
        (mp_case pre =>
            exact
              mlDsaVerify_inst_pre mlDsa44_params_valid
                ⟨h_pre.1, h_pre.2, by assumption, by assumption⟩)
      try
        (mp_case post =>
            exact
              mlDsaVerify_post_congr h_mlDsaVerify
                ⟨by assumption, by assumption, by assumption, by assumption⟩))

-- FIPS 204 ML-DSA-65 verification.
public mp def mlDsaVerify65 (pk m ctx sig : &[UInt8]) (useDomain : Bool) requires
  m.len ≤ maxMsgLen ∧ ctx.len ≤ 255 ensures
  result = true ↔ mlDsaVerifySpec mlDsa65Params pk.toList m.toList ctx.toList sig.toList useDomain :
  Bool :=
  mlDsaVerify mlDsa65K mlDsa65L mlDsa65Tau mlDsa65CTildeBytes mlDsa65ZBits mlDsa65Gamma1 gamma2High
    mlDsa65Beta mlDsa65Omega pk m ctx sig useDomain

mp prove mlDsaVerify65 by
  intro pk m ctx sig useDomain
  mp_vcgen
  all_goals
    ( have := pk.bounded
      have := m.bounded
      have := ctx.bounded
      have := sig.bounded
      simp only [mlDsaVerify65.Pre, mlDsaVerify65.Post, mlDsaVerify.Post, mlDsa65Params, Slice.len,
        sizeMax, true_and, ↓reduceIte] at *
      try exact ⟨by omega, by omega⟩
      try
        (mp_case pre =>
            exact
              mlDsaVerify_inst_pre mlDsa65_params_valid
                ⟨h_pre.1, h_pre.2, by assumption, by assumption⟩)
      try
        (mp_case post =>
            exact
              mlDsaVerify_post_congr h_mlDsaVerify
                ⟨by assumption, by assumption, by assumption, by assumption⟩))

-- FIPS 204 ML-DSA-87 verification.
public mp def mlDsaVerify87 (pk m ctx sig : &[UInt8]) (useDomain : Bool) requires
  m.len ≤ maxMsgLen ∧ ctx.len ≤ 255 ensures
  result = true ↔ mlDsaVerifySpec mlDsa87Params pk.toList m.toList ctx.toList sig.toList useDomain :
  Bool :=
  mlDsaVerify mlDsa87K mlDsa87L mlDsa87Tau mlDsa87CTildeBytes mlDsa87ZBits mlDsa87Gamma1 gamma2High
    mlDsa87Beta mlDsa87Omega pk m ctx sig useDomain

mp prove mlDsaVerify87 by
  intro pk m ctx sig useDomain
  mp_vcgen
  all_goals
    ( have := pk.bounded
      have := m.bounded
      have := ctx.bounded
      have := sig.bounded
      simp only [mlDsaVerify87.Pre, mlDsaVerify87.Post, mlDsaVerify.Post, mlDsa87Params, Slice.len,
        sizeMax, true_and, ↓reduceIte] at *
      try exact ⟨by omega, by omega⟩
      try
        (mp_case pre =>
            exact
              mlDsaVerify_inst_pre mlDsa87_params_valid
                ⟨h_pre.1, h_pre.2, by assumption, by assumption⟩)
      try
        (mp_case post =>
            exact
              mlDsaVerify_post_congr h_mlDsaVerify
                ⟨by assumption, by assumption, by assumption, by assumption⟩))

end Millipede.Lib.Crypto.MlDsa

mp unit

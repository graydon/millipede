module

public import Millipede.Meta

/-!
# SHA-3 and SHAKE in constant-time mode

This module implements FIPS 202 Keccak-f[1600], SHA3-256, SHA3-512, SHAKE128, and SHAKE256 in
constant-time mode (`set_option mp.constantTime true`), generic over a secrecy label `ℓ`, and
proves each operation against a pure Lean FIPS 202 specification.

The pure specification defines `keccakF1600Spec`, `absorbSpec`, `squeezeBytes`, `sha3_256Spec`,
`sha3_512Spec`, `shake128Spec`, and `shake256Spec` over `List UInt64` and `List UInt8`. The
tables `rcList` and `rhoOffsets` are proved equal to the FIPS 202 Algorithm 5 LFSR (`rcGen`) and
Algorithm 2 offset recurrence (`rhoGen`).

The verified Millipede functions `keccakF1600`, `absorb`, `squeeze`, `sha3_256`, `sha3_512`,
`shake128`, and `shake256` take slices and arrays tagged with `Labeled ℓ` and run without
secret-dependent branches, loop bounds, or array indices. The incremental SHAKE sponge
(`ShakeState`, `shakeAbsorbByte`, `shakeAbsorbSlice`, `shakeFinal`, `shakeSqueezeByte`, and
`shakeSqueezeSlice`) shares the same `keccakF1600` core and is proved equal to `spongeSpec`.
-/

set_option experimental.vcgen true
set_option mp.constantTime true

namespace Millipede.Lib.Crypto.Sha3

open Millipede
-- The secrecy label shared by all generic Keccak and sponge routines.
variable {ℓ : Secrecy}

/-! ## FIPS 202 parameters -/

/-- The lanes of a Keccak-f[1600] state, a 5 by 5 matrix of 64-bit words. -/
public abbrev stateWords : Nat :=
  25

/-- The rounds of Keccak-f[1600]. -/
public abbrev roundCount : Nat :=
  24

/-- The rate in bytes of SHA3-256 and SHAKE256, 1088 bits. -/
public abbrev sha3_256Rate : Nat :=
  136

/-- The rate in bytes of SHA3-512, 576 bits. -/
public abbrev sha3_512Rate : Nat :=
  72

/-- The rate in bytes of SHAKE128, 1344 bits. -/
public abbrev shake128Rate : Nat :=
  168

/-- The rate in bytes of SHAKE256, 1088 bits. -/
public abbrev shake256Rate : Nat :=
  136

/-- The digest length in bytes of SHA3-256. -/
public abbrev sha3_256Len : Nat :=
  32

/-- The digest length in bytes of SHA3-512. -/
public abbrev sha3_512Len : Nat :=
  64

/-- The domain suffix byte of SHA-3 (`01` followed by the `1` of `pad10*1`). -/
public abbrev sha3Domain : UInt8 :=
  0x06

/-- The domain suffix byte of SHAKE (`1111` followed by the `1` of `pad10*1`). -/
public abbrev shakeDomain : UInt8 :=
  0x1f

/-- The final bit of `pad10*1` in the last byte of a padded block. -/
public abbrev padFinalBit : UInt8 :=
  0x80

/-- The largest rate in bytes among the FIPS 202 instances, SHAKE128's 168 bytes. -/
public abbrev maxRate : Nat :=
  168

/-- The largest number of lanes in a rate block among the FIPS 202 instances. -/
public abbrev maxRateLanes : Nat :=
  21

/-- The longest message accepted in one call, 65536 bytes. -/
public abbrev maxMsgLen : Nat :=
  65536

/-- The most full message blocks absorbed before the padded tail, `65536 / 72`. -/
public abbrev maxMsgBlocks : Nat :=
  911

/-- The longest output accepted by `squeeze`, `shake128`, and `shake256`, 65536 bytes. -/
public abbrev maxOutLen : Nat :=
  65536

/-- The most output blocks squeezed in one call, `(65536 + 71) / 72`. -/
public abbrev maxOutBlocks : Nat :=
  911

/-- Valid FIPS 202 sponge rate in bytes: between `sha3_512Rate` and `maxRate`, lane-aligned. -/
public abbrev ValidRate (rate : Nat) : Prop :=
  sha3_512Rate ≤ rate ∧ rate ≤ maxRate ∧ rate % 8 = 0

/-! ## FIPS 202 specification -/

/-- The 24 round constants of Keccak-f[1600] from FIPS 202 Section 3.2.5. -/
@[expose]
public def rcList : List UInt64 :=
  [0x0000000000000001, 0x0000000000008082, 0x800000000000808a, 0x8000000080008000,
    0x000000000000808b, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
    0x000000000000008a, 0x0000000000000088, 0x0000000080008009, 0x000000008000000a,
    0x000000008000808b, 0x800000000000008b, 0x8000000000008089, 0x8000000000008003,
    0x8000000000008002, 0x8000000000000080, 0x000000000000800a, 0x800000008000000a,
    0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008]

/-- One step of the 8-bit LFSR of FIPS 202 Algorithm 5 (`rc`). -/
@[expose]
public def rcLfsrStep (s : Nat) : Nat :=
  let s1 := s * 2
  if s1 &&& 0x100 != 0 then s1 ^^^ 0x171 else s1

/-- Round constant `r` generated from FIPS 202 Algorithm 5. -/
@[expose]
public def rcGen (r : Nat) : UInt64 :=
  let s0 := Nat.repeat rcLfsrStep (r * 7) 1
  ((List.range 7).foldl
      (fun (p : UInt64 × Nat) j =>
        let acc :=
          if p.2 &&& 1 == 1 then p.1 ||| ((1 : UInt64) <<< UInt64.ofNat (2 ^ j - 1)) else p.1
        (acc, rcLfsrStep p.2))
      (0, s0)).1

/-- `rcList` agrees with the FIPS 202 Algorithm 5 generator for all 24 rounds. -/
public theorem rcList_eq : rcList = (List.range 24).map rcGen := by decide

/-- The 25 lane rotation offsets of Keccak-f[1600] (`rho`) in row-major `(x + 5 * y)` order. -/
@[expose]
public def rhoOffsets : List Nat :=
  [0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14]

/-- The FIPS 202 Algorithm 2 recurrence for `rho` offsets. -/
@[expose]
public def rhoGen : List Nat :=
  let rec go : Nat → Nat → Nat → Nat → List Nat → List Nat
    | 0, _, _, _, tbl => tbl
    | k + 1, t, x, y, tbl =>
      go k (t + 1) y ((2 * x + 3 * y) % 5) (tbl.set (x + 5 * y) (((t + 1) * (t + 2) / 2) % 64))
  go 24 0 1 0 (List.replicate 25 0)

/-- `rhoOffsets` agrees with the FIPS 202 Algorithm 2 recurrence. -/
public theorem rhoOffsets_eq : rhoOffsets = rhoGen := by decide

/-- Source lane index for combined `rho` and `pi` at destination lane `i`. -/
@[expose]
public def piSrcList : List Nat :=
  (List.range 25).map fun i => ((i % 5 + 3 * (i / 5)) % 5) + 5 * (i % 5)

/-- Rotation offset for combined `rho` and `pi` at destination lane `i`. -/
@[expose]
public def piRotList : List Nat :=
  piSrcList.map fun s => rhoOffsets.getD s 0

/-- Lane `i` of state `st`, defaulting to 0 past the end. -/
@[expose]
public def lane (st : List UInt64) (i : Nat) : UInt64 :=
  st.getD i 0

/-- Rotate 64-bit word `x` left by `r % 64` bits. -/
@[expose]
public def rotl64Spec (x : UInt64) (r : Nat) : UInt64 :=
  let s := r % 64
  if s = 0 then x else (x <<< UInt64.ofNat s) ||| (x >>> UInt64.ofNat (64 - s))

/-- Column parity `C[x]` in FIPS 202 `theta`. -/
@[expose]
public def thetaCol (st : List UInt64) (x : Nat) : UInt64 :=
  lane st x ^^^ lane st (x + 5) ^^^ lane st (x + 10) ^^^ lane st (x + 15) ^^^ lane st (x + 20)

/-- Theta adjustment `D[x]` from the five column parities `c`. -/
@[expose]
public def thetaD (c : List UInt64) (x : Nat) : UInt64 :=
  lane c ((x + 4) % 5) ^^^ rotl64Spec (lane c ((x + 1) % 5)) 1

/-- FIPS 202 `theta` step on a 25-lane state. -/
@[expose]
public def thetaSpec (st : List UInt64) : List UInt64 :=
  let c := (List.range 5).map (thetaCol st)
  let d := (List.range 5).map (thetaD c)
  (List.range 25).map fun i => lane st i ^^^ lane d (i % 5)

/-- Combined FIPS 202 `rho` and `pi` steps on a 25-lane state. -/
@[expose]
public def rhoPiSpec (st : List UInt64) : List UInt64 :=
  (List.range 25).map fun i => rotl64Spec (lane st (piSrcList.getD i 0)) (piRotList.getD i 0)

/-- One lane of FIPS 202 `chi` at index `i`. -/
@[expose]
public def chiLane (b : List UInt64) (i : Nat) : UInt64 :=
  let row := (i / 5) * 5
  let x := i % 5
  lane b (row + x) ^^^ (~~~lane b (row + (x + 1) % 5) &&& lane b (row + (x + 2) % 5))

/-- Combined FIPS 202 `chi` and `iota` steps on a 25-lane state. -/
@[expose]
public def chiIotaSpec (rc : UInt64) (b : List UInt64) : List UInt64 :=
  let c := (List.range 25).map (chiLane b)
  c.set 0 (lane c 0 ^^^ rc)

/-- One Keccak-f[1600] round with round constant `rc`. -/
@[expose]
public def keccakRoundSpec (st : List UInt64) (rc : UInt64) : List UInt64 :=
  chiIotaSpec rc (rhoPiSpec (thetaSpec st))

/-- First `n` rounds of Keccak-f[1600] starting from `st`. -/
@[expose]
public def keccakRoundsSpec : Nat → List UInt64 → List UInt64
  | 0, st => st
  | n + 1, st => keccakRoundSpec (keccakRoundsSpec n st) (rcList.getD n 0)

/-- Full 24-round Keccak-f[1600] permutation. -/
@[expose]
public def keccakF1600Spec (st : List UInt64) : List UInt64 :=
  keccakRoundsSpec roundCount st

/-! ## Keccak tables and proofs -/

/-- Round constants table evaluated at elaboration. -/
mp table rcTab : Arr UInt64 24 := Arr.ofFn fun r => rcList.getD r 0

/-- Source index table for `rho`/`pi` evaluated at elaboration. -/
mp table piSrcTab : Arr UInt8 25 := Arr.ofFn fun i => (piSrcList.getD i 0).toUInt8

/-- Rotation offset table for `rho`/`pi` evaluated at elaboration. -/
mp table piRotTab : Arr UInt8 25 := Arr.ofFn fun i => (piRotList.getD i 0).toUInt8

theorem piSrc_lt : ∀ i < 25, (piSrcList.getD i 0).toUInt8.toNat < 25 := by decide

theorem piRot_lt : ∀ i < 25, (piRotList.getD i 0).toUInt8.toNat < 64 := by decide

theorem piSrc_val : ∀ i < 25, (piSrcList.getD i 0).toUInt8.toNat = piSrcList.getD i 0 := by decide

theorem piRot_val : ∀ i < 25, (piRotList.getD i 0).toUInt8.toNat = piRotList.getD i 0 := by decide

theorem piSrcTab_lt (i : Nat) (hi : i < 25) : piSrcTab[i].toNat < 25 := by
  rw [piSrcTab.get i hi]
  exact piSrc_lt i hi

theorem piRotTab_lt (i : Nat) (hi : i < 25) : piRotTab[i].toNat < 64 := by
  rw [piRotTab.get i hi]
  exact piRot_lt i hi

theorem toNat_and_63_lt (x : UInt64) : (x &&& 63).toNat < 64 := by
  rw [UInt64.toNat_and]
  exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

theorem toNat_rotl64 (x r : UInt64) (hr : r.toNat < 64) :
    ((x <<< r) ||| (x >>> ((64 - r) &&& 63))).toNat = (rotl64Spec x r.toNat).toNat := by
  by_cases h0 : r.toNat = 0
  · have hr0 : r = 0 := UInt64.toNat_inj.mp h0
    subst hr0
    simp only [rotl64Spec, UInt64.toNat_zero, Nat.zero_mod, ↓reduceIte, UInt64.sub_zero]
    have h64 : ((64 : UInt64) &&& 63) = 0 := by decide
    have hshl : x <<< (0 : UInt64) = x := UInt64.toNat_inj.mp (by simp)
    have hshr : x >>> (0 : UInt64) = x := UInt64.toNat_inj.mp (by simp)
    rw [h64, hshl, hshr, UInt64.toNat_or, Nat.or_self]
  · have hs : r.toNat % 64 = r.toNat := Nat.mod_eq_of_lt hr
    have hle64 : r ≤ 64 := by
      rw [UInt64.le_iff_toNat_le]
      simp only [UInt64.reduceToNat]
      omega
    have hsub : ((64 - r) &&& 63) = UInt64.ofNat (64 - r.toNat) := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_and, UInt64.toNat_sub_of_le _ _ hle64]
      simp only [UInt64.reduceToNat, show UInt64.toNat 63 = 2 ^ 6 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod, UInt64.toNat_ofNat']
      omega
    have hr' : UInt64.ofNat r.toNat = r := UInt64.ofNat_toNat
    simp only [rotl64Spec, hs, h0, ↓reduceIte, hr', hsub]

set_option mp.autoProve false in
-- Branchless 64-bit left rotation by public count `r < 64`.
public mp def inline rotl64 (x : Labeled ℓ UInt64) (r : UInt64) requires r < 64 ensures
  result = (rotl64Spec (UInt64.ofNat x) r).toNat : Labeled ℓ UInt64 :=
  (x <<< r) ||| (x >>> ((64 -% r) &&& 63))

mp prove rotl64 by
  mp_vcgen
  mp_case post =>
    simp only [rotl64.Pre, rotl64.Post, Scalar.toNat_u64] at *
    simpa [UInt64.ofNat_toNat] using toNat_rotl64 x r (by omega)
  · exfalso
    have h := toNat_and_63_lt (64 - r)
    simp only [Scalar.toNat_u64] at *
    contradiction
  · simp only [rotl64.Pre, Scalar.toNat_u64] at *
    omega

theorem eq_of_rotl64_post {x r y : UInt64} (h : rotl64.Post x r y) : y = rotl64Spec x r.toNat := by
  simp only [rotl64.Post, UInt64.ofNat_toNat] at h
  exact UInt64.toNat_inj.mp h

theorem lane_toList {n : Nat} (v : Vector UInt64 n) (i : Nat) (h : i < n) :
    lane v.toList i = v[i] := by simp [lane, List.getD_eq_getElem?_getD, h]

theorem thetaCol_eq (st : Vector UInt64 25) (x : Nat) (hx : x < 5) :
    st[x] ^^^ st[x + 5] ^^^ st[x + 10] ^^^ st[x + 15] ^^^ st[x + 20] = thetaCol st.toList x := by
  rw [thetaCol, lane_toList st x (by omega), lane_toList st (x + 5) (by omega),
    lane_toList st (x + 10) (by omega), lane_toList st (x + 15) (by omega),
    lane_toList st (x + 20) (by omega)]

theorem thetaD_eq (c : Vector UInt64 5) (x : Nat) :
    c[(x + 4) % 5] ^^^ rotl64Spec c[(x + 1) % 5] 1 = thetaD c.toList x := by
  rw [thetaD, lane_toList c ((x + 4) % 5) (Nat.mod_lt _ (by decide)),
    lane_toList c ((x + 1) % 5) (Nat.mod_lt _ (by decide))]

/-- Reading lane `j + 5 * y` after XORing `d` into column `x` of a 25-lane state updates
column `x` and preserves all other lanes. -/
private theorem vector_xor_col (v : Vector UInt64 25) (x : Nat) (d : UInt64) (hx : x < 5) :
    ∀ y j (hy : y < 5) (hj : j < 5),
      (((((v.set x (v[x] ^^^ d) (by omega)).set (x + 5) (v[x + 5] ^^^ d) (by omega)).set (x + 10)
                    (v[x + 10] ^^^ d) (by omega)).set
                (x + 15) (v[x + 15] ^^^ d) (by omega)).set
            (x + 20) (v[x + 20] ^^^ d) (by omega))[j + 5 * y]'(by omega) =
        if j = x then v[j + 5 * y]'(by omega) ^^^ d else v[j + 5 * y]'(by omega) := by
  intro y j hy hj
  simp only [Vector.getElem_set]
  by_cases hjx : j = x
  · subst j
    rcases (show y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 by omega) with rfl | rfl | rfl | rfl |
        rfl <;>
      simp
  · simp [hjx, show x + 20 ≠ j + 5 * y by omega, show x + 15 ≠ j + 5 * y by omega,
      show x + 10 ≠ j + 5 * y by omega, show x + 5 ≠ j + 5 * y by omega,
      show x ≠ j + 5 * y by omega]

/-- Reading lane `i` after applying Keccak `chi` to row `y` of a 25-lane state updates row `y`
and preserves all other lanes. -/
private theorem vector_chi_row (v : Vector UInt64 25) (y : Nat) (hy : y < 5) :
    ∀ i (hi : i < 25),
      let r := y * 5
      let b0 := v[r]'(by omega)
      let b1 := v[r + 1]'(by omega)
      let b2 := v[r + 2]'(by omega)
      let b3 := v[r + 3]'(by omega)
      let b4 := v[r + 4]'(by omega)
      (((((v.set r (b0 ^^^ (~~~b1 &&& b2)) (by omega)).set (r + 1) (b1 ^^^ (~~~b2 &&& b3))
                        (by omega)).set
                    (r + 2) (b2 ^^^ (~~~b3 &&& b4)) (by omega)).set
                (r + 3) (b3 ^^^ (~~~b4 &&& b0)) (by omega)).set
            (r + 4) (b4 ^^^ (~~~b0 &&& b1)) (by omega))[i]'hi =
        if i / 5 = y then
          match i % 5 with
          | 0 => b0 ^^^ (~~~b1 &&& b2)
          | 1 => b1 ^^^ (~~~b2 &&& b3)
          | 2 => b2 ^^^ (~~~b3 &&& b4)
          | 3 => b3 ^^^ (~~~b4 &&& b0)
          | _ => b4 ^^^ (~~~b0 &&& b1)
        else v[i]'hi := by
  intro i hi
  dsimp only
  simp only [Vector.getElem_set]
  by_cases hrow : i / 5 = y
  · have hmod : i % 5 = 0 ∨ i % 5 = 1 ∨ i % 5 = 2 ∨ i % 5 = 3 ∨ i % 5 = 4 := by omega
    rcases hmod with hm | hm | hm | hm | hm
    · simp [hrow, hm, show y * 5 = i by omega]
    · simp [hrow, hm, show y * 5 + 4 ≠ i by omega, show y * 5 + 3 ≠ i by omega,
        show y * 5 + 2 ≠ i by omega, show y * 5 + 1 = i by omega]
    · simp [hrow, hm, show y * 5 + 4 ≠ i by omega, show y * 5 + 3 ≠ i by omega,
        show y * 5 + 2 = i by omega]
    · simp [hrow, hm, show y * 5 + 4 ≠ i by omega, show y * 5 + 3 = i by omega]
    · simp [hrow, hm, show y * 5 + 4 = i by omega]
  · simp [hrow, show y * 5 + 4 ≠ i by omega, show y * 5 + 3 ≠ i by omega,
      show y * 5 + 2 ≠ i by omega, show y * 5 + 1 ≠ i by omega, show y * 5 ≠ i by omega]

/-- Column-wise `theta` update invariant through column `k`. -/
private abbrev ThetaXInv (st st' : Vector UInt64 25) (c : Vector UInt64 5) (k : Nat) : Prop :=
  ∀ y j,
    y < 5 →
      j < 5 →
      lane st'.toList (j + 5 * y) =
        if j < k then lane st.toList (j + 5 * y) ^^^ thetaD c.toList j
        else lane st.toList (j + 5 * y)

/-- Sequential column XOR update matching the five lane assignments of `keccakTheta`. -/
private def thetaXorCol (v : Vector UInt64 25) (x : Nat) (d : UInt64) (hx : x < 5) :
    Vector UInt64 25 :=
  let v1 := v.set x (v[x] ^^^ d) (by omega)
  let v2 := v1.set (x + 5) (v1[x + 5] ^^^ d) (by omega)
  let v3 := v2.set (x + 10) (v2[x + 10] ^^^ d) (by omega)
  let v4 := v3.set (x + 15) (v3[x + 15] ^^^ d) (by omega)
  v4.set (x + 20) (v4[x + 20] ^^^ d) (by omega)

private theorem thetaD_of_rotl64 {c : Vector UInt64 5} {x : Nat} {r : UInt64}
    (hr : rotl64.Post (c[(x + 1) % 5]) 1 r) : c[(x + 4) % 5] ^^^ r = thetaD c.toList x := by
  have h := eq_of_rotl64_post hr
  simp only [UInt64.reduceToNat] at h
  rw [h, thetaD_eq]

private theorem keccakTheta_step_x {st st' : Vector UInt64 25} {c : Vector UInt64 5} {x : Nat}
    (hx : x < 5) (hinv : ThetaXInv st st' c x) :
    ThetaXInv st (thetaXorCol st' x (thetaD c.toList x) hx) c (x + 1) := by
  intro y j hy hj
  rw [lane_toList _ (j + 5 * y) (by omega)]
  dsimp only [thetaXorCol]
  simp only [Vector.getElem_set_ne _ _ (by omega : x ≠ x + 5),
    Vector.getElem_set_ne _ _ (by omega : x ≠ x + 10),
    Vector.getElem_set_ne _ _ (by omega : x + 5 ≠ x + 10),
    Vector.getElem_set_ne _ _ (by omega : x ≠ x + 15),
    Vector.getElem_set_ne _ _ (by omega : x + 5 ≠ x + 15),
    Vector.getElem_set_ne _ _ (by omega : x + 10 ≠ x + 15),
    Vector.getElem_set_ne _ _ (by omega : x ≠ x + 20),
    Vector.getElem_set_ne _ _ (by omega : x + 5 ≠ x + 20),
    Vector.getElem_set_ne _ _ (by omega : x + 10 ≠ x + 20),
    Vector.getElem_set_ne _ _ (by omega : x + 15 ≠ x + 20)]
  rw [vector_xor_col st' x (thetaD c.toList x) hx y j hy hj]
  by_cases hjp : j = x
  · have hrhs : j < x + 1 := by omega
    rw [ite_eq_left hrhs, ite_eq_left hjp]
    subst hjp
    have hprev := hinv y j hy hj
    rw [ite_eq_right (Nat.lt_irrefl _), lane_toList _ _ (by omega)] at hprev
    rw [hprev]
  · rw [ite_eq_right hjp]
    have hprev := hinv y j hy hj
    rw [lane_toList _ _ (by omega)] at hprev
    simpa [show j < x + 1 ↔ j < x by omega] using hprev

private theorem keccakTheta_exit {st st' : Vector UInt64 25} {c' : Vector UInt64 5}
    (hc : ∀ j, j < 5 → lane c'.toList j = if j < 5 then thetaCol st.toList j else 0)
    (hx : ThetaXInv st st' c' 5) : st'.toList = thetaSpec st.toList := by
  have hcx : c'.toList = (List.range 5).map (thetaCol st.toList) := by
    apply List.ext_getElem (by simp)
    intro j hj _
    simp only [Vector.length_toList] at hj
    simpa [lane, List.getD_eq_getElem?_getD, hj] using hc j hj
  apply List.ext_getElem (by simp [thetaSpec])
  intro i hi _
  simp only [Vector.length_toList] at hi
  have hstep := hx (i / 5) (i % 5) (by omega) (by omega)
  simp only [show i % 5 < 5 by omega, ↓reduceIte, show i % 5 + 5 * (i / 5) = i by omega] at hstep
  rw [lane_toList _ i hi] at hstep
  simp [thetaSpec, ← hcx, hstep, lane, List.getD_eq_getElem?_getD, show i % 5 < 5 by omega]

set_option mp.autoProve false in
-- FIPS 202 `theta` step on `st`.
mp def keccakTheta (st : &mut Arr (Labeled ℓ UInt64) 25) ensures st'.toList = thetaSpec st.toList :
  Unit := do
  let mut c : Arr (Labeled ℓ UInt64) 5 := .replicate _ 0
  for k in 0...<5
      invariant pref _ =>
      ∀ j, j < 5 → lane c'.toList j = if j < pref.length then thetaCol st.toList j else 0 do
    c[k] := st[k] ^^^ st[k + 5] ^^^ st[k + 10] ^^^ st[k + 15] ^^^ st[k + 20]
  for x in 0...<5
      invariant pref _ =>
      ∀ y j,
        y < 5 →
          j < 5 →
          lane st'.toList (j + 5 * y) =
            if j < pref.length then lane st.toList (j + 5 * y) ^^^ thetaD c.toList j
            else lane st.toList (j + 5 * y) do
    let d := c[(x + 4) % 5] ^^^ rotl64 c[(x + 1) % 5] 1
    st[x] := st[x] ^^^ d
    st[x + 5] := st[x + 5] ^^^ d
    st[x + 10] := st[x + 10] ^^^ d
    st[x + 15] := st[x + 15] ^^^ d
    st[x + 20] := st[x + 20] ^^^ d

mp prove keccakTheta by
  mp_vcgen
  mp_case obligation =>
    try have := Range.split_usize ‹_ = _ ++ _ :: _›
    simp_all [Scalar.toNat_usize, Scalar.bound_usize, sizeMax]
    try omega
  mp_case pre =>
    have := Range.split_usize hsplit
    simp_all [rotl64.Pre, Scalar.toNat_usize]
    try omega
  mp_case
    loop_entry.k =>
    have h : ∀ (j : Nat), j < 5 → lane ([0, 0, 0, 0, 0] : List UInt64) j = 0 := by decide
    exact h _ ‹_›
  mp_case loop_step.k =>
    obtain ⟨rfl, -⟩ := Range.split_usize hsplit
    intro j hj
    simp only [List.length_append, List.length_singleton]
    rw [lane_toList _ j hj, Vector.getElem_set]
    by_cases hjp : j = pref.length
    · subst hjp
      rw [if_pos rfl, if_pos (Nat.lt_succ_self _), thetaCol_eq st _ hj]
    · rw [if_neg (Ne.symm hjp)]
      have hp := ‹∀ j, j < 5 → _› j hj
      rw [lane_toList _ j hj] at hp
      simpa [show j < pref.length + 1 ↔ j < pref.length by omega] using hp
  mp_case loop_entry.x => simp
  mp_case loop_step.x =>
    obtain ⟨rfl, -⟩ := Range.split_usize hsplit
    have hdd := thetaD_of_rotl64 ‹rotl64.Post _ 1 _›
    simp only [List.length_append, List.length_singleton]
    rw [hdd]
    exact keccakTheta_step_x (by omega) ‹∀ y j, y < 5 → j < 5 → _›
  mp_case loop_exit.x =>
    exact
      keccakTheta_exit (by simpa [length_range_usize] using ‹∀ j, j < 5 → _›)
        (by simpa [length_range_usize] using ‹∀ y j, y < 5 → j < 5 → _›)

/-- Loop invariant for the first loop of `keccakRhoPi` filling `b`. -/
private abbrev RhoPiFillInv (st b : Vector UInt64 25) (k : Nat) : Prop :=
  ∀ j,
    j < 25 →
      lane b.toList j =
        if j < k then rotl64Spec (lane st.toList (piSrcList.getD j 0)) (piRotList.getD j 0) else 0

private theorem keccakRhoPi_step_i {st b' : Vector UInt64 25} {i : Nat} {v : UInt64} (hi : i < 25)
    (hrot : rotl64.Post (st[piSrcTab[i].toNat]'(piSrcTab_lt i hi)) piRotTab[i].toUInt64 v)
    (hinv : RhoPiFillInv st b' i) : RhoPiFillInv st (b'.set i v hi) (i + 1) := by
  have hs : piSrcTab[i].toNat = piSrcList.getD i 0 := by
    rw [piSrcTab.get i hi]
    exact piSrc_val i hi
  have hr : piRotTab[i].toUInt64.toNat = piRotList.getD i 0 := by
    rw [UInt8.toNat_toUInt64, piRotTab.get i hi]
    exact piRot_val i hi
  intro j hj
  rw [lane_toList _ j hj, Vector.getElem_set]
  by_cases hjp : j = i
  · subst hjp
    rw [ite_eq_left rfl, ite_eq_left (Nat.lt_succ_self _), eq_of_rotl64_post hrot, hr, ←
      lane_toList st _ (piSrcTab_lt j hj), hs]
  · rw [ite_eq_right (Ne.symm hjp)]
    have hp := hinv j hj
    rw [lane_toList _ j hj] at hp
    simpa [show j < i + 1 ↔ j < i by omega] using hp

private theorem keccakRhoPi_step_k {st st' b : Vector UInt64 25} {k : Nat} (hk : k < 25)
    (hinv : ∀ j, j < 25 → lane st'.toList j = if j < k then lane b.toList j else lane st.toList j) :
    ∀ j,
      j < 25 →
        lane (st'.set k (b[k]'hk) hk).toList j =
          if j < k + 1 then lane b.toList j else lane st.toList j := by
  intro j hj
  rw [lane_toList _ j hj, Vector.getElem_set]
  by_cases hjp : j = k
  · subst hjp
    rw [ite_eq_left rfl, ite_eq_left (Nat.lt_succ_self _), lane_toList _ _ hj]
  · rw [ite_eq_right (Ne.symm hjp)]
    have hp := hinv j hj
    rw [lane_toList _ j hj] at hp
    simpa [show j < k + 1 ↔ j < k by omega] using hp

private theorem keccakRhoPi_exit {st st' b' : Vector UInt64 25} (hb : RhoPiFillInv st b' 25)
    (hst :
      ∀ j, j < 25 → lane st'.toList j = if j < 25 then lane b'.toList j else lane st.toList j) :
    st'.toList = rhoPiSpec st.toList := by
  apply List.ext_getElem (by simp [rhoPiSpec])
  intro i hi _
  simp only [Vector.length_toList] at hi
  have h1 := hst i hi
  have h2 := hb i hi
  simp only [hi, ↓reduceIte] at h1 h2
  rw [lane_toList _ i hi, lane_toList b' i hi] at h1
  rw [lane_toList _ i hi] at h2
  rw [Vector.getElem_toList, h1, h2]
  simp [rhoPiSpec]

set_option mp.autoProve false in
-- Combined FIPS 202 `rho` and `pi` steps on `st`.
mp def keccakRhoPi (st : &mut Arr (Labeled ℓ UInt64) 25) ensures st'.toList = rhoPiSpec st.toList :
  Unit := do
  let piSrc := piSrcTab.make ()
  let piRot := piRotTab.make ()
  let mut b : Arr (Labeled ℓ UInt64) 25 := .replicate _ 0
  for i in 0...<25
      invariant pref _ =>
      ∀ j,
        j < 25 →
          lane b'.toList j =
            if j < pref.length then
              rotl64Spec (lane st.toList (piSrcList.getD j 0)) (piRotList.getD j 0)
            else 0 do
    let s := piSrc[i].toUsize
    let r := piRot[i].toUInt64
    b[i] := rotl64 st[s] r
  for k in 0...<25
      invariant pref _ =>
      ∀ j,
        j < 25 →
          lane st'.toList j = if j < pref.length then lane b.toList j else lane st.toList j do
    st[k] := b[k]

mp prove keccakRhoPi by
  mp_vcgen
  all_goals (try simp only [piSrcTab.make.Post, piRotTab.make.Post] at *)
  all_goals (try subst_vars)
  mp_case obligation =>
    exfalso
    try have := Range.split_usize ‹_ = _ ++ _ :: _›
    try
      simp only [rotl64.Pre, Scalar.toNat_usize, Scalar.toNat_u64, Scalar.bound_usize, sizeMax,
        UInt8.toNat_toUInt64] at *
    first
    | exact absurd (piSrcTab_lt _ (by omega)) ‹¬_›
    | exact absurd (piRotTab_lt _ (by omega)) ‹¬_›
    | omega
  mp_case pre =>
    try have := Range.split_usize ‹_ = _ ++ _ :: _›
    first
    | ( simp only [piSrcTab.make.Pre]
        try trivial)
    | ( simp only [piRotTab.make.Pre]
        try trivial)
    | ( simp only [rotl64.Pre, UInt8.toNat_toUInt64] at *
        exact piRotTab_lt _ (by omega))
  mp_case
    loop_entry.i =>
    have h :
      ∀ (j : Nat),
        j < 25 →
          lane
              ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
                List UInt64)
              j =
            0 := by
      decide
    exact h _ ‹_›
  mp_case loop_step.i =>
    obtain ⟨rfl, -⟩ := Range.split_usize hsplit
    simp only [List.length_append, List.length_singleton]
    exact keccakRhoPi_step_i (by omega) h_rotl64 ‹∀ j, j < 25 → _›
  mp_case loop_entry.k => simp
  mp_case loop_step.k =>
    obtain ⟨rfl, -⟩ := Range.split_usize hsplit
    simp only [List.length_append, List.length_singleton]
    exact keccakRhoPi_step_k (by omega) ‹∀ j, j < 25 → lane _ j = if j < pref.length then _ else _›
  mp_case loop_exit.k =>
    exact
      keccakRhoPi_exit (by simpa [length_range_usize] using ‹∀ j, j < 25 → lane b'.toList j = _›)
        (by
          simpa [length_range_usize] using
            ‹∀ j,
                j < 25 →
                  lane _ j =
                    if j < ({ lo := 0, hi := 25 } : Range usize).toList.length then lane b'.toList j
                    else lane st.toList j›)

theorem chiLane_row (b : List UInt64) (y k : Nat) (hk : k < 5) :
    chiLane b (y * 5 + k) =
      lane b (y * 5 + k) ^^^
        (~~~lane b (y * 5 + (k + 1) % 5) &&& lane b (y * 5 + (k + 2) % 5)) := by
  simp [chiLane, show (y * 5 + k) / 5 = y by omega, show (y * 5 + k) % 5 = k by omega]

/-- Row-wise `chi` update invariant through row `k`. -/
private abbrev ChiRowInv (st st' : Vector UInt64 25) (k : Nat) : Prop :=
  ∀ i, i < 25 → lane st'.toList i = if i / 5 < k then chiLane st.toList i else lane st.toList i

/-- Sequential row update matching the five lane assignments of `keccakChiIota`. -/
private def chiApplyRow (v : Vector UInt64 25) (y : Nat) (hy : y < 5) : Vector UInt64 25 :=
  let r := y * 5
  let b0 := v[r]'(by omega)
  let b1 := v[r + 1]'(by omega)
  let b2 := v[r + 2]'(by omega)
  let b3 := v[r + 3]'(by omega)
  let b4 := v[r + 4]'(by omega)
  let v1 := v.set r (b0 ^^^ (~~~b1 &&& b2)) (by omega)
  let v2 := v1.set (r + 1) (b1 ^^^ (~~~b2 &&& b3)) (by omega)
  let v3 := v2.set (r + 2) (b2 ^^^ (~~~b3 &&& b4)) (by omega)
  let v4 := v3.set (r + 3) (b3 ^^^ (~~~b4 &&& b0)) (by omega)
  v4.set (r + 4) (b4 ^^^ (~~~b0 &&& b1)) (by omega)

private theorem keccakChiIota_step_y {st st' : Vector UInt64 25} {y : Nat} (hy : y < 5)
    (hinv : ChiRowInv st st' y) : ChiRowInv st (chiApplyRow st' y hy) (y + 1) := by
  intro i hi
  rw [lane_toList _ i hi]
  dsimp only [chiApplyRow]
  rw [vector_chi_row st' y hy i hi]
  by_cases hrow : i / 5 = y
  · have hk : i % 5 < 5 := Nat.mod_lt _ (by decide)
    have hb : ∀ k (hk' : k < 5), st'[y * 5 + k] = lane st.toList (y * 5 + k) := by
      intro k hk'
      have hp := hinv (y * 5 + k) (by omega)
      simp only [show (y * 5 + k) / 5 = y by omega, Nat.lt_irrefl, ↓reduceIte] at hp
      rwa [lane_toList _ _ (by omega)] at hp
    have h0 := hb 0 (by decide)
    simp only [Nat.add_zero] at h0
    have h1 := hb 1 (by decide)
    have h2 := hb 2 (by decide)
    have h3 := hb 3 (by decide)
    have h4 := hb 4 (by decide)
    have hchi := chiLane_row st.toList y (i % 5) hk
    rw [show y * 5 + i % 5 = i by omega] at hchi
    have hrhs : i / 5 < y + 1 := by omega
    rw [ite_eq_left hrow, ite_eq_left hrhs, hchi]
    rcases (show i % 5 = 0 ∨ i % 5 = 1 ∨ i % 5 = 2 ∨ i % 5 = 3 ∨ i % 5 = 4 by omega) with _ | _ |
      _ | _ | _
    · have hi' : i = y * 5 := by omega
      simp [hi', h0, h1, h2]
    · have hi' : i = y * 5 + 1 := by omega
      simp [hi', h1, h2, h3]
    · have hi' : i = y * 5 + 2 := by omega
      simp [hi', h2, h3, h4]
    · have hi' : i = y * 5 + 3 := by omega
      simp [hi', h3, h4, h0]
    · have hi' : i = y * 5 + 4 := by omega
      simp [hi', h4, h0, h1]
  · rw [ite_eq_right hrow]
    have hp := hinv i hi
    rw [lane_toList _ i hi] at hp
    simpa [show i / 5 < y + 1 ↔ i / 5 < y by omega] using hp

set_option mp.autoProve false in
-- Combined FIPS 202 `chi` and `iota` steps on `st` for round constant `rc`.
mp def keccakChiIota (st : &mut Arr (Labeled ℓ UInt64) 25) (rc : UInt64) ensures
  st'.toList = chiIotaSpec (UInt64.ofNat rc) st.toList : Unit := do
  for y in 0...<5
      invariant pref _ =>
      ∀ i,
        i < 25 →
          lane st'.toList i =
            if i / 5 < pref.length then chiLane st.toList i else lane st.toList i do
    let row := y * 5
    let b0 := st[row]
    let b1 := st[row + 1]
    let b2 := st[row + 2]
    let b3 := st[row + 3]
    let b4 := st[row + 4]
    st[row] := b0 ^^^ (~~~b1 &&& b2)
    st[row + 1] := b1 ^^^ (~~~b2 &&& b3)
    st[row + 2] := b2 ^^^ (~~~b3 &&& b4)
    st[row + 3] := b3 ^^^ (~~~b4 &&& b0)
    st[row + 4] := b4 ^^^ (~~~b0 &&& b1)
  st[0] := st[0] ^^^ rc

mp prove keccakChiIota by
  mp_vcgen
  mp_case obligation =>
    try have := Range.split_usize ‹_ = _ ++ _ :: _›
    simp_all [Scalar.toNat_usize, Scalar.bound_usize, sizeMax]
    try omega
  mp_case loop_entry.y => simp
  mp_case loop_step.y =>
    obtain ⟨rfl, -⟩ := Range.split_usize hsplit
    simp only [List.length_append, List.length_singleton]
    exact keccakChiIota_step_y (by omega) hinv
  mp_case loop_exit.y =>
    simp only [keccakChiIota.Post, UInt64.ofNat_toNat]
    apply List.ext_getElem (by simp [chiIotaSpec])
    intro i hi _
    simp only [Vector.toList_set, List.length_set, Vector.length_toList] at hi
    simp only [Vector.toList_set, List.getElem_set]
    by_cases hi0 : 0 = i
    · subst hi0
      have h0 := hinv 0 (by decide)
      simp only [length_range_usize, Nat.zero_div, show (0 : Nat) < 5 by decide, ↓reduceIte] at h0
      rw [lane_toList _ 0 (by decide)] at h0
      simp [chiIotaSpec, lane, List.getD_eq_getElem?_getD, h0]
    · have hi' := hinv i hi
      simp only [length_range_usize, show i / 5 < 5 by omega, ↓reduceIte] at hi'
      rw [lane_toList _ i hi] at hi'
      simp [chiIotaSpec, hi0, hi']

set_option mp.autoProve false in
-- One round of Keccak-f[1600] on `st` with round constant `rc`.
mp def keccakRound (st : &mut Arr (Labeled ℓ UInt64) 25) (rc : UInt64) ensures
  st'.toList = keccakRoundSpec st.toList (UInt64.ofNat rc) : Unit := do
  keccakTheta (&mut st)
  keccakRhoPi (&mut st)
  keccakChiIota (&mut st) rc

mp prove keccakRound by
  mp_vcgen
  all_goals (try simp only [keccakTheta.Pre, keccakRhoPi.Pre, keccakChiIota.Pre] at *)
  mp_case
    post =>
    simp only [keccakRound.Post, keccakTheta.Post, keccakRhoPi.Post, keccakChiIota.Post,
      UInt64.ofNat_toNat] at *
    simp_all [keccakRoundSpec]

set_option mp.autoProve false in
-- Full 24-round Keccak-f[1600] permutation on `st`.
public mp def keccakF1600 (st : &mut Arr (Labeled ℓ UInt64) 25) ensures
  st'.toList = keccakF1600Spec st.toList : Unit := do
  let rcs := rcTab.make ()
  for r in 0...<24
      invariant pref _ => st'.toList = keccakRoundsSpec pref.length st.toList do
    keccakRound (&mut st) rcs[r]

mp prove keccakF1600 by
  mp_vcgen
  all_goals (try simp only [rcTab.make.Post] at *)
  all_goals (try subst_vars)
  mp_case obligation =>
    try have := Range.split_usize ‹_ = _ ++ _ :: _›
    simp_all
    try omega
  mp_case pre => simp_all [rcTab.make.Pre, keccakRound.Pre]
  mp_case loop_entry.r => rfl
  mp_case loop_step.r =>
    obtain ⟨rfl, -⟩ := Range.split_usize hsplit
    simp only [keccakRound.Post, UInt64.ofNat_toNat] at *
    rw [rcTab.get _ (by omega)] at ‹_ = keccakRoundSpec _ _›
    simp [keccakRoundsSpec, ‹_ = keccakRoundSpec _ _›, hinv]
  mp_case loop_exit.r =>
    simp only [keccakF1600.Post, length_range_usize] at *
    exact hinv

/-! ## Sponge specification and proof helpers -/

/-- Read 8 bytes in little-endian order from `bs` at offset `off`, zero-padded past the end. -/
@[expose]
public def le64OfBytes (bs : List UInt8) (off : Nat) : UInt64 :=
  let b (k : Nat) := (bs.getD (off + k) 0).toUInt64
  b 0 ||| (b 1 <<< 8) ||| (b 2 <<< 16) ||| (b 3 <<< 24) ||| (b 4 <<< 32) ||| (b 5 <<< 40) |||
    (b 6 <<< 48) |||
    (b 7 <<< 56)

/-- XOR the first `lanes` 64-bit little-endian words starting at `off` in `bs` into `st`. -/
@[expose]
public def xorBlockSpec (st : List UInt64) (bs : List UInt8) (off lanes : Nat) : List UInt64 :=
  (List.range stateWords).map fun i =>
    if i < lanes then lane st i ^^^ le64OfBytes bs (off + i * 8) else lane st i

/-- Absorb `n` full blocks of size `rate` bytes from `msg` starting from state `st`. -/
@[expose]
public def absorbFullSpec (rate : Nat) (msg : List UInt8) : Nat → List UInt64 → List UInt64
  | 0, st => st
  | n + 1, st =>
    keccakF1600Spec (xorBlockSpec (absorbFullSpec rate msg n st) msg (n * rate) (rate / 8))

/-- Append `dom` and `pad10*1` padding to a partial final block `tail` of length below `rate`. -/
@[expose]
public def padTail (tail : List UInt8) (rate : Nat) (dom : UInt8) : List UInt8 :=
  let base := tail ++ List.replicate (rate - tail.length) 0
  let withDom := base.set tail.length dom
  withDom.set (rate - 1) (withDom.getD (rate - 1) 0 ^^^ padFinalBit)

/-- Run the complete FIPS 202 absorb phase on `msg` with rate `rate` and domain byte `dom`. -/
@[expose]
public def absorbSpec (rate : Nat) (dom : UInt8) (msg : List UInt8) : List UInt64 :=
  let blocks := msg.length / rate
  let st := absorbFullSpec rate msg blocks (List.replicate stateWords 0)
  let tail := padTail (msg.drop (blocks * rate)) rate dom
  keccakF1600Spec (xorBlockSpec st tail 0 (rate / 8))

/-- Extract byte `i` in little-endian lane order from state `st`. -/
@[expose]
public def stateByte (st : List UInt64) (i : Nat) : UInt8 :=
  ((lane st (i / 8) >>> UInt64.ofNat ((i % 8) * 8)) &&& 255).toUInt8

/-- Extract `n` bytes from state `st` starting at byte 0. -/
@[expose]
public def stateBytes (st : List UInt64) (n : Nat) : List UInt8 :=
  (List.range n).map (stateByte st)

/-- Squeeze `n` full `rate`-byte blocks from state `st`. -/
@[expose]
public def squeezeStream (rate : Nat) : Nat → List UInt64 → List UInt8
  | 0, _ => []
  | n + 1, st => stateBytes st rate ++ squeezeStream rate n (keccakF1600Spec st)

/-- Squeeze `outLen` bytes from post-absorb state `st` at rate `rate`. -/
@[expose]
public def squeezeBytes (rate outLen : Nat) (st : List UInt64) : List UInt8 :=
  (squeezeStream rate ((outLen + rate - 1) / rate) st).take outLen

/-- Pure FIPS 202 sponge specification. -/
@[expose]
public def spongeSpec (rate outLen : Nat) (dom : UInt8) (msg : List UInt8) : List UInt8 :=
  squeezeBytes rate outLen (absorbSpec rate dom msg)

/-- Pure FIPS 202 SHA3-256 specification. -/
@[expose]
public def sha3_256Spec (msg : List UInt8) : List UInt8 :=
  spongeSpec sha3_256Rate sha3_256Len sha3Domain msg

/-- Pure FIPS 202 SHA3-512 specification. -/
@[expose]
public def sha3_512Spec (msg : List UInt8) : List UInt8 :=
  spongeSpec sha3_512Rate sha3_512Len sha3Domain msg

/-- Pure FIPS 202 SHAKE128 specification. -/
@[expose]
public def shake128Spec (msg : List UInt8) (outLen : Nat) : List UInt8 :=
  spongeSpec shake128Rate outLen shakeDomain msg

/-- Pure FIPS 202 SHAKE256 specification. -/
@[expose]
public def shake256Spec (msg : List UInt8) (outLen : Nat) : List UInt8 :=
  spongeSpec shake256Rate outLen shakeDomain msg

theorem length_stateBytes (st : List UInt64) (n : Nat) : (stateBytes st n).length = n := by
  simp [stateBytes]

theorem length_squeezeStream (rate n : Nat) (st : List UInt64) :
    (squeezeStream rate n st).length = n * rate := by
  induction n generalizing st with
  | zero => simp [squeezeStream]
  | succ n ih => simp [squeezeStream, length_stateBytes, ih, Nat.succ_mul, Nat.add_comm]

theorem repeat_succ_apply {α : Type} (f : α → α) (n : Nat) (x : α) :
    Nat.repeat f n (f x) = Nat.repeat f (n + 1) x := by
  induction n with
  | zero => rfl
  | succ n ih => simp [Nat.repeat, ih]

theorem apply_repeat_succ {α : Type} (f : α → α) (n : Nat) (x : α) :
    f (Nat.repeat f n x) = Nat.repeat f (n + 1) x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [← repeat_succ_apply]
    exact Eq.trans (ih (f x)) (repeat_succ_apply f (n + 1) x)

theorem squeezeStream_succ (rate n : Nat) (st : List UInt64) :
    squeezeStream rate (n + 1) st =
      squeezeStream rate n st ++ stateBytes (Nat.repeat keccakF1600Spec n st) rate := by
  induction n generalizing st with
  | zero => simp [squeezeStream, Nat.repeat]
  | succ n
    ih =>
    rw [squeezeStream, ih (keccakF1600Spec st), repeat_succ_apply, ← List.append_assoc]
    rfl

theorem stateBytes_take (st : List UInt64) {n m : Nat} (h : m ≤ n) :
    (stateBytes st n).take m = stateBytes st m := by
  have hlen : ((stateBytes st n).take m).length = (stateBytes st m).length := by
    simp [stateBytes]
    omega
  apply List.ext_getElem hlen
  intro i hi _
  simp only [stateBytes, List.length_take, List.length_map, List.length_range,
    Nat.min_eq_left h] at hi
  simp [stateBytes]

theorem squeezeBytes_of_blocks_rem {rate outLen blocks rem : Nat} (hr : 0 < rate)
    (hrem : rem < rate) (heq : outLen = blocks * rate + rem) (st : List UInt64) :
    squeezeBytes rate outLen st =
      squeezeStream rate blocks st ++
        (if 0 < rem then stateBytes (Nat.repeat keccakF1600Spec blocks st) rem else []) := by
  subst heq
  by_cases h0 : rem = 0
  · subst h0
    have hq : (blocks * rate + rate - 1) / rate = blocks := by
      rw [show blocks * rate + rate - 1 = blocks * rate + (rate - 1) by omega,
        Nat.add_comm (blocks * rate), Nat.add_mul_div_right _ _ hr, Nat.div_eq_of_lt (by omega)]
      simp
    simp [squeezeBytes, hq,
      List.take_of_length_le (Nat.le_of_eq (length_squeezeStream rate blocks st))]
  · have hpos : 0 < rem := Nat.pos_of_ne_zero h0
    have hq : (blocks * rate + rem + rate - 1) / rate = blocks + 1 := by
      rw [show blocks * rate + rem + rate - 1 = blocks * rate + (rate + rem - 1) by omega,
        Nat.add_comm (blocks * rate), Nat.add_mul_div_right _ _ hr]
      have h1 : 1 ≤ (rate + rem - 1) / rate := Nat.div_pos (by omega) hr
      have h2 : (rate + rem - 1) / rate < 2 := Nat.div_lt_of_lt_mul (by omega)
      omega
    have hlen_le : (squeezeStream rate blocks st).length ≤ blocks * rate + rem := by
      rw [length_squeezeStream]
      omega
    simp only [squeezeBytes, hq, hpos, ↓reduceIte, squeezeStream_succ]
    rw [List.take_append, List.take_of_length_le hlen_le, length_squeezeStream,
      show blocks * rate + rem - blocks * rate = rem by omega,
      stateBytes_take _ (Nat.le_of_lt hrem)]

theorem set_take_mid_drop {α : Type} (l mid : List α) (a : Nat) (b : α)
    (h : a + mid.length < l.length) :
    (l.take a ++ mid ++ l.drop (a + mid.length)).set (a + mid.length) b =
      l.take a ++ (mid ++ [b]) ++ l.drop (a + (mid.length + 1)) := by
  have ha : (l.take a).length = a := by
    simp
    omega
  have hlen : (l.take a ++ mid).length = a + mid.length := by simp [ha]
  rw [List.set_append_right _ _ (by omega), hlen, Nat.sub_self, List.drop_eq_getElem_cons h,
    List.set_cons_zero]
  simp [Nat.add_assoc, List.append_assoc]

theorem stateBytes_succ (st : List UInt64) (n : Nat) :
    stateBytes st (n + 1) = stateBytes st n ++ [stateByte st n] := by
  simp [stateBytes, List.range_succ]

theorem le64OfBytes_eq (bs : List UInt8) (off : Nat) (h : off + 8 ≤ bs.length) :
    bs[off].toUInt64 ||| (bs[off + 1].toUInt64 <<< 8) ||| (bs[off + 2].toUInt64 <<< 16) |||
        (bs[off + 3].toUInt64 <<< 24) |||
        (bs[off + 4].toUInt64 <<< 32) |||
        (bs[off + 5].toUInt64 <<< 40) |||
        (bs[off + 6].toUInt64 <<< 48) |||
        (bs[off + 7].toUInt64 <<< 56) =
      le64OfBytes bs off := by
  simp only [le64OfBytes, List.getD_eq_getElem?_getD]
  simp [show off < bs.length by omega, show off + 1 < bs.length by omega,
    show off + 2 < bs.length by omega, show off + 3 < bs.length by omega,
    show off + 4 < bs.length by omega, show off + 5 < bs.length by omega,
    show off + 6 < bs.length by omega, show off + 7 < bs.length by omega]

theorem mul_eight_word_le (off w lanes len : Nat) (hw : w < lanes) (hle : off + lanes * 8 ≤ len) :
    off + w * 8 + 8 ≤ len := by
  have h := Nat.mul_le_mul_right 8 hw
  rw [Nat.succ_mul] at h
  omega

theorem block_end_le (b len rate : Nat) (_hr : 0 < rate) (hb : b < len / rate) :
    b * rate + rate ≤ len := by
  have h1 := Nat.mul_le_mul_right rate hb
  have h2 := Nat.div_mul_le_self len rate
  rw [Nat.succ_mul] at h1
  omega

theorem blocks_le_max {len rate : Nat} (hr : sha3_512Rate ≤ rate) (hlen : len ≤ 65536) :
    len / rate ≤ maxMsgBlocks :=
  Nat.le_trans (Nat.div_le_div_left hr (by decide))
    (Nat.le_trans (Nat.div_le_div_right hlen) (by decide))

theorem getD_toList {α : Type} {n : Nat} (v : Vector α n) (i : Nat) (h : i < n) (d : α) :
    v.toList.getD i d = v[i] := by simp [List.getD_eq_getElem?_getD, h]

theorem div_mul_le_and_rem_lt (len rate : Nat) (hr : 0 < rate) :
    (len / rate) * rate ≤ len ∧ len - (len / rate) * rate < rate := by
  have h1 := Nat.div_mul_le_self len rate
  have h2 : len = rate * (len / rate) + len % rate := (Nat.div_add_mod len rate).symm
  have h3 := Nat.mod_lt len hr
  rw [Nat.mul_comm] at h2
  omega

private theorem u8_xor_shift64 (a b : UInt8) (s : UInt64) :
    ((a ^^^ b).toUInt64 <<< s) = (a.toUInt64 <<< s) ^^^ (b.toUInt64 <<< s) := by
  apply UInt64.toBitVec_inj.mp
  ext i hi
  simp only [UInt64.toBitVec_shiftLeft, UInt64.toBitVec_xor, UInt8.toUInt64_xor]
  by_cases h : i < s.toNat % 64 <;> simp [h]

private theorem u8_zero_shift64 (s : UInt64) : ((0 : UInt8).toUInt64 <<< s) = 0 := by
  apply UInt64.toNat_inj.mp
  simp

private theorem le64_or_eq_xor (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    (b0.toUInt64 ||| (b1.toUInt64 <<< 8) ||| (b2.toUInt64 <<< 16) ||| (b3.toUInt64 <<< 24) |||
        (b4.toUInt64 <<< 32) |||
        (b5.toUInt64 <<< 40) |||
        (b6.toUInt64 <<< 48) |||
        (b7.toUInt64 <<< 56)) =
      (b0.toUInt64 ^^^ (b1.toUInt64 <<< 8) ^^^ (b2.toUInt64 <<< 16) ^^^ (b3.toUInt64 <<< 24) ^^^
        (b4.toUInt64 <<< 32) ^^^
        (b5.toUInt64 <<< 40) ^^^
        (b6.toUInt64 <<< 48) ^^^
        (b7.toUInt64 <<< 56)) := by
  apply UInt64.toBitVec_inj.mp
  ext i hi
  simp only [UInt64.toBitVec_or, UInt64.toBitVec_xor]
  have hd_t : ∀ {p : Prop} [Decidable p], p → decide p = true := @decide_eq_true
  have hd_f : ∀ {p : Prop} [Decidable p], ¬p → decide p = false := @decide_eq_false
  have hcases :
    i < 8 ∨
      (8 ≤ i ∧ i < 16) ∨
      (16 ≤ i ∧ i < 24) ∨
      (24 ≤ i ∧ i < 32) ∨ (32 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 48) ∨ (48 ≤ i ∧ i < 56) ∨ 56 ≤ i := by
    omega
  rcases hcases with h | h | h | h | h | h | h | h
  · simp (discharger := omega) [hd_t]
  · simp (discharger := omega) [hd_t, hd_f]
  · simp (discharger := omega) [hd_t, hd_f]
  · simp (discharger := omega) [hd_t, hd_f]
  · simp (discharger := omega) [hd_t, hd_f]
  · simp (discharger := omega) [hd_t, hd_f]
  · simp (discharger := omega) [hd_t, hd_f]
  · simp (discharger := omega) [hd_f]

private theorem getD_eq_getElem {α : Type} (l : List α) (i : Nat) (d : α) (h : i < l.length) :
    l.getD i d = l[i]'h := by simp [List.getD_eq_getElem?_getD, h]

/-- XOR a single byte `b` into lane `idx / 8` of `st` at byte offset `idx % 8`. -/
@[expose]
public def xorLaneByte (st : List UInt64) (idx : Nat) (b : UInt8) : List UInt64 :=
  st.set (idx / 8) (st.getD (idx / 8) 0 ^^^ (b.toUInt64 <<< UInt64.ofNat ((idx % 8) * 8)))

def absorbTailBytes (st : List UInt64) (bytes : List UInt8) (start n : Nat) : List UInt64 :=
  match n with
  | 0 => st
  | k + 1 => xorLaneByte (absorbTailBytes st bytes start k) k (bytes.getD (start + k) 0)

def xorBytesPrefix (w : UInt64) (f : Nat → UInt8) (base : Nat) : Nat → UInt64
  | 0 => w
  | k + 1 => xorBytesPrefix w f base k ^^^ ((f (base + k)).toUInt64 <<< UInt64.ofNat (k * 8))

theorem length_xorLaneByte (st : List UInt64) (idx : Nat) (b : UInt8) :
    (xorLaneByte st idx b).length = st.length := by simp [xorLaneByte]

theorem length_absorbTailBytes (st : List UInt64) (bytes : List UInt8) (start n : Nat) :
    (absorbTailBytes st bytes start n).length = st.length := by
  induction n with
  | zero => rfl
  | succ k ih => simp [absorbTailBytes, length_xorLaneByte, ih]

private theorem xorBytesPrefix_zero_pad {w : UInt64} {f : Nat → UInt8} (base m n : Nat)
    (hmn : m ≤ n) (hz : ∀ k, m ≤ k → k < n → f (base + k) = 0) :
    xorBytesPrefix w f base n = xorBytesPrefix w f base m := by
  induction n with
  | zero => simp [Nat.le_zero.mp hmn]
  | succ k ih =>
    by_cases hmk : m ≤ k
    · have hzk : f (base + k) = 0 := hz k hmk (Nat.lt_succ_self k)
      have hsub : ∀ j, m ≤ j → j < k → f (base + j) = 0 := fun j h1 h2 => hz j h1 (by omega)
      simp [xorBytesPrefix, hzk, UInt64.xor_zero, ih hmk hsub]
    · have heq : m = k + 1 := by omega
      subst heq
      rfl

private theorem xorBytesPrefix_congr {w : UInt64} {f g : Nat → UInt8} (base n : Nat)
    (h : ∀ k, k < n → f (base + k) = g (base + k)) :
    xorBytesPrefix w f base n = xorBytesPrefix w g base n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [xorBytesPrefix, ih (fun j hj => h j (by omega)), h k (Nat.lt_succ_self k)]

private theorem xorBytesPrefix_xor_slot {w : UInt64} {f : Nat → UInt8} (base n r : Nat) (v : UInt8)
    (hr : r < n) :
    xorBytesPrefix w f base n ^^^ (v.toUInt64 <<< UInt64.ofNat (r * 8)) =
      xorBytesPrefix w (fun i => if i = base + r then f i ^^^ v else f i) base n := by
  induction n with
  | zero => omega
  | succ k ih =>
    simp only [xorBytesPrefix]
    by_cases hrk : r = k
    · subst hrk
      have hsub :=
        @xorBytesPrefix_congr w (fun i => if i = base + r then f i ^^^ v else f i) f base r
          (fun j hj => ite_eq_right_iff.mpr (fun h => False.elim (by omega)))
      rw [hsub, ite_eq_left_iff.mpr (fun h => False.elim (h rfl)), UInt64.xor_assoc, ←
        u8_xor_shift64]
    · have hlt : r < k := by omega
      rw [UInt64.xor_assoc, UInt64.xor_comm ((f (base + k)).toUInt64 <<< _), ← UInt64.xor_assoc,
        ih hlt, ite_eq_right_iff.mpr (fun h => False.elim (by omega))]

/-- Proof-only bundle relating lane `j` of a 25-lane state to `xorBytesPrefix w f (j * 8) 8`. -/
private structure LanePrefixInv (st : List UInt64) (w : UInt64) (f : Nat → UInt8) (j : Nat) :
    Prop where
  /-- State has all 25 Keccak lanes. -/
  hst : st.length = stateWords
  /-- Lane index is within bounds. -/
  hj : j < stateWords
  /-- Lane `j` equals the 8-byte XOR prefix of `f` over base word `w`. -/
  hcur : st.getD j 0 = xorBytesPrefix w f (j * 8) 8

private theorem absorbTailBytes_get {st : List UInt64} {bytes : List UInt8} (start n j : Nat)
    (hst : st.length = stateWords) (hj : j < stateWords) :
    (absorbTailBytes st bytes start n).getD j 0 =
      xorBytesPrefix (st.getD j 0) (fun idx => if idx < n then bytes.getD (start + idx) 0 else 0)
        (j * 8) 8 := by
  induction n with
  | zero =>
    rw [xorBytesPrefix_zero_pad (j * 8) 0 8 (by omega) (fun k _ _ => by simp)]
    rfl
  | succ m
    ih =>
    have hlen : (absorbTailBytes st bytes start m).length = stateWords := by
      simp [length_absorbTailBytes, hst]
    rw [absorbTailBytes, xorLaneByte, getD_eq_getElem _ j 0 (by simp [hlen, hj]), List.getElem_set]
    by_cases hm : m / 8 = j
    · rw [ite_eq_left_iff.mpr (fun h => False.elim (h hm)), hm, ih,
        xorBytesPrefix_xor_slot (j * 8) 8 (m % 8) (bytes.getD (start + m) 0)
          (Nat.mod_lt m (by omega))]
      apply xorBytesPrefix_congr
      intro k hk
      have hm_eq : j * 8 + m % 8 = m := by omega
      by_cases hkmod : k = m % 8
      · simp [hkmod, hm_eq]
      · have hne : j * 8 + k ≠ m := by omega
        simp [hkmod, show j * 8 + k < m + 1 ↔ j * 8 + k < m by omega]
    · rw [ite_eq_right_iff.mpr (fun h => False.elim (hm h)), ← getD_eq_getElem _ j 0 (by omega), ih]
      apply xorBytesPrefix_congr
      intro k hk
      simp [show j * 8 + k < m + 1 ↔ j * 8 + k < m by omega]

private theorem xorLaneByte_get {st : List UInt64} {w : UInt64} {f : Nat → UInt8} (idx j : Nat)
    (v : UInt8) (h : LanePrefixInv st w f j) :
    (xorLaneByte st idx v).getD j 0 =
      xorBytesPrefix w (fun i => if i = idx then f i ^^^ v else f i) (j * 8) 8 := by
  have hst := h.hst
  have hj := h.hj
  have hlen : (xorLaneByte st idx v).length = stateWords := by simp [length_xorLaneByte, hst]
  rw [getD_eq_getElem _ j 0 (by omega)]
  simp only [xorLaneByte, List.getElem_set]
  by_cases hdiv : idx / 8 = j
  · rw [ite_eq_left_iff.mpr (fun h' => False.elim (h' hdiv)), hdiv, h.hcur]
    have hslot := @xorBytesPrefix_xor_slot w f (j * 8) 8 (idx % 8) v (Nat.mod_lt idx (by omega))
    simpa [show j * 8 + idx % 8 = idx by omega] using hslot
  · rw [ite_eq_right_iff.mpr (fun h' => False.elim (hdiv h')), ← getD_eq_getElem st j 0 (by omega),
      h.hcur]
    exact
      xorBytesPrefix_congr (j * 8) 8
        (fun k hk => (ite_eq_right_iff.mpr (fun h' => False.elim (by omega))).symm)

private theorem u64_mod8_mul8 (x : Nat) :
    UInt64.ofNat (x % 8) * 8 = UInt64.ofNat ((x % 8) * 8) := by
  have h :
    x % 8 = 0 ∨
      x % 8 = 1 ∨ x % 8 = 2 ∨ x % 8 = 3 ∨ x % 8 = 4 ∨ x % 8 = 5 ∨ x % 8 = 6 ∨ x % 8 = 7 := by
    omega
  rcases h with h | h | h | h | h | h | h | h <;> rw [h] <;> rfl

private theorem xorBytesPrefix_8 (w : UInt64) (f : Nat → UInt8) (base : Nat) :
    xorBytesPrefix w f base 8 =
      w ^^^
        ((f base).toUInt64 ||| ((f (base + 1)).toUInt64 <<< 8) |||
          ((f (base + 2)).toUInt64 <<< 16) |||
          ((f (base + 3)).toUInt64 <<< 24) |||
          ((f (base + 4)).toUInt64 <<< 32) |||
          ((f (base + 5)).toUInt64 <<< 40) |||
          ((f (base + 6)).toUInt64 <<< 48) |||
          ((f (base + 7)).toUInt64 <<< 56)) := by
  rw [le64_or_eq_xor]
  simp only [xorBytesPrefix, Nat.add_zero, show UInt64.ofNat (0 * 8) = 0 from rfl,
    UInt64.shiftLeft_zero, UInt64.xor_assoc]
  rfl

/-- Proof-only bundle of rate and tail-offset bounds for `absorbTail_eq_xorBlock`. -/
private structure TailRateSpec (rate off msgLen : Nat) : Prop where
  /-- Rate is at least one 8-byte lane. -/
  hr1 : 8 ≤ rate
  /-- Rate does not exceed `maxRate`. -/
  hr2 : rate ≤ maxRate
  /-- Rate is a multiple of 8 bytes. -/
  hr8 : rate % 8 = 0
  /-- Tail offset does not exceed message length. -/
  hoff : off ≤ msgLen
  /-- Remaining tail fits strictly within one rate block. -/
  hrem : msgLen - off < rate

/-- Tail byte before domain separation at index `idx` within a rate block. -/
private def padTailByte (msg : List UInt8) (off idx : Nat) : UInt8 :=
  if idx < msg.length - off then msg.getD (off + idx) 0 else 0

/-- Tail byte after XORing domain byte `dom` at `msg.length - off`. -/
private def padTailDomByte (msg : List UInt8) (off : Nat) (dom : UInt8) (idx : Nat) : UInt8 :=
  if idx = msg.length - off then padTailByte msg off idx ^^^ dom else padTailByte msg off idx

/-- Tail byte after XORing both `dom` and `padFinalBit` at `rate - 1`. -/
private def padTailFullByte (msg : List UInt8) (off rate : Nat) (dom : UInt8) (idx : Nat) : UInt8 :=
  if idx = rate - 1 then padTailDomByte msg off dom idx ^^^ padFinalBit
  else padTailDomByte msg off dom idx

private theorem padTailBase_get {msg : List UInt8} (off rate k : Nat)
    (hspec : TailRateSpec rate off msg.length) (hk : k < rate) :
    (msg.drop off ++ List.replicate (rate - (msg.drop off).length) 0).getD k 0 =
      padTailByte msg off k := by
  have _ := hspec.hoff
  have _ := hspec.hrem
  have hlen : (msg.drop off ++ List.replicate (rate - (msg.drop off).length) 0).length = rate := by
    simp only [List.length_append, List.length_drop, List.length_replicate]
    omega
  rw [getD_eq_getElem _ k 0 (by omega)]
  dsimp only [padTailByte]
  by_cases hkr : k < msg.length - off
  · have hk_drop : k < (msg.drop off).length := by
      simp only [List.length_drop]
      omega
    rw [List.getElem_append_left hk_drop, List.getElem_drop,
      getD_eq_getElem msg (off + k) 0 (by omega), ite_eq_left_iff.mpr (fun h => False.elim (h hkr))]
  · have hk_ge : (msg.drop off).length ≤ k := by
      simp only [List.length_drop]
      omega
    rw [List.getElem_append_right hk_ge, List.getElem_replicate,
      ite_eq_right_iff.mpr (fun h => False.elim (hkr h))]

private theorem padTailDom_get {msg : List UInt8} (off rate k : Nat) (dom : UInt8)
    (hspec : TailRateSpec rate off msg.length) (hk : k < rate) :
    ((msg.drop off ++ List.replicate (rate - (msg.drop off).length) 0).set (msg.drop off).length
            dom).getD
        k 0 =
      padTailDomByte msg off dom k := by
  have _ := hspec.hoff
  have _ := hspec.hrem
  have hbase_len :
    (msg.drop off ++ List.replicate (rate - (msg.drop off).length) 0).length = rate := by
    simp only [List.length_append, List.length_drop, List.length_replicate]
    omega
  have hset1_len :
    ((msg.drop off ++ List.replicate (rate - (msg.drop off).length) 0).set (msg.drop off).length
          dom).length =
      rate := by
    rw [List.length_set, hbase_len]
  rw [getD_eq_getElem _ k 0 (by omega), List.getElem_set]
  dsimp only [padTailDomByte]
  by_cases hkrem : (msg.drop off).length = k
  · have hkrem' : k = msg.length - off := by
      simp only [List.length_drop] at hkrem
      omega
    dsimp only [padTailByte]
    simp [hkrem, hkrem']
  · have hne' : k ≠ msg.length - off := by
      simp only [List.length_drop] at hkrem
      omega
    rw [ite_eq_right_iff.mpr (fun h => False.elim (hkrem h)), ← getD_eq_getElem _ k 0 (by omega),
      padTailBase_get off rate k hspec hk, ite_eq_right_iff.mpr (fun h => False.elim (hne' h))]

/-- Each byte `i < rate` of `padTail (msg.drop off) rate dom` equals `padTailFullByte`. -/
private theorem padTail_getD {msg : List UInt8} (off rate i : Nat) (dom : UInt8)
    (hspec : TailRateSpec rate off msg.length) (hi : i < rate) :
    padTailFullByte msg off rate dom i = (padTail (msg.drop off) rate dom).getD i 0 := by
  have _ := hspec.hr1
  have _ := hspec.hoff
  have _ := hspec.hrem
  have hset1_len :
    ((msg.drop off ++ List.replicate (rate - (msg.drop off).length) 0).set (msg.drop off).length
          dom).length =
      rate := by
    simp only [List.length_set, List.length_append, List.length_drop, List.length_replicate]
    omega
  dsimp only [padTail, padTailFullByte]
  have hpad_len :
    i <
      (((msg.drop off ++ List.replicate (rate - (msg.drop off).length) 0).set (msg.drop off).length
              dom).set
          (rate - 1)
          (((msg.drop off ++ List.replicate (rate - (msg.drop off).length) 0).set
                  (msg.drop off).length dom).getD
              (rate - 1) 0 ^^^
            padFinalBit)).length := by
    rw [List.length_set, hset1_len]
    exact hi
  rw [getD_eq_getElem _ i 0 hpad_len, List.getElem_set]
  by_cases hlast : rate - 1 = i
  · rw [ite_eq_left_iff.mpr (fun h => False.elim (h hlast)),
      ite_eq_left_iff.mpr (fun h => False.elim (h hlast.symm)),
      padTailDom_get off rate (rate - 1) dom hspec (by omega), hlast]
  · have hne' : i ≠ rate - 1 := by omega
    rw [ite_eq_right_iff.mpr (fun h => False.elim (hlast h)), ← getD_eq_getElem _ i 0 (by omega),
      padTailDom_get off rate i dom hspec hi, ite_eq_right_iff.mpr (fun h => False.elim (hne' h))]

/-- Byte-wise XOR of the tail, domain byte, and final padding bit equals word-wise `xorBlockSpec`
over `padTail`. -/
private theorem absorbTail_eq_xorBlock {st : List UInt64} {msg : List UInt8} (off rate : Nat)
    (dom : UInt8) (hst : st.length = stateWords) (hspec : TailRateSpec rate off msg.length) :
    xorLaneByte (xorLaneByte (absorbTailBytes st msg off (msg.length - off)) (msg.length - off) dom)
        (rate - 1) padFinalBit =
      xorBlockSpec st (padTail (msg.drop off) rate dom) 0 (rate / 8) := by
  have _ := hspec.hr1
  have _ := hspec.hr8
  have _ := hspec.hrem
  apply List.ext_getElem (by simp [length_xorLaneByte, length_absorbTailBytes, xorBlockSpec, hst])
  intro j hj _
  simp only [length_xorLaneByte, length_absorbTailBytes, hst] at hj
  let rem := msg.length - off
  let g : Nat → UInt8 := fun idx => if idx < rem then msg.getD (off + idx) 0 else 0
  let g1 : Nat → UInt8 := fun idx => if idx = rem then g idx ^^^ dom else g idx
  let g2 : Nat → UInt8 := fun idx => if idx = rate - 1 then g1 idx ^^^ padFinalBit else g1 idx
  have h0 := @absorbTailBytes_get st msg off rem j hst hj
  have h1 := xorLaneByte_get rem j dom ⟨by simp [length_absorbTailBytes, hst], hj, h0⟩
  have h2 :=
    xorLaneByte_get (rate - 1) j padFinalBit
      ⟨by simp [length_xorLaneByte, length_absorbTailBytes, hst], hj, h1⟩
  rw [← getD_eq_getElem _ j 0 (by simp [length_xorLaneByte, length_absorbTailBytes, hst, hj]), h2]
  simp only [xorBlockSpec, List.getElem_map, List.getElem_range, lane]
  by_cases hjr : j < rate / 8
  · rw [ite_eq_left_iff.mpr (fun h => False.elim (h hjr))]
    simp only [Nat.zero_add]
    have hpb_len : (padTail (msg.drop off) rate dom).length = rate := by
      simp only [padTail, List.length_set, List.length_append, List.length_drop,
        List.length_replicate]
      have _ := hspec.hoff
      omega
    have hb :
      ∀ k,
        k < 8 →
          (if j * 8 + k = rate - 1 then g1 (j * 8 + k) ^^^ padFinalBit else g1 (j * 8 + k)) =
            (padTail (msg.drop off) rate dom).getD (j * 8 + k) 0 :=
      fun k hk => padTail_getD off rate (j * 8 + k) dom hspec (by omega)
    have hpb_getD :
      ∀ i (hi : i < rate),
        (padTail (msg.drop off) rate dom)[i]'(by omega) =
          (padTail (msg.drop off) rate dom).getD i 0 :=
      fun i hi => (getD_eq_getElem _ i 0 (by omega)).symm
    have hle := le64OfBytes_eq (padTail (msg.drop off) rate dom) (j * 8) (by omega)
    rw [hpb_getD (j * 8) (by omega), hpb_getD (j * 8 + 1) (by omega),
      hpb_getD (j * 8 + 2) (by omega), hpb_getD (j * 8 + 3) (by omega),
      hpb_getD (j * 8 + 4) (by omega), hpb_getD (j * 8 + 5) (by omega),
      hpb_getD (j * 8 + 6) (by omega), hpb_getD (j * 8 + 7) (by omega)] at hle
    have hb0 := hb 0 (by omega)
    simp only [Nat.add_zero] at hb0
    rw [xorBytesPrefix_8, hb0, hb 1 (by omega), hb 2 (by omega), hb 3 (by omega), hb 4 (by omega),
      hb 5 (by omega), hb 6 (by omega), hb 7 (by omega), Nat.add_zero, hle]
  · rw [ite_eq_right_iff.mpr (fun h => False.elim (hjr h))]
    have hz : ∀ k, 0 ≤ k → k < 8 → g2 (j * 8 + k) = 0 := by
      intro k _ hk
      simp [g2, g1, g, show j * 8 + k ≠ rate - 1 by omega, show j * 8 + k ≠ rem by omega,
        show ¬(j * 8 + k < rem) by omega]
    rw [xorBytesPrefix_zero_pad (j * 8) 0 8 (by omega) hz]
    rfl

theorem splice_written {α : Type} (written orig blk : List α) (off count : Nat)
    (hw : written.length = off) :
    (written ++ orig.drop off).take off ++ blk ++ (written ++ orig.drop off).drop (off + count) =
      (written ++ blk) ++ orig.drop (off + count) := by
  rw [List.take_left' hw, List.drop_append, List.drop_eq_nil_of_le (by omega), hw,
    show off + count - off = count by omega, List.nil_append, List.drop_drop, List.append_assoc]

/-! ## Constant-time sponge, SHA-3, and SHAKE -/

set_option mp.autoProve false in
-- XOR `lanes` little-endian 64-bit words from `blk` at byte offset `off` into `st`.
mp def xorBlock (st : &mut Arr (Labeled ℓ UInt64) stateWords) (blk : &[Labeled ℓ UInt8])
  (off lanes : usize) requires lanes ≤ stateWords ∧ off + lanes * 8 ≤ blk.len ensures
  st'.toList = xorBlockSpec st.toList blk.toList off lanes : Unit := do
  for w in 0...<min lanes stateWords
      invariant pref _ =>
      ∀ j,
        j < stateWords →
          lane st'.toList j =
            if j < min pref.length lanes then
              lane st.toList j ^^^ le64OfBytes blk.toList (off + j * 8)
            else lane st.toList j do
    let b := off + w * 8
    let word :=
      blk[b].toUInt64 ||| (blk[b + 1].toUInt64 <<< 8) ||| (blk[b + 2].toUInt64 <<< 16) |||
        (blk[b + 3].toUInt64 <<< 24) |||
        (blk[b + 4].toUInt64 <<< 32) |||
        (blk[b + 5].toUInt64 <<< 40) |||
        (blk[b + 6].toUInt64 <<< 48) |||
        (blk[b + 7].toUInt64 <<< 56)
    st[w] := st[w] ^^^ word

mp prove xorBlock by
  mp_vcgen
  mp_case obligation =>
    have := Slice.bounded blk
    try have := Range.split_usize ‹_ = _ ++ _ :: _›
    simp_all [xorBlock.Pre, Slice.len, Scalar.toNat_usize, Scalar.toNat_u64, Scalar.bound_usize,
      sizeMax]
    try have := mul_eight_word_le off pref.length lanes blk.toList.length (by omega) (by omega)
    try omega
  mp_case loop_entry.w => simp
  mp_case loop_step.w.then =>
    have hlen := congrArg List.length hsplit
    obtain ⟨rfl, -⟩ := Range.split_usize hsplit
    simp only [List.length_append, List.length_cons] at hlen
    try simp only [decide_eq_true_eq] at h_then
    intro j hj
    rw [show min _ lanes = min pref.length lanes by
        rw [hlen]
        omega]
    exact hinv j hj
  mp_case loop_step.w.else =>
    obtain ⟨rfl, -⟩ := Range.split_usize hsplit
    try simp only [decide_eq_true_eq] at h_else
    intro j hj
    have hlt : pref.length < lanes := by omega
    have hpre := ‹xorBlock.Pre st blk off lanes›
    simp only [xorBlock.Pre, Slice.len] at hpre
    have hlen := mul_eight_word_le off pref.length lanes blk.toList.length hlt hpre.2.1
    simp only [List.length_append, List.length_singleton,
      show min (pref.length + 1) lanes = pref.length + 1 by omega]
    rw [lane_toList _ j (by simpa [stateWords] using hj), Vector.getElem_set]
    by_cases hjp : j = pref.length
    · subst hjp
      have hp := hinv pref.length hj
      rw [show min pref.length lanes = pref.length by omega, if_neg (Nat.lt_irrefl _),
        lane_toList _ _ (by simpa [stateWords] using hj)] at hp
      rw [if_pos rfl, if_pos (Nat.lt_succ_self _), hp]
      congr 1
      have hle := le64OfBytes_eq blk.toList (off + pref.length * 8) hlen
      simpa [Slice.toVector, Nat.zero_add] using hle
    · rw [if_neg (Ne.symm hjp)]
      have hp := hinv j hj
      rw [lane_toList _ j (by simpa [stateWords] using hj),
        show min pref.length lanes = pref.length by omega] at hp
      simpa [show j < pref.length + 1 ↔ j < pref.length by omega] using hp
  mp_case loop_exit.w =>
    apply List.ext_getElem (by simp [xorBlockSpec])
    intro i hi _
    simp only [Vector.length_toList] at hi
    have hp := hinv i hi
    rw [Vector.getElem_toList, ← lane_toList _ i hi, hp, length_range_usize,
      Nat.min_eq_right (by simp_all [xorBlock.Pre])]
    simp [xorBlockSpec, hi, lane]

/-- Proof-only evidence for the final domain and `0x80` padding XORs of `absorbTail`. -/
private structure AbsorbTailPadHyps (st st' : Vector UInt64 stateWords) (msg : List UInt8)
    (off rate : Nat) : Prop where
  /-- Valid FIPS 202 rate. -/
  hrate : ValidRate rate
  /-- Tail offset does not exceed message length. -/
  hoff : off ≤ msg.length
  /-- Remaining tail bytes are strictly fewer than `rate`. -/
  hrem : msg.length - off < rate
  /-- State `st'` holds `st` XORed with the `msg.length - off` tail bytes. -/
  hinv : st'.toList = absorbTailBytes st.toList msg off (msg.length - off)

private theorem absorbTail_pad_eq {st st' : Vector UInt64 stateWords} {msg : List UInt8}
    {off rate : Nat} (dom : UInt8) (h : AbsorbTailPadHyps st st' msg off rate) :
    let rem := msg.length - off
    let h1 : rem / 8 < stateWords := by
      have := h.hrate
      have := h.hrem
      dsimp only [ValidRate, maxRate, stateWords] at *
      omega
    let h2 : (rate - 1) / 8 < stateWords := by
      have := h.hrate
      dsimp only [ValidRate, maxRate, stateWords] at *
      omega
    let s1 :=
      st'.set (rem / 8) (st'[rem / 8]'h1 ^^^ (dom.toUInt64 <<< (UInt64.ofNat (rem % 8) * 8))) h1
    let s2 := s1.set ((rate - 1) / 8) (s1[(rate - 1) / 8]'h2 ^^^ 9223372036854775808) h2
    s2.toList = xorBlockSpec st.toList (padTail (msg.drop off) rate dom) 0 (rate / 8) := by
  have hrate := h.hrate
  have hoff := h.hoff
  have hrem := h.hrem
  dsimp only [ValidRate, sha3_512Rate, maxRate, stateWords] at hrate
  have hsh := u64_mod8_mul8 (msg.length - off)
  have hmod : (rate - 1) % 8 = 7 := by omega
  have h56 : (56 : UInt64) = UInt64.ofNat (((rate - 1) % 8) * 8) := by
    rw [hmod]
    rfl
  have hpad :
    (9223372036854775808 : UInt64) =
      padFinalBit.toUInt64 <<< UInt64.ofNat (((rate - 1) % 8) * 8) := by
    rw [← h56]
    simp only [padFinalBit]
    rfl
  have hv :
    ∀ (v : Vector UInt64 stateWords) (k : Nat) (hk : k < stateWords),
      v[k]'(by
            simp only [stateWords] at hk
            exact hk) =
        v.toList.getD k 0 := by
    intro v k hk
    rw [← Vector.getElem_toList,
      getD_eq_getElem _ _ _
        (by
          simp only [Vector.length_toList, stateWords] at hk ⊢
          exact hk)]
  have hlast : (rate - 1) / 8 < stateWords := by
    simp only [stateWords]
    omega
  have hremIdx : (msg.length - off) / 8 < stateWords := by
    simp only [stateWords]
    omega
  dsimp only
  rw [Vector.toList_set, hv _ ((rate - 1) / 8) hlast, Vector.toList_set,
    hv _ ((msg.length - off) / 8) hremIdx, h.hinv, hsh, hpad]
  exact absorbTail_eq_xorBlock off rate dom (by simp) ⟨by omega, hrate.2.1, hrate.2.2, hoff, hrem⟩

set_option mp.autoProve false in
-- Absorb remaining bytes from `off`, apply FIPS 202 domain/final padding, and permute.
mp def absorbTail (st : &mut Arr (Labeled ℓ UInt64) stateWords) (msg : &[Labeled ℓ UInt8])
  (off rate : usize) (dom : UInt8) requires
  ValidRate rate ∧ off ≤ msg.len ∧ msg.len - off < rate ensures
  st'.toList =
    keccakF1600Spec
      (xorBlockSpec st.toList (padTail (msg.toList.drop off) rate (UInt8.ofNat dom)) 0 (rate / 8)) :
  Unit := do
  let rem := msg.len - off
  for i in 0...<min rem maxRate
      invariant pref _ =>
      st'.toList = absorbTailBytes st.toList msg.toList off (min pref.length rem) do
    let wIdx := i / 8
    let sh := (i % 8).toUInt64 * 8
    st[wIdx] := st[wIdx] ^^^ (msg[off + i].toUInt64 <<< sh)
  let rIdx := rem / 8
  let rSh := (rem % 8).toUInt64 * 8
  st[rIdx] := st[rIdx] ^^^ (dom.toUInt64 <<< rSh)
  let lastIdx := (rate - 1) / 8
  st[lastIdx] := st[lastIdx] ^^^ (padFinalBit.toUInt64 <<< 56)
  keccakF1600 (&mut st)

mp prove absorbTail by
  mp_vcgen
  mp_case obligation =>
    have := Slice.bounded msg
    try have := Range.split_usize ‹_ = _ ++ _ :: _›
    try
      simp_all [absorbTail.Pre, ValidRate, sha3_512Rate, maxRate, Slice.len, Scalar.toNat_usize,
        Scalar.toNat_u64, Scalar.bound_usize, sizeMax]
    try omega
  mp_case pre => try simp_all [keccakF1600.Pre]
  mp_case loop_entry.i => simp only [List.length_nil, Nat.zero_min, absorbTailBytes]
  mp_case loop_step.i.then =>
    have hlen := congrArg List.length hsplit
    obtain ⟨rfl, -⟩ := Range.split_usize hsplit
    simp only [List.length_append, List.length_cons] at hlen
    try simp only [decide_eq_true_eq] at h_then
    rw [show min _ (msg.len - off) = min pref.length (msg.len - off)
        by
        simp only [Slice.len]
        rw [hlen]
        omega]
    exact hinv
  mp_case loop_step.i.else =>
    obtain ⟨rfl, -⟩ := Range.split_usize hsplit
    try simp only [decide_eq_true_eq] at h_else
    simp only [List.length_append, List.length_singleton] at hinv ⊢
    have hpre := h_pre
    dsimp only [absorbTail.Pre, ValidRate, sha3_512Rate, maxRate, Slice.len] at hpre
    have hlt : pref.length < msg.toList.length - off := by omega
    rw [show min (pref.length + 1) (msg.toList.length - off) = pref.length + 1 by omega]
    rw [show min pref.length (msg.toList.length - off) = pref.length by omega] at hinv
    have hget : msg.toList.getD (off + pref.length) 0 = msg.toList[off + pref.length]'(by omega) :=
      getD_eq_getElem msg.toList (off + pref.length) 0 (by omega)
    simp only [absorbTailBytes, xorLaneByte, hget]
    rw [← hinv, Vector.toList_set, getD_toList _ _ (by omega), u64_mod8_mul8 pref.length]
    simp [Nat.zero_add, Slice.toVector]
  mp_case loop_exit.i =>
    simp only [absorbTail.Post, keccakF1600.Post, length_range_usize] at *
    have hpre := h_pre
    dsimp only [absorbTail.Pre, Slice.len] at hpre
    have hrate := hpre.1
    have hrest := hpre.2
    have hm : min 168 (msg.toList.length - off) = msg.toList.length - off := by
      have hr := hrate
      dsimp only [ValidRate, sha3_512Rate, maxRate] at hr
      omega
    rw [hm] at hinv
    refine Eq.trans h_keccakF1600 ?_
    congr 1
    rw [UInt8.ofNat_toNat]
    exact absorbTail_pad_eq dom ⟨hrate, hrest.1, hrest.2.1, hinv⟩

private theorem absorb_zero_to_replicate {st st' : Vector UInt64 stateWords}
    (hinv :
      ∀ j, j < stateWords → lane st'.toList j = if j < stateWords then 0 else lane st.toList j) :
    st'.toList = List.replicate stateWords 0 := by
  apply List.ext_getElem (by simp only [Vector.length_toList, List.length_replicate])
  intro j hj _
  simp only [Vector.length_toList] at hj
  have hp := hinv j hj
  rw [ite_eq_left hj, lane_toList _ j hj] at hp
  rw [Vector.getElem_toList, hp, List.getElem_replicate]

private theorem absorb_step_zero_lane {st st' : Vector UInt64 stateWords} {i : Nat}
    (hi : i < stateWords)
    (hinv : ∀ j, j < stateWords → lane st'.toList j = if j < i then 0 else lane st.toList j) :
    ∀ j,
      j < stateWords →
        lane (st'.set i 0 hi).toList j = if j < i + 1 then 0 else lane st.toList j := by
  intro j hj
  rw [lane_toList _ j hj, Vector.getElem_set]
  by_cases hjp : j = i
  · subst hjp
    simp
  · rw [ite_eq_right (Ne.symm hjp)]
    have hp := hinv j hj
    rw [lane_toList _ j hj] at hp
    simpa [show j < i + 1 ↔ j < i by omega] using hp

set_option mp.autoProve false in
-- Absorb `msg` into `st` with `rate` bytes per block and domain suffix byte `dom`.
mp def absorb (st : &mut Arr (Labeled ℓ UInt64) stateWords) (msg : &[Labeled ℓ UInt8])
  (rate : usize) (dom : UInt8) requires
  sha3_512Rate ≤ rate ∧ rate ≤ maxRate ∧ rate % 8 = 0 ∧ msg.len ≤ maxMsgLen ensures
  st'.toList = absorbSpec rate (UInt8.ofNat dom) msg.toList : Unit := do
  for i in 0...<stateWords
      invariant pref _ =>
      ∀ j, j < stateWords → lane st'.toList j = if j < pref.length then 0 else lane st.toList j do
    st[i] := 0
  let blocks := msg.len / rate
  for b in 0...<min blocks maxMsgBlocks
      invariant pref _ =>
      st'.toList =
        absorbFullSpec rate msg.toList (min pref.length blocks) (List.replicate stateWords 0) do
    xorBlock (&mut st) msg (b * rate) (rate / 8)
    keccakF1600 (&mut st)
  absorbTail (&mut st) msg (blocks * rate) rate dom

mp prove absorb by
  mp_vcgen
  mp_case obligation =>
    have := Slice.bounded msg
    try have := Range.split_usize ‹_ = _ ++ _ :: _›
    try simp_all [absorb.Pre, Slice.len, Scalar.toNat_usize, Scalar.bound_usize, sizeMax]
    try have := block_end_le _ msg.toList.length rate (by omega) (by omega)
    try have := div_mul_le_and_rem_lt msg.toList.length rate (by omega)
    try omega
  mp_case pre =>
    try have := Range.split_usize ‹_ = _ ++ _ :: _›
    try
      simp_all [absorb.Pre, xorBlock.Pre, keccakF1600.Pre, absorbTail.Pre, ValidRate, sha3_512Rate,
        maxRate, Slice.len]
    try have := block_end_le _ msg.toList.length rate (by omega) (by omega)
    try have := div_mul_le_and_rem_lt msg.toList.length rate (by omega)
    try omega
  mp_case loop_entry.i => simp
  mp_case loop_step.i =>
    obtain ⟨rfl, -⟩ := Range.split_usize hsplit
    simp only [List.length_append, List.length_singleton]
    exact absorb_step_zero_lane (by omega) hinv
  mp_case loop_entry.b =>
    simp only [absorbFullSpec, List.length_nil, Nat.zero_min]
    exact absorb_zero_to_replicate (by simpa [length_range_usize] using hinv)
  mp_case loop_step.b.then =>
    have hlen := congrArg List.length hsplit
    obtain ⟨rfl, -⟩ := Range.split_usize hsplit
    simp only [List.length_append, List.length_cons] at hlen
    try simp only [decide_eq_true_eq] at h_then
    rw [show min _ (msg.toList.length / rate) = min pref.length (msg.toList.length / rate)
        by
        try simp only [Slice.len]
        rw [hlen]
        omega]
    exact hinv
  mp_case loop_step.b.else =>
    first
    | ( have := Slice.bounded msg
        omega)
    | ( obtain ⟨rfl, -⟩ := Range.split_usize hsplit
        try simp only [decide_eq_true_eq, true_and, ↓reduceIte] at *
        have hx : x.toList = msg.toList := ‹x.toList = Vector.toList msg.toVector›
        simp only [xorBlock.Post, keccakF1600.Post, List.length_append, List.length_singleton] at *
        rw [Nat.min_eq_left (by omega)] at hinv
        rw [Nat.min_eq_left (by omega), absorbFullSpec, ← hinv, ← hx, h_keccakF1600, h_xorBlock])
  mp_case loop_exit.b =>
    first
    | ( have := Slice.bounded msg
        omega)
    | ( have hpre := ‹absorb.Pre st msg rate dom›
        simp only [absorb.Pre, Slice.len] at hpre
        try simp only [true_and, ↓reduceIte] at *
        have hx : x.toList = msg.toList := ‹x.toList = Vector.toList msg.toVector›
        simp only [absorb.Post, absorbTail.Post, length_range_usize] at *
        have hrest := hpre.2.2
        rw [Nat.min_eq_right (blocks_le_max hpre.1 hrest.2.1)] at hinv
        rw [h_absorbTail, hinv, hx, absorbSpec])

set_option mp.autoProve false in
-- Write `count` bytes from Keccak state `st` into `out` starting at offset `off`.
mp def extractBlock (st : &Arr (Labeled ℓ UInt64) stateWords) (out : &mut [Labeled ℓ UInt8])
  (off count : usize) requires count ≤ maxRate ∧ off + count ≤ out.len ensures
  out'.toList = out.toList.take off ++ stateBytes st.toList count ++ out.toList.drop (off + count) :
  Unit := do
  for i in 0...<min count maxRate
      invariant pref _ =>
      out'.toList =
        out.toList.take off ++ stateBytes st.toList (min pref.length count) ++
          out.toList.drop (off + min pref.length count) do
    let w := st[i / 8]
    let sh := (i % 8).toUInt64 * 8
    out[off + i] := ((w >>> sh) &&& 255).toUInt8

mp prove extractBlock by
  mp_vcgen
  mp_case obligation =>
    have := Slice.bounded out
    try have := Range.split_usize ‹_ = _ ++ _ :: _›
    try
      simp_all [extractBlock.Pre, Slice.len, Scalar.toNat_usize, Scalar.toNat_u64,
        Scalar.bound_usize, sizeMax]
    try
      exfalso
      exact
        absurd (Nat.lt_of_le_of_lt Nat.and_le_right (by decide))
          (Nat.not_lt_of_ge ‹256 ≤ _ &&& 255›)
    try omega
  mp_case loop_entry.i => simp [stateBytes]
  mp_case loop_step.i.then =>
    have hlen := congrArg List.length hsplit
    obtain ⟨rfl, -⟩ := Range.split_usize hsplit
    simp only [List.length_append, List.length_cons] at hlen
    try simp only [decide_eq_true_eq] at h_then
    rw [show min _ count = min pref.length count by
        rw [hlen]
        omega]
    exact hinv
  mp_case loop_step.i.else =>
    obtain ⟨rfl, -⟩ := Range.split_usize hsplit
    try simp only [decide_eq_true_eq] at h_else
    simp only [List.length_append, List.length_singleton, Vector.toList_set]
    rw [show min (pref.length + 1) count = pref.length + 1 by omega]
    rw [show min pref.length count = pref.length by omega] at hinv
    rw [hinv]
    have hpre := ‹extractBlock.Pre st out off count›
    simp only [extractBlock.Pre, Slice.len] at hpre
    have hlen : off + (stateBytes st.toList pref.length).length < out.toList.length := by
      simp only [length_stateBytes]
      omega
    have hset :=
      set_take_mid_drop out.toList (stateBytes st.toList pref.length) off
        (st[pref.length / 8] >>> (UInt64.ofNat (pref.length % 8) * 8) &&& 255).toUInt8 hlen
    simp only [length_stateBytes] at hset
    have hb :
      (st[pref.length / 8] >>> (UInt64.ofNat (pref.length % 8) * 8) &&& 255).toUInt8 =
        stateByte st.toList pref.length := by
      rw [stateByte, lane_toList st (pref.length / 8) (by omega), u64_mod8_mul8 pref.length]
    rw [Nat.zero_add, hset, stateBytes_succ, hb]
  mp_case loop_exit.i =>
    simp only [extractBlock.Post, length_range_usize] at *
    have hpre := ‹extractBlock.Pre st out off count›
    simp only [extractBlock.Pre] at hpre
    try simp only [maxRate] at hpre
    have hm : min 168 count = count := Nat.min_eq_right hpre.1
    rw [hm] at hinv
    exact hinv

/-- Proof-only evidence for computing the `b`-th Keccak state from the loop invariant before
squeezing block `b`. -/
private structure SqueezeStateAtHyps (st0 stCur stNext : List UInt64) (b : Nat) : Prop where
  /-- Loop invariant relating `stCur` to `b` prior blocks. -/
  hinv : stCur = if b = 0 then st0 else Nat.repeat keccakF1600Spec (b - 1) st0
  /-- Either `b = 0` and no permutation ran, or `b > 0` and one permutation ran. -/
  hstep : (b = 0 ∧ stNext = stCur) ∨ (0 < b ∧ stNext = keccakF1600Spec stCur)

private theorem squeeze_state_at {st0 stCur stNext : List UInt64} {b : Nat}
    (h : SqueezeStateAtHyps st0 stCur stNext b) : stNext = Nat.repeat keccakF1600Spec b st0 := by
  rcases h.hstep with ⟨hb0, hnext⟩ | ⟨hbpos, hperm⟩
  · subst hb0
    rw [hnext, h.hinv]
    rfl
  · have hne : b ≠ 0 := by omega
    have hcur := h.hinv
    simp only [hne, ↓reduceIte] at hcur
    rw [hperm, hcur, apply_repeat_succ keccakF1600Spec, Nat.sub_add_cancel (by omega)]

/-- Proof-only evidence for one block squeeze step combining state advance and slice splice. -/
private structure SqueezeBlockStepHyps (st0 stCur stNext : List UInt64)
    (out0 outCur outNew : List UInt8) (rate b count : Nat) : Prop where
  /-- State advance evidence for block `b`. -/
  hstate : SqueezeStateAtHyps st0 stCur stNext b
  /-- Output buffer holds `b` squeezed blocks followed by the tail of `out0`. -/
  hout : outCur = squeezeStream rate b st0 ++ out0.drop (b * rate)
  /-- `extractBlock` spliced `count` bytes from `stNext` at offset `b * rate`. -/
  hext :
    outNew = outCur.take (b * rate) ++ stateBytes stNext count ++ outCur.drop (b * rate + count)

private theorem squeeze_step_full {st0 stCur stNext : List UInt64} {out0 outCur outNew : List UInt8}
    {rate b : Nat} (h : SqueezeBlockStepHyps st0 stCur stNext out0 outCur outNew rate b rate) :
    stNext = Nat.repeat keccakF1600Spec b st0 ∧
      outNew = squeezeStream rate (b + 1) st0 ++ out0.drop ((b + 1) * rate) := by
  have hst := squeeze_state_at h.hstate
  refine ⟨hst, ?_⟩
  rw [h.hext, h.hout, hst, splice_written _ _ _ (b * rate) rate (length_squeezeStream _ _ _), ←
    squeezeStream_succ, Nat.succ_mul]

private theorem squeeze_exit_zero_rem {st0 : List UInt64} {out0 out' : List UInt8} {rate : Nat}
    (hrate : 0 < rate)
    (hout :
      out' = squeezeStream rate (out0.length / rate) st0 ++ out0.drop (out0.length / rate * rate))
    (hrem : ¬0 < out0.length - out0.length / rate * rate) :
    out' = squeezeBytes rate out0.length st0 := by
  have hd := div_mul_le_and_rem_lt out0.length rate hrate
  rw [squeezeBytes_of_blocks_rem hrate hd.2
      (show out0.length = (out0.length / rate) * rate + (out0.length - (out0.length / rate) * rate)
        by omega)
      st0,
    ite_eq_right hrem, List.append_nil, hout, show out0.length / rate * rate = out0.length by omega,
    List.drop_length, List.append_nil]

private theorem squeeze_exit_pos_rem {st0 stCur stNext : List UInt64}
    {out0 outCur outNew : List UInt8} {rate : Nat} (hrate : 0 < rate)
    (hrem : 0 < out0.length - out0.length / rate * rate)
    (h :
      SqueezeBlockStepHyps st0 stCur stNext out0 outCur outNew rate (out0.length / rate)
        (out0.length - out0.length / rate * rate)) :
    outNew = squeezeBytes rate out0.length st0 := by
  have hst := squeeze_state_at h.hstate
  have hd := div_mul_le_and_rem_lt out0.length rate hrate
  rw [squeezeBytes_of_blocks_rem hrate hd.2
      (show out0.length = (out0.length / rate) * rate + (out0.length - (out0.length / rate) * rate)
        by omega)
      st0,
    ite_eq_left hrem, h.hext, h.hout, hst,
    splice_written _ _ _ (out0.length / rate * rate) (out0.length - out0.length / rate * rate)
      (length_squeezeStream _ _ _),
    show out0.length / rate * rate + (out0.length - out0.length / rate * rate) = out0.length by
      omega,
    List.drop_length, List.append_nil]

set_option mp.autoProve false in
-- Squeeze `out.len` bytes from post-absorb state `st` into `out` at rate `rate`.
mp def squeeze (st : &mut Arr (Labeled ℓ UInt64) stateWords) (out : &mut [Labeled ℓ UInt8])
  (rate : usize) requires sha3_512Rate ≤ rate ∧ rate ≤ maxRate ∧ out.len ≤ maxOutLen ensures
  out'.toList = squeezeBytes rate out.len st.toList : Unit := do
  let blocks := out.len / rate
  let rem := out.len - blocks * rate
  for b in 0...<min blocks maxOutBlocks
      invariant pref _ =>
      st'.toList =
          (if min pref.length blocks = 0 then st.toList
          else Nat.repeat keccakF1600Spec (min pref.length blocks - 1) st.toList) ∧
        out'.toList =
          squeezeStream rate (min pref.length blocks) st.toList ++
            out.toList.drop (min pref.length blocks * rate) do
    if 0 < b then
      keccakF1600 (&mut st)
    extractBlock (&st) out (b * rate) rate
  if 0 < rem then
    if 0 < blocks then
      keccakF1600 (&mut st)
    extractBlock (&st) out (blocks * rate) rem

private theorem squeeze_blocks_min {st : Vector UInt64 stateWords} {out : Slice UInt8} {rate : Nat}
    (hpre : squeeze.Pre st out rate) :
    min maxOutBlocks (out.toList.length / rate) = out.toList.length / rate := by
  simp only [squeeze.Pre, Slice.len] at hpre
  have hrest := hpre.2
  exact Nat.min_eq_right (blocks_le_max hpre.1 hrest.2.1)

private theorem squeeze_state_zero {st0 stCur : List UInt64} {b : Nat}
    (hinv : stCur = if b = 0 then st0 else Nat.repeat keccakF1600Spec (b - 1) st0) (hb : ¬0 < b) :
    SqueezeStateAtHyps st0 stCur stCur b :=
  ⟨hinv, Or.inl ⟨Nat.eq_zero_of_not_pos hb, rfl⟩⟩

private theorem squeeze_state_pos {st0 stCur stNext : List UInt64} {b : Nat}
    (hinv : stCur = if b = 0 then st0 else Nat.repeat keccakF1600Spec (b - 1) st0) (hb : 0 < b)
    (hperm : stNext = keccakF1600Spec stCur) : SqueezeStateAtHyps st0 stCur stNext b :=
  ⟨hinv, Or.inr ⟨hb, hperm⟩⟩

private theorem min_range_eq_of_ge {a b c : Nat} (hle : b ≤ a) (hac : a ≤ c) :
    min c b = min a b := by omega

mp prove squeeze by
  mp_vcgen
  all_goals
    try (
        have := Slice.bounded out
        try have := Range.split_usize ‹_ = _ ++ _ :: _›
        simp_all [squeeze.Pre, keccakF1600.Pre, extractBlock.Pre, Slice.len, Scalar.toNat_usize,
          Scalar.bound_usize, sizeMax, length_squeezeStream, length_range_usize]
        try have := block_end_le _ out.toList.length rate (by omega) (by omega)
        try have := div_mul_le_and_rem_lt out.toList.length rate (by omega)
        try rw [Nat.min_eq_right (blocks_le_max (by omega) (by omega))] at *
        try rw [Nat.min_eq_left (by omega)] at *
        try omega
        done)
  all_goals
    try (
        simp only [Nat.sub_zero, true_and, ↓reduceIte] at *
        have hx : x.toList = out'.toList := ‹x.toList = out'.toList›
        exact ⟨by omega, by simp only [Slice.toList_ofVector, Vector.length_toList, Slice.len, hx]⟩)
  mp_case loop_entry.b => simp [squeezeStream]
  mp_case loop_step.b.then =>
    have hlen := congrArg List.length hsplit
    obtain ⟨rfl, -⟩ := Range.split_usize hsplit
    simp only [List.length_append, List.length_cons, decide_eq_true_eq] at *
    rwa [min_range_eq_of_ge (by omega) (by omega)]
  mp_case loop_step.b.else =>
    obtain ⟨rfl, -⟩ := Range.split_usize hsplit
    obtain ⟨hst, hout⟩ := hinv
    simp only [decide_eq_true_eq, Nat.sub_zero, true_and, ↓reduceIte, List.length_append,
      List.length_singleton, extractBlock.Post, keccakF1600.Post, Slice.toList_ofVector,
      Slice.len] at *
    rw [Nat.min_eq_left (by omega)] at hst hout
    rw [Nat.min_eq_left (by omega)]
    simp only [Nat.add_sub_cancel, Nat.succ_ne_zero, ↓reduceIte]
    have hstAt := by
      first
      | exact squeeze_state_pos hst ‹0 < pref.length› ‹_ = keccakF1600Spec st'.toList›
      | exact squeeze_state_zero hst ‹¬0 < pref.length›
    exact
      squeeze_step_full
        ⟨hstAt, hout, by rw [‹a.toList = _›, h_extractBlock, ‹x.toList = out'.toList›]⟩
  mp_case loop_exit.b =>
    obtain ⟨hst, hout⟩ := hinv
    have hm := squeeze_blocks_min h_pre
    simp only [squeeze.Pre, length_range_usize, hm, decide_eq_true_eq, Scalar.toNat_usize,
      Nat.sub_zero, true_and, ↓reduceIte, squeeze.Post, Slice.len, extractBlock.Post,
      keccakF1600.Post, Slice.toList_ofVector] at *
    first
    |
      exact
        squeeze_exit_zero_rem (by omega) hout
          ‹¬0 < out.toList.length - out.toList.length / rate * rate›
    | ( have hstAt := by
          first
          |
            exact
              squeeze_state_pos hst ‹0 < out.toList.length / rate› ‹_ = keccakF1600Spec st'.toList›
          | exact squeeze_state_zero hst ‹¬0 < out.toList.length / rate›
        exact
          squeeze_exit_pos_rem (by omega) ‹0 < out.toList.length - out.toList.length / rate * rate›
            ⟨hstAt, hout, by rw [‹a.toList = _›, h_extractBlock, ‹x.toList = out'.toList›]⟩)

set_option mp.autoProve false in
-- Compute the FIPS 202 sponge output of `msg` into `out`.
mp def sponge (rate : usize) (dom : UInt8) (msg : &[Labeled ℓ UInt8])
  (out : &mut [Labeled ℓ UInt8]) requires
  ValidRate rate ∧ msg.len ≤ maxMsgLen ∧ out.len ≤ maxOutLen ensures
  out'.toList = spongeSpec rate out.len (UInt8.ofNat dom) msg.toList : Unit := do
  let mut st : Arr (Labeled ℓ UInt64) stateWords := .replicate _ 0
  absorb (&mut st) msg rate dom
  squeeze (&mut st) out rate

mp prove sponge by
  mp_vcgen
  all_goals
    try (
        have := Slice.bounded msg
        have := Slice.bounded out
        omega)
  all_goals
    try
      simp_all [sponge.Pre, sponge.Post, ValidRate, sha3_512Rate, maxRate, absorb.Pre, absorb.Post,
        squeeze.Pre, squeeze.Post, spongeSpec, UInt8.ofNat_toNat, Slice.len, Slice.toList_ofVector]
  all_goals try (rw [← h_squeeze, Vector.length_toList, ‹x.toList = out.toList›])
  all_goals
    try
      (constructor <;>
          first
          | omega
          | simp_all)

set_option mp.autoProve false in
-- Compute the SHA3-256 digest of `msg` into `out`.
public mp def sha3_256 (msg : &[Labeled ℓ UInt8])
  (out : &mut Arr (Labeled ℓ UInt8) sha3_256Len) requires msg.len ≤ maxMsgLen ensures
  out'.toList = sha3_256Spec msg.toList : Unit := do
  sponge sha3_256Rate sha3Domain msg (&mut out[0...<sha3_256Len])

mp prove sha3_256 by
  mp_vcgen
  all_goals
    try (
        have := Slice.bounded msg
        omega)
  all_goals
    try
      simp_all [sha3_256.Pre, sha3_256.Post, sponge.Pre, sponge.Post, ValidRate, sha3_512Rate,
        maxRate, sha3_256Spec, Slice.len, sizeMax, sha3_256Rate, sha3_256Len, Vector.length_toList,
        Slice.toList_ofVector]
  all_goals
    try
      (constructor <;>
          first
          | omega
          | simp_all)

set_option mp.autoProve false in
-- Compute the SHA3-512 digest of `msg` into `out`.
public mp def sha3_512 (msg : &[Labeled ℓ UInt8])
  (out : &mut Arr (Labeled ℓ UInt8) sha3_512Len) requires msg.len ≤ maxMsgLen ensures
  out'.toList = sha3_512Spec msg.toList : Unit := do
  sponge sha3_512Rate sha3Domain msg (&mut out[0...<sha3_512Len])

mp prove sha3_512 by
  mp_vcgen
  all_goals
    try (
        have := Slice.bounded msg
        omega)
  all_goals
    try
      simp_all [sha3_512.Pre, sha3_512.Post, sponge.Pre, sponge.Post, ValidRate, sha3_512Rate,
        maxRate, sha3_512Spec, Slice.len, sizeMax, sha3_512Len, Vector.length_toList,
        Slice.toList_ofVector]
  all_goals
    try
      (constructor <;>
          first
          | omega
          | simp_all)

set_option mp.autoProve false in
-- Compute `out.len` bytes of SHAKE128 from `msg` into `out`.
public mp def shake128 (msg : &[Labeled ℓ UInt8]) (out : &mut [Labeled ℓ UInt8]) requires
  msg.len ≤ maxMsgLen ∧ out.len ≤ maxOutLen ensures out'.toList = shake128Spec msg.toList out.len :
  Unit := do
  sponge shake128Rate shakeDomain msg out

mp prove shake128 by
  mp_vcgen
  all_goals
    try (
        have := Slice.bounded msg
        have := Slice.bounded out
        omega)
  all_goals
    try
      simp_all [shake128.Pre, shake128.Post, sponge.Pre, sponge.Post, ValidRate, sha3_512Rate,
        maxRate, shake128Spec, shake128Rate, Slice.len, Slice.toList_ofVector]
  all_goals try (rw [← h_sponge, Vector.length_toList, ‹x.toList = out.toList›])
  all_goals
    try
      (constructor <;>
          first
          | omega
          | simp_all)

set_option mp.autoProve false in
-- Compute `out.len` bytes of SHAKE256 from `msg` into `out`.
public mp def shake256 (msg : &[Labeled ℓ UInt8]) (out : &mut [Labeled ℓ UInt8]) requires
  msg.len ≤ maxMsgLen ∧ out.len ≤ maxOutLen ensures out'.toList = shake256Spec msg.toList out.len :
  Unit := do
  sponge shake256Rate shakeDomain msg out

mp prove shake256 by
  mp_vcgen
  all_goals
    try (
        have := Slice.bounded msg
        have := Slice.bounded out
        omega)
  all_goals
    try
      simp_all [shake256.Pre, shake256.Post, sponge.Pre, sponge.Post, ValidRate, sha3_512Rate,
        maxRate, shake256Spec, shake256Rate, Slice.len, Slice.toList_ofVector]
  all_goals try (rw [← h_sponge, Vector.length_toList, ‹x.toList = out.toList›])
  all_goals
    try
      (constructor <;>
          first
          | omega
          | simp_all)

/-! ## Incremental SHAKE sponge specification and equivalence -/

/-- Pure data state of an incremental SHAKE sponge holding 25 64-bit lanes and a byte cursor. -/
public structure ShakeState where
  /-- Current 25-lane Keccak-f[1600] state. -/
  st : List UInt64
  /-- Current byte offset within the active rate block. -/
  pos : Nat
  deriving DecidableEq

/-- Initial all-zero incremental SHAKE sponge state. -/
@[expose]
public def ShakeState.init : ShakeState :=
  { st := List.replicate stateWords 0, pos := 0 }

/-- Pure specification of `shakeAbsorbByte`: XOR one byte and permute when `pos + 1 = rate`. -/
@[expose]
public def shakeAbsorbByteSpec (rate : Nat) (s : ShakeState) (b : UInt8) : ShakeState :=
  let st1 := xorLaneByte s.st s.pos b
  let pos1 := s.pos + 1
  if pos1 == rate then { st := keccakF1600Spec st1, pos := 0 } else { st := st1, pos := pos1 }

/-- Pure specification of `shakeAbsorbSlice`: absorb a list of bytes in order. -/
@[expose]
public def shakeAbsorbSliceSpec (rate : Nat) (s : ShakeState) (bs : List UInt8) : ShakeState :=
  bs.foldl (shakeAbsorbByteSpec rate) s

/-- Pure specification of `shakeFinal`: apply SHAKE `0x1f` / `0x80` domain padding and permute. -/
@[expose]
public def shakeFinalSpec (rate : Nat) (s : ShakeState) : ShakeState :=
  let st1 := xorLaneByte s.st s.pos shakeDomain
  let st2 := xorLaneByte st1 (rate - 1) padFinalBit
  { st := keccakF1600Spec st2, pos := 0 }

/-- Pure specification of `shakeSqueezeByte`: permute if at `rate`, extract one byte, advance
cursor. -/
@[expose]
public def shakeSqueezeByteSpec (rate : Nat) (s : ShakeState) : UInt8 × ShakeState :=
  let s1 := if s.pos == rate then { st := keccakF1600Spec s.st, pos := 0 } else s
  (stateByte s1.st s1.pos, { st := s1.st, pos := s1.pos + 1 })

/-- Pure specification of squeezing `n` bytes from a finalized SHAKE sponge. -/
@[expose]
public def shakeSqueezeSpec (rate : Nat) : Nat → ShakeState → List UInt8 × ShakeState
  | 0, s => ([], s)
  | n + 1, s =>
    let (b, s1) := shakeSqueezeByteSpec rate s
    let (bs, s2) := shakeSqueezeSpec rate n s1
    (b :: bs, s2)

/-- Pure streaming specification of SHAKE XOF at rate `rate`. -/
@[expose]
public def shakeXofSpec (rate : Nat) (inp : List UInt8) (outLen : Nat) : List UInt8 :=
  (shakeSqueezeSpec rate outLen
      (shakeFinalSpec rate (shakeAbsorbSliceSpec rate ShakeState.init inp))).1

/-- Squeezing `n + 1` bytes extends squeezing `n` bytes by one `shakeSqueezeByteSpec` step on the
right. -/
public theorem shakeSqueezeSpec_succ_right (rate n : Nat) (s : ShakeState) :
    shakeSqueezeSpec rate (n + 1) s =
      let r := shakeSqueezeSpec rate n s
      let (b, s') := shakeSqueezeByteSpec rate r.2
      (r.1 ++ [b], s') := by
  induction n generalizing s with
  | zero => simp [shakeSqueezeSpec]
  | succ n ih =>
    rcases hsb : shakeSqueezeByteSpec rate s with ⟨b, s1⟩
    have hL :
      shakeSqueezeSpec rate (n + 2) s =
        (b :: (shakeSqueezeSpec rate (n + 1) s1).1, (shakeSqueezeSpec rate (n + 1) s1).2) := by
      simp [shakeSqueezeSpec, hsb]
    have hR :
      shakeSqueezeSpec rate (n + 1) s =
        (b :: (shakeSqueezeSpec rate n s1).1, (shakeSqueezeSpec rate n s1).2) := by
      simp [shakeSqueezeSpec, hsb]
    rw [hL, hR, ih s1]
    simp

/-- Absorbing a concatenation absorbs the prefix and then the suffix. -/
public theorem shakeAbsorbSliceSpec_append (rate : Nat) (s : ShakeState) (xs ys : List UInt8) :
    shakeAbsorbSliceSpec rate s (xs ++ ys) =
      shakeAbsorbSliceSpec rate (shakeAbsorbSliceSpec rate s xs) ys := by
  simp [shakeAbsorbSliceSpec, List.foldl_append]

/-- Absorbing a singleton byte list matches `shakeAbsorbByteSpec`. -/
public theorem shakeAbsorbSliceSpec_singleton (rate : Nat) (s : ShakeState) (b : UInt8) :
    shakeAbsorbSliceSpec rate s [b] = shakeAbsorbByteSpec rate s b :=
  rfl

/-- Squeezing `n` bytes produces a list of length `n`. -/
public theorem shakeSqueezeSpec_length (rate n : Nat) (s : ShakeState) :
    (shakeSqueezeSpec rate n s).1.length = n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp only [shakeSqueezeSpec, List.length_cons, ih]

private theorem length_keccakRoundsSpec (n : Nat) (st : List UInt64)
    (hst : st.length = stateWords) : (keccakRoundsSpec n st).length = stateWords := by
  induction n with
  | zero => exact hst
  | succ k ih =>
    simp only [keccakRoundsSpec, keccakRoundSpec, chiIotaSpec, List.length_set, List.length_map,
      List.length_range, stateWords]

private theorem length_keccakF1600Spec (st : List UInt64) (hst : st.length = stateWords) :
    (keccakF1600Spec st).length = stateWords :=
  length_keccakRoundsSpec roundCount st hst

private theorem length_absorbFullSpec (rate : Nat) (msg : List UInt8) (n : Nat) (st : List UInt64) :
    st.length = stateWords → (absorbFullSpec rate msg n st).length = stateWords := by
  intro hst
  induction n with
  | zero => exact hst
  | succ k _ => exact length_keccakF1600Spec _ (by simp [xorBlockSpec, stateWords])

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

/-- Proof-only evidence that `rate` is a valid word-aligned block rate and `off + rate` lies
within `msgLen`. -/
private structure FullBlockRateSpec (rate off msgLen : Nat) : Prop where
  /-- Rate is at least one 64-bit word. -/
  hr1 : 8 ≤ rate
  /-- Rate does not exceed `maxRate`. -/
  hr2 : rate ≤ maxRate
  /-- Rate is a multiple of 8 bytes. -/
  hr8 : rate % 8 = 0
  /-- Full block fits within the message. -/
  hle : off + rate ≤ msgLen

private theorem absorbTailBytes_full_eq_xorBlock {st : List UInt64} {msg : List UInt8}
    (off rate : Nat) (hst : st.length = stateWords)
    (hspec : FullBlockRateSpec rate off msg.length) :
    absorbTailBytes st msg off rate = xorBlockSpec st msg off (rate / 8) := by
  have hr1 := hspec.hr1
  have hr2 := hspec.hr2
  have hr8 := hspec.hr8
  have hle := hspec.hle
  apply List.ext_getElem (by simp [length_absorbTailBytes, xorBlockSpec, hst])
  intro j hj _
  simp only [length_absorbTailBytes, hst] at hj
  have h0 := @absorbTailBytes_get st msg off rate j hst hj
  rw [← getD_eq_getElem _ j 0 (by simp [length_absorbTailBytes, hst, hj]), h0]
  simp only [xorBlockSpec, List.getElem_map, List.getElem_range, lane]
  by_cases hjr : j < rate / 8
  · rw [ite_eq_left_iff.mpr (fun h => False.elim (h hjr))]
    have hlt : ∀ k, k < 8 → j * 8 + k < rate := fun k hk => by omega
    have hget :
      ∀ k,
        k < 8 →
          (if j * 8 + k < rate then msg.getD (off + (j * 8 + k)) 0 else 0) =
            msg.getD (off + j * 8 + k) 0 := by
      intro k hk
      rw [ite_eq_left (hlt k hk), Nat.add_assoc]
    have hle64 := le64OfBytes_eq msg (off + j * 8) (by omega)
    have hmg : ∀ k (hk : k < 8), msg[off + j * 8 + k]'(by omega) = msg.getD (off + j * 8 + k) 0 :=
      fun k hk => (getD_eq_getElem msg (off + j * 8 + k) 0 (by omega)).symm
    have hmg0 := hmg 0 (by omega)
    simp only [Nat.add_zero] at hmg0
    rw [hmg0, hmg 1 (by omega), hmg 2 (by omega), hmg 3 (by omega), hmg 4 (by omega),
      hmg 5 (by omega), hmg 6 (by omega), hmg 7 (by omega)] at hle64
    rw [xorBytesPrefix_8]
    have h0' := hget 0 (by omega)
    simp only [Nat.add_zero] at h0'
    rw [h0', hget 1 (by omega), hget 2 (by omega), hget 3 (by omega), hget 4 (by omega),
      hget 5 (by omega), hget 6 (by omega), hget 7 (by omega), Nat.add_zero, hle64]
  · rw [ite_eq_right_iff.mpr (fun h => False.elim (hjr h))]
    have hz :
      ∀ k,
        0 ≤ k → k < 8 → (if j * 8 + k < rate then msg.getD (off + (j * 8 + k)) 0 else 0) = 0 := by
      intro k _ hk
      rw [ite_eq_right (by omega)]
    rw [xorBytesPrefix_zero_pad (j * 8) 0 8 (by omega) hz]
    rfl

private theorem shakeAbsorbSliceSpec_partial {st : List UInt64} {msg : List UInt8}
    (rate off n : Nat) (hn : n < rate) (hle : off + n ≤ msg.length) :
    shakeAbsorbSliceSpec rate { st := st, pos := 0 } ((msg.drop off).take n) =
      { st := absorbTailBytes st msg off n, pos := n } := by
  induction n with
  | zero => simp [shakeAbsorbSliceSpec, absorbTailBytes]
  | succ k
    ih =>
    have hk_drop : k < (msg.drop off).length := by
      simp only [List.length_drop]
      omega
    rw [list_take_succ_eq_append (msg.drop off) k hk_drop, shakeAbsorbSliceSpec_append,
      shakeAbsorbSliceSpec_singleton, ih (by omega) (by omega)]
    have hne : (k + 1 == rate) = false := beq_false_of_ne (by omega)
    have hget : (msg.drop off)[k]'hk_drop = msg.getD (off + k) 0 := by
      rw [List.getElem_drop, getD_eq_getElem msg (off + k) 0 (by omega)]
    rw [hget]
    simp only [shakeAbsorbByteSpec, hne, Bool.false_eq_true, ↓reduceIte, absorbTailBytes]

private theorem shakeAbsorbSliceSpec_fullBlock {st : List UInt64} {msg : List UInt8}
    (rate off : Nat) (hst : st.length = stateWords) (hr : rate = shake128Rate ∨ rate = shake256Rate)
    (hle : off + rate ≤ msg.length) :
    shakeAbsorbSliceSpec rate { st := st, pos := 0 } ((msg.drop off).take rate) =
      { st := keccakF1600Spec (xorBlockSpec st msg off (rate / 8)), pos := 0 } := by
  have hr_pos : 0 < rate := by rcases hr with rfl | rfl <;> decide
  have hrm1_drop : rate - 1 < (msg.drop off).length := by
    simp only [List.length_drop]
    omega
  have htake :
    (msg.drop off).take rate =
      (msg.drop off).take (rate - 1) ++ [(msg.drop off)[rate - 1]'hrm1_drop] := by
    have h := list_take_succ_eq_append (msg.drop off) (rate - 1) hrm1_drop
    simpa [Nat.sub_add_cancel hr_pos] using h
  rw [htake, shakeAbsorbSliceSpec_append, shakeAbsorbSliceSpec_singleton,
    shakeAbsorbSliceSpec_partial rate off (rate - 1) (by omega) (by omega)]
  have hget : (msg.drop off)[rate - 1]'hrm1_drop = msg.getD (off + (rate - 1)) 0 := by
    rw [List.getElem_drop, getD_eq_getElem msg (off + (rate - 1)) 0 (by omega)]
  have hbeq : (rate - 1 + 1 == rate) = true := beq_iff_eq.mpr (by omega)
  have hstep :
    xorLaneByte (absorbTailBytes st msg off (rate - 1)) (rate - 1) (msg.getD (off + (rate - 1)) 0) =
      absorbTailBytes st msg off rate := by
    have hr1 : rate - 1 + 1 = rate := by omega
    rw [← hr1]
    rfl
  have hspec : FullBlockRateSpec rate off msg.length := by
    rcases hr with rfl | rfl
    · exact ⟨by decide, by decide, by decide, hle⟩
    · exact ⟨by decide, by decide, by decide, hle⟩
  simp only [shakeAbsorbByteSpec, hget, hbeq, ↓reduceIte, hstep]
  rw [absorbTailBytes_full_eq_xorBlock off rate hst hspec]

private theorem shakeAbsorbSliceSpec_blocks {msg : List UInt8} (rate b : Nat)
    (hr : rate = shake128Rate ∨ rate = shake256Rate) (hle : b * rate ≤ msg.length) :
    shakeAbsorbSliceSpec rate ShakeState.init (msg.take (b * rate)) =
      { st := absorbFullSpec rate msg b (List.replicate stateWords 0), pos := 0 } := by
  induction b with
  | zero => simp [shakeAbsorbSliceSpec, ShakeState.init, absorbFullSpec]
  | succ k
    ih =>
    have hsplit :
      msg.take ((k + 1) * rate) = msg.take (k * rate) ++ (msg.drop (k * rate)).take rate := by
      rw [Nat.add_mul, Nat.one_mul, List.take_add]
    have hle' : k * rate + rate ≤ msg.length := by
      rw [Nat.add_mul, Nat.one_mul] at hle
      exact hle
    have hkle : k * rate ≤ msg.length := by omega
    have hlen : (absorbFullSpec rate msg k (List.replicate stateWords 0)).length = stateWords :=
      length_absorbFullSpec rate msg k _ (by simp)
    rw [hsplit, shakeAbsorbSliceSpec_append, ih hkle,
      shakeAbsorbSliceSpec_fullBlock rate (k * rate) hlen hr hle']
    rfl

private theorem shakeFinal_absorb_eq_absorbSpec (rate : Nat) (msg : List UInt8)
    (hr : rate = shake128Rate ∨ rate = shake256Rate) :
    shakeFinalSpec rate (shakeAbsorbSliceSpec rate ShakeState.init msg) =
      { st := absorbSpec rate shakeDomain msg, pos := 0 } := by
  have hr_pos : 0 < rate := by rcases hr with rfl | rfl <;> decide
  let blocks := msg.length / rate
  let rem := msg.length - blocks * rate
  have hdiv := div_mul_le_and_rem_lt msg.length rate hr_pos
  have hmsg : msg = msg.take (blocks * rate) ++ (msg.drop (blocks * rate)).take rem := by
    have hrem_len : (msg.drop (blocks * rate)).length = rem := by
      simp only [List.length_drop]
      rfl
    rw [← hrem_len, List.take_length, List.take_append_drop]
  have hst_len :
    (absorbFullSpec rate msg blocks (List.replicate stateWords 0)).length = stateWords :=
    length_absorbFullSpec rate msg blocks _ (by simp)
  have hts : TailRateSpec rate (blocks * rate) msg.length := by
    rcases hr with rfl | rfl
    · exact ⟨by decide, by decide, by decide, hdiv.1, hdiv.2⟩
    · exact ⟨by decide, by decide, by decide, hdiv.1, hdiv.2⟩
  have habs :
    shakeAbsorbSliceSpec rate ShakeState.init msg =
      shakeAbsorbSliceSpec rate ShakeState.init
        (msg.take (blocks * rate) ++ (msg.drop (blocks * rate)).take rem) :=
    congrArg (shakeAbsorbSliceSpec rate ShakeState.init) hmsg
  have hdiv1 := hdiv.1
  have hdiv2 := hdiv.2
  have hsum : blocks * rate + rem ≤ msg.length := by
    dsimp only [blocks, rem]
    omega
  rw [habs, shakeAbsorbSliceSpec_append, shakeAbsorbSliceSpec_blocks rate blocks hr hdiv1,
    shakeAbsorbSliceSpec_partial rate (blocks * rate) rem hdiv2 hsum]
  simp only [shakeFinalSpec, absorbSpec]
  congr 2
  exact absorbTail_eq_xorBlock (blocks * rate) rate shakeDomain hst_len hts

private theorem shakeSqueezeSpec_add (rate m n : Nat) (s : ShakeState) :
    shakeSqueezeSpec rate (m + n) s =
      let r1 := shakeSqueezeSpec rate m s
      let r2 := shakeSqueezeSpec rate n r1.2
      (r1.1 ++ r2.1, r2.2) := by
  induction m generalizing s with
  | zero => simp [shakeSqueezeSpec]
  | succ k ih =>
    rw [Nat.succ_add]
    simp only [shakeSqueezeSpec]
    rcases hsb : shakeSqueezeByteSpec rate s with ⟨b, s1⟩
    simp only [ih s1, List.cons_append]

private theorem shakeSqueezeSpec_within_rate (rate n : Nat) (st : List UInt64) (hn : n ≤ rate) :
    shakeSqueezeSpec rate n { st := st, pos := 0 } = (stateBytes st n, { st := st, pos := n }) := by
  induction n with
  | zero => simp [shakeSqueezeSpec, stateBytes]
  | succ k ih =>
    rw [shakeSqueezeSpec_succ_right, ih (by omega)]
    have hne : (k == rate) = false := beq_false_of_ne (by omega)
    simp [shakeSqueezeByteSpec, hne, stateBytes_succ]

private theorem shakeSqueezeSpec_at_rate (rate n : Nat) (st : List UInt64) (hr : 0 < rate)
    (hn : 0 < n) :
    shakeSqueezeSpec rate n { st := st, pos := rate } =
      shakeSqueezeSpec rate n { st := keccakF1600Spec st, pos := 0 } := by
  cases n with
  | zero => omega
  | succ k =>
    have hne : (0 == rate) = false := beq_false_of_ne (by omega)
    simp [shakeSqueezeSpec, shakeSqueezeByteSpec, hne]

private theorem shakeSqueezeSpec_blocks (rate b : Nat) (st : List UInt64) (hr : 0 < rate) :
    shakeSqueezeSpec rate (b * rate) { st := st, pos := 0 } =
      (squeezeStream rate b st,
        if b = 0 then { st := st, pos := 0 }
        else { st := Nat.repeat keccakF1600Spec (b - 1) st, pos := rate }) := by
  induction b with
  | zero => simp [shakeSqueezeSpec, squeezeStream]
  | succ k ih =>
    rw [Nat.add_mul, Nat.one_mul, shakeSqueezeSpec_add, ih]
    cases k with
    | zero =>
      simp only [↓reduceIte, Nat.zero_add]
      rw [shakeSqueezeSpec_within_rate rate rate st (Nat.le_refl rate)]
      simp [squeezeStream, Nat.repeat]
    | succ m =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rw [shakeSqueezeSpec_at_rate rate rate _ hr hr,
        shakeSqueezeSpec_within_rate rate rate _ (Nat.le_refl rate),
        apply_repeat_succ keccakF1600Spec]
      simp [squeezeStream_succ]

/-- Streaming `shakeXofSpec` agrees with single-shot `spongeSpec` for SHAKE128 and SHAKE256. -/
public theorem shakeXofSpec_eq_spongeSpec (rate outLen : Nat) (inp : List UInt8)
    (hr : rate = shake128Rate ∨ rate = shake256Rate) :
    shakeXofSpec rate inp outLen = spongeSpec rate outLen shakeDomain inp := by
  have hr_pos : 0 < rate := by rcases hr with rfl | rfl <;> decide
  let st := absorbSpec rate shakeDomain inp
  let blocks := outLen / rate
  let rem := outLen - blocks * rate
  have hdiv := div_mul_le_and_rem_lt outLen rate hr_pos
  have hdiv1 := hdiv.1
  have hdiv2 := hdiv.2
  have heq : outLen = blocks * rate + rem := by
    dsimp only [blocks, rem]
    omega
  rw [shakeXofSpec, shakeFinal_absorb_eq_absorbSpec rate inp hr, spongeSpec,
    squeezeBytes_of_blocks_rem hr_pos hdiv2 heq st]
  have hsplit :
    (shakeSqueezeSpec rate outLen { st := st, pos := 0 }).1 =
      (shakeSqueezeSpec rate (blocks * rate + rem) { st := st, pos := 0 }).1 := by
    rw [heq]
  rw [hsplit, shakeSqueezeSpec_add, shakeSqueezeSpec_blocks rate blocks st hr_pos]
  by_cases hrem : 0 < rem
  · rw [ite_eq_left hrem]
    cases blocks with
    | zero =>
      simp only [↓reduceIte]
      rw [shakeSqueezeSpec_within_rate rate rem st (Nat.le_of_lt hdiv2)]
      rfl
    | succ m =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rw [shakeSqueezeSpec_at_rate rate rem _ hr_pos hrem,
        shakeSqueezeSpec_within_rate rate rem _ (Nat.le_of_lt hdiv2),
        apply_repeat_succ keccakF1600Spec]
  · have hrem0 : rem = 0 := by omega
    have hneg : ¬0 < outLen - outLen / rate * rate := by
      dsimp only [blocks, rem] at hrem
      exact hrem
    rw [ite_eq_right hneg, hrem0]
    simp [shakeSqueezeSpec]

/-- Streaming SHAKE128 equals `shake128Spec`. -/
public theorem shakeXofSpec_128 (inp : List UInt8) (outLen : Nat) :
    shakeXofSpec shake128Rate inp outLen = shake128Spec inp outLen :=
  shakeXofSpec_eq_spongeSpec shake128Rate outLen inp (Or.inl rfl)

/-- Streaming SHAKE256 equals `shake256Spec`. -/
public theorem shakeXofSpec_256 (inp : List UInt8) (outLen : Nat) :
    shakeXofSpec shake256Rate inp outLen = shake256Spec inp outLen :=
  shakeXofSpec_eq_spongeSpec shake256Rate outLen inp (Or.inr rfl)

/-- `shake256Spec inp outLen` produces exactly `outLen` bytes. -/
public theorem shake256Spec_length (inp : List UInt8) (outLen : Nat) :
    (shake256Spec inp outLen).length = outLen := by
  rw [← shakeXofSpec_256]
  exact shakeSqueezeSpec_length shake256Rate outLen _

/-! ## Constant-time incremental SHAKE sponge operations -/

set_option mp.autoProve false in
-- Absorb one byte into an active SHAKE sponge state, permuting on full-block boundaries.
public mp def shakeAbsorbByte (st : &mut Arr (Labeled ℓ UInt64) stateWords) (pos : &mut usize)
  (rate : usize) (b : Labeled ℓ UInt8) requires
  (rate = shake128Rate ∨ rate = shake256Rate) ∧ pos < rate ensures
  pos' < rate ∧
    ({ st := st'.toList, pos := pos' } : ShakeState) =
      shakeAbsorbByteSpec rate { st := st.toList, pos := pos } (UInt8.ofNat b) :
  Unit := do
  let w := pos / 8
  let sh := ((pos % 8) * 8).toUInt64
  st[w] := st[w] ^^^ (b.toUInt64 <<< sh)
  pos := pos + 1
  if pos == rate then
    keccakF1600 (&mut st)
    pos := 0

mp prove shakeAbsorbByte by
  intro st pos rate b
  mp_vcgen
  all_goals try exact trivial
  mp_case
    post.then =>
    simp only [shakeAbsorbByte.Pre, shakeAbsorbByte.Post, keccakF1600.Post, beq_iff_eq] at *
    refine ⟨by omega, ?_⟩
    simp only [shakeAbsorbByteSpec, xorLaneByte, beq_iff_eq, h_then, ↓reduceIte, h_keccakF1600,
      Vector.toList_set, UInt8.ofNat_toNat]
    rw [getD_toList st (pos / 8) (by omega) 0]
  mp_case post.else =>
    simp only [shakeAbsorbByte.Pre, shakeAbsorbByte.Post, beq_iff_eq] at *
    refine ⟨by omega, ?_⟩
    have hbne : (pos + 1 == rate) = false := beq_false_of_ne (by omega)
    simp only [shakeAbsorbByteSpec, xorLaneByte, hbne, Bool.false_eq_true, ↓reduceIte,
      Vector.toList_set, UInt8.ofNat_toNat]
    rw [getD_toList st (pos / 8) (by omega) 0]
  all_goals exfalso
  all_goals have _hs1 : ∀ x : Nat, Scalar.toNat x = x := fun _ => rfl
  all_goals have _hs2 : Scalar.bound Nat = sizeMax + 1 := rfl
  all_goals have _hmod : pos % 8 < 8 := Nat.mod_lt _ (by decide)
  all_goals
    try
      (have _hsh : (UInt64.ofNat (pos % 8 * 8)).toNat < 64 := by
          rw [UInt64.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          omega)
  all_goals
    simp_all [shakeAbsorbByte.Pre, Scalar.toNat_u64, sizeMax, shake128Rate, shake256Rate,
      stateWords]
  all_goals try omega

set_option mp.autoProve false in
-- Absorb a slice of at most `maxMsgLen` bytes into an active SHAKE sponge state.
public mp def shakeAbsorbSlice (st : &mut Arr (Labeled ℓ UInt64) stateWords) (pos : &mut usize)
  (rate : usize) (inp : &[Labeled ℓ UInt8]) requires
  (rate = shake128Rate ∨ rate = shake256Rate) ∧ pos < rate ∧ inp.len ≤ maxMsgLen ensures
  pos' < rate ∧
    ({ st := st'.toList, pos := pos' } : ShakeState) =
      shakeAbsorbSliceSpec rate { st := st.toList, pos := pos } inp.toList :
  Unit := do
  for i in 0...<min inp.len maxMsgLen
      invariant pref _ =>
      pos' < rate ∧
        ({ st := st'.toList, pos := pos' } : ShakeState) =
          shakeAbsorbSliceSpec rate { st := st.toList, pos := pos } (inp.toList.take pref.length) do
    shakeAbsorbByte (&mut st) (&mut pos) rate inp[i]

mp prove shakeAbsorbSlice by
  intro st pos rate inp
  mp_vcgen
  mp_case loop_entry.i =>
    simp only [shakeAbsorbSlice.Pre] at h_pre
    exact ⟨h_pre.2.1, by simp [shakeAbsorbSliceSpec]⟩
  mp_case loop_step.i.then =>
    have hlen := congrArg List.length hsplit
    simp only [List.length_append, List.length_cons] at hlen
    obtain ⟨rfl, _⟩ := Range.split_usize hsplit
    simp only [decide_eq_true_eq] at h_then
    refine ⟨hinv.1, ?_⟩
    rw [hinv.2, List.take_of_length_le h_then, List.take_of_length_le (by omega)]
  mp_case
    pre.Millipede.Lib.Crypto.Sha3.shakeAbsorbByte.else =>
    simp only [shakeAbsorbSlice.Pre, shakeAbsorbByte.Pre] at *
    exact ⟨h_pre.1, hinv.1, by omega⟩
  mp_case obligation.loop_step.i.else =>
    exfalso
    simp only [decide_eq_true_eq, Nat.not_le] at *
    omega
  mp_case loop_step.i.else =>
    obtain ⟨rfl, _⟩ := Range.split_usize hsplit
    simp only [decide_eq_true_eq, Nat.not_le, shakeAbsorbByte.Post] at *
    refine ⟨h_shakeAbsorbByte.1, ?_⟩
    rw [h_shakeAbsorbByte.2, hinv.2, List.length_append, List.length_singleton,
      list_take_succ_eq_append inp.toList pref.length (by omega), shakeAbsorbSliceSpec_append,
      shakeAbsorbSliceSpec_singleton]
    congr 1
    simp only [Nat.zero_add, UInt8.ofNat_toNat]
    exact (Vector.getElem_toList ..).symm
  mp_case loop_exit.i =>
    simp only [shakeAbsorbSlice.Pre, shakeAbsorbSlice.Post, Slice.len] at *
    simp only [Range.toList, List.length_map, List.length_range', Scalar.toNat, id_eq] at hinv
    refine ⟨hinv.1, ?_⟩
    rw [hinv.2, List.take_of_length_le (by omega)]
  all_goals
    exfalso
    simp only [decide_eq_true_eq, Nat.not_le] at *
    omega

set_option mp.autoProve false in
-- Apply SHAKE domain-separation padding (`0x1f`, `0x80`) and permute the sponge state.
public mp def shakeFinal (st : &mut Arr (Labeled ℓ UInt64) stateWords) (pos : &mut usize)
  (rate : usize) requires (rate = shake128Rate ∨ rate = shake256Rate) ∧ pos < rate ensures
  pos' = 0 ∧
    ({ st := st'.toList, pos := pos' } : ShakeState) =
      shakeFinalSpec rate { st := st.toList, pos := pos } :
  Unit := do
  let w := pos / 8
  let sh := ((pos % 8) * 8).toUInt64
  st[w] := st[w] ^^^ (shakeDomain.toUInt64 <<< sh)
  let lw := (rate - 1) / 8
  let lsh := (((rate - 1) % 8) * 8).toUInt64
  st[lw] := st[lw] ^^^ (padFinalBit.toUInt64 <<< lsh)
  keccakF1600 (&mut st)
  pos := 0

mp prove shakeFinal by
  intro st pos rate
  mp_vcgen
  all_goals try exact trivial
  mp_case post =>
    simp only [shakeFinal.Pre, shakeFinal.Post, keccakF1600.Post] at *
    refine ⟨trivial, ?_⟩
    simp only [shakeFinalSpec, xorLaneByte, shakeDomain, padFinalBit, h_keccakF1600]
    rw [getD_toList st (pos / 8) (by omega) 0, Vector.toList_set]
    have h1 :
      (st.set (pos / 8) (st[pos / 8] ^^^ (31 : UInt64) <<< UInt64.ofNat (pos % 8 * 8))
            (by omega))[(rate - 1) / 8]'(by omega) =
        (st.toList.set (pos / 8)
              (st[pos / 8] ^^^ (31 : UInt64) <<< UInt64.ofNat (pos % 8 * 8))).getD
          ((rate - 1) / 8) 0 := by
      rw [← getD_toList (st.set (pos / 8) _ _) ((rate - 1) / 8) (by omega) 0, Vector.toList_set]
    rw [h1, Vector.toList_set]
    rfl
  all_goals exfalso
  all_goals have _hs1 : ∀ x : Nat, Scalar.toNat x = x := fun _ => rfl
  all_goals have _hs2 : Scalar.bound Nat = sizeMax + 1 := rfl
  all_goals have _hmod : pos % 8 < 8 := Nat.mod_lt _ (by decide)
  all_goals
    try
      (have _hsh : (UInt64.ofNat (pos % 8 * 8)).toNat < 64 := by
          rw [UInt64.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          omega)
  all_goals
    simp_all [shakeFinal.Pre, Scalar.toNat_u64, sizeMax, shake128Rate, shake256Rate, stateWords]
  all_goals try (rcases h_pre.1 with rfl | rfl <;> decide)
  all_goals omega

private theorem nat_and_255_lt (x : Nat) : x &&& 255 < 256 :=
  Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

set_option mp.autoProve false in
-- Squeeze one byte from a finalized SHAKE sponge state, permuting when `pos = rate`.
public mp def shakeSqueezeByte (st : &mut Arr (Labeled ℓ UInt64) stateWords) (pos : &mut usize)
  (rate : usize) requires (rate = shake128Rate ∨ rate = shake256Rate) ∧ pos ≤ rate ensures
  pos' ≤ rate ∧
    (UInt8.ofNat result, ({ st := st'.toList, pos := pos' } : ShakeState)) =
      shakeSqueezeByteSpec rate { st := st.toList, pos := pos } :
  Labeled ℓ UInt8 := do
  if pos == rate then
    keccakF1600 (&mut st)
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
  mp_case
    post.then =>
    simp only [shakeSqueezeByte.Pre, shakeSqueezeByte.Post, keccakF1600.Post] at *
    refine ⟨by omega, ?_⟩
    simp only [shakeSqueezeByteSpec, stateByte, lane, h_then, ↓reduceIte, ← h_keccakF1600,
      UInt8.ofNat_toNat]
    rw [getD_toList _ (0 / 8) (by decide) 0]
  mp_case post.else =>
    simp only [shakeSqueezeByte.Pre, shakeSqueezeByte.Post, beq_iff_eq] at *
    have hbne : (pos == rate) = false := beq_false_of_ne (by omega)
    refine ⟨by omega, ?_⟩
    simp only [shakeSqueezeByteSpec, stateByte, lane, hbne, Bool.false_eq_true, ↓reduceIte,
      UInt8.ofNat_toNat]
    rw [getD_toList st (pos / 8) (by omega) 0]
  all_goals exfalso
  all_goals try dsimp at *
  all_goals have _hs1 : ∀ x : Nat, Scalar.toNat x = x := fun _ => rfl
  all_goals have _hs2 : Scalar.bound Nat = sizeMax + 1 := rfl
  all_goals have _hmod : pos % 8 < 8 := Nat.mod_lt _ (by decide)
  all_goals
    try
      (have _hsh : (UInt64.ofNat (pos % 8 * 8)).toNat < 64 := by
          rw [UInt64.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          omega)
  all_goals
    simp_all [shakeSqueezeByte.Pre, Scalar.toNat_u64, nat_and_255_lt, sizeMax, shake128Rate,
      shake256Rate, stateWords]
  all_goals try omega

set_option mp.autoProve false in
-- Squeeze `out.len` bytes from a finalized SHAKE sponge state into `out`.
public mp def shakeSqueezeSlice (st : &mut Arr (Labeled ℓ UInt64) stateWords) (pos : &mut usize)
  (rate : usize) (out : &mut [Labeled ℓ UInt8]) requires
  (rate = shake128Rate ∨ rate = shake256Rate) ∧ pos ≤ rate ∧ out.len ≤ maxOutLen ensures
  pos' ≤ rate ∧
    ({ st := st'.toList, pos := pos' } : ShakeState) =
      (shakeSqueezeSpec rate out.len { st := st.toList, pos := pos }).2 ∧
    out'.toList = (shakeSqueezeSpec rate out.len { st := st.toList, pos := pos }).1 :
  Unit := do
  for i in 0...<min out.len maxOutLen
      invariant pref _ =>
      pos' ≤ rate ∧
        ({ st := st'.toList, pos := pos' } : ShakeState) =
          (shakeSqueezeSpec rate (min pref.length out.len) { st := st.toList, pos := pos }).2 ∧
        out'.toList.take (min pref.length out.len) =
          (shakeSqueezeSpec rate (min pref.length out.len) { st := st.toList, pos := pos }).1 do
    out[i] := shakeSqueezeByte (&mut st) (&mut pos) rate

/-- Proof-only evidence for one active output-byte step of `shakeSqueezeSlice`. -/
private structure SqueezeStepHyps (rate k : Nat) (s0 s1 s2 : ShakeState) (outList : List UInt8)
    (b : UInt8) : Prop where
  /-- Current index fits in `outList`. -/
  hk : k < outList.length
  /-- Sponge state matches `k` squeezed bytes. -/
  hst : s1 = (shakeSqueezeSpec rate k s0).2
  /-- Prefix matches the first `k` squeezed bytes. -/
  hout : outList.take k = (shakeSqueezeSpec rate k s0).1
  /-- Next byte and state match `shakeSqueezeByteSpec`. -/
  hstep : (b, s2) = shakeSqueezeByteSpec rate s1

private theorem shakeSqueezeSlice_step {rate k : Nat} {s0 s1 s2 : ShakeState} {outList : List UInt8}
    {b : UInt8} (h : SqueezeStepHyps rate k s0 s1 s2 outList b) :
    s2 = (shakeSqueezeSpec rate (k + 1) s0).2 ∧
      (outList.set k b).take (k + 1) = (shakeSqueezeSpec rate (k + 1) s0).1 := by
  have hsq := shakeSqueezeSpec_succ_right rate k s0
  have hsb := h.hstep
  rw [h.hst] at hsb
  refine ⟨?_, ?_⟩
  · rw [hsq]
    simpa using congrArg Prod.snd hsb
  · rw [hsq, list_take_set_eq_take_append outList k b h.hk, h.hout]
    simpa using congrArg (fun x => (shakeSqueezeSpec rate k s0).1 ++ [x]) (congrArg Prod.fst hsb)

mp prove shakeSqueezeSlice by
  intro st pos rate out
  mp_vcgen
  all_goals have := out.bounded
  all_goals try (obtain ⟨rfl, _⟩ := Range.split_usize hsplit)
  mp_case loop_entry.i =>
    simp only [shakeSqueezeSlice.Pre] at h_pre
    exact ⟨h_pre.2.1, rfl, by simp [shakeSqueezeSpec]⟩
  mp_case
    pre.Millipede.Lib.Crypto.Sha3.shakeSqueezeByte =>
    simp only [shakeSqueezeSlice.Pre, shakeSqueezeByte.Pre] at *
    exact ⟨h_pre.1, hinv.1, by omega⟩
  mp_case loop_step.i.then =>
    have hlen := congrArg List.length hsplit
    simp only [List.length_append, List.length_cons] at hlen
    simp only [decide_eq_true_eq] at *
    have hmin1 : min pref.length out.toList.length = out.toList.length := Nat.min_eq_right h_then
    have hmin2 :
      min ({ lo := 0, hi := maxOutLen } : Range Nat).toList.length out.toList.length =
        out.toList.length := by
      simp only [Range.toList, List.length_map, List.length_range', Scalar.toNat, id_eq, maxOutLen]
      exact Nat.min_eq_right (by omega)
    rw [hmin1] at hinv
    rw [hmin2]
    exact hinv
  mp_case obligation.loop_step.i.else =>
    exfalso
    simp only [decide_eq_true_eq, Nat.not_le] at *
    omega
  mp_case
    loop_step.i.else =>
    simp only [decide_eq_true_eq, Nat.not_le, shakeSqueezeByte.Post, sizeMax] at *
    have hmin1 : min pref.length out.toList.length = pref.length := Nat.min_eq_left (by omega)
    have hmin2 : min (pref ++ [pref.length]).length out.toList.length = pref.length + 1 := by
      simp only [List.length_append, List.length_singleton]
      exact Nat.min_eq_left (by omega)
    rw [hmin1] at hinv
    rw [hmin2]
    have hstep :=
      shakeSqueezeSlice_step
        ⟨by
          simp only [Vector.length_toList]
          omega, hinv.2.1, hinv.2.2, by simpa only [UInt8.ofNat_toNat] using h_shakeSqueezeByte.2⟩
    rw [Vector.toList_set, Nat.zero_add]
    exact ⟨h_shakeSqueezeByte.1, hstep.1, hstep.2⟩
  mp_case
    loop_exit.i =>
    simp only [shakeSqueezeSlice.Pre, shakeSqueezeSlice.Post, Slice.len] at *
    simp only [Range.toList, List.length_map, List.length_range', Scalar.toNat, id_eq] at hinv
    rcases h_pre with ⟨_, _, hrest⟩
    have hmin : min maxOutLen out.toList.length = out.toList.length := Nat.min_eq_right hrest.1
    rw [hmin] at hinv
    have htake : out'.toList.take out.toList.length = out'.toList :=
      List.take_of_length_le (by simp [Vector.length_toList])
    rw [htake] at hinv
    exact ⟨hinv.1, hinv.2.1, hinv.2.2⟩
  all_goals
    exfalso
    simp only [shakeSqueezeSlice.Pre, Slice.len, sizeMax, maxOutLen, decide_eq_true_eq,
      Nat.not_le] at *
    omega

end Millipede.Lib.Crypto.Sha3

mp unit

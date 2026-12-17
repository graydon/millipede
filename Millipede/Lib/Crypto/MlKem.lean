module
public import Millipede.Meta
public import Millipede.Lib.Crypto.MlKemNtt

open Millipede
open Millipede.Lib.Crypto.MlKem

set_option experimental.vcgen true
set_option mp.constantTime true

/-!
# Constant-time FIPS 203 ML-KEM-768

Self-contained constant-time ML-KEM-768 implementation in Millipede:
- Minimal Keccak-f[1600] sponge with SHA3-256, SHA3-512, SHAKE128, and SHAKE256
- Constant-time `Compress_d`, `Decompress_d`, `ByteEncode_d`, `ByteDecode_d`, `SamplePolyCBD_2`, and public `SampleNTT`
- K-PKE (`KeyGen`, `Encrypt`, `Decrypt`) and ML-KEM-768 (`KeyGen_internal`, `Encaps_internal`, `Decaps_internal`)
  with public key modulus validation, decapsulation key hash verification, and branchless implicit rejection.
-/

namespace Millipede.Lib.Crypto.MlKem

-- Secrecy label variable for constant-time polymorphic helpers.
variable {ℓ : Secrecy}

/-! ## Keccak-f[1600] and FIPS 202 sponge -/

-- Keccak-f[1600] 24 round constants.
mp table keccakRC : Arr UInt64 24 := #v[
  0x0000000000000001, 0x0000000000008082, 0x800000000000808a, 0x8000000080008000,
  0x000000000000808b, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
  0x000000000000008a, 0x0000000000000088, 0x0000000080008009, 0x000000008000000a,
  0x000000008000808b, 0x800000000000008b, 0x8000000000008089, 0x8000000000008003,
  0x8000000000008002, 0x8000000000000080, 0x000000000000800a, 0x800000008000000a,
  0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008
]

-- Keccak-f[1600] rho rotation offsets.
mp table keccakRho : Arr UInt64 24 := #v[
  1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 2, 14,
  27, 41, 56, 8, 25, 43, 62, 18, 39, 61, 20, 44
]

-- Keccak-f[1600] pi lane permutation indices.
mp table keccakPi : Arr UInt64 24 := #v[
  10, 7, 11, 17, 18, 3, 5, 16, 8, 21, 24, 4,
  15, 23, 19, 13, 12, 2, 20, 14, 22, 9, 6, 1
]

private theorem keccakRho_bounds :
    ∀ i : Fin 24, 0 < (keccakRho[i.val]).toNat ∧ (keccakRho[i.val]).toNat < 64 := by
  decide

private theorem keccakPi_bounds : ∀ i : Fin 24, (keccakPi[i.val]).toNat < 25 := by
  decide

private theorem keccakRho_lt (i : Nat) (hi : i < 24) :
    0 < (keccakRho[i]'hi).toNat ∧ (keccakRho[i]'hi).toNat < 64 :=
  keccakRho_bounds ⟨i, hi⟩

private theorem keccakPi_lt (i : Nat) (hi : i < 24) :
    (keccakPi[i]'hi).toNat < 25 :=
  keccakPi_bounds ⟨i, hi⟩

private theorem and_ff_lt (w : UInt64) : (w &&& 0xFF).toNat < 256 := by
  rw [UInt64.toNat_and, show (0xFF : UInt64).toNat = 2 ^ 8 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (by decide)

set_option mp.autoProve false in
-- Truncate the low 8 bits of a 64-bit word without triggering overflow VCs.
mp def inline toByteMask (w : Labeled ℓ UInt64)
    ensures True : Labeled ℓ UInt8 :=
  (w &&& 0xFF).toUInt8

mp prove toByteMask by
  intro w
  mp_vcgen
  all_goals
    first
    | trivial
    | (exfalso; have := and_ff_lt w; contradiction)

-- Rotate a 64-bit word left by `0 < r < 64` bits.
mp def inline rotl64 (x : Labeled ℓ UInt64) (r : UInt64)
    requires 0 < r ∧ r < 64
    ensures True : Labeled ℓ UInt64 :=
  (x <<< r) ||| (x >>> (64 -% r))

-- Keccak theta step over 25 state lanes.
mp def keccakTheta (st : &mut Arr (Labeled ℓ UInt64) 25)
    ensures True : Unit := do
  let mut bc : Arr (Labeled ℓ UInt64) 5 := .replicate _ 0
  for i in 0...<5 do
    bc[i] := st[i] ^^^ st[i + 5] ^^^ st[i + 10] ^^^ st[i + 15] ^^^ st[i + 20]
  for i in 0...<5 do
    let t := bc[(i + 4) % 5] ^^^ rotl64 (bc[(i + 1) % 5]) 1
    for j in 0...<5 do
      st[5 * j + i] := st[5 * j + i] ^^^ t

set_option mp.autoProve false in
-- Keccak rho + pi permutation step over 24 lanes.
mp def keccakRhoPi (rhoTab piTab : &Arr UInt64 24) (st : &mut Arr (Labeled ℓ UInt64) 25)
    requires rhoTab = keccakRho ∧ piTab = keccakPi
    ensures True : Unit := do
  let mut t := st[1]
  for i in 0...<24 invariant _ _ => True do
    let piIdx := piTab[i]
    let j : usize := piIdx.toUsize
    let bc0 := st[j]
    st[j] := rotl64 t (rhoTab[i])
    t := bc0

mp prove keccakRhoPi by
  mp_vcgen
  all_goals try simp only [keccakRhoPi.Pre, keccakRhoPi.Post, rotl64.Pre, sizeMax] at *
  all_goals try obtain ⟨hrho, hpi⟩ := h_pre
  all_goals try subst hrho
  all_goals try subst hpi
  all_goals try obtain ⟨rfl, _⟩ := Range.split_usize (n := 24) ‹_ = _ ++ _ :: _›
  all_goals
    first
    | trivial
    | (exfalso; omega)
    | (have := keccakRho_lt pref.length (by omega); omega)
    | (have := keccakPi_lt pref.length (by omega); omega)

-- Keccak chi non-linear step over 25 state lanes.
mp def keccakChi (st : &mut Arr (Labeled ℓ UInt64) 25)
    ensures True : Unit := do
  let mut bc : Arr (Labeled ℓ UInt64) 5 := .replicate _ 0
  for r5 in 0...<5 do
    let base := 5 * r5
    for i in 0...<5 do
      bc[i] := st[base + i]
    for i in 0...<5 do
      st[base + i] := bc[i] ^^^ ((0xFFFFFFFFFFFFFFFF ^^^ bc[(i + 1) % 5]) &&& bc[(i + 2) % 5])

-- Keccak-f[1600] 24-round permutation over 25 state lanes.
mp def keccakF (st : &mut Arr (Labeled ℓ UInt64) 25)
    ensures True : Unit := do
  let rcTab := keccakRC.make ()
  let rhoTab := keccakRho.make ()
  let piTab := keccakPi.make ()
  for r in 0...<24 do
    keccakTheta (&mut st)
    keccakRhoPi (&rhoTab) (&piTab) (&mut st)
    keccakChi (&mut st)
    let rc : Labeled ℓ UInt64 := rcTab[r]
    st[0] := st[0] ^^^ rc

-- XOR a single byte into the Keccak state at byte position `pos < 200`.
mp def inline keccakXorByte (st : &mut Arr (Labeled ℓ UInt64) 25) (pos : usize) (b : Labeled ℓ UInt8)
    requires pos < 200
    ensures True : Unit := do
  let lane : usize := pos / 8
  let sh : UInt64 := ((pos % 8).toUInt64) <<< 3
  st[lane] := st[lane] ^^^ (b.toUInt64 <<< sh)

set_option mp.autoProve false in
-- Absorb a byte slice into the Keccak sponge at `rate`, returning updated `pos < rate`.
mp def keccakAbsorb (st : &mut Arr (Labeled ℓ UInt64) 25) (pos rate : usize)
    (data : &[Labeled ℓ UInt8])
    requires pos < rate ∧ 0 < rate ∧ rate ≤ 200 ∧ data.len ≤ 65536
    ensures result < rate : usize := do
  let mut p := pos
  for i in 0...<min data.len 65536 invariant _ _ => p' < rate do
    keccakXorByte (&mut st) p (data[i])
    p := p + 1
    if p == rate then
      keccakF (&mut st)
      p := 0
  return p

mp prove keccakAbsorb by
  mp_vcgen
  all_goals try have := Range.split_usize (n := 65536) ‹_ = _ ++ _ :: _›
  all_goals try simp only [keccakAbsorb.Pre, keccakAbsorb.Post, keccakXorByte.Pre,
    keccakF.Pre, Slice.len, sizeMax, Scalar.toNat_usize, Scalar.bound_usize] at *
  all_goals
    first
    | trivial
    | (exfalso; omega)
    | omega
    | grind

-- Pad with domain separator `dom` and `0x80` and permute once.
mp def keccakFinalize (st : &mut Arr (Labeled ℓ UInt64) 25) (pos rate : usize) (dom : UInt8)
    requires pos < rate ∧ 0 < rate ∧ rate ≤ 200
    ensures True : Unit := do
  let d : Labeled ℓ UInt8 := dom
  let hi : Labeled ℓ UInt8 := 0x80
  keccakXorByte (&mut st) pos d
  keccakXorByte (&mut st) (rate - 1) hi
  keccakF (&mut st)

-- Squeeze `out.len ≤ 200` bytes from the Keccak state.
mp def keccakSqueeze (st : &Arr (Labeled ℓ UInt64) 25) (out : &mut [Labeled ℓ UInt8])
    requires out.len ≤ 200
    ensures True : Unit := do
  for i in 0...<min out.len 200 do
    let lane : usize := i / 8
    let sh : UInt64 := ((i % 8).toUInt64) <<< 3
    out[i] := toByteMask (st[lane] >>> sh)

-- SHA3-256 hash (`H` in FIPS 203).
mp def sha3_256 (inp : &[Labeled ℓ UInt8]) (out : &mut Arr (Labeled ℓ UInt8) 32)
    requires inp.len ≤ 65536
    ensures True : Unit := do
  let mut st : Arr (Labeled ℓ UInt64) 25 := .replicate _ 0
  let p := keccakAbsorb (&mut st) 0 136 inp
  keccakFinalize (&mut st) p 136 0x06
  keccakSqueeze (&st) (&mut out[0...<32])

-- Two-part SHA3-512 hash (`G` in FIPS 203).
mp def sha3_512Two (in1 in2 : &[Labeled ℓ UInt8]) (out : &mut Arr (Labeled ℓ UInt8) 64)
    requires in1.len ≤ 65536 ∧ in2.len ≤ 65536
    ensures True : Unit := do
  let mut st : Arr (Labeled ℓ UInt64) 25 := .replicate _ 0
  let p1 := keccakAbsorb (&mut st) 0 72 in1
  let p2 := keccakAbsorb (&mut st) p1 72 in2
  keccakFinalize (&mut st) p2 72 0x06
  keccakSqueeze (&st) (&mut out[0...<64])

-- Two-part SHAKE256 output up to 136 bytes (`J` and `PRF_2` in FIPS 203).
mp def shake256Two (in1 in2 : &[Labeled ℓ UInt8]) (out : &mut [Labeled ℓ UInt8])
    requires in1.len ≤ 65536 ∧ in2.len ≤ 65536 ∧ out.len ≤ 136
    ensures True : Unit := do
  let mut st : Arr (Labeled ℓ UInt64) 25 := .replicate _ 0
  let p1 := keccakAbsorb (&mut st) 0 136 in1
  let p2 := keccakAbsorb (&mut st) p1 136 in2
  keccakFinalize (&mut st) p2 136 0x1F
  keccakSqueeze (&st) out

-- Initialize and pad a SHAKE128 state with `rho || j || i` for `SampleNTT`.
mp def shake128Init (rho : &Arr UInt8 32) (j i : UInt8) (st : &mut Arr UInt64 25)
    ensures True : Unit := do
  for k in 0...<25 do st[k] := 0
  let suffix : Arr UInt8 2 := #v[j, i]
  let p1 := keccakAbsorb (&mut st) 0 168 (&rho[0...<32])
  let p2 := keccakAbsorb (&mut st) p1 168 (&suffix[0...<2])
  keccakFinalize (&mut st) p2 168 0x1F

/-! ## Compression, decompression, and serialization -/

-- Pure FIPS 203 `Compress_d` specification.
@[expose] public def compressSpec (d x : Nat) : Nat :=
  ((x * 2 ^ d + 1664) / q) % 2 ^ d

-- Pure FIPS 203 `Decompress_d` specification.
@[expose] public def decompressSpec (d y : Nat) : Nat :=
  (y * q + 2 ^ (d - 1)) / 2 ^ d

-- Compressed values fit in `d` bits.
public theorem compressSpec_lt (d x : Nat) : compressSpec d x < 2 ^ d :=
  Nat.mod_lt _ (Nat.two_pow_pos d)

-- Decompressed values for `d ≤ 12` are reduced modulo `3329`.
public theorem decompressSpec_lt {d y : Nat} (hd12 : d ≤ 12) (hy : y < 2 ^ d) :
    decompressSpec d y < q := by
  unfold decompressSpec q
  have h1 : y * 3329 + 3329 ≤ 2 ^ d * 3329 := by
    have hm := Nat.mul_le_mul_right 3329 hy
    rw [Nat.succ_mul] at hm; exact hm
  have h2 : 2 ^ (d - 1) ≤ 2 ^ 11 := Nat.pow_le_pow_right (by decide) (by omega)
  have h2048 : 2 ^ 11 = 2048 := rfl
  exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos d)).mpr (by rw [Nat.mul_comm]; omega)

private theorem pow_two_eq (d : Nat) (hd : 1 ≤ d) : 2 ^ d = 2 * 2 ^ (d - 1) := by
  cases d with
  | zero => contradiction
  | succ k => rw [Nat.succ_sub_one, Nat.pow_succ, Nat.mul_comm]

-- Round-trip identity `Compress_d (Decompress_d y) = y` for `1 ≤ d ≤ 10`.
public theorem compress_decompress_id {d y : Nat} (hd1 : 1 ≤ d) (hd10 : d ≤ 10) (hy : y < 2 ^ d) :
    compressSpec d (decompressSpec d y) = y := by
  unfold compressSpec decompressSpec q
  have hpow : 2 ^ d = 2 * 2 ^ (d - 1) := pow_two_eq d hd1
  have hle512 : 2 ^ (d - 1) ≤ 2 ^ 9 := Nat.pow_le_pow_right (by decide) (by omega)
  have h512 : 2 ^ 9 = 512 := rfl
  let x := (y * 3329 + 2 ^ (d - 1)) / 2 ^ d
  have hx_mul : x * 2 ^ d ≤ y * 3329 + 2 ^ (d - 1) := by
    rw [Nat.mul_comm]; exact Nat.mul_div_le _ _
  have hx_lt : y * 3329 + 2 ^ (d - 1) < (x + 1) * 2 ^ d := by
    rw [Nat.mul_comm (x + 1)]; exact Nat.lt_mul_div_succ _ (Nat.two_pow_pos d)
  rw [Nat.add_mul, Nat.one_mul] at hx_lt
  have hlo : y * 3329 ≤ x * 2 ^ d + 1664 := by omega
  have hhi : x * 2 ^ d + 1664 < (y + 1) * 3329 := by rw [Nat.add_mul, Nat.one_mul]; omega
  have hdiv : (x * 2 ^ d + 1664) / 3329 = y := by
    rw [Nat.div_eq_iff (by decide)]
    exact ⟨hlo, by omega⟩
  change (x * 2 ^ d + 1664) / 3329 % 2 ^ d = y
  rw [hdiv, Nat.mod_eq_of_lt hy]

private theorem compress_barrett_exact (n : Nat) (hn : n ≤ 13785388) :
    (n * 5160670) / 2 ^ 34 = n / q := by
  have hmul : 5160670 * q = 2 ^ 34 + 1246 := by decide
  have hr : n % q < q := Nat.mod_lt n (by unfold q; decide)
  have hq : n / q ≤ 4140 := by unfold q at *; omega
  let q' := n / q
  let r' := n % q
  have hn_eq : n = q * q' + r' := (Nat.div_add_mod n q).symm
  have hprod : n * 5160670 = 2 ^ 34 * q' + (1246 * q' + 5160670 * r') := by
    calc n * 5160670
        = (q * q' + r') * 5160670 := congrArg (· * 5160670) hn_eq
      _ = q' * (5160670 * q) + 5160670 * r' := by
          rw [Nat.add_mul, Nat.mul_comm q q', Nat.mul_assoc, Nat.mul_comm q 5160670, Nat.mul_comm r' 5160670]
      _ = q' * (2 ^ 34 + 1246) + 5160670 * r' := by rw [hmul]
      _ = 2 ^ 34 * q' + (1246 * q' + 5160670 * r') := by
          rw [Nat.mul_add, Nat.mul_comm q' (2 ^ 34), Nat.mul_comm q' 1246, Nat.add_assoc]
  have hr' : r' < 3329 := hr
  have hq' : q' ≤ 4140 := hq
  have hrem : 1246 * q' + 5160670 * r' < 2 ^ 34 := by omega
  rw [hprod, Nat.mul_add_div (by decide), Nat.div_eq_of_lt hrem, Nat.add_zero]

private theorem toNat_compressD (d x : UInt64) (hd : d.toNat ≤ 12) (hx : x.toNat < q) :
    (((((x <<< d) + 1664) * 5160670) >>> 34) &&& ((1 <<< d) - 1)).toNat < 2 ^ d.toNat ∧
    (((((x <<< d) + 1664) * 5160670) >>> 34) &&& ((1 <<< d) - 1)).toNat = compressSpec d.toNat x.toNat := by
  unfold q at hx
  have h2d_le : 2 ^ d.toNat ≤ 4096 :=
    Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) hd) (by decide)
  have h2d_pos : 0 < 2 ^ d.toNat := Nat.two_pow_pos d.toNat
  have hd_lt64 : d.toNat % 64 = d.toNat := Nat.mod_eq_of_lt (by omega)
  have hmul_le : x.toNat * 2 ^ d.toNat ≤ 3328 * 4096 := Nat.mul_le_mul (by omega) h2d_le
  have hsh : (x <<< d).toNat = x.toNat * 2 ^ d.toNat := by
    rw [UInt64.toNat_shiftLeft, hd_lt64, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  have h1664 : (1664 : UInt64).toNat = 1664 := rfl
  have hnum : (((x <<< d) + 1664) : UInt64).toNat = x.toNat * 2 ^ d.toNat + 1664 := by
    rw [UInt64.toNat_add, hsh, h1664]; exact Nat.mod_eq_of_lt (by omega)
  have h516 : (5160670 : UInt64).toNat = 5160670 := rfl
  have hprod_le : (x.toNat * 2 ^ d.toNat + 1664) * 5160670 ≤ (3328 * 4096 + 1664) * 5160670 :=
    Nat.mul_le_mul_right _ (by omega)
  have hprod_lt : (x.toNat * 2 ^ d.toNat + 1664) * 5160670 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt hprod_le (by decide)
  have hprod : ((((x <<< d) + 1664) * 5160670) : UInt64).toNat = (x.toNat * 2 ^ d.toNat + 1664) * 5160670 := by
    rw [UInt64.toNat_mul, hnum, h516]; exact Nat.mod_eq_of_lt hprod_lt
  have h34 : (34 : UInt64).toNat % 64 = 34 := rfl
  have hle_n : x.toNat * 2 ^ d.toNat + 1664 ≤ 13785388 :=
    Nat.le_trans (Nat.add_le_add_right hmul_le 1664) (by decide)
  have hq : (((((x <<< d) + 1664) * 5160670) >>> 34) : UInt64).toNat = (x.toNat * 2 ^ d.toNat + 1664) / q := by
    rw [UInt64.toNat_shiftRight, hprod, h34, Nat.shiftRight_eq_div_pow]
    exact compress_barrett_exact (x.toNat * 2 ^ d.toNat + 1664) hle_n
  have h1sh : ((1 : UInt64) <<< d).toNat = 2 ^ d.toNat := by
    rw [UInt64.toNat_shiftLeft, hd_lt64, Nat.shiftLeft_eq, show (1 : UInt64).toNat = 1 from rfl,
      Nat.one_mul, Nat.mod_eq_of_lt (by omega)]
  have hmask : (((1 : UInt64) <<< d) - 1 : UInt64).toNat = 2 ^ d.toNat - 1 := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [h1sh, show (1 : UInt64).toNat = 1 from rfl]; exact h2d_pos)),
      h1sh, show (1 : UInt64).toNat = 1 from rfl]
  have hand : (((((x <<< d) + 1664) * 5160670) >>> 34 &&& ((1 <<< d) - 1) : UInt64).toNat) =
      (((x.toNat * 2 ^ d.toNat + 1664) / q) &&& (2 ^ d.toNat - 1)) := by
    rw [UInt64.toNat_and, hq, hmask]
  rw [hand, Nat.and_two_pow_sub_one_eq_mod]
  exact ⟨Nat.mod_lt _ h2d_pos, rfl⟩

set_option mp.autoProve false in
-- Constant-time FIPS 203 `Compress_d` via exact Barrett division for `d ∈ {1, 4, 10, 12}`.
public mp def inline compressD (d : UInt64) (x : Labeled ℓ UInt64)
    requires (d = 1 ∨ d = 4 ∨ d = 10 ∨ d = 12) ∧ x < q
    ensures result < 2 ^ d ∧ result = compressSpec d x : Labeled ℓ UInt64 :=
  ((((x <<< d) +% 1664) *% 5160670) >>> 34) &&& ((1 <<< d) -% 1)

mp prove compressD by
  intro d x
  vcgen [compressD]
  all_goals simp only [compressD.Pre, compressD.Post, Scalar.toNat] at *
  · rcases ‹(_ = _ ∨ _) ∧ _› with ⟨hd, hx⟩
    have h12 : d.toNat ≤ 12 := by rcases hd with h | h | h | h <;> omega
    exact toNat_compressD d x h12 hx
  all_goals
    exfalso
    have h34 : (34 : UInt64).toNat = 34 := rfl
    rcases ‹(_ = _ ∨ _) ∧ _› with ⟨hd, _⟩
    rcases hd with h | h | h | h <;> omega

private theorem toNat_decompressD (d y : UInt64) (hd1 : 1 ≤ d.toNat) (hd12 : d.toNat ≤ 12)
    (hy : y.toNat < 2 ^ d.toNat) :
    ((y * qU64 + ((1 : UInt64) <<< (d - 1))) >>> d).toNat < q ∧
    ((y * qU64 + ((1 : UInt64) <<< (d - 1))) >>> d).toNat = decompressSpec d.toNat y.toNat := by
  have h2d_le : 2 ^ d.toNat ≤ 4096 :=
    Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) hd12) (by decide)
  have hdm1_le : d.toNat - 1 ≤ 11 := by omega
  have h2dm1_le : 2 ^ (d.toNat - 1) ≤ 2048 :=
    Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) hdm1_le) (by decide)
  have hdm1 : (d - 1 : UInt64).toNat = d.toNat - 1 := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [show (1 : UInt64).toNat = 1 from rfl]; exact hd1)),
      show (1 : UInt64).toNat = 1 from rfl]
  have hdm1_mod : (d - 1 : UInt64).toNat % 64 = d.toNat - 1 := by
    rw [hdm1]; exact Nat.mod_eq_of_lt (by omega)
  have hsh : ((1 : UInt64) <<< (d - 1)).toNat = 2 ^ (d.toNat - 1) := by
    rw [UInt64.toNat_shiftLeft, hdm1_mod, Nat.shiftLeft_eq,
      show (1 : UInt64).toNat = 1 from rfl, Nat.one_mul, Nat.mod_eq_of_lt (by omega)]
  have hq : qU64.toNat = 3329 := rfl
  have hmul_le : y.toNat * 3329 ≤ 4095 * 3329 := Nat.mul_le_mul (by omega) (by decide)
  have hmul : (y * qU64 : UInt64).toNat = y.toNat * 3329 := by
    rw [UInt64.toNat_mul, hq]; exact Nat.mod_eq_of_lt (by omega)
  have hadd : ((y * qU64 + ((1 : UInt64) <<< (d - 1))) : UInt64).toNat = y.toNat * 3329 + 2 ^ (d.toNat - 1) := by
    rw [UInt64.toNat_add, hmul, hsh]; exact Nat.mod_eq_of_lt (by omega)
  have hres : ((y * qU64 + ((1 : UInt64) <<< (d - 1))) >>> d : UInt64).toNat = decompressSpec d.toNat y.toNat := by
    rw [UInt64.toNat_shiftRight, hadd, Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow]
    rfl
  rw [hres]
  exact ⟨decompressSpec_lt hd12 hy, rfl⟩

set_option mp.autoProve false in
-- Constant-time FIPS 203 `Decompress_d` for `1 ≤ d ≤ 12`.
public mp def inline decompressD (d : UInt64) (y : Labeled ℓ UInt64)
    requires 1 ≤ d ∧ d ≤ 12 ∧ y < 2 ^ d
    ensures result < q ∧ result = decompressSpec d y : Labeled ℓ UInt64 :=
  (y *% qU64 +% (1 <<< (d -% 1))) >>> d

mp prove decompressD by
  intro d y
  vcgen [decompressD]
  all_goals simp only [decompressD.Pre, decompressD.Post, Scalar.toNat] at *
  · rcases ‹1 ≤ d.toNat ∧ _› with ⟨hd1, hd12, hy⟩
    exact toNat_decompressD d y hd1 hd12 hy
  all_goals
    exfalso
    rcases ‹1 ≤ d.toNat ∧ _› with ⟨hd1, _, _⟩
    have hdm1 : (d - 1 : UInt64).toNat = d.toNat - 1 := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [show (1 : UInt64).toNat = 1 from rfl]; exact hd1)),
        show (1 : UInt64).toNat = 1 from rfl]
    omega

set_option mp.autoProve false in
-- Fill a polynomial with zeros (`PolyBound` postcondition).
mp def zeroPoly (f : &mut Poly ℓ)
    ensures PolyBound f' : Unit := do
  for k in 0...<256 invariant pref _ => ∀ m (hm : m < 256), m < pref.length → f'[m].toNat < q do
    f[k] := 0

mp prove zeroPoly by
  mp_vcgen
  all_goals try have := Range.split_usize (n := 256) ‹_ = _ ++ _ :: _›
  all_goals try simp only [Scalar.bound_usize, sizeMax, id_eq] at *
  all_goals
    first
    | (simp only [zeroPoly.Post, PolyBound, length_range_usize] at *; intro m hm; exact hinv m hm (by omega))
    | (intro m _hm hlt; simp only [List.length_nil] at hlt; omega)
    | (simp only [List.length_nil] at *; omega)
    | (intro m hm hlt; simp only [Vector.getElem_set, List.length_append, List.length_singleton] at *
       split
       · simp
       · exact hinv m hm (by omega))
    | (exfalso; omega)

-- Encode a polynomial in 12-bit form (`ByteEncode_12`).
public mp def byteEncode12 (f : &Poly ℓ) (out : &mut [Labeled ℓ UInt8])
    requires out.len == 384
    ensures True : Unit := do
  for i in 0...<128 do
    let t0 := f[2 * i]
    let t1 := f[2 * i + 1]
    out[3 * i] := toByteMask t0
    out[3 * i + 1] := toByteMask (((t0 >>> 8) &&& 0x0F) ||| ((t1 &&& 0x0F) <<< 4))
    out[3 * i + 2] := toByteMask (t1 >>> 4)

set_option mp.autoProve false in
-- Decode a 12-bit polynomial (`ByteDecode_12`), reducing modulo `q` cleanly via `condSubQ`.
public mp def byteDecode12 (inp : &[Labeled ℓ UInt8]) (f : &mut Poly ℓ)
    requires inp.len == 384
    ensures PolyBound f' : Unit := do
  zeroPoly (&mut f)
  for i in 0...<128 invariant _ _ => PolyBound f' do
    let b0 := inp[3 * i].toUInt64
    let b1 := inp[3 * i + 1].toUInt64
    let b2 := inp[3 * i + 2].toUInt64
    let t0 := b0 ||| ((b1 &&& 0x0F) <<< 8)
    let t1 := (b1 >>> 4) ||| (b2 <<< 4)
    f[2 * i] := condSubQ t0
    f[2 * i + 1] := condSubQ t1

private theorem u8_or_4096 (b0 b1 : UInt8) :
    (b0.toUInt64 ||| ((b1.toUInt64 &&& 0x0F) <<< 8)).toNat < 2 * q := by
  have hb0 : b0.toUInt64.toNat < 256 := b0.toNat_lt
  have hb1 : (b1.toUInt64 &&& 0x0F).toNat < 16 := by
    rw [UInt64.toNat_and, show (0x0F : UInt64).toNat = 15 from rfl,
      show (15 : Nat) = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (by decide)
  have hsh : (((b1.toUInt64 &&& 0x0F) <<< 8) : UInt64).toNat = (b1.toUInt64 &&& 0x0F).toNat * 256 := by
    rw [UInt64.toNat_shiftLeft, show (8 : UInt64).toNat % 64 = 8 from rfl, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by omega)]
  have hor : (b0.toUInt64 ||| ((b1.toUInt64 &&& 0x0F) <<< 8)).toNat < 4096 := by
    rw [UInt64.toNat_or]
    exact Nat.or_lt_two_pow (n := 12) (by omega) (by omega)
  unfold q; omega

private theorem u8_shift_4096 (b1 b2 : UInt8) :
    ((b1.toUInt64 >>> 4) ||| (b2.toUInt64 <<< 4)).toNat < 2 * q := by
  have hb1 : (b1.toUInt64 >>> 4).toNat < 16 := by
    rw [UInt64.toNat_shiftRight, show (4 : UInt64).toNat % 64 = 4 from rfl,
      Nat.shiftRight_eq_div_pow, UInt8.toNat_toUInt64]
    have := b1.toNat_lt; omega
  have hb2 : (b2.toUInt64 <<< 4).toNat < 4096 := by
    rw [UInt64.toNat_shiftLeft, show (4 : UInt64).toNat % 64 = 4 from rfl, Nat.shiftLeft_eq,
      UInt8.toNat_toUInt64, Nat.mod_eq_of_lt (by have := b2.toNat_lt; omega)]
    have := b2.toNat_lt; omega
  have hor : ((b1.toUInt64 >>> 4) ||| (b2.toUInt64 <<< 4)).toNat < 4096 := by
    rw [UInt64.toNat_or]
    exact Nat.or_lt_two_pow (n := 12) (by omega) (by omega)
  unfold q; omega

mp prove byteDecode12 by
  mp_vcgen
  all_goals try have := Range.split_usize (n := 128) ‹_ = _ ++ _ :: _›
  all_goals try simp only [byteDecode12.Pre, zeroPoly.Pre, Slice.len, beq_iff_eq, Scalar.toNat,
    Scalar.bound_usize, sizeMax, id_eq, UInt64.reduceToNat] at *
  all_goals
    first
    | trivial
    | (exfalso; omega)
    | omega
    | (simp only [condSubQ.Pre]; exact u8_or_4096 _ _)
    | (simp only [condSubQ.Pre]; exact u8_shift_4096 _ _)
    | (unfold PolyBound; intro k hk; simp only [Vector.getElem_set]
       simp only [condSubQ.Post] at h_condSubQ h_condSubQ_2
       split
       · exact h_condSubQ_2.1
       · split
         · exact h_condSubQ.1
         · exact hinv k hk)
    | assumption

-- Validate the FIPS 203 public encapsulation key modulus check (`ek` coefficients `< q`).
public mp def checkEkModulus (ek : &Arr UInt8 1184)
    ensures True : Bool := do
  for polyIdx in 0...<3 do
    let base := 384 * polyIdx
    for i in 0...<128 do
      let b0 := ek[base + 3 * i].toUInt64
      let b1 := ek[base + 3 * i + 1].toUInt64
      let b2 := ek[base + 3 * i + 2].toUInt64
      let t0 := b0 ||| ((b1 &&& 0x0F) <<< 8)
      let t1 := (b1 >>> 4) ||| (b2 <<< 4)
      if qU64 ≤ t0 || qU64 ≤ t1 then
        return false
  return true

set_option mp.autoProve false in
-- Compress `f` (`d = 10`) and encode into 320 bytes (`ByteEncode_10 ∘ Compress_10`).
public mp def encodeCompress10 (f : &Poly ℓ) (out : &mut [Labeled ℓ UInt8])
    requires PolyBound f ∧ out.len == 320
    ensures True : Unit := do
  for i in 0...<64 invariant _ _ => True do
    let c0 := compressD 10 (f[4 * i])
    let c1 := compressD 10 (f[4 * i + 1])
    let c2 := compressD 10 (f[4 * i + 2])
    let c3 := compressD 10 (f[4 * i + 3])
    out[5 * i] := toByteMask c0
    out[5 * i + 1] := toByteMask ((c0 >>> 8) ||| (c1 <<< 2))
    out[5 * i + 2] := toByteMask ((c1 >>> 6) ||| (c2 <<< 4))
    out[5 * i + 3] := toByteMask ((c2 >>> 4) ||| (c3 <<< 6))
    out[5 * i + 4] := toByteMask (c3 >>> 2)

mp prove encodeCompress10 by
  mp_vcgen
  all_goals try have := Range.split_usize (n := 64) ‹_ = _ ++ _ :: _›
  all_goals try simp only [encodeCompress10.Pre, toByteMask.Pre, Slice.len, beq_iff_eq,
    Scalar.toNat, Scalar.bound_usize, sizeMax, id_eq, UInt64.reduceToNat] at *
  all_goals try obtain ⟨hpb, _⟩ := h_pre
  all_goals
    first
    | trivial
    | (simp only [compressD.Pre]; exact ⟨by decide, hpb _ (by omega)⟩)
    | (exfalso; omega)
    | omega

set_option mp.autoProve false in
-- Decode 320 bytes and decompress (`Decompress_10 ∘ ByteDecode_10`).
public mp def decodeDecompress10 (inp : &[Labeled ℓ UInt8]) (f : &mut Poly ℓ)
    requires inp.len == 320
    ensures PolyBound f' : Unit := do
  zeroPoly (&mut f)
  for i in 0...<64 invariant _ _ => PolyBound f' do
    let b0 := inp[5 * i].toUInt64
    let b1 := inp[5 * i + 1].toUInt64
    let b2 := inp[5 * i + 2].toUInt64
    let b3 := inp[5 * i + 3].toUInt64
    let b4 := inp[5 * i + 4].toUInt64
    let y0 := (b0 ||| (b1 <<< 8)) &&& 0x3FF
    let y1 := ((b1 >>> 2) ||| (b2 <<< 6)) &&& 0x3FF
    let y2 := ((b2 >>> 4) ||| (b3 <<< 4)) &&& 0x3FF
    let y3 := ((b3 >>> 6) ||| (b4 <<< 2)) &&& 0x3FF
    f[4 * i] := decompressD 10 y0
    f[4 * i + 1] := decompressD 10 y1
    f[4 * i + 2] := decompressD 10 y2
    f[4 * i + 3] := decompressD 10 y3

private theorem and_0x3ff_lt (w : UInt64) : (w &&& 0x3FF).toNat < 2 ^ 10 := by
  rw [UInt64.toNat_and, show (0x3FF : UInt64).toNat = 2 ^ 10 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (by decide)

mp prove decodeDecompress10 by
  mp_vcgen
  all_goals try have := Range.split_usize (n := 64) ‹_ = _ ++ _ :: _›
  all_goals try simp only [decodeDecompress10.Pre, zeroPoly.Pre, Slice.len, beq_iff_eq,
    Scalar.toNat, Scalar.bound_usize, sizeMax, id_eq, UInt64.reduceToNat] at *
  all_goals
    first
    | trivial
    | (exfalso; omega)
    | omega
    | (simp only [decompressD.Pre]; exact ⟨by decide, by decide, and_0x3ff_lt _⟩)
    | (unfold PolyBound q at *; intro k hk; simp only [Vector.getElem_set]
       simp only [decompressD.Post] at h_decompressD h_decompressD_2 h_decompressD_3 h_decompressD_4
       repeat any_goals split
       all_goals first | exact h_decompressD.1 | exact h_decompressD_2.1 | exact h_decompressD_3.1 | exact h_decompressD_4.1 | exact hinv k hk)
    | assumption

set_option mp.autoProve false in
-- Compress `f` (`d = 4`) and encode into 128 bytes (`ByteEncode_4 ∘ Compress_4`).
public mp def encodeCompress4 (f : &Poly ℓ) (out : &mut [Labeled ℓ UInt8])
    requires PolyBound f ∧ out.len == 128
    ensures True : Unit := do
  for i in 0...<128 invariant _ _ => True do
    let c0 := compressD 4 (f[2 * i])
    let c1 := compressD 4 (f[2 * i + 1])
    out[i] := toByteMask (c0 ||| (c1 <<< 4))

mp prove encodeCompress4 by
  mp_vcgen
  all_goals try have := Range.split_usize (n := 128) ‹_ = _ ++ _ :: _›
  all_goals try simp only [encodeCompress4.Pre, toByteMask.Pre, Slice.len, beq_iff_eq,
    Scalar.toNat, Scalar.bound_usize, sizeMax, id_eq, UInt64.reduceToNat] at *
  all_goals try obtain ⟨hpb, _⟩ := h_pre
  all_goals
    first
    | trivial
    | (simp only [compressD.Pre]; exact ⟨by decide, hpb _ (by omega)⟩)
    | (exfalso; omega)
    | omega

set_option mp.autoProve false in
-- Decode 128 bytes and decompress (`Decompress_4 ∘ ByteDecode_4`).
public mp def decodeDecompress4 (inp : &[Labeled ℓ UInt8]) (f : &mut Poly ℓ)
    requires inp.len == 128
    ensures PolyBound f' : Unit := do
  zeroPoly (&mut f)
  for i in 0...<128 invariant _ _ => PolyBound f' do
    let b := inp[i].toUInt64
    let y0 := b &&& 0x0F
    let y1 := b >>> 4
    f[2 * i] := decompressD 4 y0
    f[2 * i + 1] := decompressD 4 y1

private theorem u8_and_0x0f_lt (b : UInt8) : (b.toUInt64 &&& 0x0F).toNat < 2 ^ 4 := by
  rw [UInt64.toNat_and, show (0x0F : UInt64).toNat = 2 ^ 4 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (by decide)

private theorem u8_shr4_lt (b : UInt8) : (b.toUInt64 >>> 4).toNat < 2 ^ 4 := by
  rw [UInt64.toNat_shiftRight, show (4 : UInt64).toNat % 64 = 4 from rfl,
    Nat.shiftRight_eq_div_pow, UInt8.toNat_toUInt64]
  have := b.toNat_lt; omega

mp prove decodeDecompress4 by
  mp_vcgen
  all_goals try have := Range.split_usize (n := 128) ‹_ = _ ++ _ :: _›
  all_goals try simp only [decodeDecompress4.Pre, zeroPoly.Pre, Slice.len, beq_iff_eq,
    Scalar.toNat, Scalar.bound_usize, sizeMax, id_eq, UInt64.reduceToNat] at *
  all_goals
    first
    | trivial
    | (exfalso; omega)
    | omega
    | (simp only [decompressD.Pre]; exact ⟨by decide, by decide, u8_and_0x0f_lt _⟩)
    | (simp only [decompressD.Pre]; exact ⟨by decide, by decide, u8_shr4_lt _⟩)
    | (unfold PolyBound q at *; intro k hk; simp only [Vector.getElem_set]
       simp only [decompressD.Post] at h_decompressD h_decompressD_2
       repeat any_goals split
       all_goals first | exact h_decompressD.1 | exact h_decompressD_2.1 | exact hinv k hk)
    | assumption

set_option mp.autoProve false in
-- Compress `f` (`d = 1`) and encode into 32 message bytes (`ByteEncode_1 ∘ Compress_1`).
public mp def encodeCompress1 (f : &Poly ℓ) (out : &mut Arr (Labeled ℓ UInt8) 32)
    requires PolyBound f
    ensures True : Unit := do
  for i in 0...<32 invariant _ _ => True do
    let mut acc : Labeled ℓ UInt8 := 0
    for j in 0...<8 invariant _ _ => True do
      let bit := compressD 1 (f[8 * i + j])
      acc := acc ||| toByteMask (bit <<< j.toUInt64)
    out[i] := acc

mp prove encodeCompress1 by
  mp_vcgen
  all_goals try have := Range.split_usize (n := 32) ‹_ = _ ++ _ :: _›
  all_goals try have := Range.split_usize (n := 8) ‹_ = _ ++ _ :: _›
  all_goals try simp only [encodeCompress1.Pre, toByteMask.Pre, Scalar.toNat,
    Scalar.bound_usize, sizeMax, id_eq, UInt64.toNat_ofNat'] at *
  all_goals
    first
    | trivial
    | (simp only [compressD.Pre]; exact ⟨by decide, h_pre _ (by omega)⟩)
    | (exfalso; omega)
    | omega

set_option mp.autoProve false in
-- Decode 32 message bytes and decompress (`Decompress_1 ∘ ByteDecode_1`).
public mp def decodeDecompress1 (inp : &Arr (Labeled ℓ UInt8) 32) (f : &mut Poly ℓ)
    ensures PolyBound f' : Unit := do
  zeroPoly (&mut f)
  for i in 0...<32 invariant _ _ => PolyBound f' do
    let b := inp[i].toUInt64
    for j in 0...<8 invariant _ _ => PolyBound f' do
      let bit := (b >>> j.toUInt64) &&& 1
      f[8 * i + j] := decompressD 1 bit

private theorem and_1_lt (w : UInt64) : (w &&& 1).toNat < 2 ^ 1 := by
  rw [UInt64.toNat_and, show (1 : UInt64).toNat = 2 ^ 1 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (by decide)

mp prove decodeDecompress1 by
  mp_vcgen
  all_goals try have := Range.split_usize (n := 32) ‹_ = _ ++ _ :: _›
  all_goals try have := Range.split_usize (n := 8) ‹_ = _ ++ _ :: _›
  all_goals try simp only [zeroPoly.Pre, Scalar.toNat,
    Scalar.bound_usize, sizeMax, id_eq, UInt64.toNat_ofNat'] at *
  all_goals
    first
    | trivial
    | (exfalso; omega)
    | omega
    | (simp only [decompressD.Pre]; exact ⟨by decide, by decide, and_1_lt _⟩)
    | (unfold PolyBound q at *; intro k hk; simp only [Vector.getElem_set]
       simp only [decompressD.Post] at h_decompressD
       split
       · exact h_decompressD.1
       · exact hinv k hk)
    | assumption

/-! ## Sampling algorithms (`SampleNTT` and `SamplePolyCBD_2`) -/

set_option mp.autoProve false in
-- Conditionally append one rejection-sampled candidate coefficient, returning the updated index.
private mp def sampleNTTPush (a : &mut Poly Secrecy.public) (p : usize) (cand : UInt64)
    requires p ≤ 256 ∧ PolyBound a
    ensures result ≤ 256 ∧ PolyBound a' : usize := do
  let mut idx := p
  if cand < qU64 then
    if idx < 256 then
      a[idx] := cand
      idx := idx + 1
  return idx

mp prove sampleNTTPush by
  mp_vcgen
  all_goals
    try simp only [sampleNTTPush.Pre, sampleNTTPush.Post, UInt64.lt_iff_toNat_lt,
      decide_eq_true_eq, Scalar.toNat, Scalar.bound_usize, sizeMax, id_eq,
      UInt64.reduceToNat] at *
  all_goals
    first
    | omega
    | (rcases h_pre with ⟨_, hpb, _⟩
       refine ⟨by omega, ?_⟩
       intro m hm
       simp only [Vector.getElem_set]
       split
       · unfold q; omega
       · exact hpb m hm)
    | (rcases h_pre with ⟨_, hpb, _⟩; exact ⟨by omega, hpb⟩)

set_option mp.autoProve false in
-- Rejection-sample up to 112 candidate coefficients from a single 168-byte SHAKE128 block.
mp def sampleNTTBlock (blk : &Arr UInt8 168) (a : &mut Poly Secrecy.public) (p : usize)
    requires p ≤ 256 ∧ PolyBound a
    ensures result ≤ 256 ∧ PolyBound a' : usize := do
  let mut idx := p
  for k in 0...<56 invariant _ _ => idx' ≤ 256 ∧ PolyBound a' do
    let b0 := blk[3 * k].toUInt64
    let b1 := blk[3 * k + 1].toUInt64
    let b2 := blk[3 * k + 2].toUInt64
    let d1 := b0 ||| ((b1 &&& 0x0F) <<< 8)
    let d2 := (b1 >>> 4) ||| (b2 <<< 4)
    idx := sampleNTTPush (&mut a) idx d1
    idx := sampleNTTPush (&mut a) idx d2
  return idx

mp prove sampleNTTBlock by
  mp_vcgen
  all_goals try have := Range.split_usize (n := 56) ‹_ = _ ++ _ :: _›
  all_goals
    try simp only [sampleNTTBlock.Pre, sampleNTTBlock.Post, sampleNTTPush.Pre, sampleNTTPush.Post,
      Scalar.toNat, Scalar.bound_usize, sizeMax, id_eq, UInt64.reduceToNat] at *
  all_goals
    first
    | (exfalso; omega)
    | omega
    | assumption
    | (rcases h_pre with ⟨hp, hpb, _⟩; exact ⟨hp, hpb⟩)
    | (rcases hinv with ⟨hi, hpb⟩; exact ⟨hi, hpb, by omega⟩)
    | (rcases h_sampleNTTPush with ⟨hs, hpb⟩; exact ⟨hs, hpb, by omega⟩)

set_option maxRecDepth 8192 in
set_option mp.autoProve false in
-- FIPS 203 Algorithm 7 (`SampleNTT`): rejection sample 256 NTT coefficients from public `SHAKE128(rho || j || i)`.
public mp def sampleNTT (rho : &Arr UInt8 32) (j i : UInt8) (a : &mut Poly Secrecy.public)
    ensures PolyBound a' : Unit := do
  zeroPoly (&mut a)
  let mut st : Arr UInt64 25 := .replicate _ 0
  shake128Init (&rho) j i (&mut st)
  let mut blk : Arr UInt8 168 := .replicate _ 0
  let mut idx : usize := 0
  for _b in 0...<16 invariant _ _ => idx' ≤ 256 ∧ PolyBound a' do
    if idx < 256 then
      keccakSqueeze (&st) (&mut blk[0...<168])
      idx := sampleNTTBlock (&blk) (&mut a) idx
      keccakF (&mut st)

mp prove sampleNTT by
  mp_vcgen
  all_goals
    try simp only [sampleNTT.Pre, sampleNTT.Post, zeroPoly.Pre, shake128Init.Pre,
      sampleNTTBlock.Pre, sampleNTTBlock.Post, keccakSqueeze.Pre, keccakF.Pre,
      Slice.len, sizeMax] at *
  all_goals
    first
    | trivial
    | (exfalso; omega)
    | omega
    | assumption
    | (refine ⟨by omega, h_zeroPoly⟩)
    | (rcases hinv with ⟨hi, hpb⟩; first | exact hpb | exact ⟨hi, hpb, by omega⟩)
    | (have hlen := congrArg List.length ‹Slice.toList _ = Vector.toList _›
       simp only [Slice.len, Slice.toList_ofVector, Vector.length_toList] at *
       omega)

private theorem bit_le1 (x : UInt64) : (x &&& (1 : UInt64)).toNat ≤ 1 := by
  rw [UInt64.toNat_and, show (1 : UInt64).toNat = 1 from rfl, Nat.and_one_is_mod]
  omega

private theorem cbd2_diff_lt (d : UInt64) :
    let x := (d &&& (1 : UInt64)) + ((d >>> 1) &&& (1 : UInt64))
    let y := ((d >>> 2) &&& (1 : UInt64)) + ((d >>> 3) &&& (1 : UInt64))
    ((x + (3329 : UInt64)) - y).toNat < 2 * q := by
  intro x y
  have hx0 := bit_le1 d
  have hx1 := bit_le1 (d >>> 1)
  have hy0 := bit_le1 (d >>> 2)
  have hy1 := bit_le1 (d >>> 3)
  have hadd1 : ∀ a b : UInt64, a.toNat ≤ 1 → b.toNat ≤ 1 → (a + b).toNat = a.toNat + b.toNat := by
    intro a b ha hb
    rw [UInt64.toNat_add]
    exact Nat.mod_eq_of_lt (by omega)
  have hx : x.toNat ≤ 2 := by
    dsimp only [x]; rw [hadd1 _ _ hx0 hx1]; omega
  have hy : y.toNat ≤ 2 := by
    dsimp only [y]; rw [hadd1 _ _ hy0 hy1]; omega
  have hxq : (x + (3329 : UInt64)).toNat = x.toNat + 3329 := by
    rw [UInt64.toNat_add, show (3329 : UInt64).toNat = 3329 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hxqy : ((x + (3329 : UInt64)) - y).toNat = x.toNat + 3329 - y.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [hxq]; omega)), hxq]
  unfold q; omega

set_option mp.autoProve false in
-- FIPS 203 Algorithm 8 (`SamplePolyCBD_2`): constant-time centered binomial sampling from `PRF_2(sigma, n)`.
public mp def samplePolyCBD2 (sigma : &Arr (Labeled ℓ UInt8) 32) (n : UInt8) (f : &mut Poly ℓ)
    ensures PolyBound f' : Unit := do
  zeroPoly (&mut f)
  let nArr : Arr UInt8 1 := #v[n]
  let mut nLab : Arr (Labeled ℓ UInt8) 1 := .replicate _ 0
  let n0 : Labeled ℓ UInt8 := nArr[0]
  nLab[0] := n0
  let mut buf : Arr (Labeled ℓ UInt8) 128 := .replicate _ 0
  shake256Two (&sigma[0...<32]) (&nLab[0...<1]) (&mut buf[0...<128])
  for i in 0...<64 invariant _ _ => PolyBound f' do
    let w := buf[2 * i].toUInt64 ||| (buf[2 * i + 1].toUInt64 <<< 8)
    for j in 0...<4 invariant _ _ => PolyBound f' do
      let d := (w >>> (4 *% j.toUInt64)) &&& 0x0F
      let x := (d &&& 1) +% ((d >>> 1) &&& 1)
      let y := ((d >>> 2) &&& 1) +% ((d >>> 3) &&& 1)
      f[4 * i + j] := condSubQ ((x +% qU64) -% y)

mp prove samplePolyCBD2 by
  mp_vcgen
  all_goals try have := Range.split_usize (n := 64) ‹_ = _ ++ _ :: _›
  all_goals try have := Range.split_usize (n := 4) ‹_ = _ ++ _ :: _›
  all_goals try simp only [zeroPoly.Pre, shake256Two.Pre, Slice.len,
    Scalar.bound_usize, sizeMax, true_and, if_true] at *
  all_goals try exact h_zeroPoly
  all_goals try exact hinv
  all_goals try omega
  all_goals try (exfalso; omega)
  all_goals try (simp only [condSubQ.Pre]; exact cbd2_diff_lt _)
  all_goals
    try (unfold PolyBound q at *; intro k hk; simp only [Vector.getElem_set]
         simp only [condSubQ.Post] at h_condSubQ
         split
         · exact h_condSubQ.1
         · exact hinv k hk)
  all_goals
    try (have hneg := ‹¬_›
         simp only [Scalar.toNat, id_eq, UInt64.toNat_mul, UInt64.toNat_ofNat',
           UInt64.reduceToNat] at hneg
         exfalso; omega)
  all_goals
    (simp only [Slice.len, Slice.toList_ofVector, Vector.length_toList, *]; decide)

/-! ## K-PKE and ML-KEM-768 -/

set_option maxRecDepth 16384 in
set_option mp.autoProve false in
-- Allocate a fresh zero-initialized polynomial satisfying `PolyBound`.
mp def newZeroPoly (_u : Unit)
    ensures PolyBound result : Poly ℓ := do
  let mut f : Poly ℓ := .replicate _ 0
  zeroPoly (&mut f)
  return f

set_option maxRecDepth 16384 in
mp prove newZeroPoly by
  mp_vcgen
  all_goals try simp only [newZeroPoly.Post, zeroPoly.Pre] at *
  all_goals first | trivial | exact h_zeroPoly

set_option maxRecDepth 32768 in
set_option mp.autoProve false in
-- Allocate a zeroed 320-byte secret buffer.
mp def zeroSec320 (_u : Unit) ensures True : Arr (Secret UInt8) 320 := do
  let a : Arr (Secret UInt8) 320 := .replicate _ 0
  return a

set_option maxRecDepth 32768 in
mp prove zeroSec320 by mp_vcgen; all_goals first | trivial | simp [zeroSec320.Post]

set_option maxRecDepth 32768 in
set_option mp.autoProve false in
-- Allocate a zeroed 384-byte secret buffer.
mp def zeroSec384 (_u : Unit) ensures True : Arr (Secret UInt8) 384 := do
  let a : Arr (Secret UInt8) 384 := .replicate _ 0
  return a

set_option maxRecDepth 32768 in
mp prove zeroSec384 by mp_vcgen; all_goals first | trivial | simp [zeroSec384.Post]

set_option maxRecDepth 65536 in
set_option mp.autoProve false in
-- Allocate a zeroed 1088-byte secret ciphertext buffer.
mp def zeroSec1088 (_u : Unit) ensures True : Arr (Secret UInt8) 1088 := do
  let a : Arr (Secret UInt8) 1088 := .replicate _ 0
  return a

set_option maxRecDepth 65536 in
mp prove zeroSec1088 by mp_vcgen; all_goals first | trivial | simp [zeroSec1088.Post]

set_option maxRecDepth 65536 in
set_option mp.autoProve false in
-- Allocate a zeroed 1152-byte secret PKE decapsulation-key buffer.
mp def zeroSec1152 (_u : Unit) ensures True : Arr (Secret UInt8) 1152 := do
  let a : Arr (Secret UInt8) 1152 := .replicate _ 0
  return a

set_option maxRecDepth 65536 in
mp prove zeroSec1152 by mp_vcgen; all_goals first | trivial | simp [zeroSec1152.Post]

-- Constant table for initializing public 1184-byte encapsulation-key buffers.
mp table zeroPub1184Tab : Arr UInt8 1184 := Arr.ofFn fun _ => 0

private theorem not_and_1_lt_256 {w : UInt64} (h : ¬(w &&& (1 : UInt64)).toNat < 256) : False := by
  have h1 : (w &&& (1 : UInt64)).toNat ≤ 1 := by
    rw [UInt64.toNat_and, show (1 : UInt64).toNat = 1 from rfl, Nat.and_one_is_mod]
    omega
  omega

private theorem not_one_sub_and_1_lt_256 {w : UInt64}
    (h : ¬((1 : UInt64) - (w &&& (1 : UInt64))).toNat < 256) : False := by
  have h1 : (w &&& (1 : UInt64)).toNat ≤ 1 := by
    rw [UInt64.toNat_and, show (1 : UInt64).toNat = 1 from rfl, Nat.and_one_is_mod]
    omega
  have hle : (w &&& (1 : UInt64)) ≤ (1 : UInt64) :=
    UInt64.le_iff_toNat_le.mpr (by rw [show (1 : UInt64).toNat = 1 from rfl]; omega)
  rw [UInt64.toNat_sub_of_le _ _ hle, show (1 : UInt64).toNat = 1 from rfl] at h
  omega

set_option mp.autoProve false in
-- Constant-time equality check over two 32-byte arrays (`1` iff equal, `0` otherwise).
mp def ctEq32 (a b : &Arr (Secret UInt8) 32)
    ensures True : Secret UInt8 := do
  let mut diff : Secret UInt8 := 0
  for i in 0...<32 invariant _ _ => True do
    diff := diff ||| (a[i] ^^^ b[i])
  let dw : Secret UInt64 := diff.toUInt64
  let nz : Secret UInt64 := ((dw ||| (0 -% dw)) >>> 63) &&& 1
  return (1 -% nz).toUInt8

mp prove ctEq32 by
  mp_vcgen
  all_goals try have := Range.split_usize (n := 32) ‹_ = _ ++ _ :: _›
  all_goals try simp only [ctEq32.Pre] at *
  all_goals
    first
    | trivial
    | (exfalso; omega)
    | omega
    | exact False.elim (not_one_sub_and_1_lt_256 ‹_›)

set_option mp.autoProve false in
-- Constant-time byte-slice inequality check (`1` iff any byte differs, `0` iff equal).
mp def ctNeqSlice (a : &[Secret UInt8]) (b : &[UInt8])
    requires a.len = b.len ∧ a.len ≤ 2048
    ensures True : Secret UInt8 := do
  let mut diff : Secret UInt8 := 0
  for i in 0...<min a.len 2048 invariant _ _ => True do
    let bi : Secret UInt8 := b[i]
    diff := diff ||| (a[i] ^^^ bi)
  let dw : Secret UInt64 := diff.toUInt64
  let nz : Secret UInt64 := ((dw ||| (0 -% dw)) >>> 63) &&& 1
  return nz.toUInt8

mp prove ctNeqSlice by
  mp_vcgen
  all_goals try have := Range.split_usize ‹_ = _ ++ _ :: _›
  all_goals try simp only [ctNeqSlice.Pre, Slice.len, decide_eq_true_eq] at *
  all_goals
    first
    | trivial
    | (exfalso; omega)
    | omega
    | exact False.elim (not_and_1_lt_256 ‹_›)

set_option mp.autoProve false in
-- Constant-time inequality check between secret and public 1088-byte ciphertexts (`1` iff any byte differs, `0` iff equal).
mp def ctNeq1088 (a : &Arr (Secret UInt8) 1088) (b : &Arr UInt8 1088)
    ensures True : Secret UInt8 := do
  return ctNeqSlice (&a[0...<1088]) (&b[0...<1088])

mp prove ctNeq1088 by
  mp_vcgen
  all_goals try simp only [true_and, if_true] at *
  all_goals try simp only [ctNeqSlice.Pre, Slice.len, Vector.length_toList, *]
  all_goals first | trivial | decide | omega

set_option mp.autoProve false in
-- Copy bytes between same-length slices (`≤ 2048` bytes).
mp def copySlice (dst : &mut [Labeled ℓ UInt8]) (src : &[Labeled ℓ UInt8])
    requires src.len = dst.len ∧ dst.len ≤ 2048
    ensures True : Unit := do
  for i in 0...<min dst.len 2048 invariant _ _ => True do
    dst[i] := src[i]

mp prove copySlice by
  mp_vcgen
  all_goals try have := Range.split_usize ‹_ = _ ++ _ :: _›
  all_goals try simp only [copySlice.Pre, Slice.len, decide_eq_true_eq] at *
  all_goals first | trivial | (exfalso; omega) | omega

set_option mp.autoProve false in
-- Promote public slice bytes into a secret slice (`≤ 2048` bytes).
mp def widenSlice (dst : &mut [Secret UInt8]) (src : &[UInt8])
    requires src.len = dst.len ∧ dst.len ≤ 2048
    ensures True : Unit := do
  for i in 0...<min dst.len 2048 invariant _ _ => True do
    let s : Secret UInt8 := src[i]
    dst[i] := s

mp prove widenSlice by
  mp_vcgen
  all_goals try have := Range.split_usize ‹_ = _ ++ _ :: _›
  all_goals try simp only [widenSlice.Pre, Slice.len, decide_eq_true_eq] at *
  all_goals first | trivial | (exfalso; omega) | omega

set_option mp.autoProve false in
-- Declassify secret bytes into a public output slice (ciphertext or public key per FIPS 203).
mp def declassifySlice (dst : &mut [UInt8]) (src : &[Secret UInt8])
    requires src.len = dst.len ∧ dst.len ≤ 2048
    ensures True : Unit := do
  for i in 0...<min dst.len 2048 invariant _ _ => True do
    dst[i] := declassify (src[i])

mp prove declassifySlice by
  mp_vcgen
  all_goals try have := Range.split_usize ‹_ = _ ++ _ :: _›
  all_goals try simp only [declassifySlice.Pre, Slice.len, decide_eq_true_eq] at *
  all_goals first | trivial | (exfalso; omega) | omega

set_option mp.autoProve false in
-- Compute row `r` of `(A * vec)` (`trans = false`) or `(A^T * vec)` (`trans = true`) in NTT domain.
mp def matRowNTT (rho : &Arr UInt8 32) (trans : Bool) (r : UInt8)
    (vec : &Arr (Poly Secrecy.secret) 3) (acc : &mut Poly Secrecy.secret)
    requires ∀ c (hc : c < 3), PolyBound vec[c]
    ensures PolyBound acc' : Unit := do
  zeroPoly (&mut acc)
  let mut aPub := newZeroPoly ()
  let mut aSec := newZeroPoly ()
  let mut prod := newZeroPoly ()
  for c in 0...<3 invariant _ _ => PolyBound acc' do
    if trans then
      sampleNTT (&rho) r (c.toUInt8) (&mut aPub)
    else
      sampleNTT (&rho) (c.toUInt8) r (&mut aPub)
    for i in 0...<256 invariant pref _ => ∀ m (hm : m < 256), m < pref.length → aSec'[m].toNat < q do
      let v : Secret UInt64 := aPub[i]
      aSec[i] := v
    let vc := vec[c]
    mulNtts (&aSec) (&vc) (&mut prod)
    let accCur := acc
    polyAdd (&accCur) (&prod) (&mut acc)

mp prove matRowNTT by
  mp_vcgen
  all_goals try have := Range.split_usize (n := 3) ‹_ = _ ++ _ :: _›
  all_goals try have := Range.split_usize (n := 256) ‹_ = _ ++ _ :: _›
  all_goals try simp only [matRowNTT.Pre, matRowNTT.Post, zeroPoly.Pre, zeroPoly.Post,
    sampleNTT.Pre, sampleNTT.Post, newZeroPoly.Post, mulNtts.Pre, mulNtts.Post, polyAdd.Pre,
    polyAdd.Post] at *
  all_goals
    first
    | trivial
    | (exfalso; omega)
    | omega
    | assumption
    | (intro m _hm hlt; simp only [List.length_nil] at hlt; omega)
    | (intro m hm hlt; simp only [Vector.getElem_set, List.length_append, List.length_singleton] at *
       split
       · unfold PolyBound at *
         first
         | exact h_sampleNTT _ (by omega)
         | exact h_sampleNTT_2 _ (by omega)
       · exact hinv m hm (by omega))
    | (exact ⟨fun m hm => hinv m hm (by simp only [length_range_usize]; omega), h_pre _ (by omega)⟩)
    | (refine ⟨?_, h_mulNtts.1⟩ <;> assumption)
    | (exact h_polyAdd.1)

set_option mp.autoProve false in
-- Matrix-vector NTT multiplication `out := A * vec` (`trans = false`) or `A^T * vec` (`trans = true`).
mp def matVecMulNTT (rho : &Arr UInt8 32) (trans : Bool)
    (vec : &Arr (Poly Secrecy.secret) 3) (out : &mut Arr (Poly Secrecy.secret) 3)
    requires ∀ r (hr : r < 3), PolyBound vec[r]
    ensures ∀ r (hr : r < 3), PolyBound out'[r] : Unit := do
  let mut acc := newZeroPoly ()
  for r in 0...<3 invariant pref _ => ∀ k (hk : k < 3), k < pref.length → PolyBound out'[k] do
    matRowNTT (&rho) trans (r.toUInt8) (&vec) (&mut acc)
    out[r] := acc

mp prove matVecMulNTT by
  mp_vcgen
  all_goals try have := Range.split_usize (n := 3) ‹_ = _ ++ _ :: _›
  all_goals try simp only [matVecMulNTT.Pre] at *
  all_goals
    first
    | trivial
    | (exfalso; omega)
    | omega
    | (simp only [matRowNTT.Pre]; exact h_pre)
    | (intro k _hk hlt; simp only [List.length_nil] at hlt; omega)
    | (intro k hk hlt; simp only [Vector.getElem_set]
       split
       · exact ‹PolyBound _›
       · simp only [List.length_append, List.length_singleton] at hlt
         exact hinv k hk (by omega))
    | (intro k hk; (try simp only [length_range_usize] at hinv); exact hinv k hk (by omega))

set_option mp.autoProve false in
-- Sample a 3-polynomial noise vector via `SamplePolyCBD_2` and forward-NTT each polynomial.
mp def sampleVecCBD2 (sigma : &Arr (Secret UInt8) 32) (off : UInt8)
    (v : &mut Arr (Poly Secrecy.secret) 3)
    requires off ≤ 3
    ensures ∀ r (hr : r < 3), PolyBound v'[r] : Unit := do
  let mut tmp := newZeroPoly ()
  for i in 0...<3 invariant pref _ => ∀ r (hr : r < 3), r < pref.length → PolyBound v'[r] do
    samplePolyCBD2 (&sigma) ((off.toUsize + i).toUInt8) (&mut tmp)
    ntt (&mut tmp)
    v[i] := tmp

mp prove sampleVecCBD2 by
  mp_vcgen
  all_goals try have := Range.split_usize (n := 3) ‹_ = _ ++ _ :: _›
  all_goals try simp only [sampleVecCBD2.Pre, samplePolyCBD2.Pre, samplePolyCBD2.Post,
    newZeroPoly.Post, ntt.Pre, ntt.Post, Scalar.toNat, Scalar.bound_usize, sizeMax, id_eq] at *
  all_goals
    first
    | trivial
    | (exfalso; have : off.toNat ≤ (3 : UInt8).toNat := h_pre; omega)
    | omega
    | assumption
    | (intro r _hr hlt; simp only [List.length_nil] at hlt; omega)
    | (intro r hr hlt; simp only [Vector.getElem_set]
       split
       · exact h_ntt.1
       · simp only [List.length_append, List.length_singleton] at hlt
         exact hinv r hr (by omega))
    | (intro r _hr; (try simp only [length_range_usize] at hinv); exact hinv r _hr (by omega))

set_option mp.autoProve false in
-- Compute `out := ∑ r < 3, mulNtts a[r] b[r]` in NTT domain.
mp def innerProdNTT (a b : &Arr (Poly Secrecy.secret) 3) (out : &mut Poly Secrecy.secret)
    requires (∀ r (hr : r < 3), PolyBound a[r]) ∧ (∀ r (hr : r < 3), PolyBound b[r])
    ensures PolyBound out' : Unit := do
  zeroPoly (&mut out)
  let mut prod := newZeroPoly ()
  for i in 0...<3 invariant _ _ => PolyBound out' do
    let ai := a[i]
    let bi := b[i]
    mulNtts (&ai) (&bi) (&mut prod)
    let accCur := out
    polyAdd (&accCur) (&prod) (&mut out)

mp prove innerProdNTT by
  mp_vcgen
  all_goals try have := Range.split_usize (n := 3) ‹_ = _ ++ _ :: _›
  all_goals try simp only [innerProdNTT.Pre, innerProdNTT.Post, zeroPoly.Pre, zeroPoly.Post,
    newZeroPoly.Post, mulNtts.Pre, mulNtts.Post, polyAdd.Pre, polyAdd.Post] at *
  all_goals
    first
    | trivial
    | (exfalso; omega)
    | omega
    | assumption
    | (exact h_polyAdd.1)
    | (exact ⟨h_pre.1 _ (by omega), h_pre.2 _ (by omega)⟩)
    | (exact ⟨hinv, h_mulNtts.1⟩)

private theorem getElem_rep3 {α : Type _} (x : α) (j : Nat) (hj : j < 3) :
    (#v[x, x, x] : Vector α 3)[j] = x := by
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;> rfl

set_option mp.autoProve false in
-- FIPS 203 Algorithm 13 (`K-PKE.KeyGen`).
public mp def kpkeKeyGen (d : &Arr (Secret UInt8) 32)
    (ekPke : &mut Arr UInt8 1184) (dkPke : &mut Arr (Secret UInt8) 1152)
    ensures True : Unit := do
  let kThree : Secret UInt8 := 3
  let kArr : Arr (Secret UInt8) 1 := #v[kThree]
  let mut gOut : Arr (Secret UInt8) 64 := .replicate _ 0
  sha3_512Two (&d[0...<32]) (&kArr[0...<1]) (&mut gOut)
  let mut rho : Arr UInt8 32 := .replicate _ 0
  let mut sigma : Arr (Secret UInt8) 32 := .replicate _ 0
  for i in 0...<32 invariant _ _ => True do
    -- `rho` is explicitly published in `ekPke` per FIPS 203.
    rho[i] := declassify (gOut[i])
    sigma[i] := gOut[32 + i]
  let zeroP := newZeroPoly ()
  let mut s : Arr (Poly Secrecy.secret) 3 := #v[zeroP, zeroP, zeroP]
  let mut e : Arr (Poly Secrecy.secret) 3 := #v[zeroP, zeroP, zeroP]
  let mut t : Arr (Poly Secrecy.secret) 3 := #v[zeroP, zeroP, zeroP]
  let mut tmp := newZeroPoly ()
  sampleVecCBD2 (&sigma) 0 (&mut s)
  sampleVecCBD2 (&sigma) 3 (&mut e)
  matVecMulNTT (&rho) false (&s) (&mut t)
  for i in 0...<3 invariant _ _ => ∀ r (hr : r < 3), PolyBound t'[r] do
    let ti := t[i]
    let ei := e[i]
    polyAdd (&ti) (&ei) (&mut tmp)
    t[i] := tmp
  let mut tEnc := zeroSec384 ()
  for i in 0...<3 invariant _ _ => True do
    let si := s[i]
    let ti := t[i]
    byteEncode12 (&si) (&mut dkPke[384 * i...<384 * (i + 1)])
    byteEncode12 (&ti) (&mut tEnc[0...<384])
    declassifySlice (&mut ekPke[384 * i...<384 * (i + 1)]) (&tEnc[0...<384])
  for i in 0...<32 invariant _ _ => True do
    ekPke[1152 + i] := rho[i]

mp prove kpkeKeyGen by
  mp_vcgen
  all_goals try have := Range.split_usize (n := 32) ‹_ = _ ++ _ :: _›
  all_goals try have := Range.split_usize (n := 3) ‹_ = _ ++ _ :: _›
  all_goals repeat (first | rw [if_pos (by decide)] at * | rw [if_neg (by omega)] at *)
  all_goals try simp only [sha3_512Two.Pre, matVecMulNTT.Pre, matVecMulNTT.Post,
    sampleVecCBD2.Post, polyAdd.Post, declassifySlice.Pre, byteEncode12.Pre, newZeroPoly.Post,
    Slice.len, Slice.toList_ofVector, Vector.length_toList, beq_iff_eq,
    Scalar.toNat_usize, Scalar.bound_usize, sizeMax] at *
  all_goals
    first
    | trivial
    | decide
    | (exfalso; omega)
    | omega
    | (simp only [sampleVecCBD2.Pre]; decide)
    | (intro r hr
       rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl <;> exact h_newZeroPoly)
    | (intro r hr; exact (‹∀ r (hr : r < 3), PolyBound _› r hr))
    | (simp only [polyAdd.Pre]; exact ⟨‹∀ r (hr : r < 3), PolyBound _› _ (by omega), ‹∀ r (hr : r < 3), PolyBound _› _ (by omega)⟩)
    | (intro r hr; simp only [Vector.getElem_set]
       split
       · exact h_polyAdd.1
       · exact hinv r hr)
    | (simp only [Vector.length_toList, List.length_take, List.length_drop, *] <;>
         first | trivial | decide | omega)

set_option mp.autoProve false in
-- FIPS 203 Algorithm 14 (`K-PKE.Encrypt`): encrypts secret `m` under public `ekPke` with randomness `r`.
public mp def kpkeEncrypt (ekPke : &Arr UInt8 1184) (m r : &Arr (Secret UInt8) 32)
    (ct : &mut Arr (Secret UInt8) 1088)
    ensures True : Unit := do
  let zeroP := newZeroPoly ()
  let mut t : Arr (Poly Secrecy.secret) 3 := #v[zeroP, zeroP, zeroP]
  let mut tmp := newZeroPoly ()
  let mut ekTmp := zeroSec384 ()
  for i in 0...<3 invariant _ _ => ∀ j (hj : j < 3), PolyBound t'[j] do
    widenSlice (&mut ekTmp[0...<384]) (&ekPke[384 * i...<384 * (i + 1)])
    byteDecode12 (&ekTmp[0...<384]) (&mut tmp)
    t[i] := tmp
  let mut rho : Arr UInt8 32 := .replicate _ 0
  for i in 0...<32 invariant _ _ => True do
    rho[i] := ekPke[1152 + i]
  let mut y : Arr (Poly Secrecy.secret) 3 := #v[zeroP, zeroP, zeroP]
  sampleVecCBD2 (&r) 0 (&mut y)
  let mut u : Arr (Poly Secrecy.secret) 3 := #v[zeroP, zeroP, zeroP]
  matVecMulNTT (&rho) true (&y) (&mut u)
  let mut uSum := newZeroPoly ()
  for i in 0...<3 invariant _ _ => True do
    let mut ui := u[i]
    invNtt (&mut ui)
    samplePolyCBD2 (&r) ((3 + i).toUInt8) (&mut tmp)
    polyAdd (&ui) (&tmp) (&mut uSum)
    encodeCompress10 (&uSum) (&mut ct[320 * i...<320 * (i + 1)])
  let mut accV := newZeroPoly ()
  innerProdNTT (&t) (&y) (&mut accV)
  invNtt (&mut accV)
  let mut e2 := newZeroPoly ()
  let mut mu := newZeroPoly ()
  samplePolyCBD2 (&r) 6 (&mut e2)
  decodeDecompress1 (&m) (&mut mu)
  let mut vSum := newZeroPoly ()
  let accFin := accV
  polyAdd (&accFin) (&e2) (&mut tmp)
  polyAdd (&tmp) (&mu) (&mut vSum)
  encodeCompress4 (&vSum) (&mut ct[960...<1088])

mp prove kpkeEncrypt by
  mp_vcgen
  all_goals try have := Range.split_usize (n := 3) ‹_ = _ ++ _ :: _›
  all_goals try have := Range.split_usize (n := 32) ‹_ = _ ++ _ :: _›
  all_goals repeat (first | rw [if_pos (by decide)] at * | rw [if_neg (by omega)] at *)
  all_goals try simp only [widenSlice.Pre, byteDecode12.Pre, byteDecode12.Post,
    matVecMulNTT.Pre, matVecMulNTT.Post, sampleVecCBD2.Pre, sampleVecCBD2.Post,
    samplePolyCBD2.Pre, samplePolyCBD2.Post, decodeDecompress1.Pre, decodeDecompress1.Post,
    encodeCompress10.Pre, encodeCompress4.Pre, newZeroPoly.Post, invNtt.Pre, invNtt.Post,
    polyAdd.Pre, polyAdd.Post, innerProdNTT.Pre, innerProdNTT.Post, Slice.len,
    Slice.toList_ofVector, Vector.length_toList, beq_iff_eq, Scalar.toNat, Scalar.bound_usize,
    sizeMax, id_eq] at *
  all_goals
    first
    | trivial
    | decide
    | (exfalso; omega)
    | omega
    | assumption
    | (rw [getElem_rep3]; exact h_newZeroPoly)
    | (intro j hj; simp only [Vector.getElem_set]; split <;> first | assumption | exact hinv j hj)
    | (exact ‹∀ r (hr : r < 3), PolyBound _› _ (by omega))
    | (exact h_invNtt.1)
    | (exact ⟨h_invNtt.1, h_samplePolyCBD2⟩)
    | (exact ⟨h_polyAdd.1, h_decodeDecompress1⟩)
    | (exact ⟨‹PolyBound _›, by assumption⟩)
    | (exact ⟨‹∀ j (hj : j < 3), PolyBound _›, ‹∀ r (hr : r < 3), PolyBound _›⟩)
    | (refine ⟨h_polyAdd.1, ?_⟩
       simp only [Vector.length_toList, List.length_take, List.length_drop, *]; omega)
    | (refine ⟨h_polyAdd_2.1, ?_⟩
       simp only [Vector.length_toList, List.length_take, List.length_drop, *]; omega)
    | (simp only [Vector.length_toList, List.length_take, List.length_drop, *] <;>
         first | trivial | decide | omega)

set_option maxRecDepth 16384 in
set_option mp.autoProve false in
-- Allocate a zeroed 128-byte secret buffer.
mp def zeroSec128 (_u : Unit) ensures True : Arr (Secret UInt8) 128 := do
  let a : Arr (Secret UInt8) 128 := .replicate _ 0
  return a

set_option maxRecDepth 16384 in
mp prove zeroSec128 by mp_vcgen; all_goals first | trivial | simp [zeroSec128.Post]

set_option mp.autoProve false in
-- FIPS 203 Algorithm 15 (`K-PKE.Decrypt`): constant-time decryption.
public mp def kpkeDecrypt (dkPke : &Arr (Secret UInt8) 1152) (ct : &Arr UInt8 1088)
    (mOut : &mut Arr (Secret UInt8) 32)
    ensures True : Unit := do
  let mut ctSecU := zeroSec320 ()
  let mut ctSecV := zeroSec128 ()
  let mut acc := newZeroPoly ()
  let mut u := newZeroPoly ()
  let mut s := newZeroPoly ()
  let mut prod := newZeroPoly ()
  for i in 0...<3 invariant _ _ => PolyBound acc' do
    widenSlice (&mut ctSecU[0...<320]) (&ct[320 * i...<320 * (i + 1)])
    decodeDecompress10 (&ctSecU[0...<320]) (&mut u)
    ntt (&mut u)
    byteDecode12 (&dkPke[384 * i...<384 * (i + 1)]) (&mut s)
    mulNtts (&s) (&u) (&mut prod)
    let accCur := acc
    polyAdd (&accCur) (&prod) (&mut acc)
  invNtt (&mut acc)
  widenSlice (&mut ctSecV[0...<128]) (&ct[960...<1088])
  let mut v := newZeroPoly ()
  decodeDecompress4 (&ctSecV[0...<128]) (&mut v)
  let mut w := newZeroPoly ()
  let accFin := acc
  polySub (&v) (&accFin) (&mut w)
  encodeCompress1 (&w) (&mut mOut)

mp prove kpkeDecrypt by
  mp_vcgen
  all_goals try have := Range.split_usize (n := 3) ‹_ = _ ++ _ :: _›
  all_goals repeat (first | rw [if_pos (by decide)] at * | rw [if_neg (by omega)] at *)
  all_goals try simp only [widenSlice.Pre, decodeDecompress10.Pre, decodeDecompress10.Post,
    byteDecode12.Pre, byteDecode12.Post, decodeDecompress4.Pre, decodeDecompress4.Post,
    newZeroPoly.Post, ntt.Pre, ntt.Post, mulNtts.Pre, mulNtts.Post, polyAdd.Pre, polyAdd.Post,
    invNtt.Pre, invNtt.Post, polySub.Pre, polySub.Post, encodeCompress1.Pre, Slice.len,
    Slice.toList_ofVector, Vector.length_toList, beq_iff_eq, Scalar.toNat_usize, Scalar.bound_usize,
    sizeMax] at *
  all_goals
    first
    | trivial
    | decide
    | (exfalso; omega)
    | omega
    | assumption
    | (exact ⟨h_byteDecode12, h_ntt.1⟩)
    | (exact ⟨hinv, h_mulNtts.1⟩)
    | (exact h_polyAdd.1)
    | (exact ⟨h_decodeDecompress4, h_invNtt.1⟩)
    | (exact h_polySub.1)
    | (simp only [Vector.length_toList, List.length_take, List.length_drop, *] <;>
         first | trivial | decide | omega)

set_option mp.autoProve false in
-- FIPS 203 Algorithm 16 (`ML-KEM.KeyGen_internal`).
public mp def mlKemKeyGenInternal (d z : &Arr (Secret UInt8) 32)
    (ek : &mut Arr UInt8 1184) (dk : &mut Arr (Secret UInt8) 2400)
    ensures True : Unit := do
  let mut dkPke := zeroSec1152 ()
  kpkeKeyGen (&d) (&mut ek) (&mut dkPke)
  copySlice (&mut dk[0...<1152]) (&dkPke[0...<1152])
  let mut h : Arr UInt8 32 := .replicate _ 0
  sha3_256 (&ek[0...<1184]) (&mut h)
  widenSlice (&mut dk[1152...<2336]) (&ek[0...<1184])
  for i in 0...<32 invariant _ _ => True do
    let hi : Secret UInt8 := h[i]
    dk[2336 + i] := hi
    dk[2368 + i] := z[i]

mp prove mlKemKeyGenInternal by
  mp_vcgen
  all_goals try have := Range.split_usize (n := 32) ‹_ = _ ++ _ :: _›
  all_goals try simp only [kpkeKeyGen.Pre, copySlice.Pre, sha3_256.Pre, widenSlice.Pre,
    Slice.len, Slice.toList_ofVector, Vector.length_toList,
    Scalar.toNat_usize, Scalar.bound_usize, sizeMax] at *
  all_goals
    first
    | trivial
    | decide
    | (exfalso; omega)
    | omega
    | ((try simp only [true_and, if_true, Nat.reduceSub, Nat.reduceEqDiff, and_false, if_false] at *);
       simp only [Vector.length_toList, List.length_take, List.length_drop,
         List.length_append, Nat.min_def, *] <;> first | trivial | decide | omega)

set_option mp.autoProve false in
-- FIPS 203 Algorithm 17 (`ML-KEM.Encaps_internal`), returning `false` if `ek` fails modulus validation.
public mp def mlKemEncapsInternal (ek : &Arr UInt8 1184) (m : &Arr (Secret UInt8) 32)
    (kOut : &mut Arr (Secret UInt8) 32) (ctOut : &mut Arr UInt8 1088)
    ensures True : Bool := do
  if !checkEkModulus (&ek) then
    return false
  let mut h : Arr UInt8 32 := .replicate _ 0
  sha3_256 (&ek[0...<1184]) (&mut h)
  let mut hSec : Arr (Secret UInt8) 32 := .replicate _ 0
  for i in 0...<32 invariant _ _ => True do
    let hi : Secret UInt8 := h[i]
    hSec[i] := hi
  let mut kr : Arr (Secret UInt8) 64 := .replicate _ 0
  sha3_512Two (&m[0...<32]) (&hSec[0...<32]) (&mut kr)
  for i in 0...<32 invariant _ _ => True do
    kOut[i] := kr[i]
  let mut r : Arr (Secret UInt8) 32 := .replicate _ 0
  for i in 0...<32 invariant _ _ => True do
    r[i] := kr[32 + i]
  let mut ctSec := zeroSec1088 ()
  kpkeEncrypt (&ek) (&m) (&r) (&mut ctSec)
  declassifySlice (&mut ctOut[0...<1088]) (&ctSec[0...<1088])
  return true

mp prove mlKemEncapsInternal by
  mp_vcgen
  all_goals try have := Range.split_usize (n := 32) ‹_ = _ ++ _ :: _›
  all_goals repeat (first | rw [if_pos (by decide)] at * | rw [if_neg (by omega)] at *)
  all_goals try simp only [checkEkModulus.Pre, sha3_256.Pre, sha3_512Two.Pre,
    kpkeEncrypt.Pre, declassifySlice.Pre, Slice.len, Slice.toList_ofVector,
    Vector.length_toList, Scalar.toNat_usize, Scalar.bound_usize, sizeMax] at *
  all_goals
    first
    | trivial
    | decide
    | (exfalso; omega)
    | omega
    | (simp only [Vector.length_toList, *] <;> first | trivial | decide | omega)

set_option mp.autoProve false in
-- FIPS 203 Algorithm 18 (`ML-KEM.Decaps_internal`) with `dk` hash validation and branchless implicit rejection.
public mp def mlKemDecapsInternal (dk : &Arr (Secret UInt8) 2400) (ct : &Arr UInt8 1088)
    (kOut : &mut Arr (Secret UInt8) 32)
    ensures True : Bool := do
  let mut ekPub := zeroPub1184Tab.make ()
  -- `ek` embedded in `dk` is the public encapsulation key needed by `SampleNTT` and key validation.
  declassifySlice (&mut ekPub[0...<1184]) (&dk[1152...<2336])
  let mut hCalc : Arr UInt8 32 := .replicate _ 0
  sha3_256 (&ekPub[0...<1184]) (&mut hCalc)
  let mut hCalcSec : Arr (Secret UInt8) 32 := .replicate _ 0
  let mut hStored : Arr (Secret UInt8) 32 := .replicate _ 0
  let mut zSec : Arr (Secret UInt8) 32 := .replicate _ 0
  for i in 0...<32 invariant _ _ => True do
    let hc : Secret UInt8 := hCalc[i]
    hCalcSec[i] := hc
    hStored[i] := dk[2336 + i]
    zSec[i] := dk[2368 + i]
  let eqFlag := ctEq32 (&hCalcSec) (&hStored)
  if declassify eqFlag == 0 || !checkEkModulus (&ekPub) then
    return false
  let mut dkPke := zeroSec1152 ()
  copySlice (&mut dkPke[0...<1152]) (&dk[0...<1152])
  let mut mPrime : Arr (Secret UInt8) 32 := .replicate _ 0
  kpkeDecrypt (&dkPke) (&ct) (&mut mPrime)
  let mut kr : Arr (Secret UInt8) 64 := .replicate _ 0
  sha3_512Two (&mPrime[0...<32]) (&hStored[0...<32]) (&mut kr)
  let mut rPrime : Arr (Secret UInt8) 32 := .replicate _ 0
  for i in 0...<32 invariant _ _ => True do
    rPrime[i] := kr[32 + i]
  let mut ctSec := zeroSec1088 ()
  kpkeEncrypt (&ekPub) (&mPrime) (&rPrime) (&mut ctSec)
  let mut ctPub := zeroSec1088 ()
  widenSlice (&mut ctPub[0...<1088]) (&ct[0...<1088])
  let mut kBar : Arr (Secret UInt8) 32 := .replicate _ 0
  shake256Two (&zSec[0...<32]) (&ctPub[0...<1088]) (&mut kBar[0...<32])
  let neq := ctNeq1088 (&ctSec) (&ct)
  let mask : Secret UInt8 := 0 -% neq
  for i in 0...<32 invariant _ _ => True do
    let kp := kr[i]
    kOut[i] := kp ^^^ ((kp ^^^ kBar[i]) &&& mask)
  return true

mp prove mlKemDecapsInternal by
  mp_vcgen
  all_goals try have := Range.split_usize (n := 32) ‹_ = _ ++ _ :: _›
  all_goals repeat (first | rw [if_pos (by decide)] at * | rw [if_neg (by omega)] at *)
  all_goals try simp only [declassifySlice.Pre, sha3_256.Pre, ctEq32.Pre, checkEkModulus.Pre,
    copySlice.Pre, kpkeDecrypt.Pre, sha3_512Two.Pre, kpkeEncrypt.Pre, widenSlice.Pre,
    shake256Two.Pre, ctNeq1088.Pre, Slice.len, Slice.toList_ofVector, Vector.length_toList,
    Scalar.toNat_usize, Scalar.bound_usize, sizeMax] at *
  all_goals
    first
    | trivial
    | decide
    | (exfalso; omega)
    | omega
    | (simp only [Vector.length_toList, List.length_take, List.length_drop, *] <;>
         first | trivial | decide | omega)

end Millipede.Lib.Crypto.MlKem

mp unit

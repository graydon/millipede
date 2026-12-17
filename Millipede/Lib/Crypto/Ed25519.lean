module

public import Millipede.Lib.Crypto.Field25519

/-!
# Constant-time Ed25519

This module implements RFC 8032 Ed25519 key derivation, signing, and signature verification in
constant-time mode (`mp.constantTime true`), built on the verified `GF(2^255 - 19)` arithmetic in
`Millipede.Lib.Crypto.Field25519`.

It pairs pure Lean mathematical specifications for extended twisted Edwards coordinates
`(X : Y : Z : T)`, scalar arithmetic modulo `L`, and SHA-512 with constant-time `mp def`
implementations and `mp prove` functional correctness theorems.
-/

set_option experimental.vcgen true
set_option mp.constantTime true

namespace Millipede.Lib.Crypto.Ed25519

open Millipede
open Millipede.Lib.Crypto.Field25519

/-! ## Constants -/

/-- The prime order `L` of the Ed25519 base point subgroup. -/
public abbrev orderL : Nat := 2 ^ 252 + 27742317777372353535851937790883648493

/-- The Edwards curve parameter `d = -121665 / 121666 mod p`. -/
public abbrev curveD : Nat := 37095705934669439343138083508754565189542113879843219016388785533085940283555

/-- Twice the curve parameter `2 * d mod p`, used in unified point addition. -/
public abbrev curveD2 : Nat := 16295367250680780974490674513165176452449235426866156013048779062215315747161

/-- A square root of `-1` modulo `prime`, `2^((p - 1) / 4) mod p`. -/
public abbrev sqrtM1 : Nat := 19681161376707505956807079304988542015446066515923890162744021073123829784752

/-- The x-coordinate of the Ed25519 base point `B`. -/
public abbrev baseX : Nat := 15112221349535400772501151409588531511454012693041857206046113283949847762202

/-- The y-coordinate `4 / 5 mod p` of the Ed25519 base point `B`. -/
public abbrev baseY : Nat := 46316835694926478169428394003475163141307993866256225615783033603165251855960

/-- The extended coordinate `baseX * baseY mod p` of the Ed25519 base point `B`. -/
public abbrev baseT : Nat := 46827403850823179245072216630277197565144205554125654976674165829533817101731

/-- The 80 round constants of SHA-512 (FIPS 180-4), computed at elaboration. -/
mp table sha512K : Arr UInt64 80 := #v[
  0x428a2f98d728ae22, 0x7137449123ef65cd, 0xb5c0fbcfec4d3b2f, 0xe9b5dba58189dbbc, 0x3956c25bf348b538, 0x59f111f1b605d019, 0x923f82a4af194f9b, 0xab1c5ed5da6d8118,
  0xd807aa98a3030242, 0x12835b0145706fbe, 0x243185be4ee4b28c, 0x550c7dc3d5ffb4e2, 0x72be5d74f27b896f, 0x80deb1fe3b1696b1, 0x9bdc06a725c71235, 0xc19bf174cf692694,
  0xe49b69c19ef14ad2, 0xefbe4786384f25e3, 0x0fc19dc68b8cd5b5, 0x240ca1cc77ac9c65, 0x2de92c6f592b0275, 0x4a7484aa6ea6e483, 0x5cb0a9dcbd41fbd4, 0x76f988da831153b5,
  0x983e5152ee66dfab, 0xa831c66d2db43210, 0xb00327c898fb213f, 0xbf597fc7beef0ee4, 0xc6e00bf33da88fc2, 0xd5a79147930aa725, 0x06ca6351e003826f, 0x142929670a0e6e70,
  0x27b70a8546d22ffc, 0x2e1b21385c26c926, 0x4d2c6dfc5ac42aed, 0x53380d139d95b3df, 0x650a73548baf63de, 0x766a0abb3c77b2a8, 0x81c2c92e47edaee6, 0x92722c851482353b,
  0xa2bfe8a14cf10364, 0xa81a664bbc423001, 0xc24b8b70d0f89791, 0xc76c51a30654be30, 0xd192e819d6ef5218, 0xd69906245565a910, 0xf40e35855771202a, 0x106aa07032bbd1b8,
  0x19a4c116b8d2d0c8, 0x1e376c085141ab53, 0x2748774cdf8eeb99, 0x34b0bcb5e19b48a8, 0x391c0cb3c5c95a63, 0x4ed8aa4ae3418acb, 0x5b9cca4f7763e373, 0x682e6ff3d6b2b8a3,
  0x748f82ee5defb2fc, 0x78a5636f43172f60, 0x84c87814a1f0ab72, 0x8cc702081a6439ec, 0x90befffa23631e28, 0xa4506cebde82bde9, 0xbef9a3f7b2c67915, 0xc67178f2e372532b,
  0xca273eceea26619c, 0xd186b8c721c0c207, 0xeada7dd6cde0eb1e, 0xf57d4f7fee6ed178, 0x06f067aa72176fba, 0x0a637dc5a2c898a6, 0x113f9804bef90dae, 0x1b710b35131c471b,
  0x28db77f523047d84, 0x32caab7b40c72493, 0x3c9ebe0a15c9bebc, 0x431d67c49c100d4c, 0x4cc5d4becb3e42b6, 0x597f299cfc657e2a, 0x5fcb6fab3ad6faec, 0x6c44198c4a475817]

/-! ## Pure Mathematical Specification -/

/-- Natural number represented by eight 32-bit limbs, least significant first. -/
@[expose] public def val8 (l0 l1 l2 l3 l4 l5 l6 l7 : Nat) : Nat :=
  l0 + 2 ^ 32 * l1 + 2 ^ 64 * l2 + 2 ^ 96 * l3 +
    2 ^ 128 * l4 + 2 ^ 160 * l5 + 2 ^ 192 * l6 + 2 ^ 224 * l7

/-- Extended twisted Edwards point `(X : Y : Z : T)` with `x = X/Z`, `y = Y/Z`, `T = XY/Z`.
This is data for the pure mathematical specification. -/
public structure EdPt where
  /-- projective X coordinate -/
  x : Nat
  /-- projective Y coordinate -/
  y : Nat
  /-- projective Z coordinate -/
  z : Nat
  /-- extended coordinate `T = X*Y/Z` -/
  t : Nat
  deriving DecidableEq, Repr

/-- The neutral point `(0, 1, 1, 0)` on Edwards25519. -/
@[expose] public def edNeutral : EdPt := ⟨0, 1, 1, 0⟩

/-- The Ed25519 base point `B`. -/
@[expose] public def edBase : EdPt := ⟨baseX, baseY, 1, baseT⟩

/-- Curve equation `-X^2 * Z^2 + Y^2 * Z^2 ≡ Z^4 + d * X^2 * Y^2 (mod p)`, `Z ≢ 0`, `X*Y ≡ T*Z`. -/
@[expose] public def edOnCurve (pt : EdPt) : Prop :=
  let x2 := fmul pt.x pt.x
  let y2 := fmul pt.y pt.y
  let z2 := fmul pt.z pt.z
  pt.z % prime ≠ 0 ∧
    fmul pt.x pt.y = fmul pt.t pt.z ∧
    fmul (fsub y2 x2) z2 = fadd (fmul z2 z2) (fmul curveD (fmul x2 y2))

instance (pt : EdPt) : Decidable (edOnCurve pt) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- Projective equality of two extended points. -/
@[expose] public def edEq (p q : EdPt) : Bool :=
  (fmul p.x q.z == fmul q.x p.z) && (fmul p.y q.z == fmul q.y p.z)

/-- Negation of an extended point. -/
@[expose] public def edNeg (p : EdPt) : EdPt :=
  ⟨fneg p.x, p.y % prime, p.z % prime, fneg p.t⟩

/-- Point doubling (`dbl-2008-hwcd`, RFC 8032 section 5.1.4) in extended coordinates. -/
@[expose] public def edDbl (p : EdPt) : EdPt :=
  let a := fmul p.x p.x
  let b := fmul p.y p.y
  let c := fadd (fmul p.z p.z) (fmul p.z p.z)
  let h := fadd a b
  let xy := fadd p.x p.y
  let e := fsub h (fmul xy xy)
  let g := fsub a b
  let f := fadd c g
  ⟨fmul e f, fmul g h, fmul f g, fmul e h⟩

/-- Unified complete point addition (`add-2008-hwcd-3`, RFC 8032 section 5.1.4). -/
@[expose] public def edAdd (p q : EdPt) : EdPt :=
  let a := fmul (fsub p.y p.x) (fsub q.y q.x)
  let b := fmul (fadd p.y p.x) (fadd q.y q.x)
  let c := fmul (fmul p.t curveD2) q.t
  let d0 := fmul p.z q.z
  let d := fadd d0 d0
  let e := fsub b a
  let f := fsub d c
  let g := fadd d c
  let h := fadd b a
  ⟨fmul e f, fmul g h, fmul f g, fmul e h⟩

/-- Scalar multiplication loop over the low `n` bits of `s`, from MSB down to LSB. -/
@[expose] public def edMulLoop (p : EdPt) (s : Nat) : Nat → EdPt → EdPt
  | 0, acc => acc
  | n + 1, acc =>
    let dbl := edDbl acc
    let next := if (s / 2 ^ n) % 2 = 1 then edAdd dbl p else dbl
    edMulLoop p s n next

/-- Scalar multiplication `[s]p` over 256 scalar bits. -/
@[expose] public def edMul (s : Nat) (p : EdPt) : EdPt :=
  edMulLoop p s 256 edNeutral

/-- RFC 8032 section 5.1.2 encoding of an extended point into 32 bytes. -/
@[expose] public def edEncode (p : EdPt) : List UInt8 :=
  let zi := finv p.z
  let x := fmul p.x zi
  let y := fmul p.y zi
  let bs := leBytes 32 y
  let b31 := bs.getD 31 0
  bs.set 31 (b31 ||| UInt8.ofNat ((x % 2) * 128))

/-- Core algebraic decoding step after computing candidate `cand` and check value `chk`. -/
@[expose] public def edDecodeCore (y sign u chk cand : Nat) : Option EdPt :=
  let x? :=
    if chk == u then some cand
    else if chk == fneg u then some (fmul cand sqrtM1)
    else none
  match x? with
  | none => none
  | some x =>
    if x == 0 && sign == 1 then none
    else
      let xf := if x % 2 != sign then fneg x else x
      some ⟨xf, y, 1, fmul xf y⟩

/-- RFC 8032 section 5.1.3 point decoding from 32 bytes, rejecting non-canonical `y ≥ p`,
non-square residues, and `x = 0` with sign bit `1`. -/
@[expose] public def edDecode (bs : List UInt8) : Option EdPt :=
  if bs.length != 32 then none
  else
    let y := leNum bs % 2 ^ 255
    let sign := (bs.getD 31 0).toNat / 128
    if prime ≤ y then none
    else
      let y2 := fmul y y
      let u := fsub y2 1
      let v := fadd (fmul curveD y2) 1
      let v3 := fmul v (fmul v v)
      let v7 := fmul v (fmul v3 v3)
      let cand := fmul (fmul u v3) (fpow2523 (fmul u v7))
      let chk := fmul v (fmul cand cand)
      edDecodeCore y sign u chk cand

/-- RFC 8032 section 5.1.5 secret scalar clamping of 32 bytes. -/
@[expose] public def clampScalar (bs : List UInt8) : Nat :=
  leNum bs % 2 ^ 255 / 8 * 8 % 2 ^ 254 + 2 ^ 254

/-- Rotate a 64-bit word right by `n` bits (`0 < n < 64`). -/
@[expose] public def rotr64 (x : UInt64) (n : UInt64) : UInt64 :=
  (x >>> n) ||| (x <<< (64 - n))

/-- SHA-512 initial hash values (FIPS 180-4). -/
@[expose] public def sha512IV : Vector UInt64 8 := #v[
  0x6a09e667f3bcc908, 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1,
  0x510e527fade682d1, 0x9b05688c2b3e6c1f, 0x1f83d9abfb41bd6b, 0x5be0cd19137e2179]

/-- One SHA-512 round with rolling 16-word message schedule `w`. -/
@[expose] public def sha512Round (t : Nat) (st : Vector UInt64 8) (w : Vector UInt64 16) :
    Vector UInt64 8 × Vector UInt64 16 :=
  let w' := if t < 16 then w else
    let w15 := w[(t + 1) % 16]'(Nat.mod_lt _ (by decide))
    let w2 := w[(t + 14) % 16]'(Nat.mod_lt _ (by decide))
    let s0 := rotr64 w15 1 ^^^ rotr64 w15 8 ^^^ (w15 >>> 7)
    let s1 := rotr64 w2 19 ^^^ rotr64 w2 61 ^^^ (w2 >>> 6)
    let idx := t % 16
    w.set idx (w[idx]'(Nat.mod_lt _ (by decide)) + s0 +
      w[(t + 9) % 16]'(Nat.mod_lt _ (by decide)) + s1) (Nat.mod_lt _ (by decide))
  let a := st[0]; let b := st[1]; let c := st[2]; let d := st[3]
  let e := st[4]; let f := st[5]; let g := st[6]; let h := st[7]
  let s1 := rotr64 e 14 ^^^ rotr64 e 18 ^^^ rotr64 e 41
  let ch := (e &&& f) ^^^ (~~~e &&& g)
  let t1 := h + s1 + ch + sha512K.getD t 0 + w'[t % 16]'(Nat.mod_lt _ (by decide))
  let s0 := rotr64 a 28 ^^^ rotr64 a 34 ^^^ rotr64 a 39
  let maj := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
  let t2 := s0 + maj
  (#v[t1 + t2, a, b, c, d + t1, e, f, g], w')

/-- Iterate `n` SHA-512 rounds starting at round `80 - n`. -/
@[expose] public def sha512Rounds : Nat → Vector UInt64 8 → Vector UInt64 16 → Vector UInt64 8
  | 0, st, _ => st
  | n + 1, st, w =>
    let (st', w') := sha512Round (79 - n) st w
    sha512Rounds n st' w'

/-- Big-endian 64-bit word from eight bytes starting at offset `off` in `bs`. -/
@[expose] public def beWord64 (bs : List UInt8) (off : Nat) : UInt64 :=
  (List.range 8).foldl (fun acc k => (acc <<< 8) ||| (bs.getD (off + k) 0).toUInt64) 0

/-- Pad `msg` according to FIPS 180-4 SHA-512 (for lengths below `2^61` bytes). -/
@[expose] public def sha512Pad (msg : List UInt8) : List UInt8 :=
  let bitLen : UInt64 := UInt64.ofNat (msg.length * 8)
  let zeros := (240 - (msg.length + 1) % 128) % 128
  let lenBytes := (List.range 8).map fun k => ((bitLen >>> UInt64.ofNat ((7 - k) * 8)) &&& 255).toUInt8
  msg ++ [0x80] ++ List.replicate (zeros + 8) 0 ++ lenBytes

/-- Compress `n` 128-byte blocks of `padded` into SHA-512 state `hv`. -/
@[expose] public def sha512CompressBlocks (padded : List UInt8) (off : Nat) :
    Nat → Vector UInt64 8 → Vector UInt64 8
  | 0, hv => hv
  | n + 1, hv =>
    let w : Vector UInt64 16 := Vector.ofFn fun k => beWord64 padded (off + k.1 * 8)
    let st := sha512Rounds 80 hv w
    let hv' := Vector.ofFn fun k => hv[k.1] + st[k.1]
    sha512CompressBlocks padded (off + 128) n hv'

/-- Pure Lean SHA-512 digest of `msg` as 64 bytes. -/
@[expose] public def sha512Spec (msg : List UInt8) : List UInt8 :=
  let padded := sha512Pad msg
  let hv := sha512CompressBlocks padded 0 (padded.length / 128) sha512IV
  hv.toList.flatMap fun w =>
    (List.range 8).map fun k => ((w >>> UInt64.ofNat ((7 - k) * 8)) &&& 255).toUInt8

/-- Pure RFC 8032 Ed25519 public key derivation from a 32-byte secret key. -/
@[expose] public def edDerivePkSpec (sk : List UInt8) : Option (List UInt8) :=
  if sk.length != 32 then none
  else
    let h := sha512Spec sk
    let s := clampScalar (h.take 32)
    some (edEncode (edMul s edBase))

/-- Pure RFC 8032 Ed25519 signing of `msg` under 32-byte secret key `sk`. -/
@[expose] public def edSignSpec (sk msg : List UInt8) : Option (List UInt8) :=
  if sk.length != 32 then none
  else
    let h := sha512Spec sk
    let s := clampScalar (h.take 32)
    let prefixBytes := h.drop 32
    let pk := edEncode (edMul s edBase)
    let r := leNum (sha512Spec (prefixBytes ++ msg)) % orderL
    let rBytes := edEncode (edMul r edBase)
    let k := leNum (sha512Spec (rBytes ++ pk ++ msg)) % orderL
    let sigS := (r + k * s) % orderL
    some (rBytes ++ leBytes 32 sigS)

/-- Pure RFC 8032 section 5.1.7 cofactored signature verification. -/
@[expose] public def edVerifySpec (pk msg sig : List UInt8) : Bool :=
  if pk.length != 32 || sig.length != 64 then false
  else
    let rBytes := sig.take 32
    let sBytes := sig.drop 32
    match edDecode pk, edDecode rBytes with
    | some ptA, some ptR =>
      let s := leNum sBytes
      if orderL ≤ s then false
      else
        let k := leNum (sha512Spec (rBytes ++ pk ++ msg)) % orderL
        let lhs := edMul s edBase
        let rhs := edAdd ptR (edMul k ptA)
        let diff := edAdd lhs (edNeg rhs)
        edEq (edDbl (edDbl (edDbl diff))) edNeutral
    | _, _ => false

/-! ## Pure Algebraic Correctness Lemmas -/

/-- The neutral point lies on the Edwards25519 curve. -/
public theorem edNeutral_onCurve : edOnCurve edNeutral := by decide

/-- The Ed25519 base point `B` lies on the Edwards25519 curve. -/
public theorem edBase_onCurve : edOnCurve edBase := by decide

private theorem fmul_mod_left (a b : Nat) : fmul (a % prime) b = fmul a b := mod_mul_left a b
private theorem fmul_mod_right (a b : Nat) : fmul a (b % prime) = fmul a b := mod_mul_right a b

private theorem fadd_cases {a b : Nat} (ha : a < prime) (hb : b < prime) :
    fadd a b = if a + b < prime then a + b else a + b - prime := by
  simp only [fadd]
  split
  · next h => exact Nat.mod_eq_of_lt h
  · next h =>
    rw [Nat.mod_eq_sub_mod (by omega)]
    exact Nat.mod_eq_of_lt (by omega)

private theorem fsub_cases {a b : Nat} (ha : a < prime) (hb : b < prime) :
    fsub a b = if b ≤ a then a - b else a + prime - b := by
  simp only [fsub, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  split
  · next h =>
    rw [show a + prime - b = (a - b) + prime by omega, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (by omega)
  · next h => exact Nat.mod_eq_of_lt (by omega)

/-- `(y + x) - (y - x) ≡ 2 * x (mod p)`. -/
private theorem fsub_fadd_fsub (x y : Nat) : fsub (fadd y x) (fsub y x) = (2 * x) % prime := by
  have go : ∀ a b, a < prime → b < prime → fsub (fadd b a) (fsub b a) = (2 * a) % prime := by
    intro a b ha hb
    rw [fadd_cases hb ha, fsub_cases hb ha]
    have key : fsub (if b + a < prime then b + a else b + a - prime)
        (if a ≤ b then b - a else b + prime - a) =
        if 2 * a < prime then 2 * a else 2 * a - prime := by
      by_cases h1 : b + a < prime <;> by_cases h2 : a ≤ b <;> by_cases h3 : 2 * a < prime <;>
        simp only [h1, h2, h3, ↓reduceIte] <;>
        rw [fsub_cases (by omega) (by omega)] <;> split <;> omega
    rw [key]
    split
    · exact (Nat.mod_eq_of_lt (by omega)).symm
    · rw [Nat.mod_eq_sub_mod (by omega)]; exact (Nat.mod_eq_of_lt (by omega)).symm
  have h1 := go (x % prime) (y % prime) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
  have h2x : (2 * (x % prime)) % prime = (2 * x) % prime := mod_mul_right 2 x
  simpa only [fadd, fsub, Nat.add_mod y x prime, Nat.mod_mod, h2x] using h1

/-- `(y + x) + (y - x) ≡ 2 * y (mod p)`. -/
private theorem fadd_fadd_fsub (x y : Nat) : fadd (fadd y x) (fsub y x) = (2 * y) % prime := by
  have go : ∀ a b, a < prime → b < prime → fadd (fadd b a) (fsub b a) = (2 * b) % prime := by
    intro a b ha hb
    rw [fadd_cases hb ha, fsub_cases hb ha]
    split <;> split
    · simp only [fadd, show b + a + (b - a) = 2 * b by omega]
    · simp only [fadd, show b + a + (b + prime - a) = 2 * b + prime by omega, Nat.add_mod_right]
    · simp only [fadd, show b + a - prime + (b - a) = 2 * b - prime by omega]
      exact (Nat.mod_eq_sub_mod (by omega)).symm
    · simp only [fadd, show b + a - prime + (b + prime - a) = 2 * b by omega]
  have h1 := go (x % prime) (y % prime) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
  have h2y : (2 * (y % prime)) % prime = (2 * y) % prime := mod_mul_right 2 y
  simpa only [fadd, fsub, Nat.add_mod y x prime, Nat.mod_mod, h2y] using h1

/-- Negating a curve point keeps it on the curve. -/
public theorem edNeg_onCurve (pt : EdPt) (h : edOnCurve pt) : edOnCurve (edNeg pt) := by
  rcases h with ⟨hz, hxy, hcurve⟩
  simp only [edOnCurve, edNeg] at *
  refine ⟨by rwa [Nat.mod_mod], ?_, ?_⟩
  · rw [fmul_mod_right, fmul_fneg_left, fmul_mod_right, fmul_fneg_left, hxy]
  · rw [fneg_mul_fneg, fmul_mod_left, fmul_mod_right, fmul_mod_left, fmul_mod_right]
    exact hcurve

/-- Projective equality is reflexive. -/
public theorem edEq_refl (pt : EdPt) : edEq pt pt = true := by
  simp [edEq, fmul]

/-- Projective equality is symmetric. -/
public theorem edEq_symm (p q : EdPt) : edEq p q = edEq q p := by
  apply Bool.eq_iff_iff.mpr
  simp only [edEq, Bool.and_eq_true, beq_iff_eq]
  rw [eq_comm (a := fmul p.x q.z), eq_comm (a := fmul p.y q.z)]

/-- Doubling the neutral point yields the neutral point. -/
public theorem edDbl_neutral : edEq (edDbl edNeutral) edNeutral = true := by decide

/-- Adding the neutral point on the left preserves any extended point up to projective equality. -/
public theorem edAdd_neutral_left (pt : EdPt) : edEq (edAdd edNeutral pt) pt = true := by
  have h1 : fsub 1 0 = 1 := by decide
  have h2 : fadd 1 0 = 1 := by decide
  have hm1 : ∀ x, fmul 1 x = x % prime := fun x => by simp [fmul]
  have hm0 : ∀ x, fmul 0 x = 0 := fun x => by simp [fmul]
  have hfsub_lt : ∀ x y, fsub x y < prime := fun _ _ => Nat.mod_lt _ (by decide)
  have hfadd_lt : ∀ x y, fadd x y < prime := fun _ _ => Nat.mod_lt _ (by decide)
  have hsub0 : ∀ x, fsub x 0 = x % prime := fun x => by simp [fsub]
  have hadd0 : ∀ x, fadd x 0 = x % prime := fun x => by simp [fadd]
  have hd : fadd (pt.z % prime) (pt.z % prime) = (2 * pt.z) % prime := by
    simp only [fadd]; rw [← Nat.add_mod, show pt.z + pt.z = 2 * pt.z by omega]
  simp only [edAdd, edNeutral, h1, h2, hm1, hm0, Nat.mod_eq_of_lt (hfsub_lt _ _),
    Nat.mod_eq_of_lt (hfadd_lt _ _), hd, hsub0, hadd0, fsub_fadd_fsub, fadd_fadd_fsub]
  simp only [edEq, Bool.and_eq_true, beq_iff_eq, fmul, mod_mul_left, mod_mul_right]
  refine ⟨?_, ?_⟩ <;> (congr 1; ac_rfl)

/-- Encoding and decoding the neutral point is an exact round trip. -/
public theorem edDecode_edEncode_neutral : edDecode (edEncode edNeutral) = some edNeutral := by
  decide +kernel

/-- Encoding and decoding the base point `B` is an exact round trip. -/
public theorem edDecode_edEncode_base : edDecode (edEncode edBase) = some edBase := by
  decide +kernel

/-! ## Constant-Time Twisted Edwards25519 Arithmetic -/

/-- Extended twisted Edwards point in four 51-bit-limb field elements. -/
public structure ExtPt where
  /-- projective X coordinate -/
  x : Fe
  /-- projective Y coordinate -/
  y : Fe
  /-- projective Z coordinate -/
  z : Fe
  /-- extended coordinate `T = X * Y / Z` -/
  t : Fe
  deriving Data

/-- Interpret a concrete `ExtPt` as its mathematical `EdPt` specification. -/
@[expose] public def ptVal (p : ExtPt) : EdPt :=
  ⟨feVal p.x, feVal p.y, feVal p.z, feVal p.t⟩

/-- Weak 52-bit limb bound invariant across all four coordinates of `p`. -/
@[expose] public def PtWeak (p : ExtPt) : Prop :=
  FeWeak p.x ∧ FeWeak p.y ∧ FeWeak p.z ∧ FeWeak p.t

/-- Coordinatewise congruence modulo `prime` between two extended points. -/
@[expose] public def ptMod (p q : EdPt) : Prop :=
  p.x % prime = q.x % prime ∧ p.y % prime = q.y % prime ∧
    p.z % prime = q.z % prime ∧ p.t % prime = q.t % prime

private theorem fadd_mod_left (a b : Nat) : fadd (a % prime) b = fadd a b := by
  simp only [fadd, Nat.add_mod, Nat.mod_mod]
private theorem fadd_mod_right (a b : Nat) : fadd a (b % prime) = fadd a b := by
  simp only [fadd, Nat.add_mod, Nat.mod_mod]
private theorem fsub_mod_left (a b : Nat) : fsub (a % prime) b = fsub a b := by
  simp only [fsub, Nat.mod_mod]
private theorem fsub_mod_right (a b : Nat) : fsub a (b % prime) = fsub a b := by
  simp only [fsub, Nat.mod_mod]
private theorem fneg_mod (a : Nat) : fneg (a % prime) = fneg a := by
  simp only [fneg, fsub, Nat.mod_mod]
private theorem fadd_mod_out (a b : Nat) : fadd a b % prime = fadd a b := Nat.mod_mod _ _
private theorem fsub_mod_out (a b : Nat) : fsub a b % prime = fsub a b := Nat.mod_mod _ _
private theorem fmul_mod_out (a b : Nat) : fmul a b % prime = fmul a b := Nat.mod_mod _ _
private theorem fneg_mod_out (a : Nat) : fneg a % prime = fneg a := Nat.mod_mod _ _
private theorem fadd_cong {a b a' b' : Nat} (ha : a % prime = a') (hb : b % prime = b') :
    fadd a b = fadd a' b' := by
  rw [← fadd_mod_left, ← fadd_mod_right (a % prime), ha, hb]
private theorem fsub_cong {a b a' b' : Nat} (ha : a % prime = a') (hb : b % prime = b') :
    fsub a b = fsub a' b' := by
  rw [← fsub_mod_left, ← fsub_mod_right (a % prime), ha, hb]
private theorem fmul_cong {a b a' b' : Nat} (ha : a % prime = a') (hb : b % prime = b') :
    fmul a b = fmul a' b' := by
  rw [← fmul_mod_left, ← fmul_mod_right (a % prime), ha, hb]
private theorem fneg_cong {a a' : Nat} (ha : a % prime = a') : fneg a = fneg a' := by
  rw [← fneg_mod, ha]

private theorem ptMod_refl (p : EdPt) : ptMod p p := ⟨rfl, rfl, rfl, rfl⟩
private theorem ptMod_trans {p q r : EdPt} (h1 : ptMod p q) (h2 : ptMod q r) : ptMod p r :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.1.trans h2.2.2.1, h1.2.2.2.trans h2.2.2.2⟩

private theorem edDbl_ptMod {p q : EdPt} (h : ptMod p q) : ptMod (edDbl p) (edDbl q) := by
  rcases h with ⟨hx, hy, hz, _⟩; simp only [ptMod, edDbl]
  rw [fmul_cong hx hx, fmul_cong hy hy, fmul_cong hz hz, fadd_cong hx hy]
  simp only [fmul_mod_left, fmul_mod_right, fadd_mod_left, fadd_mod_right, and_self]

private theorem edAdd_ptMod {p₁ q₁ p₂ q₂ : EdPt} (h1 : ptMod p₁ q₁) (h2 : ptMod p₂ q₂) :
    ptMod (edAdd p₁ p₂) (edAdd q₁ q₂) := by
  rcases h1 with ⟨hx1, hy1, hz1, ht1⟩; rcases h2 with ⟨hx2, hy2, hz2, ht2⟩; simp only [ptMod, edAdd]
  have hpt : fmul (fmul p₁.t curveD2) p₂.t = fmul (fmul q₁.t curveD2) q₂.t := by
    have h1' : fmul p₁.t curveD2 = fmul q₁.t curveD2 := by
      rw [fmul_cong ht1 (rfl : curveD2 % prime = _), fmul_mod_left, fmul_mod_right]
    rw [fmul_cong (by rw [h1']) ht2, fmul_mod_left, fmul_mod_right]
  rw [fsub_cong hy1 hx1, fsub_cong hy2 hx2, fadd_cong hy1 hx1, fadd_cong hy2 hx2,
    hpt, fmul_cong hz1 hz2]
  simp only [fsub_mod_left, fsub_mod_right, fadd_mod_left, fadd_mod_right,
    fmul_mod_left, fmul_mod_right, and_self]

private theorem edMulLoop_ptMod (p : EdPt) (s : Nat) : ∀ (n : Nat) {a b : EdPt},
    ptMod a b → ptMod (edMulLoop p s n a) (edMulLoop p s n b)
  | 0, _, _, hab => hab
  | n + 1, _, _, hab => by
    simp only [edMulLoop]
    apply edMulLoop_ptMod p s n
    split
    · exact edAdd_ptMod (edDbl_ptMod hab) (ptMod_refl p)
    · exact edDbl_ptMod hab

private theorem fmul_mod_eq {a b a' b' : Nat} (ha : a % prime = a' % prime)
    (hb : b % prime = b' % prime) : fmul a b = fmul a' b' := by
  simp only [fmul]
  conv => lhs; rw [Nat.mul_mod, ha, hb, ← Nat.mul_mod]

private theorem finv_mod_eq {a b : Nat} (h : a % prime = b % prime) : finv a = finv b := by
  simp only [finv, h]

private theorem edNeg_ptMod {p q : EdPt} (h : ptMod p q) : ptMod (edNeg p) (edNeg q) := by
  rcases h with ⟨hx, hy, hz, ht⟩
  simp only [ptMod, edNeg, fneg, fsub, Nat.zero_mod, Nat.zero_add, Nat.mod_mod]
  exact ⟨by rw [hx], hy, hz, by rw [ht]⟩

private theorem edMulLoop_ptMod' {p q : EdPt} (hpq : ptMod p q) (s : Nat) :
    ∀ (n : Nat) {a b : EdPt}, ptMod a b → ptMod (edMulLoop p s n a) (edMulLoop q s n b)
  | 0, _, _, hab => hab
  | n + 1, _, _, hab => by
    simp only [edMulLoop]
    apply edMulLoop_ptMod' hpq s n
    split
    · exact edAdd_ptMod (edDbl_ptMod hab) hpq
    · exact edDbl_ptMod hab

private theorem edMul_ptMod (s : Nat) {p q : EdPt} (h : ptMod p q) :
    ptMod (edMul s p) (edMul s q) :=
  edMulLoop_ptMod' h s 256 ⟨rfl, rfl, rfl, rfl⟩

private theorem edEq_ptMod {p₁ q₁ p₂ q₂ : EdPt} (h1 : ptMod p₁ q₁) (h2 : ptMod p₂ q₂) :
    edEq p₁ p₂ = edEq q₁ q₂ := by
  rcases h1 with ⟨hx1, hy1, hz1, _⟩; rcases h2 with ⟨hx2, hy2, hz2, _⟩
  simp only [edEq, fmul_mod_eq hx1 hz2, fmul_mod_eq hx2 hz1,
    fmul_mod_eq hy1 hz2, fmul_mod_eq hy2 hz1]

private theorem edEncode_ptMod {p q : EdPt} (h : ptMod p q) : edEncode p = edEncode q := by
  rcases h with ⟨hx, hy, hz, _⟩
  have hzi : finv p.z % prime = finv q.z % prime := congrArg (· % prime) (finv_mod_eq hz)
  simp only [edEncode, fmul_mod_eq hx hzi, fmul_mod_eq hy hzi]

private theorem u64_one_sub_bit {x : UInt64} (hx : x.toNat = 0 ∨ x.toNat = 1) :
    ((1 - x).toNat = 0 ∨ (1 - x).toNat = 1) ∧ ((1 - x).toNat = 0 ↔ x.toNat = 1) := by
  rcases hx with h | h
  · have hx0 : x = 0 := UInt64.toNat_inj.mp h
    subst hx0; decide
  · have hx1 : x = 1 := UInt64.toNat_inj.mp h
    subst hx1; decide

private theorem ct_and4_bit {a b c d : UInt64}
    (ha : a.toNat = 0 ∨ a.toNat = 1) (hb : b.toNat = 0 ∨ b.toNat = 1)
    (hc : c.toNat = 0 ∨ c.toNat = 1) (hd : d.toNat = 0 ∨ d.toNat = 1) :
    ((a &&& b &&& c &&& d).toNat = 0 ∨ (a &&& b &&& c &&& d).toNat = 1) ∧
    ((a &&& b &&& c &&& d).toNat = 1 ↔
      a.toNat = 1 ∧ b.toNat = 1 ∧ c.toNat = 1 ∧ d.toNat = 1) := by
  have to01 : ∀ x : UInt64, x.toNat = 0 ∨ x.toNat = 1 → x = 0 ∨ x = 1 := fun x hx => by
    rcases hx with h | h
    · exact Or.inl (UInt64.toNat_inj.mp h)
    · exact Or.inr (UInt64.toNat_inj.mp h)
  rcases to01 a ha with rfl | rfl <;> rcases to01 b hb with rfl | rfl <;>
    rcases to01 c hc with rfl | rfl <;> rcases to01 d hd with rfl | rfl <;> decide

private theorem ptWeak_cmov_decode {x : UInt64} {p n : ExtPt}
    (hx : x.toNat = 0 ∨ x.toNat = 1) (hp : x.toNat = 1 → PtWeak p) (hn : PtWeak n) :
    PtWeak (if (1 - x).toNat = 0 then p else n) := by
  by_cases h : (1 - x).toNat = 0
  · rw [ite_eq_left h]; exact hp ((u64_one_sub_bit hx).2.mp h)
  · rw [ite_eq_right h]; exact hn

private theorem vec64_eq_append {s : Vector UInt8 64} {a b : Vector UInt8 32}
    (h : ∀ j (hj : j < 32), s[j]'(by omega) = a[j] ∧ s[32 + j]'(by omega) = b[j]) :
    s.toList = a.toList ++ b.toList := by
  refine List.ext_getElem (by simp) fun j hj _ => ?_
  by_cases hj32 : j < 32
  · rw [List.getElem_append_left (by simp; exact hj32), Vector.getElem_toList, Vector.getElem_toList]
    exact (h j hj32).1
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 32 ≤ j by omega)
    rw [List.getElem_append_right (by simp), Vector.getElem_toList, Vector.getElem_toList]
    simp only [Vector.length_toList, Nat.add_sub_cancel_left]
    exact (h k (by simp at hj; omega)).2

private theorem eq01_of_ite {n : Nat} {b : Bool} (h : n = if b = true then 1 else 0) :
    n = 0 ∨ n = 1 := by
  subst h; cases b <;> simp

private theorem ptMod_cmov_decode {x : UInt64} {v p n : ExtPt} {dec : EdPt}
    (_hv : v = if (1 - x).toNat = 0 then p else n)
    (hx : x.toNat = 0 ∨ x.toNat = 1) (hok : x.toNat = 1) (hp : ptMod (ptVal p) dec) :
    ptMod (ptVal (if (1 - x).toNat = 0 then p else n)) dec := by
  rw [ite_eq_left ((u64_one_sub_bit hx).2.mpr hok)]
  exact hp

private theorem bool_true_of_ite_eq_one {n : Nat} {b : Bool}
    (hn : n = if b = true then 1 else 0) (h1 : n = 1) : b = true := by
  cases b <;> simp_all

private theorem ite_eq_one_of_bool_true {n : Nat} {b : Bool}
    (hn : n = if b = true then 1 else 0) (hb : b = true) : n = 1 := by
  simp [hn, hb]

private theorem add_mod_mul_mod (a b c m : Nat) :
    (a % m + b * (c % m) % m) % m = (a % m + (c % m) * b) % m := by
  rw [Nat.mul_comm b (c % m)]
  conv => lhs; lhs; lhs; rw [← Nat.mod_mod a m]
  exact (Nat.add_mod (a % m) (c % m * b) m).symm

private theorem leNum_lt (xs : List UInt8) : leNum xs < 256 ^ xs.length := by
  induction xs with
  | nil => simp [leNum]
  | cons x xs ih =>
    have hx := x.toNat_lt
    simp only [leNum, List.foldr_cons, List.length_cons, Nat.pow_succ] at ih ⊢
    omega

private theorem leNum_bit {n : Nat} (bs : Arr UInt8 n) {k : Nat} (hk : k < 8 * n) :
    ((bs[k / 8].toUInt64 >>> UInt64.ofNat (k % 8)) &&& 1).toNat = (leNum bs.toList / 2 ^ k) % 2 := by
  have hi : k / 8 < bs.toList.length := by rw [Vector.length_toList]; omega
  have hr : k % 8 < 8 := Nat.mod_lt k (by decide)
  have hsplit : bs.toList = bs.toList.take (k / 8) ++ bs[k / 8] :: bs.toList.drop (k / 8 + 1) := by
    have h1 := List.take_append_drop (k / 8) bs.toList
    have h2 : bs.toList.drop (k / 8) = bs.toList[k / 8] :: bs.toList.drop (k / 8 + 1) :=
      List.drop_eq_getElem_cons hi
    simpa only [Vector.getElem_toList, h2] using h1.symm
  have hle : leNum bs.toList = leNum (bs.toList.take (k / 8)) +
      2 ^ (8 * (k / 8)) * (bs[k / 8].toNat + 256 * leNum (bs.toList.drop (k / 8 + 1))) := by
    conv => lhs; rw [hsplit, leNum_append]
    rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hi),
      show (256 : Nat) ^ (k / 8) = 2 ^ (8 * (k / 8)) by rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul]]
    simp only [leNum, List.foldr_cons]
  have hlt_pref : leNum (bs.toList.take (k / 8)) < 2 ^ (8 * (k / 8)) := by
    have h1 := leNum_lt (bs.toList.take (k / 8))
    rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hi),
      show (256 : Nat) ^ (k / 8) = 2 ^ (8 * (k / 8)) by rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul]] at h1
    exact h1
  have hk_eq : k = 8 * (k / 8) + k % 8 := by omega
  have hdiv : leNum bs.toList / 2 ^ k =
      (bs[k / 8].toNat + 256 * leNum (bs.toList.drop (k / 8 + 1))) / 2 ^ (k % 8) := by
    conv => lhs; rw [hk_eq, Nat.pow_add, ← Nat.div_div_eq_div_mul, hle]
    rw [Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide : 0 < 2)),
      Nat.div_eq_of_lt hlt_pref, Nat.zero_add]
  have h256 : 256 = 2 ^ (k % 8) * (2 * 2 ^ (7 - k % 8)) := by
    rw [← Nat.pow_succ', ← Nat.pow_add, show k % 8 + (7 - k % 8 + 1) = 8 by omega]
  have hmul : 2 ^ (k % 8) * (2 * 2 ^ (7 - k % 8)) * leNum (bs.toList.drop (k / 8 + 1)) =
      2 ^ (k % 8) * (2 * (2 ^ (7 - k % 8) * leNum (bs.toList.drop (k / 8 + 1)))) := by ac_rfl
  rw [hdiv, h256, hmul, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide : 0 < 2)),
    Nat.add_mul_mod_self_left]
  have hand : ∀ w : UInt64, (w &&& (1 : UInt64)).toNat = w.toNat % 2 := fun w => by
    rw [UInt64.toNat_and, show (1 : UInt64).toNat = 2 ^ 1 - 1 by decide]
    exact Nat.and_two_pow_sub_one_eq_mod w.toNat 1
  have hsm : (UInt64.ofNat (k % 8)).toNat = k % 8 := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  rw [hand, UInt64.toNat_shiftRight, hsm, Nat.mod_eq_of_lt (show k % 8 < 64 by omega),
    Nat.shiftRight_eq_div_pow, UInt8.toNat_toUInt64]

private theorem leNum32_hi_bit (bs : List UInt8) (h32 : bs.length = 32) :
    leNum bs / 2 ^ 255 = (bs.getD 31 0).toNat / 128 := by
  have hi : 31 < bs.length := by omega
  have h1 := List.take_append_drop 31 bs
  have h2 : bs.drop 31 = [bs[31]] := by
    rw [List.drop_eq_getElem_cons hi, List.drop_eq_nil_of_le (by omega)]
  rw [h2] at h1
  have hlt := leNum_lt (bs.take 31)
  rw [List.length_take, Nat.min_eq_left (by omega)] at hlt
  have hle : leNum bs = leNum (bs.take 31) + 2 ^ 248 * bs[31].toNat := by
    conv => lhs; rw [← h1, leNum_append]
    rw [List.length_take, Nat.min_eq_left (by omega), show (256 : Nat) ^ 31 = 2 ^ 248 by decide]
    simp [leNum]
  have hget : bs.getD 31 0 = bs[31] := by simp [List.getD, hi]
  rw [hget, hle, show (255 : Nat) = 248 + 7 by rfl, Nat.pow_add, ← Nat.div_div_eq_div_mul,
    Nat.add_mul_div_left _ _ (by decide : 0 < 2 ^ 248),
    Nat.div_eq_of_lt (Nat.lt_of_lt_of_eq hlt (by decide : 256 ^ 31 = 2 ^ 248)),
    Nat.zero_add, show (2 ^ 7 : Nat) = 128 by decide]

private theorem feVal_mod_two (f : Fe) : feVal f % 2 = f.l0.toNat % 2 := by
  dsimp only [feVal, val]
  have h2 : ∀ k ≥ 1, 2 ^ k = 2 * 2 ^ (k - 1) := fun k hk => by
    rw [← Nat.pow_succ']; congr 1; omega
  rw [h2 51 (by decide), h2 102 (by decide), h2 153 (by decide), h2 204 (by decide)]
  omega

public abbrev feOneLit : Fe := ⟨1, 0, 0, 0, 0⟩
public abbrev feCurveDLit : Fe :=
  ⟨0x34dca135978a3, 0x1a8283b156ebd, 0x5e7a26001c029, 0x739c663a03cbb, 0x52036cee2b6ff⟩
public abbrev feCurveD2Lit : Fe :=
  ⟨0x69b9426b2f159, 0x35050762add7a, 0x3cf44c0038052, 0x6738cc7407977, 0x2406d9dc56dff⟩
public abbrev feSqrtM1Lit : Fe :=
  ⟨0x61b274a0ea0b0, 0x0d5a5fc8f189d, 0x7ef5e9cbd0c60, 0x78595a6804c9e, 0x2b8324804fc1d⟩
public abbrev feBaseXLit : Fe :=
  ⟨0x62d608f25d51a, 0x412a4b4f6592a, 0x75b7171a4b31d, 0x1ff60527118fe, 0x216936d3cd6e5⟩
public abbrev feBaseYLit : Fe :=
  ⟨0x6666666666658, 0x4cccccccccccc, 0x1999999999999, 0x3333333333333, 0x6666666666666⟩
public abbrev feBaseTLit : Fe :=
  ⟨0x68ab3a5b7dda3, 0x00eea2a5eadbb, 0x2af8df483c27e, 0x332b375274732, 0x67875f0fd78b7⟩

private theorem feWeak_feZeroLit : FeWeak ⟨0, 0, 0, 0, 0⟩ := by
  dsimp only [FeWeak, FeBound, Scalar.toNat_u64]; exact ⟨by decide, by decide, by decide, by decide, by decide⟩
private theorem feWeak_feOneLit : FeWeak feOneLit := by
  dsimp only [FeWeak, FeBound, Scalar.toNat_u64]; exact ⟨by decide, by decide, by decide, by decide, by decide⟩
private theorem feVal_feOneLit : feVal feOneLit = 1 := by decide
private theorem feVal_feCurveD : feVal feCurveDLit = curveD := by decide
private theorem feWeak_feCurveD : FeWeak feCurveDLit := by
  dsimp only [FeWeak, FeBound, Scalar.toNat_u64]; exact ⟨by decide, by decide, by decide, by decide, by decide⟩
private theorem feVal_feCurveD2 : feVal feCurveD2Lit = curveD2 := by decide
private theorem feWeak_feCurveD2 : FeWeak feCurveD2Lit := by
  dsimp only [FeWeak, FeBound, Scalar.toNat_u64]; exact ⟨by decide, by decide, by decide, by decide, by decide⟩
private theorem feVal_feSqrtM1 : feVal feSqrtM1Lit = sqrtM1 := by decide
private theorem feWeak_feSqrtM1 : FeWeak feSqrtM1Lit := by
  dsimp only [FeWeak, FeBound, Scalar.toNat_u64]; exact ⟨by decide, by decide, by decide, by decide, by decide⟩
private theorem ptVal_feBase : ptVal ⟨feBaseXLit, feBaseYLit, feOneLit, feBaseTLit⟩ = edBase := by decide
private theorem ptWeak_feBase : PtWeak ⟨feBaseXLit, feBaseYLit, feOneLit, feBaseTLit⟩ := by
  dsimp only [PtWeak, FeWeak, FeBound, Scalar.toNat_u64]
  refine ⟨⟨by decide, by decide, by decide, by decide, by decide⟩,
    ⟨by decide, by decide, by decide, by decide, by decide⟩,
    ⟨by decide, by decide, by decide, by decide, by decide⟩,
    ⟨by decide, by decide, by decide, by decide, by decide⟩⟩

private theorem u64_bit0_shl7_lt (w : UInt64) : ((w &&& 1) <<< 7).toNat < 256 := by
  rw [UInt64.toNat_shiftLeft, show (7 : UInt64).toNat % 64 = 7 by decide, UInt64.toNat_and,
    show (1 : UInt64).toNat = 2 ^ 1 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftLeft_eq]
  have : w.toNat % 2 < 2 := Nat.mod_lt _ (by decide)
  rw [Nat.mod_eq_of_lt (by omega)]; omega

private theorem u64_bit0_shl7_eq (w : UInt64) (n : Nat) (h : w.toNat % 2 = n % 2) :
    ((w &&& 1) <<< 7).toUInt8 = UInt8.ofNat ((n % 2) * 128) := by
  apply UInt8.toNat_inj.mp
  rw [UInt8.toNat_ofNat', UInt64.toNat_toUInt8, UInt64.toNat_shiftLeft,
    show (7 : UInt64).toNat % 64 = 7 by decide, UInt64.toNat_and,
    show (1 : UInt64).toNat = 2 ^ 1 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod,
    Nat.shiftLeft_eq, h]
  have hm2 : n % 2 < 2 := Nat.mod_lt _ (by decide)
  have hlt256 : (n % 2) * 2 ^ 7 < 256 := by omega
  have h264 : (2 ^ 64 : Nat) = 18446744073709551616 := by decide
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hlt256, show (2 ^ 7 : Nat) = 128 by decide]
  exact Nat.mod_eq_of_lt (by omega)

private theorem u64_and1_bit (w : UInt64) : (w &&& 1) = 0 ∨ (w &&& 1) = 1 := by
  have hm : (w &&& 1).toNat < 2 := by
    rw [UInt64.toNat_and, show (1 : UInt64).toNat = 2 ^ 1 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (by decide)
  rcases Nat.lt_or_ge (w &&& 1).toNat 1 with h0 | h1
  · left; exact UInt64.toNat_inj.mp (by rw [show (0 : UInt64).toNat = 0 by rfl]; omega)
  · right; exact UInt64.toNat_inj.mp (by rw [show (1 : UInt64).toNat = 1 by rfl]; omega)

private theorem u64_toNat_ite01 {r : UInt64} {P : Prop} [Decidable P]
    (h : r.toNat = if P then 1 else 0) : r.toNat = 0 ∨ r.toNat = 1 := by
  by_cases hp : P
  · right; rw [h, ite_eq_left hp]
  · left; rw [h, ite_eq_right hp]

private theorem u64_and1_toNat (w : UInt64) : (w &&& 1).toNat = 0 ∨ (w &&& 1).toNat = 1 := by
  rcases u64_and1_bit w with h | h <;> simp [h]

private theorem u64_toNat_not_and_toNat {a b : UInt64} (ha : a.toNat = 0 ∨ a.toNat = 1)
    (hb : b.toNat = 0 ∨ b.toNat = 1) : ((1 - a) &&& b).toNat = 0 ∨ ((1 - a) &&& b).toNat = 1 := by
  have to01 : ∀ x : UInt64, x.toNat = 0 ∨ x.toNat = 1 → x = 0 ∨ x = 1 := fun x hx => by
    rcases hx with h | h
    · exact Or.inl (UInt64.toNat_inj.mp h)
    · exact Or.inr (UInt64.toNat_inj.mp h)
  rcases to01 a ha with rfl | rfl <;> rcases to01 b hb with rfl | rfl <;> decide

private theorem u64_toNat_xor_toNat {a b : UInt64} (ha : a.toNat = 0 ∨ a.toNat = 1)
    (hb : b.toNat = 0 ∨ b.toNat = 1) : (a ^^^ b).toNat = 0 ∨ (a ^^^ b).toNat = 1 := by
  have to01 : ∀ x : UInt64, x.toNat = 0 ∨ x.toNat = 1 → x = 0 ∨ x = 1 := fun x hx => by
    rcases hx with h | h
    · exact Or.inl (UInt64.toNat_inj.mp h)
    · exact Or.inr (UInt64.toNat_inj.mp h)
  rcases to01 a ha with rfl | rfl <;> rcases to01 b hb with rfl | rfl <;> decide

private theorem ct_decode_flags (canonY isU isNegU isZeroX sign : UInt64)
    (hc : canonY.toNat = 0 ∨ canonY.toNat = 1) (hu : isU.toNat = 0 ∨ isU.toNat = 1)
    (hn : isNegU.toNat = 0 ∨ isNegU.toNat = 1) (hz : isZeroX.toNat = 0 ∨ isZeroX.toNat = 1)
    (hs : sign.toNat = 0 ∨ sign.toNat = 1) :
    ((canonY &&& (isU ||| isNegU) &&& (1 - (isZeroX &&& sign))).toNat = 0 ∨
      (canonY &&& (isU ||| isNegU) &&& (1 - (isZeroX &&& sign))).toNat = 1) ∧
    ((canonY &&& (isU ||| isNegU) &&& (1 - (isZeroX &&& sign))).toNat = 1 ↔
      canonY.toNat = 1 ∧ (isU.toNat = 1 ∨ isNegU.toNat = 1) ∧ ¬(isZeroX.toNat = 1 ∧ sign.toNat = 1)) := by
  have to01 : ∀ x : UInt64, x.toNat = 0 ∨ x.toNat = 1 → x = 0 ∨ x = 1 := fun x hx => by
    rcases hx with h | h
    · exact Or.inl (UInt64.toNat_inj.mp h)
    · exact Or.inr (UInt64.toNat_inj.mp h)
  rcases to01 canonY hc with rfl | rfl <;> rcases to01 isU hu with rfl | rfl <;>
    rcases to01 isNegU hn with rfl | rfl <;> rcases to01 isZeroX hz with rfl | rfl <;>
    rcases to01 sign hs with rfl | rfl <;> decide

private theorem edDecodeCore_bridge
    {ySpec sSpec uSpec candSpec chkSpec : Nat}
    {canonY sign isU isNegU isZeroX : UInt64}
    {y cand candM1 xCand0 xCanon negX xCand1 outT : Fe}
    (h_redY : FeReduced y) (h_sgn01 : sign.toNat = 0 ∨ sign.toNat = 1)
    (h_can01 : canonY.toNat = 0 ∨ canonY.toNat = 1)
    (h_yv : feVal y = ySpec) (h_sgnv : sign.toNat = sSpec)
    (h_canIff : canonY.toNat = 1 ↔ ySpec < prime)
    (h_cand : feVal cand % prime = candSpec) (h_cand_lt : candSpec < prime)
    (h_isU : isU.toNat = if chkSpec = uSpec then 1 else 0)
    (h_isNegU : isNegU.toNat = if chkSpec = fneg uSpec then 1 else 0)
    (h_candM1 : feVal candM1 % prime = fmul (feVal cand) (feVal feSqrtM1Lit))
    (h_x0 : xCand0 = if ((1 - isU) &&& isNegU).toNat = 0 then cand else candM1)
    (h_canX : FeReduced xCanon ∧ feVal xCanon < prime ∧ feVal xCanon = feVal xCand0 % prime)
    (h_zx : isZeroX.toNat = if feVal xCanon % prime = 0 then 1 else 0)
    (h_wNegX : FeWeak negX) (h_negX : feVal negX % prime = fneg (feVal xCanon))
    (h_x1 : xCand1 = if (xCanon.l0 &&& 1 ^^^ sign).toNat = 0 then xCanon else negX)
    (h_wOutT : FeWeak outT) (h_outT : feVal outT % prime = fmul (feVal xCand1) (feVal y)) :
    ((canonY &&& (isU ||| isNegU) &&& (1 - (isZeroX &&& sign))).toNat = 0 ∨
      (canonY &&& (isU ||| isNegU) &&& (1 - (isZeroX &&& sign))).toNat = 1) ∧
      ((canonY &&& (isU ||| isNegU) &&& (1 - (isZeroX &&& sign))).toNat = 1 ↔
        (if prime ≤ ySpec then none else edDecodeCore ySpec sSpec uSpec chkSpec candSpec).isSome = true) ∧
      ((canonY &&& (isU ||| isNegU) &&& (1 - (isZeroX &&& sign))).toNat = 1 →
        PtWeak ⟨xCand1, y, feOneLit, outT⟩ ∧
        ∀ pt, (if prime ≤ ySpec then none else edDecodeCore ySpec sSpec uSpec chkSpec candSpec) = some pt →
          ptMod (ptVal ⟨xCand1, y, feOneLit, outT⟩) pt) := by
  have hfl := ct_decode_flags canonY isU isNegU isZeroX sign h_can01
    (u64_toNat_ite01 h_isU) (u64_toNat_ite01 h_isNegU) (u64_toNat_ite01 h_zx) h_sgn01
  have hisU' : isU = if chkSpec = uSpec then 1 else 0 := by
    apply UInt64.toNat_inj.mp; rw [h_isU]
    by_cases h : chkSpec = uSpec <;> simp [h]
  have hisNegU' : isNegU = if chkSpec = fneg uSpec then 1 else 0 := by
    apply UInt64.toNat_inj.mp; rw [h_isNegU]
    by_cases h : chkSpec = fneg uSpec <;> simp [h]
  have hcandM1' : feVal candM1 % prime = fmul candSpec sqrtM1 := by
    refine h_candM1.trans (fmul_cong h_cand ?_)
    rw [feVal_feSqrtM1]; exact Nat.mod_eq_of_lt (by decide)
  have hx1_eq : (isU.toNat = 1 ∨ isNegU.toNat = 1) →
      feVal xCanon = if chkSpec = uSpec then candSpec else fmul candSpec sqrtM1 := by
    intro hsq1
    rw [h_canX.2.2, h_x0]
    by_cases hu : chkSpec = uSpec
    · have huse : ((1 - isU) &&& isNegU).toNat = 0 := by
        rw [hisU', ite_eq_left hu]; simp
      rw [ite_eq_left hu, ite_eq_left huse]; exact h_cand
    · have h0u : isU = 0 := by rw [hisU', ite_eq_right hu]
      have hnu : chkSpec = fneg uSpec := by
        rcases hsq1 with h | h
        · have : isU.toNat = 0 := by rw [h_isU, ite_eq_right hu]
          omega
        · by_cases hn : chkSpec = fneg uSpec
          · exact hn
          · rw [h_isNegU, ite_eq_right hn] at h; omega
      have huse : ((1 - isU) &&& isNegU).toNat ≠ 0 := by
        rw [h0u, hisNegU', ite_eq_left hnu]; decide
      rw [ite_eq_right hu, ite_eq_right huse]; exact hcandM1'
  refine ⟨hfl.1, ?_, ?_⟩
  · constructor
    · intro hok
      rcases hfl.2.mp hok with ⟨hc1, hsq1, hbz0⟩
      have hylt : ySpec < prime := h_canIff.mp hc1
      have hynle : ¬(prime ≤ ySpec) := by omega
      rw [ite_eq_right hynle]
      dsimp only [edDecodeCore]
      have hx1 := hx1_eq hsq1
      by_cases hu : chkSpec = uSpec
      · have hx0 : ¬(candSpec = 0 ∧ sSpec = 1) := by
          rintro ⟨hc0, hs1⟩; apply hbz0
          have hzx : feVal xCanon % prime = 0 := by rw [hx1, ite_eq_left hu, hc0]; simp
          exact ⟨by rw [h_zx, ite_eq_left hzx], by rw [h_sgnv, hs1]⟩
        simp only [beq_iff_eq]
        rw [ite_eq_left hu]; dsimp only
        simp only [Bool.and_eq_true, beq_iff_eq]
        rw [ite_eq_right hx0]; rfl
      · have hnu : chkSpec = fneg uSpec := by
          rcases hsq1 with h | h
          · have : isU.toNat = 0 := by rw [h_isU, ite_eq_right hu]
            omega
          · by_cases hn : chkSpec = fneg uSpec
            · exact hn
            · rw [h_isNegU, ite_eq_right hn] at h; omega
        have hx0 : ¬(fmul candSpec sqrtM1 = 0 ∧ sSpec = 1) := by
          rintro ⟨hc0, hs1⟩; apply hbz0
          have hzx : feVal xCanon % prime = 0 := by rw [hx1, ite_eq_right hu, hc0]; simp
          exact ⟨by rw [h_zx, ite_eq_left hzx], by rw [h_sgnv, hs1]⟩
        simp only [beq_iff_eq]
        rw [ite_eq_right hu, ite_eq_left hnu]; dsimp only
        simp only [Bool.and_eq_true, beq_iff_eq]
        rw [ite_eq_right hx0]; rfl
    · intro hdec
      by_cases hyn : prime ≤ ySpec
      · rw [ite_eq_left hyn] at hdec; simp at hdec
      have hc1 : canonY.toNat = 1 := h_canIff.mpr (by omega)
      rw [ite_eq_right hyn] at hdec
      dsimp only [edDecodeCore] at hdec
      have hsq1 : isU.toNat = 1 ∨ isNegU.toNat = 1 := by
        by_cases hu : chkSpec = uSpec
        · exact Or.inl (by rw [h_isU, ite_eq_left hu])
        · by_cases hnu : chkSpec = fneg uSpec
          · exact Or.inr (by rw [h_isNegU, ite_eq_left hnu])
          · simp only [beq_iff_eq] at hdec
            rw [ite_eq_right hu, ite_eq_right hnu] at hdec
            simp at hdec
      have hx1 := hx1_eq hsq1
      have hbz0 : ¬(isZeroX.toNat = 1 ∧ sign.toNat = 1) := by
        rintro ⟨hz, hs⟩
        have hzx : feVal xCanon % prime = 0 := by
          rw [h_zx] at hz; by_cases h : feVal xCanon % prime = 0 <;> first | exact h | simp [h] at hz
        have hs1 : sSpec = 1 := by rw [← h_sgnv, hs]
        by_cases hu : chkSpec = uSpec
        · have hc0 : candSpec = 0 := by
            rwa [hx1, ite_eq_left hu, Nat.mod_eq_of_lt h_cand_lt] at hzx
          simp only [beq_iff_eq] at hdec
          rw [ite_eq_left hu] at hdec; dsimp only at hdec
          simp only [Bool.and_eq_true, beq_iff_eq, hc0, hs1, and_self, ↓reduceIte] at hdec
          simp at hdec
        · have hnu : chkSpec = fneg uSpec := by
            rcases hsq1 with h | h
            · have : isU.toNat = 0 := by rw [h_isU, ite_eq_right hu]
              omega
            · by_cases hn : chkSpec = fneg uSpec
              · exact hn
              · rw [h_isNegU, ite_eq_right hn] at h; omega
          have hc0 : fmul candSpec sqrtM1 = 0 := by
            have hlt : fmul candSpec sqrtM1 < prime := Nat.mod_lt _ (by decide)
            rwa [hx1, ite_eq_right hu, Nat.mod_eq_of_lt hlt] at hzx
          simp only [beq_iff_eq] at hdec
          rw [ite_eq_right hu, ite_eq_left hnu] at hdec; dsimp only at hdec
          simp only [Bool.and_eq_true, beq_iff_eq, hc0, hs1, and_self, ↓reduceIte] at hdec
          simp at hdec
      exact hfl.2.mpr ⟨hc1, hsq1, hbz0⟩
  · intro hok
    rcases hfl.2.mp hok with ⟨hc1, hsq1, _⟩
    have hw_x1 : FeWeak xCand1 := by
      rw [h_x1]; split <;> first | exact feWeak_of_reduced h_canX.1 | exact h_wNegX
    refine ⟨⟨hw_x1, feWeak_of_reduced h_redY, feWeak_feOneLit, h_wOutT⟩, ?_⟩
    intro pt hpt
    have hynle : ¬(prime ≤ ySpec) := by have := h_canIff.mp hc1; omega
    rw [ite_eq_right hynle] at hpt
    dsimp only [edDecodeCore] at hpt
    have hx1 := hx1_eq hsq1
    let x1Spec := if chkSpec = uSpec then candSpec else fmul candSpec sqrtM1
    have hpt_eq : pt.x = (if x1Spec % 2 ≠ sSpec then fneg x1Spec else x1Spec) ∧
        pt.y = ySpec ∧ pt.z = 1 ∧ pt.t = fmul pt.x ySpec := by
      by_cases hu : chkSpec = uSpec
      · simp only [beq_iff_eq] at hpt
        rw [ite_eq_left hu] at hpt; dsimp only at hpt
        simp only [Bool.and_eq_true, beq_iff_eq] at hpt
        split at hpt
        · simp at hpt
        · simp only [Option.some.injEq] at hpt; subst hpt
          refine ⟨?_, rfl, rfl, rfl⟩
          simp only [x1Spec, hu, ↓reduceIte]
          by_cases hc : candSpec % 2 = sSpec <;> simp [hc]
      · have hnu : chkSpec = fneg uSpec := by
          rcases hsq1 with h | h
          · have : isU.toNat = 0 := by rw [h_isU, ite_eq_right hu]
            omega
          · by_cases hn : chkSpec = fneg uSpec
            · exact hn
            · rw [h_isNegU, ite_eq_right hn] at h; omega
        simp only [beq_iff_eq] at hpt
        rw [ite_eq_right hu, ite_eq_left hnu] at hpt; dsimp only at hpt
        simp only [Bool.and_eq_true, beq_iff_eq] at hpt
        split at hpt
        · simp at hpt
        · simp only [Option.some.injEq] at hpt; subst hpt
          refine ⟨?_, rfl, rfl, rfl⟩
          simp only [x1Spec, hu, ↓reduceIte]
          by_cases hc : fmul candSpec sqrtM1 % 2 = sSpec <;> simp [hc]
    have hx_par : (xCanon.l0 &&& 1).toNat = feVal xCanon % 2 := by
      rw [feVal_mod_two, UInt64.toNat_and, show (1 : UInt64).toNat = 2 ^ 1 - 1 by decide,
        Nat.and_two_pow_sub_one_eq_mod]
    have hflip : ((xCanon.l0 &&& 1 ^^^ sign).toNat = 0) ↔ feVal xCanon % 2 = sSpec := by
      rw [← h_sgnv, ← hx_par]
      have hs01 : sign = 0 ∨ sign = 1 := by
        rcases h_sgn01 with h | h
        · exact Or.inl (UInt64.toNat_inj.mp h)
        · exact Or.inr (UInt64.toNat_inj.mp h)
      rcases u64_and1_bit xCanon.l0 with h0 | h1 <;> rcases hs01 with s0 | s1 <;> simp [*]
    have hx2m : feVal xCand1 % prime = pt.x % prime := by
      rw [h_x1, hpt_eq.1]
      change _ = (if (if chkSpec = uSpec then candSpec else fmul candSpec sqrtM1) % 2 ≠ sSpec then
        fneg (if chkSpec = uSpec then candSpec else fmul candSpec sqrtM1) else
        if chkSpec = uSpec then candSpec else fmul candSpec sqrtM1) % prime
      rw [← hx1]
      by_cases hfl2 : (xCanon.l0 &&& 1 ^^^ sign).toNat = 0
      · have heq : ¬(feVal xCanon % 2 ≠ sSpec) := fun h => h (hflip.mp hfl2)
        rw [ite_eq_left hfl2, ite_eq_right heq]
      · have hne : feVal xCanon % 2 ≠ sSpec := fun h => hfl2 (hflip.mpr h)
        rw [ite_eq_right hfl2, ite_eq_left hne, h_negX, fneg_mod_out]
    have hym : feVal y % prime = pt.y % prime := by rw [h_yv, hpt_eq.2.1]
    have hzm : feVal feOneLit % prime = pt.z % prime := by rw [feVal_feOneLit, hpt_eq.2.2.1]
    have htm : feVal outT % prime = pt.t % prime := by
      rw [h_outT, hpt_eq.2.2.2]
      refine (fmul_cong hx2m hym).trans ?_
      rw [hpt_eq.2.1, fmul_mod_left, fmul_mod_right, fmul_mod_out]
    exact ⟨hx2m, hym, hzm, htm⟩

private theorem edDecodeCt_bridge {bs : Vector UInt8 32}
    {canonY sign isU isNegU isZeroX : UInt64}
    {y y2 u dy2 v v2 v3 v6 v7 uv3 uv7 pow7 cand cand2 chk negU candM1 xCand0 xCanon negX xCand1 outT : Fe}
    (h_redY : FeReduced y) (h_sgn01 : sign.toNat = 0 ∨ sign.toNat = 1)
    (h_can01 : canonY.toNat = 0 ∨ canonY.toNat = 1)
    (h_yv : feVal y = leNum bs.toList % 2 ^ 255) (h_sgnv : sign.toNat = leNum bs.toList / 2 ^ 255)
    (h_canIff : canonY.toNat = 1 ↔ leNum bs.toList % 2 ^ 255 < prime)
    (h_y2 : feVal y2 % prime = fmul (feVal y) (feVal y))
    (h_u : feVal u % prime = fsub (feVal y2) (feVal feOneLit))
    (h_dy2 : feVal dy2 % prime = fmul (feVal feCurveDLit) (feVal y2))
    (h_v : feVal v % prime = fadd (feVal dy2) (feVal feOneLit))
    (h_v2 : feVal v2 % prime = fmul (feVal v) (feVal v))
    (h_v3 : feVal v3 % prime = fmul (feVal v) (feVal v2))
    (h_v6 : feVal v6 % prime = fmul (feVal v3) (feVal v3))
    (h_v7 : feVal v7 % prime = fmul (feVal v) (feVal v6))
    (h_uv3 : feVal uv3 % prime = fmul (feVal u) (feVal v3))
    (h_uv7 : feVal uv7 % prime = fmul (feVal u) (feVal v7))
    (h_pow7 : feVal pow7 % prime = fpow2523 (feVal uv7))
    (h_cand : feVal cand % prime = fmul (feVal uv3) (feVal pow7))
    (h_cand2 : feVal cand2 % prime = fmul (feVal cand) (feVal cand))
    (h_chk : feVal chk % prime = fmul (feVal v) (feVal cand2))
    (h_isU : isU.toNat = if feVal chk % prime = feVal u % prime then 1 else 0)
    (h_negU : feVal negU % prime = fneg (feVal u))
    (h_isNegU : isNegU.toNat = if feVal chk % prime = feVal negU % prime then 1 else 0)
    (h_candM1 : feVal candM1 % prime = fmul (feVal cand) (feVal feSqrtM1Lit))
    (h_x0 : xCand0 = if ((1 - isU) &&& isNegU).toNat = 0 then cand else candM1)
    (h_canX : FeReduced xCanon ∧ feVal xCanon < prime ∧ feVal xCanon = feVal xCand0 % prime)
    (h_zx : isZeroX.toNat = if feVal xCanon % prime = 0 then 1 else 0)
    (h_wNegX : FeWeak negX) (h_negX : feVal negX % prime = fneg (feVal xCanon))
    (h_x1 : xCand1 = if (xCanon.l0 &&& 1 ^^^ sign).toNat = 0 then xCanon else negX)
    (h_wOutT : FeWeak outT) (h_outT : feVal outT % prime = fmul (feVal xCand1) (feVal y)) :
    ((canonY &&& (isU ||| isNegU) &&& (1 - (isZeroX &&& sign))).toNat = 0 ∨
      (canonY &&& (isU ||| isNegU) &&& (1 - (isZeroX &&& sign))).toNat = 1) ∧
      ((canonY &&& (isU ||| isNegU) &&& (1 - (isZeroX &&& sign))).toNat = 1 ↔ (edDecode bs.toList).isSome = true) ∧
      ((canonY &&& (isU ||| isNegU) &&& (1 - (isZeroX &&& sign))).toNat = 1 →
        PtWeak ⟨xCand1, y, feOneLit, outT⟩ ∧
        ∀ pt, edDecode bs.toList = some pt → ptMod (ptVal ⟨xCand1, y, feOneLit, outT⟩) pt) := by
  have hsign_get : sign.toNat = (bs.toList.getD 31 0).toNat / 128 := by
    rw [h_sgnv, leNum32_hi_bit bs.toList (by rw [Vector.length_toList])]
  have hu : feVal u % prime = fsub (fmul (feVal y) (feVal y)) 1 := by
    rw [h_u, feVal_feOneLit]; exact fsub_cong h_y2 (Nat.mod_eq_of_lt (by decide))
  have hv : feVal v % prime = fadd (fmul curveD (fmul (feVal y) (feVal y))) 1 := by
    have hdy : feVal dy2 % prime = fmul curveD (fmul (feVal y) (feVal y)) := by
      rw [h_dy2, feVal_feCurveD]; exact fmul_cong (Nat.mod_eq_of_lt (by decide)) h_y2
    rw [h_v, feVal_feOneLit]; exact fadd_cong hdy (Nat.mod_eq_of_lt (by decide))
  have hv3 : feVal v3 % prime = fmul (feVal v % prime) (fmul (feVal v % prime) (feVal v % prime)) :=
    h_v3.trans (fmul_cong rfl (h_v2.trans (fmul_cong rfl rfl)))
  have hv7 : feVal v7 % prime = fmul (feVal v % prime) (fmul (feVal v3 % prime) (feVal v3 % prime)) :=
    h_v7.trans (fmul_cong rfl (h_v6.trans (fmul_cong rfl rfl)))
  rw [hv] at hv3; rw [hv, hv3] at hv7
  have huv3 := h_uv3.trans (fmul_cong hu hv3)
  have huv7 := h_uv7.trans (fmul_cong hu hv7)
  have hpow7 : feVal pow7 % prime = fpow2523 (feVal uv7 % prime) := by
    rw [h_pow7]; simp only [fpow2523, Nat.mod_mod]
  rw [huv7] at hpow7
  have hcand := h_cand.trans (fmul_cong huv3 hpow7)
  have hnegU : feVal negU % prime = fneg (feVal u % prime) := by rw [h_negU, fneg_mod]
  let y0 := leNum bs.toList % 2 ^ 255
  let u0 := fsub (fmul y0 y0) 1
  let v0 := fadd (fmul curveD (fmul y0 y0)) 1
  let v30 := fmul v0 (fmul v0 v0)
  let v70 := fmul v0 (fmul v30 v30)
  let cand0 := fmul (fmul u0 v30) (fpow2523 (fmul u0 v70))
  let chk0 := fmul v0 (fmul cand0 cand0)
  have huSpec : feVal u % prime = u0 := by rw [h_yv] at hu; exact hu
  have hcandSpec : feVal cand % prime = cand0 := by rw [h_yv] at hcand; exact hcand
  have hchkSpec : feVal chk % prime = chk0 := by
    have h1 : feVal chk % prime = fmul (feVal v % prime) (fmul (feVal cand % prime) (feVal cand % prime)) :=
      h_chk.trans (fmul_cong rfl (h_cand2.trans (fmul_cong rfl rfl)))
    rw [hv, h_yv, hcandSpec] at h1
    exact h1
  have hisU' : isU.toNat = if chk0 = u0 then 1 else 0 := by rw [h_isU, hchkSpec, huSpec]
  have hnegU' : feVal negU % prime = fneg u0 := by rw [hnegU, huSpec]
  have hisNegU' : isNegU.toNat = if chk0 = fneg u0 then 1 else 0 := by rw [h_isNegU, hchkSpec, hnegU']
  have hcore := edDecodeCore_bridge h_redY h_sgn01 h_can01 h_yv hsign_get h_canIff
    hcandSpec (Nat.mod_lt _ (by decide)) hisU' hisNegU'
    h_candM1 h_x0 h_canX h_zx h_wNegX h_negX h_x1 h_wOutT h_outT
  dsimp only [edDecode]
  rw [ite_eq_right (by simp [Vector.length_toList])]
  exact hcore

/-- Compress one 128-byte block `blk` into 8-word SHA-512 state `hv`. -/
@[expose] public def sha512OneBlock (blk : Arr UInt8 128) (hv : Vector UInt64 8) : Vector UInt64 8 :=
  let w : Vector UInt64 16 := Vector.ofFn fun k => beWord64 blk.toList (k.1 * 8)
  let st := sha512Rounds 80 hv w
  Vector.ofFn fun k => hv[k.1] + st[k.1]

/-- Pure streaming byte-step of SHA-512 over `(hv, blk, pos)`. -/
@[expose] public def sha512Step (st : Vector UInt64 8 × Arr UInt8 128 × Nat) (b : UInt8) :
    Vector UInt64 8 × Arr UInt8 128 × Nat :=
  let (hv, blk, pos) := st
  if h : pos < 128 then
    let blk' := blk.set pos b h
    if pos + 1 == 128 then (sha512OneBlock blk' hv, blk', 0)
    else (hv, blk', pos + 1)
  else (hv, blk, pos)

private def sha512BufInv (acc : List UInt8) (st : Vector UInt64 8 × Arr UInt8 128 × Nat) : Prop :=
  let (hv, blk, pos) := st
  pos < 128 ∧
  pos = acc.length % 128 ∧
  hv = sha512CompressBlocks acc 0 (acc.length / 128) sha512IV ∧
  blk.toList.take pos = acc.drop (acc.length - pos)

private theorem u64_and_255_lt (x : UInt64) : (x &&& 255).toNat < 256 := by
  rw [UInt64.toNat_and, show (255 : UInt64).toNat = 2 ^ 8 - 1 by rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (by decide)

private theorem min_range_of_le {n : Nat} {pref suff : List Nat} {i len : Nat}
    (hsplit : ({ lo := 0, hi := n } : Range usize).toList = pref ++ i :: suff) (hlen : len ≤ i) :
    min ({ lo := 0, hi := n } : Range usize).toList.length len = min pref.length len := by
  have := Range.split_usize hsplit
  rw [length_range_usize]; omega

private theorem fst_eq_of_pair_eq {α : Type _} {β : Type _} {p : α × β} {a : α} {b : β}
    (h : (a, b) = p) : a = p.1 := congrArg Prod.fst h
private theorem snd_eq_of_pair_eq {α : Type _} {β : Type _} {p : α × β} {a : α} {b : β}
    (h : (a, b) = p) : b = p.2 := congrArg Prod.snd h

private theorem sha512Rounds_zero (st : Vector UInt64 8) (w : Vector UInt64 16) :
    sha512Rounds 0 st w = st := rfl

private theorem sha512Rounds_step (t : Nat) (ht : t < 80) (st : Vector UInt64 8) (w : Vector UInt64 16) :
    sha512Rounds (80 - t) st w =
      sha512Rounds (80 - (t + 1)) (sha512Round t st w).1 (sha512Round t st w).2 := by
  have h1 : 80 - t = (79 - t) + 1 := by omega
  have h2 : 79 - (79 - t) = t := by omega
  have h3 : 79 - t = 80 - (t + 1) := by omega
  rw [h1, sha512Rounds, h2, h3]

private theorem beWord64_ext (xs ys : List UInt8) (off₁ off₂ : Nat)
    (h : ∀ k < 8, xs.getD (off₁ + k) 0 = ys.getD (off₂ + k) 0) :
    beWord64 xs off₁ = beWord64 ys off₂ := by
  unfold beWord64
  suffices ∀ n ≤ 8, ∀ acc : UInt64,
      (List.range n).foldl (fun (a : UInt64) k => (a <<< 8) ||| (xs.getD (off₁ + k) 0).toUInt64) acc =
      (List.range n).foldl (fun (a : UInt64) k => (a <<< 8) ||| (ys.getD (off₂ + k) 0).toUInt64) acc from
    this 8 (Nat.le_refl _) 0
  intro n hn acc
  induction n generalizing acc with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_append, ih (by omega),
      List.foldl_cons, List.foldl_cons, List.foldl_nil, List.foldl_nil, h n hn]

private theorem sha512CompressBlocks_append (xs ys : List UInt8) (off n : Nat) (hv : Vector UInt64 8)
    (hlen : off + n * 128 ≤ xs.length) :
    sha512CompressBlocks (xs ++ ys) off n hv = sha512CompressBlocks xs off n hv := by
  induction n generalizing off hv with
  | zero => rfl
  | succ n ih =>
    have hw : (Vector.ofFn fun k : Fin 16 => beWord64 (xs ++ ys) (off + k.1 * 8)) =
        Vector.ofFn fun k : Fin 16 => beWord64 xs (off + k.1 * 8) := by
      congr 1; funext k
      apply beWord64_ext
      intro j hj
      rw [Nat.add_assoc, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by have := k.2; omega)]
    dsimp only [sha512CompressBlocks]
    rw [hw]
    exact ih (off + 128) _ (by rw [Nat.succ_mul] at hlen; omega)

private theorem sha512CompressBlocks_add (bs : List UInt8) (off a c : Nat) (hv : Vector UInt64 8) :
    sha512CompressBlocks bs off (a + c) hv =
      sha512CompressBlocks bs (off + a * 128) c (sha512CompressBlocks bs off a hv) := by
  induction a generalizing off hv with
  | zero => simp [sha512CompressBlocks]
  | succ a ih =>
    rw [Nat.succ_add]
    dsimp only [sha512CompressBlocks]
    rw [ih (off + 128), show off + 128 + a * 128 = off + (a + 1) * 128 by rw [Nat.succ_mul]; omega]

private theorem sha512BufInv_step (acc : List UInt8) (st : Vector UInt64 8 × Arr UInt8 128 × Nat)
    (b : UInt8) (h : sha512BufInv acc st) :
    sha512BufInv (acc ++ [b]) (sha512Step st b) := by
  rcases st with ⟨hv, blk, pos⟩
  rcases h with ⟨hpos, hmod, hhv, hblk⟩
  dsimp only [sha512Step]
  rw [dite_eq_left hpos]
  let blk' := blk.set pos b hpos
  have hple : pos ≤ acc.length := by rw [hmod]; exact Nat.mod_le _ _
  have htake : blk'.toList.take (pos + 1) = (acc ++ [b]).drop (acc.length - pos) := by
    refine List.ext_getElem (by simp [blk']; omega) fun i hi _ => ?_
    have hip1 : i < pos + 1 := by simp [blk'] at hi; omega
    rw [List.getElem_take, Vector.getElem_toList]
    simp only [blk', Vector.getElem_set]
    by_cases hip : i = pos
    · have hidx : acc.length - pos + pos = acc.length := Nat.sub_add_cancel hple
      simp only [hip, ↓reduceIte, List.getElem_drop, hidx,
        List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero]
    · rw [ite_eq_right (fun h => hip h.symm), List.getElem_drop,
        List.getElem_append_left (by omega)]
      have hi_lt : i < pos := by omega
      have hi_blk : (blk.toList.take pos)[i]? = (acc.drop (acc.length - pos))[i]? :=
        congrArg (·[i]?) hblk
      have hb1 : (blk.toList.take pos)[i]? = some blk[i] := by
        rw [List.getElem?_eq_getElem (by simp; omega), List.getElem_take, Vector.getElem_toList]
      have hb2 : (acc.drop (acc.length - pos))[i]? = some acc[acc.length - pos + i] := by
        rw [List.getElem?_eq_getElem (by simp; omega), List.getElem_drop]
      rw [hb1, hb2, Option.some.injEq] at hi_blk
      exact hi_blk
  by_cases h128 : pos + 1 = 128
  · rw [ite_eq_left (by simp; omega)]
    refine ⟨by omega, ?_, ?_, ?_⟩
    · simp; omega
    · have hlen1 : (acc ++ [b]).length / 128 = acc.length / 128 + 1 := by
        simp; omega
      rw [hlen1, sha512CompressBlocks_add, Nat.zero_add,
        sha512CompressBlocks_append acc [b] 0 (acc.length / 128) sha512IV (by omega), ← hhv]
      dsimp only [sha512CompressBlocks, sha512OneBlock]
      have hw : (Vector.ofFn fun k : Fin 16 => beWord64 (acc ++ [b]) (acc.length / 128 * 128 + k.1 * 8)) =
          Vector.ofFn fun k : Fin 16 => beWord64 blk'.toList (k.1 * 8) := by
        congr 1; funext k
        apply beWord64_ext
        intro j hj
        have hk := k.2
        have hdrop : blk'.toList = (acc ++ [b]).drop (acc.length - pos) := by
          have : blk'.toList = blk'.toList.take (pos + 1) := by
            rw [show pos + 1 = 128 by omega, List.take_of_length_le (by simp [blk'])]
          rw [this, htake]
        have hq : acc.length - pos = acc.length / 128 * 128 := by omega
        rw [hdrop, hq, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_drop, Nat.add_assoc]
      rw [hw]
    · simp
  · rw [ite_eq_right (by simp; omega)]
    refine ⟨by omega, ?_, ?_, ?_⟩
    · simp; omega
    · have hdiv : (acc ++ [b]).length / 128 = acc.length / 128 := by simp; omega
      rw [hdiv, sha512CompressBlocks_append acc [b] 0 (acc.length / 128) sha512IV (by omega), ← hhv]
    · have hsublen : (acc ++ [b]).length - (pos + 1) = acc.length - pos := by simp
      rw [hsublen]; exact htake

private theorem sha512BufInv_foldl (xs acc : List UInt8) (st : Vector UInt64 8 × Arr UInt8 128 × Nat)
    (h : sha512BufInv acc st) :
    sha512BufInv (acc ++ xs) (xs.foldl sha512Step st) := by
  induction xs generalizing acc st with
  | nil => simpa using h
  | cons x xs ih =>
    simpa [List.append_assoc] using ih (acc ++ [x]) (sha512Step st x) (sha512BufInv_step acc st x h)

private theorem sha512BufInv_pad (msg : List UInt8) (blk0 : Arr UInt8 128) :
    ((sha512Pad msg).foldl sha512Step (sha512IV, blk0, 0)).1 =
      sha512CompressBlocks (sha512Pad msg) 0 ((sha512Pad msg).length / 128) sha512IV := by
  have h0 : sha512BufInv [] (sha512IV, blk0, 0) :=
    ⟨by decide, rfl, rfl, by simp⟩
  have h := sha512BufInv_foldl (sha512Pad msg) [] (sha512IV, blk0, 0) h0
  rw [List.nil_append] at h
  exact h.2.2.1

private theorem flatMap_eight_length {α : Type _} {β : Type _} (xs : List α) (f : α → Nat → β) :
    (xs.flatMap fun w => (List.range 8).map (f w)).length = xs.length * 8 := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons, ih]; omega

private theorem flatMap_eight_getElem (xs : List UInt64) (f : UInt64 → Nat → UInt8)
    (j : Nat) (hj : j < xs.length * 8) :
    (xs.flatMap fun w => (List.range 8).map (f w))[j]'(by
      rw [flatMap_eight_length]; exact hj) =
      f (xs[j / 8]'(by omega)) (j % 8) := by
  induction xs generalizing j with
  | nil => simp at hj
  | cons x xs ih =>
    simp only [List.flatMap_cons]
    by_cases hj8 : j < 8
    · rw [List.getElem_append_left (by simp [hj8]), List.getElem_map, List.getElem_range]
      simp [Nat.div_eq_of_lt hj8, Nat.mod_eq_of_lt hj8]
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_map, List.length_range]
      have hj' : j - 8 < xs.length * 8 := by simp at hj; omega
      rw [ih (j - 8) hj']
      have hq : j / 8 = (j - 8) / 8 + 1 := by omega
      have hr : j % 8 = (j - 8) % 8 := by omega
      simp [hq, hr]

section

set_option mp.autoProve false
variable {ℓ : Secrecy}

-- Write the neutral Edwards25519 point `(0, 1, 1, 0)` into `out`.
public mp def edNeutralCt (out : &mut Labeled ℓ ExtPt)
    ensures PtWeak out' ∧ ptVal out' = edNeutral : Unit := do
  out := ⟨⟨0, 0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩⟩

mp prove edNeutralCt by
  mp_vcgen
  mp_case post =>
    dsimp only [edNeutralCt.Post]
    exact ⟨⟨feWeak_feZeroLit, feWeak_feOneLit, feWeak_feOneLit, feWeak_feZeroLit⟩, rfl⟩

-- Write the Edwards25519 base point `B` into `out`.
public mp def edBaseCt (out : &mut Labeled ℓ ExtPt)
    ensures PtWeak out' ∧ ptVal out' = edBase : Unit := do
  out := ⟨
    ⟨0x62d608f25d51a, 0x412a4b4f6592a, 0x75b7171a4b31d, 0x1ff60527118fe, 0x216936d3cd6e5⟩,
    ⟨0x6666666666658, 0x4cccccccccccc, 0x1999999999999, 0x3333333333333, 0x6666666666666⟩,
    ⟨1, 0, 0, 0, 0⟩,
    ⟨0x68ab3a5b7dda3, 0x00eea2a5eadbb, 0x2af8df483c27e, 0x332b375274732, 0x67875f0fd78b7⟩⟩

mp prove edBaseCt by
  mp_vcgen
  mp_case post =>
    dsimp only [edBaseCt.Post]
    exact ⟨ptWeak_feBase, ptVal_feBase⟩

-- Constant-time conditional move: set `dst` to `src` if `c = 1`, leaving it unchanged if `c = 0`.
public mp def ptCmov (dst : &mut Labeled ℓ ExtPt) (src : &Labeled ℓ ExtPt) (c : Labeled ℓ UInt64)
    requires c = 0 ∨ c = 1
    ensures dst' = if c = 0 then dst else src : Unit := do
  feCmov (&mut dst.x) (&src.x) c
  feCmov (&mut dst.y) (&src.y) c
  feCmov (&mut dst.z) (&src.z) c
  feCmov (&mut dst.t) (&src.t) c

mp prove ptCmov by
  mp_vcgen
  all_goals try dsimp only [ptCmov.Pre, ptCmov.Post, feCmov.Pre, feCmov.Post] at *
  mp_case pre => exact h_pre
  mp_case post =>
    rw [h_feCmov, h_feCmov_2, h_feCmov_3, h_feCmov_4]
    cases dst; cases src; split <;> rfl

-- Constant-time extended point negation `(-X : Y : Z : -T)` into `out`.
public mp def edNegCt (out : &mut Labeled ℓ ExtPt) (p : &Labeled ℓ ExtPt)
    requires PtWeak p
    ensures PtWeak out' ∧ ptMod (ptVal out') (edNeg (ptVal p)) : Unit := do
  feNeg (&mut out.x) (&p.x)
  out.y := p.y
  out.z := p.z
  feNeg (&mut out.t) (&p.t)

mp prove edNegCt by
  mp_vcgen
  all_goals try dsimp only [edNegCt.Pre, edNegCt.Post, PtWeak, feNeg.Pre, feNeg.Post] at *
  mp_case pre => first | exact h_pre.1 | exact h_pre.2.2.2
  mp_case post =>
    refine ⟨⟨h_feNeg.1, h_pre.2.1, h_pre.2.2.1, h_feNeg_2.1⟩, ?_⟩
    simp only [ptMod, ptVal, edNeg, fneg_mod_out, Nat.mod_mod, h_feNeg.2, h_feNeg_2.2, and_self]

-- Constant-time extended point doubling (`dbl-2008-hwcd`) into `out`.
public mp def edDblCt (out : &mut Labeled ℓ ExtPt) (p : &Labeled ℓ ExtPt)
    requires PtWeak p
    ensures PtWeak out' ∧ ptMod (ptVal out') (edDbl (ptVal p)) : Unit := do
  let mut a : Labeled ℓ Fe := ⟨0, 0, 0, 0, 0⟩
  let mut b : Labeled ℓ Fe := ⟨0, 0, 0, 0, 0⟩
  let mut z2 : Labeled ℓ Fe := ⟨0, 0, 0, 0, 0⟩
  let mut c : Labeled ℓ Fe := ⟨0, 0, 0, 0, 0⟩
  let mut h : Labeled ℓ Fe := ⟨0, 0, 0, 0, 0⟩
  let mut xy : Labeled ℓ Fe := ⟨0, 0, 0, 0, 0⟩
  let mut xy2 : Labeled ℓ Fe := ⟨0, 0, 0, 0, 0⟩
  let mut e : Labeled ℓ Fe := ⟨0, 0, 0, 0, 0⟩
  let mut g : Labeled ℓ Fe := ⟨0, 0, 0, 0, 0⟩
  let mut f : Labeled ℓ Fe := ⟨0, 0, 0, 0, 0⟩
  feSq (&mut a) (&p.x)
  feSq (&mut b) (&p.y)
  feSq (&mut z2) (&p.z)
  feAdd (&mut c) (&z2) (&z2)
  feAdd (&mut h) (&a) (&b)
  feAdd (&mut xy) (&p.x) (&p.y)
  feSq (&mut xy2) (&xy)
  feSub (&mut e) (&h) (&xy2)
  feSub (&mut g) (&a) (&b)
  feAdd (&mut f) (&c) (&g)
  feMul (&mut out.x) (&e) (&f)
  feMul (&mut out.y) (&g) (&h)
  feMul (&mut out.z) (&f) (&g)
  feMul (&mut out.t) (&e) (&h)

mp prove edDblCt by
  mp_vcgen
  all_goals try dsimp only [edDblCt.Pre, edDblCt.Post, PtWeak, feSq.Pre, feSq.Post,
    feAdd.Pre, feAdd.Post, feSub.Pre, feSub.Post, feMul.Pre, feMul.Post] at *
  mp_case pre =>
    first
    | exact feLoose_of_weak h_pre.1
    | exact feLoose_of_weak h_pre.2.1
    | exact feLoose_of_weak h_pre.2.2.1
    | exact ⟨h_feSq_3.1, h_feSq_3.1⟩
    | exact ⟨h_feSq.1, h_feSq_2.1⟩
    | exact ⟨h_pre.1, h_pre.2.1⟩
    | exact feLoose_of_weak h_feAdd_3.1
    | exact ⟨h_feAdd_2.1, h_feSq_4.1⟩
    | exact ⟨h_feSq.1, h_feSq_2.1⟩
    | exact ⟨h_feAdd.1, h_feSub_2.1⟩
    | exact ⟨feLoose_of_weak h_feSub.1, feLoose_of_weak h_feAdd_4.1⟩
    | exact ⟨feLoose_of_weak h_feSub_2.1, feLoose_of_weak h_feAdd_2.1⟩
    | exact ⟨feLoose_of_weak h_feAdd_4.1, feLoose_of_weak h_feSub_2.1⟩
    | exact ⟨feLoose_of_weak h_feSub.1, feLoose_of_weak h_feAdd_2.1⟩
  mp_case post =>
    have ha := h_feSq.2
    have hb := h_feSq_2.2
    have hz2 := h_feSq_3.2
    have hc := h_feAdd.2.trans (fadd_cong hz2 hz2)
    have hh := h_feAdd_2.2.trans (fadd_cong ha hb)
    have hxy := h_feAdd_3.2
    have hxy2 := h_feSq_4.2.trans (fmul_cong hxy hxy)
    have he := h_feSub.2.trans (fsub_cong hh hxy2)
    have hg := h_feSub_2.2.trans (fsub_cong ha hb)
    have hf := h_feAdd_4.2.trans (fadd_cong hc hg)
    refine ⟨⟨h_feMul.1, h_feMul_2.1, h_feMul_3.1, h_feMul_4.1⟩, ?_⟩
    simp only [ptMod, ptVal, edDbl, fmul_mod_out]
    exact ⟨h_feMul.2.trans (fmul_cong he hf), h_feMul_2.2.trans (fmul_cong hg hh),
      h_feMul_3.2.trans (fmul_cong hf hg), h_feMul_4.2.trans (fmul_cong he hh)⟩

-- Constant-time unified extended point addition (`add-2008-hwcd-3`) into `out`.
public mp def edAddCt (out : &mut Labeled ℓ ExtPt) (p q : &Labeled ℓ ExtPt)
    requires PtWeak p ∧ PtWeak q
    ensures PtWeak out' ∧ ptMod (ptVal out') (edAdd (ptVal p) (ptVal q)) : Unit := do
  let mut ympx1 : Labeled ℓ Fe := ⟨0, 0, 0, 0, 0⟩
  let mut ympx2 : Labeled ℓ Fe := ⟨0, 0, 0, 0, 0⟩
  let mut ypx1 : Labeled ℓ Fe := ⟨0, 0, 0, 0, 0⟩
  let mut ypx2 : Labeled ℓ Fe := ⟨0, 0, 0, 0, 0⟩
  let mut a : Labeled ℓ Fe := ⟨0, 0, 0, 0, 0⟩
  let mut b : Labeled ℓ Fe := ⟨0, 0, 0, 0, 0⟩
  let mut td : Labeled ℓ Fe := ⟨0, 0, 0, 0, 0⟩
  let mut c : Labeled ℓ Fe := ⟨0, 0, 0, 0, 0⟩
  let mut d0 : Labeled ℓ Fe := ⟨0, 0, 0, 0, 0⟩
  let mut d : Labeled ℓ Fe := ⟨0, 0, 0, 0, 0⟩
  let mut e : Labeled ℓ Fe := ⟨0, 0, 0, 0, 0⟩
  let mut f : Labeled ℓ Fe := ⟨0, 0, 0, 0, 0⟩
  let mut g : Labeled ℓ Fe := ⟨0, 0, 0, 0, 0⟩
  let mut h : Labeled ℓ Fe := ⟨0, 0, 0, 0, 0⟩
  let d2 : Labeled ℓ Fe :=
    ⟨0x69b9426b2f159, 0x35050762add7a, 0x3cf44c0038052, 0x6738cc7407977, 0x2406d9dc56dff⟩
  feSub (&mut ympx1) (&p.y) (&p.x)
  feSub (&mut ympx2) (&q.y) (&q.x)
  feMul (&mut a) (&ympx1) (&ympx2)
  feAdd (&mut ypx1) (&p.y) (&p.x)
  feAdd (&mut ypx2) (&q.y) (&q.x)
  feMul (&mut b) (&ypx1) (&ypx2)
  feMul (&mut td) (&p.t) (&d2)
  feMul (&mut c) (&td) (&q.t)
  feMul (&mut d0) (&p.z) (&q.z)
  feAdd (&mut d) (&d0) (&d0)
  feSub (&mut e) (&b) (&a)
  feSub (&mut f) (&d) (&c)
  feAdd (&mut g) (&d) (&c)
  feAdd (&mut h) (&b) (&a)
  feMul (&mut out.x) (&e) (&f)
  feMul (&mut out.y) (&g) (&h)
  feMul (&mut out.z) (&f) (&g)
  feMul (&mut out.t) (&e) (&h)

mp prove edAddCt by
  mp_vcgen
  all_goals try dsimp only [edAddCt.Pre, edAddCt.Post, PtWeak, feSub.Pre, feSub.Post,
    feMul.Pre, feMul.Post, feAdd.Pre, feAdd.Post] at *
  mp_case pre =>
    first
    | exact ⟨h_pre.1.2.1, h_pre.1.1⟩
    | exact ⟨h_pre.2.2.1, h_pre.2.1⟩
    | exact ⟨feLoose_of_weak h_feSub.1, feLoose_of_weak h_feSub_2.1⟩
    | exact ⟨feLoose_of_weak h_feAdd.1, feLoose_of_weak h_feAdd_2.1⟩
    | exact ⟨feLoose_of_weak h_pre.1.2.2.2, feLoose_of_weak feWeak_feCurveD2⟩
    | exact ⟨feLoose_of_weak h_feMul_3.1, feLoose_of_weak h_pre.2.2.2.2⟩
    | exact ⟨feLoose_of_weak h_pre.1.2.2.1, feLoose_of_weak h_pre.2.2.2.1⟩
    | exact ⟨h_feMul_5.1, h_feMul_5.1⟩
    | exact ⟨h_feMul_2.1, h_feMul.1⟩
    | exact ⟨h_feAdd_3.1, h_feMul_4.1⟩
    | exact ⟨feLoose_of_weak h_feSub_3.1, feLoose_of_weak h_feSub_4.1⟩
    | exact ⟨feLoose_of_weak h_feAdd_4.1, feLoose_of_weak h_feAdd_5.1⟩
    | exact ⟨feLoose_of_weak h_feSub_4.1, feLoose_of_weak h_feAdd_4.1⟩
    | exact ⟨feLoose_of_weak h_feSub_3.1, feLoose_of_weak h_feAdd_5.1⟩
  mp_case post =>
    have ha := h_feMul.2.trans (fmul_cong h_feSub.2 h_feSub_2.2)
    have hb := h_feMul_2.2.trans (fmul_cong h_feAdd.2 h_feAdd_2.2)
    have htd := h_feMul_3.2
    rw [feVal_feCurveD2] at htd
    have hc := (h_feMul_4.2.trans (fmul_cong htd (rfl : feVal q.t % prime = _))).trans
      (fmul_mod_right _ _)
    have hd0 := h_feMul_5.2
    have hd := h_feAdd_3.2.trans (fadd_cong hd0 hd0)
    have he := h_feSub_3.2.trans (fsub_cong hb ha)
    have hf := h_feSub_4.2.trans (fsub_cong hd hc)
    have hg := h_feAdd_4.2.trans (fadd_cong hd hc)
    have hh := h_feAdd_5.2.trans (fadd_cong hb ha)
    refine ⟨⟨h_feMul_6.1, h_feMul_7.1, h_feMul_8.1, h_feMul_9.1⟩, ?_⟩
    simp only [ptMod, ptVal, edAdd, fmul_mod_out]
    exact ⟨h_feMul_6.2.trans (fmul_cong he hf), h_feMul_7.2.trans (fmul_cong hg hh),
      h_feMul_8.2.trans (fmul_cong hf hg), h_feMul_9.2.trans (fmul_cong he hh)⟩

-- Constant-time projective equality check: `1` iff `X1*Z2 ≡ X2*Z1` and `Y1*Z2 ≡ Y2*Z1 (mod p)`.
public mp def edEqCt (p q : &Labeled ℓ ExtPt)
    requires PtWeak p ∧ PtWeak q
    ensures result = if edEq (ptVal p) (ptVal q) then 1 else 0 : Labeled ℓ UInt64 := do
  let mut x1z2 : Labeled ℓ Fe := ⟨0, 0, 0, 0, 0⟩
  let mut x2z1 : Labeled ℓ Fe := ⟨0, 0, 0, 0, 0⟩
  let mut y1z2 : Labeled ℓ Fe := ⟨0, 0, 0, 0, 0⟩
  let mut y2z1 : Labeled ℓ Fe := ⟨0, 0, 0, 0, 0⟩
  feMul (&mut x1z2) (&p.x) (&q.z)
  feMul (&mut x2z1) (&q.x) (&p.z)
  feMul (&mut y1z2) (&p.y) (&q.z)
  feMul (&mut y2z1) (&q.y) (&p.z)
  let eqX := feEq (&x1z2) (&x2z1)
  let eqY := feEq (&y1z2) (&y2z1)
  eqX &&& eqY

mp prove edEqCt by
  mp_vcgen
  all_goals try dsimp only [edEqCt.Pre, edEqCt.Post, PtWeak, feMul.Pre, feMul.Post,
    feEq.Pre, feEq.Post] at *
  mp_case pre =>
    first
    | exact ⟨feLoose_of_weak h_pre.1.1, feLoose_of_weak h_pre.2.2.2.1⟩
    | exact ⟨feLoose_of_weak h_pre.2.1, feLoose_of_weak h_pre.1.2.2.1⟩
    | exact ⟨feLoose_of_weak h_pre.1.2.1, feLoose_of_weak h_pre.2.2.2.1⟩
    | exact ⟨feLoose_of_weak h_pre.2.2.1, feLoose_of_weak h_pre.1.2.2.1⟩
    | exact ⟨h_feMul.1, h_feMul_2.1⟩
    | exact ⟨h_feMul_3.1, h_feMul_4.1⟩
  mp_case post =>
    rw [UInt64.toNat_and, h_feEq, h_feEq_2, h_feMul.2, h_feMul_2.2, h_feMul_3.2, h_feMul_4.2]
    dsimp only [edEq, ptVal]
    by_cases hx : fmul (feVal p.x) (feVal q.z) = fmul (feVal q.x) (feVal p.z) <;>
      by_cases hy : fmul (feVal p.y) (feVal q.z) = fmul (feVal q.y) (feVal p.z) <;>
      simp [hx, hy]

-- Constant-time 256-bit MSB-to-LSB scalar multiplication `[s]p`.
public mp def edScalarMul (out : &mut Labeled ℓ ExtPt) (s : &Arr (Labeled ℓ UInt8) 32)
    (p : &Labeled ℓ ExtPt)
    requires PtWeak p
    ensures PtWeak out' ∧ ptMod (ptVal out') (edMul (leNum s.toList) (ptVal p)) : Unit := do
  edNeutralCt (&mut out)
  let mut dbl : Labeled ℓ ExtPt := ⟨⟨0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩⟩
  let mut add : Labeled ℓ ExtPt := ⟨⟨0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩⟩
  for i in 0...<256 invariant pref _ =>
      PtWeak out' ∧
      ptMod (edMulLoop (ptVal p) (leNum s.toList) (256 - pref.length) (ptVal out'))
        (edMul (leNum s.toList) (ptVal p)) do
    let k := 255 - i
    let bit : Labeled ℓ UInt64 := (s[k / 8].toUInt64 >>> (k % 8).toUInt64) &&& 1
    edDblCt (&mut dbl) (&out)
    edAddCt (&mut add) (&dbl) (&p)
    out := dbl
    ptCmov (&mut out) (&add) bit

mp prove edScalarMul by
  mp_vcgen
  all_goals try dsimp only [edScalarMul.Pre, edScalarMul.Post, edNeutralCt.Post,
    edDblCt.Pre, edDblCt.Post, edAddCt.Pre, edAddCt.Post, ptCmov.Pre, ptCmov.Post] at *
  mp_case loop_entry =>
    dsimp only [edMul]
    simp only [List.length_nil, Nat.sub_zero]
    rw [h_edNeutralCt.2]
    exact ⟨h_edNeutralCt.1, ptMod_refl _⟩
  mp_case obligation.loop_step =>
    exfalso
    have hsp := Range.split_usize hsplit
    have _h1 : Scalar.toNat (1 : usize) = 1 := rfl
    have _h8 : Scalar.toNat (8 : usize) = 8 := rfl
    have _h255 : Scalar.toNat (255 : usize) = 255 := rfl
    have _hsm : 8 ≤ sizeMax := by decide
    simp only [Scalar.toNat_usize] at *
    have _hmod : (255 - i) % 8 ≤ sizeMax := by omega
    have _hsh : Scalar.toNat (UInt64.ofNat ((255 - i) % 8)) < 64 := by
      rw [Scalar.toNat_u64, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega
    first | contradiction | omega
  mp_case pre =>
    first
    | trivial
    | exact hinv.1
    | exact ⟨h_edDblCt.1, h_pre⟩
    | (have hlt : 255 - i < 256 := by omega
       have hlb := leNum_bit s hlt
       rcases Nat.lt_or_ge ((leNum s.toList / 2 ^ (255 - i)) % 2) 1 with h0 | h1
       · left; rw [hlb]; exact Nat.eq_zero_of_le_zero (by omega)
       · right; rw [hlb]
         have := Nat.mod_lt (leNum s.toList / 2 ^ (255 - i)) (by decide : 0 < 2); omega)
  mp_case loop_step =>
    have hsp := Range.split_usize hsplit
    have hlt : 255 - i < 256 := by omega
    have hlb := leNum_bit s hlt
    have hm1 : 256 - pref.length = (255 - i) + 1 := by omega
    have hm2 : 256 - (pref ++ [i]).length = 255 - i := by
      rw [List.length_append, List.length_singleton]; omega
    have hinv2 := hinv.2
    rw [hm1, edMulLoop] at hinv2
    constructor
    · rw [h_ptCmov]; split
      · exact h_edDblCt.1
      · exact h_edAddCt.1
    · rw [hm2]
      apply ptMod_trans (edMulLoop_ptMod _ _ _ ?_) hinv2
      rw [h_ptCmov]
      by_cases hb0 : ((s[(255 - i) / 8].toUInt64 >>> UInt64.ofNat ((255 - i) % 8)) &&& 1).toNat = 0
      · have hbne : (leNum s.toList / 2 ^ (255 - i)) % 2 ≠ 1 := by omega
        rw [ite_eq_left hb0, ite_eq_right hbne]
        exact h_edDblCt.2
      · have hb1' : (leNum s.toList / 2 ^ (255 - i)) % 2 = 1 := by
          have := Nat.mod_lt (leNum s.toList / 2 ^ (255 - i)) (by decide : 0 < 2); omega
        rw [ite_eq_right hb0, ite_eq_left hb1']
        exact ptMod_trans h_edAddCt.2 (edAdd_ptMod h_edDblCt.2 (ptMod_refl _))
  mp_case loop_exit =>
    have hlen := length_range_usize 256
    simp only [hlen, Nat.sub_self, edMulLoop] at hinv
    exact hinv

-- Constant-time RFC 8032 section 5.1.2 encoding of `p` into 32 bytes.
public mp def edEncodeCt (out : &mut Arr (Labeled ℓ UInt8) 32) (p : &Labeled ℓ ExtPt)
    requires PtWeak p
    ensures out'.toList = edEncode (ptVal p) : Unit := do
  let mut zi : Labeled ℓ Fe := ⟨0, 0, 0, 0, 0⟩
  let mut x : Labeled ℓ Fe := ⟨0, 0, 0, 0, 0⟩
  let mut y : Labeled ℓ Fe := ⟨0, 0, 0, 0, 0⟩
  feInvert (&mut zi) (&p.z)
  feMul (&mut x) (&p.x) (&zi)
  feMul (&mut y) (&p.y) (&zi)
  feCanon (&mut x)
  feEncode (&mut out) (&y)
  let signBit : Labeled ℓ UInt64 := (x.l0 &&& 1) <<< 7
  let sign : Labeled ℓ UInt8 := signBit.toUInt8
  out[31] := out[31] ||| sign

mp prove edEncodeCt by
  mp_vcgen
  all_goals try dsimp only [edEncodeCt.Pre, edEncodeCt.Post, PtWeak, feInvert.Pre, feInvert.Post,
    feMul.Pre, feMul.Post, feCanon.Pre, feCanon.Post, feEncode.Pre, feEncode.Post] at *
  mp_case obligation =>
    exfalso
    have _h1 : (1 : UInt64).toNat = 1 := rfl
    have _h7 : (7 : UInt64).toNat = 7 := rfl
    simp only [Scalar.toNat_u64] at *
    first
    | contradiction
    | exact absurd (u64_bit0_shl7_lt _) (by assumption)
    | omega
  mp_case pre =>
    first
    | exact h_pre.2.2.1
    | exact ⟨feLoose_of_weak h_pre.1, feLoose_of_weak h_feInvert.1⟩
    | exact ⟨feLoose_of_weak h_pre.2.1, feLoose_of_weak h_feInvert.1⟩
    | exact h_feMul.1
    | exact h_feMul_2.1
  mp_case post =>
    have hx_eq := h_feCanon.2.2
    rw [h_feMul.2, ← fmul_mod_right, h_feInvert.2] at hx_eq
    have hbs := h_feEncode
    rw [h_feMul_2.2, ← fmul_mod_right, h_feInvert.2] at hbs
    have hlen : (leBytes 32 (fmul (feVal p.y) (finv (feVal p.z)))).length = 32 := leBytes_length _ _
    have hbit := u64_bit0_shl7_eq _ (fmul (feVal p.x) (finv (feVal p.z)))
      (by rw [← feVal_mod_two, hx_eq])
    have hvec31 : ∀ (v : Arr UInt8 32) (h : 31 < 32),
        v[31] = v.toList[31]'(by simpa using h) := fun _ _ => rfl
    dsimp only [edEncode, ptVal]
    rw [Vector.toList_set, hvec31 _ _]
    simp [hbs, hbit, List.getD, hlen]

-- Constant-time RFC 8032 section 5.1.3 decoding from 32 bytes into `out`, returning `1` iff valid.
public mp def edDecodeCt (out : &mut Labeled ℓ ExtPt) (bs : &Arr (Labeled ℓ UInt8) 32)
    ensures (result = 0 ∨ result = 1) ∧
      (result = 1 ↔ (edDecode bs.toList).isSome = true) ∧
      (result = 1 → PtWeak out' ∧ ∀ pt, edDecode bs.toList = some pt → ptMod (ptVal out') pt)
      : Labeled ℓ UInt64 := do
  let mut y : Labeled ℓ Fe := ⟨0, 0, 0, 0, 0⟩
  let mut sign : Labeled ℓ UInt64 := 0
  let canonY := feDecode255 (&mut y) (&mut sign) (&bs)
  let mut y2 : Labeled ℓ Fe := ⟨0, 0, 0, 0, 0⟩
  let mut u : Labeled ℓ Fe := ⟨0, 0, 0, 0, 0⟩
  let d : Labeled ℓ Fe :=
    ⟨0x34dca135978a3, 0x1a8283b156ebd, 0x5e7a26001c029, 0x739c663a03cbb, 0x52036cee2b6ff⟩
  let mut dy2 : Labeled ℓ Fe := ⟨0, 0, 0, 0, 0⟩
  let mut v : Labeled ℓ Fe := ⟨0, 0, 0, 0, 0⟩
  let mut v2 : Labeled ℓ Fe := ⟨0, 0, 0, 0, 0⟩
  let mut v3 : Labeled ℓ Fe := ⟨0, 0, 0, 0, 0⟩
  let mut v6 : Labeled ℓ Fe := ⟨0, 0, 0, 0, 0⟩
  let mut v7 : Labeled ℓ Fe := ⟨0, 0, 0, 0, 0⟩
  let mut uv3 : Labeled ℓ Fe := ⟨0, 0, 0, 0, 0⟩
  let mut uv7 : Labeled ℓ Fe := ⟨0, 0, 0, 0, 0⟩
  let mut pow7 : Labeled ℓ Fe := ⟨0, 0, 0, 0, 0⟩
  let mut cand : Labeled ℓ Fe := ⟨0, 0, 0, 0, 0⟩
  let mut cand2 : Labeled ℓ Fe := ⟨0, 0, 0, 0, 0⟩
  let mut chk : Labeled ℓ Fe := ⟨0, 0, 0, 0, 0⟩
  let mut negU : Labeled ℓ Fe := ⟨0, 0, 0, 0, 0⟩
  let mut candM1 : Labeled ℓ Fe := ⟨0, 0, 0, 0, 0⟩
  let mut negX : Labeled ℓ Fe := ⟨0, 0, 0, 0, 0⟩
  let mut xCand : Labeled ℓ Fe := ⟨0, 0, 0, 0, 0⟩
  let one : Labeled ℓ Fe := ⟨1, 0, 0, 0, 0⟩
  let m1 : Labeled ℓ Fe :=
    ⟨0x61b274a0ea0b0, 0x0d5a5fc8f189d, 0x7ef5e9cbd0c60, 0x78595a6804c9e, 0x2b8324804fc1d⟩
  feSq (&mut y2) (&y)
  feSub (&mut u) (&y2) (&one)
  feMul (&mut dy2) (&d) (&y2)
  feAdd (&mut v) (&dy2) (&one)
  feSq (&mut v2) (&v)
  feMul (&mut v3) (&v) (&v2)
  feSq (&mut v6) (&v3)
  feMul (&mut v7) (&v) (&v6)
  feMul (&mut uv3) (&u) (&v3)
  feMul (&mut uv7) (&u) (&v7)
  fePow2523 (&mut pow7) (&uv7)
  feMul (&mut cand) (&uv3) (&pow7)
  feSq (&mut cand2) (&cand)
  feMul (&mut chk) (&v) (&cand2)
  let isU := feEq (&chk) (&u)
  feNeg (&mut negU) (&u)
  let isNegU := feEq (&chk) (&negU)
  let useNegU := (1 -% isU) &&& isNegU
  xCand := cand
  feMul (&mut candM1) (&cand) (&m1)
  feCmov (&mut xCand) (&candM1) useNegU
  feCanon (&mut xCand)
  let isZeroX := feIsZero (&xCand)
  let badZero := isZeroX &&& sign
  let flipSign := (xCand.l0 &&& 1) ^^^ sign
  feNeg (&mut negX) (&xCand)
  feCmov (&mut xCand) (&negX) flipSign
  out.x := xCand
  out.y := y
  out.z := one
  feMul (&mut out.t) (&xCand) (&y)
  canonY &&& (isU ||| isNegU) &&& (1 -% badZero)

mp prove edDecodeCt by
  mp_vcgen
  all_goals try dsimp only [edDecodeCt.Pre, edDecodeCt.Post, PtWeak, feDecode255.Pre, feDecode255.Post,
    feSq.Pre, feSq.Post, feSub.Pre, feSub.Post, feMul.Pre, feMul.Post, feAdd.Pre, feAdd.Post,
    fePow2523.Pre, fePow2523.Post, feEq.Pre, feEq.Post, feNeg.Pre, feNeg.Post,
    feCmov.Pre, feCmov.Post, feCanon.Pre, feCanon.Post, feIsZero.Pre, feIsZero.Post] at *
  mp_case pre =>
    have hw_y := feWeak_of_reduced h_feDecode255.1
    first
    | trivial
    | exact feLoose_of_weak hw_y
    | exact ⟨h_feSq.1, feWeak_feOneLit⟩
    | exact ⟨feLoose_of_weak feWeak_feCurveD, feLoose_of_weak h_feSq.1⟩
    | exact ⟨h_feMul.1, feWeak_feOneLit⟩
    | exact feLoose_of_weak h_feAdd.1
    | exact ⟨feLoose_of_weak h_feAdd.1, feLoose_of_weak h_feSq_2.1⟩
    | exact feLoose_of_weak h_feMul_2.1
    | exact ⟨feLoose_of_weak h_feAdd.1, feLoose_of_weak h_feSq_3.1⟩
    | exact ⟨feLoose_of_weak h_feSub.1, feLoose_of_weak h_feMul_2.1⟩
    | exact ⟨feLoose_of_weak h_feSub.1, feLoose_of_weak h_feMul_3.1⟩
    | exact h_feMul_5.1
    | exact ⟨feLoose_of_weak h_feMul_4.1, feLoose_of_weak h_fePow2523.1⟩
    | exact feLoose_of_weak h_feMul_6.1
    | exact ⟨feLoose_of_weak h_feAdd.1, feLoose_of_weak h_feSq_4.1⟩
    | exact ⟨h_feMul_7.1, h_feSub.1⟩
    | exact h_feSub.1
    | exact ⟨h_feMul_7.1, h_feNeg.1⟩
    | exact ⟨feLoose_of_weak h_feMul_6.1, feLoose_of_weak feWeak_feSqrtM1⟩
    | exact u64_toNat_not_and_toNat (u64_toNat_ite01 h_feEq) (u64_toNat_ite01 h_feEq_2)
    | (rw [h_feCmov]; split; exact h_feMul_6.1; exact h_feMul_8.1)
    | exact feWeak_of_reduced h_feCanon.1
    | exact u64_toNat_xor_toNat (u64_and1_toNat _) h_feDecode255.2.1
    | (refine ⟨feLoose_of_weak ?_, feLoose_of_weak hw_y⟩
       rw [h_feCmov_2]; split; exact feWeak_of_reduced h_feCanon.1; exact h_feNeg_2.1)
  mp_case post =>
    exact edDecodeCt_bridge
      h_feDecode255.1 h_feDecode255.2.1 h_feDecode255.2.2.1 h_feDecode255.2.2.2.1
      h_feDecode255.2.2.2.2.1 h_feDecode255.2.2.2.2.2
      h_feSq.2 h_feSub.2 h_feMul.2 h_feAdd.2 h_feSq_2.2 h_feMul_2.2 h_feSq_3.2 h_feMul_3.2
      h_feMul_4.2 h_feMul_5.2 h_fePow2523.2 h_feMul_6.2 h_feSq_4.2 h_feMul_7.2
      h_feEq h_feNeg.2 h_feEq_2 h_feMul_8.2 h_feCmov h_feCanon h_feIsZero
      h_feNeg_2.1 h_feNeg_2.2 h_feCmov_2 h_feMul_9.1 h_feMul_9.2

end

/-! ## Scalar Arithmetic Modulo `orderL` -/

/-- Mathematical value of an 8 × 32-bit-limb scalar. -/
@[expose] public def scVal (v : Arr UInt64 8) : Nat :=
  val8 v[0].toNat v[1].toNat v[2].toNat v[3].toNat v[4].toNat v[5].toNat v[6].toNat v[7].toNat

/-- Each of the 8 scalar limbs fits in 32 bits. -/
@[expose] public def Sc8Bound (v : Arr UInt64 8) : Prop :=
  ∀ j (hj : j < 8), v[j].toNat < 2 ^ 32

private def scPref (v : Arr UInt64 8) : Nat → Nat
  | 0 => 0
  | k + 1 => scPref v k + 2 ^ (32 * k) * (if h : k < 8 then v[k].toNat else 0)

private def orderLVec : Arr UInt64 8 :=
  #v[0x5cf5d3ed, 0x5812631a, 0xa2f79cd6, 0x14def9de, 0, 0, 0, 0x10000000]

private theorem scVal_orderL : scVal orderLVec = orderL := by decide
private theorem two_mul_orderL_lt : 2 * orderL < 2 ^ 256 := by decide

private theorem scBound_orderL : Sc8Bound orderLVec := fun j hj => by
  dsimp only [orderLVec]
  match j with
  | 0 => decide +revert | 1 => decide +revert | 2 => decide +revert | 3 => decide +revert
  | 4 => decide +revert | 5 => decide +revert | 6 => decide +revert | 7 => decide +revert
  | n + 8 => omega

private theorem scPref_eight (v : Arr UInt64 8) : scPref v 8 = scVal v := by
  dsimp only [scPref, scVal, val8]
  simp only [show (0 < 8) = True by decide, show (1 < 8) = True by decide,
    show (2 < 8) = True by decide, show (3 < 8) = True by decide,
    show (4 < 8) = True by decide, show (5 < 8) = True by decide,
    show (6 < 8) = True by decide, show (7 < 8) = True by decide, ↓reduceDIte]
  omega

private theorem scPref_set_le (v : Arr UInt64 8) {i : Nat} (hi : i < 8) (x : UInt64)
    {k : Nat} (hk : k ≤ i) :
    scPref (v.set i x) k = scPref v k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [scPref, ih (by omega)]
    split
    · rw [Vector.getElem_set, ite_eq_right (by omega)]
    · rfl

private theorem scPref_lt {v : Arr UInt64 8} (hv : Sc8Bound v) (k : Nat) :
    scPref v k < 2 ^ (32 * k) := by
  induction k with
  | zero => simp [scPref]
  | succ k ih =>
    dsimp only [scPref]
    have hpow : 2 ^ (32 * (k + 1)) = 2 ^ (32 * k) * 2 ^ 32 := by
      rw [Nat.mul_add, Nat.mul_one, Nat.pow_add]
    split
    · next hk =>
      have hv_lt := hv k hk
      have hmul : 2 ^ (32 * k) * (v[k].toNat + 1) ≤ 2 ^ (32 * k) * 2 ^ 32 :=
        Nat.mul_le_mul_left _ hv_lt
      rw [Nat.mul_add, Nat.mul_one] at hmul; omega
    · have : 2 ^ (32 * k) ≤ 2 ^ (32 * k) * 2 ^ 32 :=
        Nat.le_mul_of_pos_right _ (by decide)
      omega

private theorem scVal_lt (v : Arr UInt64 8) (hv : Sc8Bound v) : scVal v < 2 ^ 256 := by
  rw [← scPref_eight]; exact scPref_lt hv 8

private theorem scSub_step (x l b : UInt64) (hx : x.toNat < 2 ^ 32) (hl : l.toNat < 2 ^ 32)
    (hb : b = 0 ∨ b = 1) :
    let t := (0x100000000 : UInt64) + x - l - b
    let d := t &&& 0xffffffff
    let b' := (1 : UInt64) - (t >>> 32)
    (b' = 0 ∨ b' = 1) ∧ d.toNat < 2 ^ 32 ∧
      d.toNat + l.toNat + b.toNat = x.toNat + 2 ^ 32 * b'.toNat := by
  have hb_lt : b.toNat ≤ 1 := by rcases hb with rfl | rfl <;> decide
  have h1 : ((0x100000000 : UInt64) + x).toNat = 2 ^ 32 + x.toNat := by
    rw [u64_add_lt (by rw [show (0x100000000 : UInt64).toNat = 2 ^ 32 by decide]; omega),
      show (0x100000000 : UInt64).toNat = 2 ^ 32 by decide]
  have h2 : ((0x100000000 : UInt64) + x - l).toNat = 2 ^ 32 + x.toNat - l.toNat := by
    rw [u64_sub_le (by omega), h1]
  have h3 : ((0x100000000 : UInt64) + x - l - b).toNat = 2 ^ 32 + x.toNat - l.toNat - b.toNat := by
    rw [u64_sub_le (by omega), h2]
  let t := (0x100000000 : UInt64) + x - l - b
  have ht_lt : t.toNat < 2 * 2 ^ 32 := by rw [h3]; omega
  have hd : (t &&& 0xffffffff).toNat = t.toNat % 2 ^ 32 := by
    rw [UInt64.toNat_and, show (0xffffffff : UInt64).toNat = 2 ^ 32 - 1 by decide]
    exact Nat.and_two_pow_sub_one_eq_mod _ 32
  have hq : (t >>> 32).toNat = t.toNat / 2 ^ 32 := by
    rw [UInt64.toNat_shiftRight, show (32 : UInt64).toNat % 64 = 32 by decide,
      Nat.shiftRight_eq_div_pow]
  have hq_le : (t >>> 32).toNat ≤ 1 := by rw [hq]; omega
  have hb'_eq : ((1 : UInt64) - (t >>> 32)).toNat = 1 - t.toNat / 2 ^ 32 := by
    rw [u64_sub_le (by rw [show (1 : UInt64).toNat = 1 by rfl]; exact hq_le), hq]; rfl
  have hb'_01 : ((1 : UInt64) - (t >>> 32)) = 0 ∨ ((1 : UInt64) - (t >>> 32)) = 1 := by
    rcases Nat.lt_or_ge ((1 : UInt64) - (t >>> 32)).toNat 1 with h0 | h1'
    · left; exact UInt64.toNat_inj.mp (by rw [show (0 : UInt64).toNat = 0 by rfl]; omega)
    · right; exact UInt64.toNat_inj.mp (by rw [show (1 : UInt64).toNat = 1 by rfl]; omega)
  have hdiv : t.toNat = t.toNat % 2 ^ 32 + 2 ^ 32 * (t.toNat / 2 ^ 32) := by
    have := Nat.div_add_mod t.toNat (2 ^ 32); omega
  have ht3 : t.toNat = 2 ^ 32 + x.toNat - l.toNat - b.toNat := h3
  have hq_nat : t.toNat / 2 ^ 32 ≤ 1 := by rw [← hq]; exact hq_le
  have hmul_q : 2 ^ 32 * (1 - t.toNat / 2 ^ 32) + 2 ^ 32 * (t.toNat / 2 ^ 32) = 2 ^ 32 := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hq_nat, Nat.mul_one]
  refine ⟨hb'_01, ?_, ?_⟩
  · rw [hd]; exact Nat.mod_lt _ (by decide)
  · rw [hd, hb'_eq]; omega

private theorem scAdd_step (a b c : UInt64) (ha : a.toNat < 2 ^ 32) (hb : b.toNat < 2 ^ 32)
    (hc : c.toNat < 2) :
    let t := a + b + c
    let d := t &&& 0xffffffff
    let c' := t >>> 32
    c'.toNat < 2 ∧ d.toNat < 2 ^ 32 ∧
      d.toNat + 2 ^ 32 * c'.toNat = a.toNat + b.toNat + c.toNat := by
  have h1 : (a + b).toNat = a.toNat + b.toNat := u64_add_lt (by omega)
  have h2 : (a + b + c).toNat = a.toNat + b.toNat + c.toNat := by
    rw [u64_add_lt (by omega), h1]
  have hd : ((a + b + c) &&& 0xffffffff).toNat = (a + b + c).toNat % 2 ^ 32 := by
    rw [UInt64.toNat_and, show (0xffffffff : UInt64).toNat = 2 ^ 32 - 1 by decide]
    exact Nat.and_two_pow_sub_one_eq_mod _ 32
  have hc' : ((a + b + c) >>> 32).toNat = (a + b + c).toNat / 2 ^ 32 := by
    rw [UInt64.toNat_shiftRight, show (32 : UInt64).toNat % 64 = 32 by decide,
      Nat.shiftRight_eq_div_pow]
  refine ⟨by rw [hc', h2]; omega, by rw [hd]; exact Nat.mod_lt _ (by decide), ?_⟩
  rw [hd, hc']; have := Nat.div_add_mod (a + b + c).toNat (2 ^ 32); omega

private theorem scDbl_step (a c : UInt64) (ha : a.toNat < 2 ^ 32) (hc : c.toNat < 2) :
    let t := (a <<< 1) + c
    let d := t &&& 0xffffffff
    let c' := t >>> 32
    c'.toNat < 2 ∧ d.toNat < 2 ^ 32 ∧
      d.toNat + 2 ^ 32 * c'.toNat = 2 * a.toNat + c.toNat := by
  have h1 : (a <<< 1).toNat = 2 * a.toNat := by
    rw [UInt64.toNat_shiftLeft, show (1 : UInt64).toNat % 64 = 1 by decide, Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  have h2 : ((a <<< 1) + c).toNat = 2 * a.toNat + c.toNat := by
    rw [u64_add_lt (by omega), h1]
  have hd : (((a <<< 1) + c) &&& 0xffffffff).toNat = ((a <<< 1) + c).toNat % 2 ^ 32 := by
    rw [UInt64.toNat_and, show (0xffffffff : UInt64).toNat = 2 ^ 32 - 1 by decide]
    exact Nat.and_two_pow_sub_one_eq_mod _ 32
  have hc' : (((a <<< 1) + c) >>> 32).toNat = ((a <<< 1) + c).toNat / 2 ^ 32 := by
    rw [UInt64.toNat_shiftRight, show (32 : UInt64).toNat % 64 = 32 by decide,
      Nat.shiftRight_eq_div_pow]
  refine ⟨by rw [hc', h2]; omega, by rw [hd]; exact Nat.mod_lt _ (by decide), ?_⟩
  rw [hd, hc']; have := Nat.div_add_mod ((a <<< 1) + c).toNat (2 ^ 32); omega

private theorem leNum_leBytes (n v : Nat) : leNum (leBytes n v) = v % 256 ^ n := by
  induction n generalizing v with
  | zero => simp [leBytes, leNum, Nat.pow_zero, Nat.mod_one]
  | succ n ih =>
    dsimp only [leNum] at ih ⊢
    simp only [leBytes, List.foldr_cons, ih (v / 256), UInt8.toNat_ofNat',
      Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide : 0 < 256)), Nat.pow_succ']
    have hm : 0 < 256 ^ n := Nat.pow_pos (by decide)
    have hv1 := Nat.div_add_mod v 256
    have hv2 := Nat.div_add_mod (v / 256) (256 ^ n)
    have hlt : v % 256 + 256 * (v / 256 % 256 ^ n) < 256 * 256 ^ n := by
      have hlt1 : v % 256 < 256 := Nat.mod_lt _ (by decide)
      have hlt2 : v / 256 % 256 ^ n < 256 ^ n := Nat.mod_lt _ hm
      have hmul : 256 * (v / 256 % 256 ^ n + 1) ≤ 256 * 256 ^ n := Nat.mul_le_mul_left 256 hlt2
      omega
    have heq : v = v % 256 + 256 * (v / 256 % 256 ^ n) + (256 * 256 ^ n) * (v / 256 / 256 ^ n) := by
      calc v = 256 * (v / 256) + v % 256 := hv1.symm
        _ = 256 * (256 ^ n * (v / 256 / 256 ^ n) + v / 256 % 256 ^ n) + v % 256 := by rw [hv2]
        _ = v % 256 + 256 * (v / 256 % 256 ^ n) + (256 * 256 ^ n) * (v / 256 / 256 ^ n) := by
          rw [Nat.mul_add, Nat.mul_assoc]; omega
    conv => rhs; rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

private theorem scVal_div_pow32 (a : Arr UInt64 8) (ha : Sc8Bound a) {q : Nat} (hq : q < 8) :
    (scVal a / 2 ^ (32 * q)) % 2 ^ 32 = a[q].toNat := by
  have h0 := ha 0 (by decide); have h1 := ha 1 (by decide)
  have h2 := ha 2 (by decide); have h3 := ha 3 (by decide)
  have h4 := ha 4 (by decide); have h5 := ha 5 (by decide)
  have h6 := ha 6 (by decide); have h7 := ha 7 (by decide)
  dsimp only [scVal, val8]
  match q with
  | 0 => simp; omega
  | 1 => simp; omega
  | 2 => simp; omega
  | 3 => simp; omega
  | 4 => simp; omega
  | 5 => simp; omega
  | 6 => simp; omega
  | 7 => simp; omega
  | n + 8 => omega

private theorem scEncode32_byte (a : Arr UInt64 8) (ha : Sc8Bound a) {i : Nat} (hi : i < 32) :
    ((a[i / 4] >>> ((i % 4 : Nat).toUInt64 * 8)) &&& 0xff).toUInt8 =
      UInt8.ofNat ((scVal a / 256 ^ i) % 256) := by
  have hq : i / 4 < 8 := by omega
  have hr : i % 4 < 4 := Nat.mod_lt _ (by decide)
  have hsh : ((i % 4 : Nat).toUInt64 * 8).toNat = 8 * (i % 4) := by
    have h4 : ((i % 4 : Nat).toUInt64).toNat = i % 4 :=
      UInt64.toNat_ofNat_of_lt' (Nat.lt_of_lt_of_le hr (by decide))
    rw [u64_mul_lt (by rw [h4, show (8 : UInt64).toNat = 8 by rfl]; omega), h4,
      show (8 : UInt64).toNat = 8 by rfl]; omega
  have hsh_lt : 8 * (i % 4) < 64 := by omega
  have hval : ((a[i / 4] >>> ((i % 4 : Nat).toUInt64 * 8)) &&& 0xff).toNat =
      (a[i / 4].toNat / 2 ^ (8 * (i % 4))) % 256 := by
    rw [UInt64.toNat_and, show (0xff : UInt64).toNat = 2 ^ 8 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod, UInt64.toNat_shiftRight, hsh, Nat.mod_eq_of_lt hsh_lt,
      Nat.shiftRight_eq_div_pow]
  rw [← scVal_div_pow32 a ha hq] at hval
  let x := scVal a / 2 ^ (32 * (i / 4))
  have hpow32 : 2 ^ 32 = 2 ^ (8 * (i % 4)) * (256 * 2 ^ (8 * (3 - i % 4))) := by
    rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_add, ← Nat.pow_add]
    congr 1; omega
  have h256 : 256 ^ i = 2 ^ (32 * (i / 4)) * 2 ^ (8 * (i % 4)) := by
    rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul, ← Nat.pow_add]
    congr 1; omega
  have hdiv_x : (x % 2 ^ 32) / 2 ^ (8 * (i % 4)) % 256 = (x / 2 ^ (8 * (i % 4))) % 256 := by
    have hdx := Nat.div_add_mod x (2 ^ 32)
    have hmul : 2 ^ 32 * (x / 2 ^ 32) =
        2 ^ (8 * (i % 4)) * ((256 * 2 ^ (8 * (3 - i % 4))) * (x / 2 ^ 32)) := by
      rw [← Nat.mul_assoc]; congr 1
    have hdiv_a : x / 2 ^ (8 * (i % 4)) =
        (256 * 2 ^ (8 * (3 - i % 4))) * (x / 2 ^ 32) + (x % 2 ^ 32) / 2 ^ (8 * (i % 4)) := by
      conv => lhs; rw [← hdx, hmul, Nat.mul_add_div (Nat.pow_pos (by decide : 0 < 2))]
    rw [hdiv_a, Nat.mul_assoc, Nat.mul_add_mod]
  rw [h256, ← Nat.div_div_eq_div_mul]
  apply UInt8.toNat_inj.mp
  rw [UInt64.toNat_toUInt8, UInt8.toNat_ofNat', hval, hdiv_x,
    show (2 ^ 8 : Nat) = 256 by decide, Nat.mod_mod]

private theorem scLtL_post (ge : UInt64) (s : Nat) (h01 : ge.toNat = 0 ∨ ge.toNat = 1)
    (hiff : ge.toNat = 1 ↔ orderL ≤ s) :
    ((1 - ge).toNat = 0 ∨ (1 - ge).toNat = 1) ∧ ((1 - ge).toNat = 1 ↔ s < orderL) := by
  refine ⟨?_, ?_⟩
  · rcases h01 with h0 | h1
    · right; rw [u64_sub_le (by rw [h0]; decide), h0]; rfl
    · left; rw [u64_sub_le (by rw [h1]; decide), h1]; rfl
  · rcases h01 with h0 | h1
    · have h1' : (1 - ge).toNat = 1 := by rw [u64_sub_le (by rw [h0]; decide), h0]; rfl
      have hlt : s < orderL := if h : s < orderL then h else False.elim (by have := hiff.mpr (by omega); omega)
      simp [h1', hlt]
    · have h0' : (1 - ge).toNat = 0 := by rw [u64_sub_le (by rw [h1]; decide), h1]; rfl
      have hge : ¬(s < orderL) := by have := hiff.mp h1; omega
      simp [h0', hge]

private theorem u8_clamp_lo (x : UInt8) : (x &&& 248).toNat = x.toNat / 8 * 8 := by
  have hall : (List.range 256).all (fun k => ((UInt8.ofNat k &&& 248).toNat == k / 8 * 8)) = true := by
    decide +kernel
  have hm := List.all_eq_true.mp hall x.toNat (List.mem_range.mpr x.toNat_lt)
  simpa [UInt8.ofNat_toNat] using hm

private theorem u8_clamp_hi (x : UInt8) : ((x &&& 127) ||| 64).toNat = x.toNat % 64 + 64 := by
  have hall : (List.range 256).all
      (fun k => (((UInt8.ofNat k &&& 127) ||| 64).toNat == k % 64 + 64)) = true := by
    decide +kernel
  have hm := List.all_eq_true.mp hall x.toNat (List.mem_range.mpr x.toNat_lt)
  simpa [UInt8.ofNat_toNat] using hm

private theorem clampScalar_bytes_eq (v : Vector UInt8 32) :
    let v1 := v.set 0 (v[0] &&& 248)
    let v2 := v1.set 31 ((v1[31] &&& 127) ||| 64)
    leNum v2.toList = clampScalar v.toList := by
  intro v1 v2
  have hmid_len : (v.toList.drop 1 |>.take 30).length = 30 := by simp
  have hmid_lt : leNum (v.toList.drop 1 |>.take 30) < 2 ^ 240 := by
    have h := leNum_lt (v.toList.drop 1 |>.take 30)
    rw [hmid_len, show (256 : Nat) ^ 30 = 2 ^ 240 by decide] at h; exact h
  have hsplit : ∀ (w : Vector UInt8 32) (hmid : (w.toList.drop 1 |>.take 30) = (v.toList.drop 1 |>.take 30)),
      leNum w.toList = w[0].toNat + 256 * leNum (v.toList.drop 1 |>.take 30) + 2 ^ 248 * w[31].toNat := by
    intro w hmid
    have h0 : w.toList = w[0] :: ((w.toList.drop 1 |>.take 30) ++ [w[31]]) := by
      have hlen : w.toList.length = 32 := w.length_toList
      have hd0 : w.toList = w[0] :: w.toList.drop 1 := by
        simpa [Vector.getElem_toList] using
          (List.drop_eq_getElem_cons (l := w.toList) (i := 0) (by omega))
      have hd31 : (w.toList.drop 1).length = 31 := by simp [hlen]
      have ht := List.take_append_drop 30 (w.toList.drop 1)
      have hlast : (w.toList.drop 1).drop 30 = [w[31]] := by
        rw [List.drop_drop, List.drop_eq_getElem_cons (by omega), List.drop_eq_nil_of_le (by omega)]
        simp [Vector.getElem_toList]
      conv => lhs; rw [hd0]; rhs; rw [← ht, hlast]
    have hcons : ∀ (b : UInt8) (bs : List UInt8), leNum (b :: bs) = b.toNat + 256 * leNum bs :=
      fun _ _ => rfl
    rw [h0, hcons, leNum_append, hmid, hmid_len]
    simp only [leNum, List.foldr_cons, List.foldr_nil, show (256 : Nat) ^ 30 = 2 ^ 240 by decide]
    omega
  have hmid2 : (v2.toList.drop 1 |>.take 30) = (v.toList.drop 1 |>.take 30) := by
    refine List.ext_getElem (by simp) fun i hi _ => ?_
    simp only [List.length_take, List.length_drop, Vector.length_toList] at hi
    simp only [List.getElem_take, List.getElem_drop, Vector.getElem_toList, v2, v1, Vector.getElem_set]
    have h0 : (0 : Nat) ≠ 1 + i := by omega
    have h31 : (31 : Nat) ≠ 1 + i := by omega
    simp [h0, h31]
  have hv := hsplit v rfl
  have hv2 := hsplit v2 hmid2
  have hv2_0 : v2[0] = v[0] &&& 248 := by simp [v2, v1]
  have hv2_31 : v2[31] = (v[31] &&& 127) ||| 64 := by simp [v2, v1]
  rw [hv2_0, hv2_31, u8_clamp_lo, u8_clamp_hi] at hv2
  dsimp only [clampScalar]
  rw [hv, hv2]
  have hv0 := v[0].toNat_lt
  have hv31 := v[31].toNat_lt
  let mid := leNum (v.toList.drop 1 |>.take 30)
  have hmid_lt' : mid < 2 ^ 240 := hmid_lt
  have h255 : (2 ^ 255 : Nat) = 2 ^ 248 * 128 := by decide
  have h254 : (2 ^ 254 : Nat) = 2 ^ 248 * 64 := by decide
  have h248 : (2 ^ 248 : Nat) = 256 * 2 ^ 240 := by decide
  have h245 : (2 ^ 248 : Nat) = 8 * 2 ^ 245 := by decide
  have hm_le : 256 * (mid + 1) ≤ 2 ^ 248 := by
    rw [h248]; exact Nat.mul_le_mul_left 256 hmid_lt'
  have hm_lt : v[0].toNat + 256 * mid < 2 ^ 248 := by
    have h1 : 2 ^ 8 + 256 * mid ≤ 2 ^ 248 := by
      rw [show (2 ^ 8 : Nat) = 256 by decide, Nat.add_comm]
      simpa [Nat.mul_add] using hm_le
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right hv0 _) h1
  have hlo_lt : v[0].toNat / 8 * 8 + 256 * mid < 2 ^ 248 := by
    have : v[0].toNat / 8 * 8 ≤ v[0].toNat := Nat.div_mul_le_self _ 8
    exact Nat.lt_of_le_of_lt (Nat.add_le_add_right this _) hm_lt
  let b1 := v[31].toNat % 128
  have hb1_lt : b1 < 128 := Nat.mod_lt _ (by decide)
  have hb31_eq : v[31].toNat = b1 + 128 * (v[31].toNat / 128) := by
    have := Nat.div_add_mod v[31].toNat 128; exact (by omega : v[31].toNat = v[31].toNat % 128 + 128 * (v[31].toNat / 128))
  have hmod255_lt : v[0].toNat + 256 * mid + 2 ^ 248 * b1 < 2 ^ 255 := by
    have hmul : 2 ^ 248 * (b1 + 1) ≤ 2 ^ 255 := by
      rw [h255]; exact Nat.mul_le_mul_left _ hb1_lt
    have hmul' : 2 ^ 248 + 2 ^ 248 * b1 ≤ 2 ^ 255 := by
      rw [Nat.add_comm, ← Nat.mul_succ]; exact hmul
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right hm_lt _) hmul'
  have hmod255 : (v[0].toNat + 256 * mid + 2 ^ 248 * v[31].toNat) % 2 ^ 255 =
      v[0].toNat + 256 * mid + 2 ^ 248 * b1 := by
    calc (v[0].toNat + 256 * mid + 2 ^ 248 * v[31].toNat) % 2 ^ 255
        = ((v[0].toNat + 256 * mid + 2 ^ 248 * b1) + 2 ^ 255 * (v[31].toNat / 128)) % 2 ^ 255 := by
          congr 1; conv => lhs; rw [hb31_eq, Nat.mul_add]
          rw [← Nat.mul_assoc, ← h255, ← Nat.add_assoc]
      _ = (v[0].toNat + 256 * mid + 2 ^ 248 * b1) % 2 ^ 255 := Nat.add_mul_mod_self_left _ _ _
      _ = v[0].toNat + 256 * mid + 2 ^ 248 * b1 := Nat.mod_eq_of_lt hmod255_lt
  have hv0_eq : v[0].toNat = v[0].toNat % 8 + 8 * (v[0].toNat / 8) := by
    have := Nat.div_add_mod v[0].toNat 8; omega
  have hdiv8 : (v[0].toNat + 256 * mid + 2 ^ 248 * b1) / 8 * 8 =
      v[0].toNat / 8 * 8 + 256 * mid + 2 ^ 248 * b1 := by
    have hd : (v[0].toNat + 256 * mid + 2 ^ 248 * b1) / 8 =
        v[0].toNat / 8 + 32 * mid + 2 ^ 245 * b1 := by
      calc (v[0].toNat + 256 * mid + 2 ^ 248 * b1) / 8
          = (v[0].toNat % 8 + 8 * (v[0].toNat / 8 + 32 * mid + 2 ^ 245 * b1)) / 8 := by
            congr 1; conv => lhs; rw [hv0_eq]
            rw [show (256 : Nat) = 8 * 32 by decide, h245, Nat.mul_add, Nat.mul_add]; ac_rfl
        _ = (v[0].toNat % 8) / 8 + (v[0].toNat / 8 + 32 * mid + 2 ^ 245 * b1) :=
            Nat.add_mul_div_left _ _ (by decide)
        _ = v[0].toNat / 8 + 32 * mid + 2 ^ 245 * b1 := by
            rw [Nat.div_eq_of_lt (Nat.mod_lt _ (by decide)), Nat.zero_add]
    have hmul_mid : 32 * mid * 8 = 256 * mid := by
      rw [show (256 : Nat) = 8 * 32 by decide]; ac_rfl
    have hmul_b1 : 2 ^ 245 * b1 * 8 = 2 ^ 248 * b1 := by rw [h245]; ac_rfl
    rw [hd, Nat.add_mul, Nat.add_mul, hmul_mid, hmul_b1]
  have hb64_mod : b1 % 64 = v[31].toNat % 64 := Nat.mod_mod_of_dvd v[31].toNat (by decide : 64 ∣ 128)
  have hb1_eq : b1 = v[31].toNat % 64 + 64 * (b1 / 64) := by
    have := Nat.div_add_mod b1 64; rw [hb64_mod] at this; omega
  have hmod254_lt : v[0].toNat / 8 * 8 + 256 * mid + 2 ^ 248 * (v[31].toNat % 64) < 2 ^ 254 := by
    have hmul : 2 ^ 248 * (v[31].toNat % 64 + 1) ≤ 2 ^ 254 := by
      rw [h254]; exact Nat.mul_le_mul_left _ (Nat.mod_lt _ (by decide))
    have hmul' : 2 ^ 248 + 2 ^ 248 * (v[31].toNat % 64) ≤ 2 ^ 254 := by
      rw [Nat.add_comm, ← Nat.mul_succ]; exact hmul
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right hlo_lt _) hmul'
  have hin : v[0].toNat / 8 * 8 + 256 * mid + 2 ^ 248 * b1 =
      (v[0].toNat / 8 * 8 + 256 * mid + 2 ^ 248 * (v[31].toNat % 64)) + 2 ^ 254 * (b1 / 64) := by
    conv => lhs; rw [hb1_eq, Nat.mul_add]
    rw [← Nat.mul_assoc, ← h254, ← Nat.add_assoc]
  rw [hmod255, hdiv8, hin, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hmod254_lt,
    h254, Nat.mul_add, Nat.add_assoc]; dsimp only [mid]; ac_rfl

section

set_option mp.autoProve false
variable {ℓ : Secrecy}

-- Constant-time conditional overwrite of an 8-limb scalar (`if c = 0 then dst else src`).
public mp def scCmov (dst : &mut Arr (Labeled ℓ UInt64) 8) (src : &Arr (Labeled ℓ UInt64) 8)
    (c : Labeled ℓ UInt64)
    requires c = 0 ∨ c = 1
    ensures dst' = if c = 0 then dst else src : Unit := do
  let mask := 0 -% c
  for i in 0...<8 invariant pref _ =>
      ∀ j (hj : j < 8), dst'[j] = if j < pref.length then (if c = 0 then dst[j] else src[j]) else dst[j] do
    dst[i] := (mask &&& (dst[i] ^^^ src[i])) ^^^ dst[i]

mp prove scCmov by
  mp_vcgen
  all_goals try dsimp only [scCmov.Pre, scCmov.Post] at *
  mp_case loop_entry => grind
  mp_case obligation.loop_step =>
    exfalso; have := Range.split_usize hsplit; (try simp only [Scalar.toNat_usize] at *); omega
  mp_case loop_step =>
    have hsp := Range.split_usize hsplit
    have hc : c = 0 ∨ c = 1 := by
      rcases h_pre with h | h
      · exact Or.inl (UInt64.toNat_inj.mp h)
      · exact Or.inr (UInt64.toNat_inj.mp h)
    intro j hj
    rw [Vector.getElem_set]
    by_cases hji : j = pref.length
    · subst hji; rw [List.length_append, List.length_singleton]
      simp only [hsp.1, ↓reduceIte, show pref.length < pref.length + 1 by omega]
      have h0 : dst'[pref.length] = dst[pref.length] := by
        have h := hinv pref.length hj
        rw [ite_eq_right (Nat.lt_irrefl _)] at h
        exact h
      rw [h0, ct_xor_select c hc]
    · rw [List.length_append, List.length_singleton, hinv j hj]
      simp only [hsp.1, show ¬(pref.length = j) from fun h => hji h.symm, ↓reduceIte]
      by_cases hlt : j < pref.length
      · rw [ite_eq_left hlt, ite_eq_left (by omega : j < pref.length + 1)]
      · rw [ite_eq_right hlt, ite_eq_right (by omega : ¬(j < pref.length + 1))]
  mp_case loop_exit =>
    have hlen := length_range_usize 8
    rw [hlen] at hinv
    split
    · rename_i hc0
      have hcu : c = 0 := by first | exact hc0 | exact UInt64.toNat_inj.mp hc0
      exact Vector.ext fun j hj => by
        have h := hinv j hj
        rw [ite_eq_left hj, ite_eq_left hcu] at h
        exact h
    · rename_i hne
      have hcne : c ≠ 0 := fun h => hne (by subst h; first | rfl | exact rfl)
      exact Vector.ext fun j hj => by
        have h := hinv j hj
        rw [ite_eq_left hj, ite_eq_right hcne] at h
        exact h

-- Constant-time conditional subtraction of `orderL` (`x ← x - L` if `L ≤ x`), returning `1` iff `L ≤ x`.
public mp def scCondSubL (x : &mut Arr (Labeled ℓ UInt64) 8)
    requires Sc8Bound x
    ensures (result = 0 ∨ result = 1) ∧ (result = 1 ↔ orderL ≤ scVal x) ∧
      Sc8Bound x' ∧ scVal x' = if orderL ≤ scVal x then scVal x - orderL else scVal x
      : Labeled ℓ UInt64 := do
  let lv : Arr (Labeled ℓ UInt64) 8 :=
    #v[0x5cf5d3ed, 0x5812631a, 0xa2f79cd6, 0x14def9de, 0, 0, 0, 0x10000000]
  let mut diff : Arr (Labeled ℓ UInt64) 8 := .replicate 8 0
  let mut borrow : Labeled ℓ UInt64 := 0
  for i in 0...<8 invariant pref _ =>
      (borrow' = 0 ∨ borrow' = 1) ∧ Sc8Bound diff' ∧
      scPref diff' pref.length + scPref lv pref.length =
        scPref x pref.length + 2 ^ (32 * pref.length) * borrow'.toNat do
    let two32 : Labeled ℓ UInt64 := 0x100000000
    let t := two32 +% x[i] -% lv[i] -% borrow
    diff[i] := t &&& 0xffffffff
    borrow := 1 -% (t >>> 32)
  let ge := 1 -% borrow
  scCmov (&mut x) (&diff) ge
  return ge

mp prove scCondSubL by
  mp_vcgen
  all_goals try dsimp only [scCondSubL.Pre, scCondSubL.Post, scCmov.Pre, scCmov.Post] at *
  mp_case loop_entry =>
    refine ⟨Or.inl rfl, fun j hj => by
      match j with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => decide +revert
      | _ + 8 => omega,
      by simp [scPref]⟩
  mp_case obligation.loop_step =>
    exfalso; have := Range.split_usize hsplit
    have _ : (32 : UInt64).toNat = 32 := rfl
    (try simp only [Scalar.toNat_u64] at *); omega
  mp_case loop_step =>
    have hsp := Range.split_usize hsplit
    have hi8 : i < 8 := by omega
    have hbv : borrow' = 0 ∨ borrow' = 1 := hinv.1
    have hs := scSub_step x[i] orderLVec[i] borrow' (h_pre i hi8) (scBound_orderL i hi8) hbv
    have hlen : (pref ++ [i]).length = i + 1 := by
      rw [List.length_append, List.length_singleton, ← hsp.1]
    refine ⟨?_, ?_, ?_⟩
    · exact hs.1
    · intro j hj; rw [Vector.getElem_set]
      dsimp only [orderLVec] at hs
      split <;> first | exact hs.2.1 | exact hinv.2.1 j hj
    · rw [hlen]; rw [← hsp.1] at hinv
      dsimp only [scPref]
      simp only [dif_pos hi8]
      rw [scPref_set_le diff' hi8 _ (Nat.le_refl _), Vector.getElem_set_self]
      have hpow : 2 ^ (32 * (i + 1)) = 2 ^ (32 * i) * 2 ^ 32 := by rw [Nat.mul_add, Nat.mul_one, Nat.pow_add]
      rw [hpow]
      have hstep := hs.2.2
      have hinv_sum := hinv.2.2
      let dv := (((0x100000000 : UInt64) + x[i] - orderLVec[i] - borrow') &&& 0xffffffff).toNat
      let bv := ((1 : UInt64) - (((0x100000000 : UInt64) + x[i] - orderLVec[i] - borrow') >>> 32)).toNat
      change dv + orderLVec[i].toNat + borrow'.toNat = x[i].toNat + 2 ^ 32 * bv at hstep
      change scPref diff' i + scPref orderLVec i = scPref x i + 2 ^ (32 * i) * borrow'.toNat at hinv_sum
      change scPref diff' i + 2 ^ (32 * i) * dv + (scPref orderLVec i + 2 ^ (32 * i) * orderLVec[i].toNat) =
        scPref x i + 2 ^ (32 * i) * x[i].toNat + 2 ^ (32 * i) * 2 ^ 32 * bv
      calc scPref diff' i + 2 ^ (32 * i) * dv + (scPref orderLVec i + 2 ^ (32 * i) * orderLVec[i].toNat)
          = (scPref diff' i + scPref orderLVec i) + 2 ^ (32 * i) * (dv + orderLVec[i].toNat) := by
            simp only [Nat.mul_add]; omega
        _ = (scPref x i + 2 ^ (32 * i) * borrow'.toNat) + 2 ^ (32 * i) * (dv + orderLVec[i].toNat) := by
            rw [hinv_sum]
        _ = scPref x i + 2 ^ (32 * i) * (dv + orderLVec[i].toNat + borrow'.toNat) := by
            simp only [Nat.mul_add]; omega
        _ = scPref x i + 2 ^ (32 * i) * (x[i].toNat + 2 ^ 32 * bv) := by
            rw [hstep]
        _ = scPref x i + 2 ^ (32 * i) * x[i].toNat + 2 ^ (32 * i) * 2 ^ 32 * bv := by
            simp only [Nat.mul_add, Nat.mul_assoc]; omega
  mp_case pre =>
    rcases hinv.1 with h0 | h1
    · right; rw [u64_sub_le (by rw [h0]; decide), h0]; rfl
    · left; rw [u64_sub_le (by rw [h1]; decide), h1]; rfl
  mp_case loop_exit =>
    have hlen := length_range_usize 8
    rw [hlen, scPref_eight, scPref_eight, scPref_eight] at hinv
    change _ ∧ _ ∧ scVal diff' + scVal orderLVec = scVal x + 2 ^ 256 * borrow'.toNat at hinv
    rw [scVal_orderL] at hinv
    have hdx := scVal_lt diff' hinv.2.1
    have hxx := scVal_lt x h_pre
    have _h0 : (0 : UInt64).toNat = 0 := rfl
    have _h1 : (1 : UInt64).toNat = 1 := rfl
    have hge01 : (1 - borrow').toNat = 0 ∨ (1 - borrow').toNat = 1 := by
      rcases hinv.1 with h0 | h1
      · right; rw [u64_sub_le (by rw [h0]; decide), h0]; rfl
      · left; rw [u64_sub_le (by rw [h1]; decide), h1]; rfl
    have hge_iff : (1 - borrow').toNat = 1 ↔ orderL ≤ scVal x := by
      rcases hinv.1 with h0 | h1
      · have : (1 - borrow').toNat = 1 := by rw [u64_sub_le (by rw [h0]; decide), h0]; rfl
        rw [h0] at hinv; (try dsimp only [orderL] at *); omega
      · have : (1 - borrow').toNat = 0 := by rw [u64_sub_le (by rw [h1]; decide), h1]; rfl
        rw [h1] at hinv; (try dsimp only [orderL] at *); omega
    refine ⟨hge01, hge_iff, ?_, ?_⟩
    · rw [h_scCmov]; split <;> first | exact h_pre | exact hinv.2.1
    · rw [h_scCmov]
      by_cases hle : orderL ≤ scVal x
      · have h1 : (1 - borrow').toNat = 1 := hge_iff.mpr hle
        rw [ite_eq_right (by omega), ite_eq_left hle]
        rcases hinv.1 with h0 | h1'
        · rw [h0] at hinv; (try dsimp only [orderL] at *); omega
        · have : (1 - borrow').toNat = 0 := by rw [u64_sub_le (by rw [h1']; decide), h1']; rfl
          omega
      · have h0 : (1 - borrow').toNat = 0 := by
          rcases hge01 with h | h
          · exact h
          · exact absurd (hge_iff.mp h) hle
        rw [ite_eq_left h0, ite_eq_right hle]

-- Constant-time modular addition `(a + b) mod orderL`.
public mp def scAddModL (a : &mut Arr (Labeled ℓ UInt64) 8) (b : &Arr (Labeled ℓ UInt64) 8)
    requires Sc8Bound a ∧ Sc8Bound b ∧ scVal a < orderL ∧ scVal b < orderL
    ensures Sc8Bound a' ∧ scVal a' < orderL ∧ scVal a' = (scVal a + scVal b) % orderL : Unit := do
  let mut sum : Arr (Labeled ℓ UInt64) 8 := .replicate 8 0
  let mut carry : Labeled ℓ UInt64 := 0
  for i in 0...<8 invariant pref _ =>
      carry'.toNat < 2 ∧ Sc8Bound sum' ∧
      scPref sum' pref.length + 2 ^ (32 * pref.length) * carry'.toNat =
        scPref a pref.length + scPref b pref.length do
    let t := a[i] +% b[i] +% carry
    sum[i] := t &&& 0xffffffff
    carry := t >>> 32
  a := sum
  let _ge := scCondSubL (&mut a)

mp prove scAddModL by
  mp_vcgen
  all_goals try dsimp only [scAddModL.Pre, scAddModL.Post, scCondSubL.Pre, scCondSubL.Post] at *
  mp_case loop_entry =>
    refine ⟨by decide, fun j hj => by
      match j with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => decide +revert
      | _ + 8 => omega,
      by simp [scPref]⟩
  mp_case obligation.loop_step =>
    exfalso; have := Range.split_usize hsplit
    have _ : (32 : UInt64).toNat = 32 := rfl
    (try simp only [Scalar.toNat_u64] at *); omega
  mp_case loop_step =>
    have hsp := Range.split_usize hsplit
    have hi8 : i < 8 := by omega
    have hs := scAdd_step a[i] b[i] carry' (h_pre.1 i hi8) (h_pre.2.1 i hi8) hinv.1
    have hlen : (pref ++ [i]).length = i + 1 := by
      rw [List.length_append, List.length_singleton, ← hsp.1]
    refine ⟨hs.1, ?_, ?_⟩
    · intro j hj; rw [Vector.getElem_set]; split <;> first | exact hs.2.1 | exact hinv.2.1 j hj
    · rw [hlen]; rw [← hsp.1] at hinv
      have hset : scPref (sum'.set i ((a[i] + b[i] + carry') &&& 0xffffffff)) (i + 1) =
          scPref sum' i + 2 ^ (32 * i) * ((a[i] + b[i] + carry') &&& 0xffffffff).toNat := by
        dsimp only [scPref]
        rw [scPref_set_le _ hi8 _ (Nat.le_refl _), dif_pos hi8, Vector.getElem_set_self]
      have ha1 : scPref a (i + 1) = scPref a i + 2 ^ (32 * i) * a[i].toNat := by
        dsimp only [scPref]; rw [dif_pos hi8]
      have hb1 : scPref b (i + 1) = scPref b i + 2 ^ (32 * i) * b[i].toNat := by
        dsimp only [scPref]; rw [dif_pos hi8]
      rw [hset, ha1, hb1, show 2 ^ (32 * (i + 1)) = 2 ^ (32 * i) * 2 ^ 32 by rw [Nat.mul_add, Nat.mul_one, Nat.pow_add]]
      have hinv_s := hinv.2.2
      let lo := ((a[i] + b[i] + carry') &&& 0xffffffff).toNat
      let hi := ((a[i] + b[i] + carry') >>> 32).toNat
      have hstep' : lo + 2 ^ 32 * hi = a[i].toNat + b[i].toNat + carry'.toNat := hs.2.2
      change scPref sum' i + 2 ^ (32 * i) * lo + 2 ^ (32 * i) * 2 ^ 32 * hi =
        scPref a i + 2 ^ (32 * i) * a[i].toNat + (scPref b i + 2 ^ (32 * i) * b[i].toNat)
      calc scPref sum' i + 2 ^ (32 * i) * lo + 2 ^ (32 * i) * 2 ^ 32 * hi
          = scPref sum' i + 2 ^ (32 * i) * (lo + 2 ^ 32 * hi) := by
            simp only [Nat.mul_add, Nat.mul_assoc]; omega
        _ = scPref sum' i + 2 ^ (32 * i) * (a[i].toNat + b[i].toNat + carry'.toNat) := by
            rw [hstep']
        _ = (scPref sum' i + 2 ^ (32 * i) * carry'.toNat) + 2 ^ (32 * i) * a[i].toNat +
              2 ^ (32 * i) * b[i].toNat := by
            simp only [Nat.mul_add]; omega
        _ = scPref a i + scPref b i + 2 ^ (32 * i) * a[i].toNat + 2 ^ (32 * i) * b[i].toNat := by
            rw [hinv_s]
        _ = scPref a i + 2 ^ (32 * i) * a[i].toNat + (scPref b i + 2 ^ (32 * i) * b[i].toNat) := by
            omega
  mp_case pre => exact hinv.2.1
  mp_case loop_exit =>
    have hlen := length_range_usize 8
    rw [hlen, scPref_eight, scPref_eight, scPref_eight] at hinv
    have hsum : scVal sum' = scVal a + scVal b := by
      have hs := hinv.2.2
      have hlt : scVal a + scVal b < 2 ^ 256 := by
        have := two_mul_orderL_lt; (try dsimp only [orderL] at *); omega
      have hc : carry'.toNat = 0 := by
        by_cases hnz : carry'.toNat = 0
        · exact hnz
        · exfalso
          have h1 : carry'.toNat = 1 := by have := hinv.1; omega
          rw [h1, Nat.mul_one] at hs
          have : (2 ^ (32 * 8) : Nat) = 2 ^ 256 := by decide
          omega
      rw [hc, Nat.mul_zero, Nat.add_zero] at hs
      exact hs
    have hlt2 : scVal sum' < 2 * orderL := by (try dsimp only [orderL] at *); omega
    rcases h_scCondSubL with ⟨_, _, hw, hval⟩
    refine ⟨hw, ?_, ?_⟩
    · rw [hval]; split <;> (try dsimp only [orderL] at *) <;> omega
    · rw [hval, hsum]; by_cases hle : orderL ≤ scVal a + scVal b
      · rw [ite_eq_left hle, Nat.mod_eq_sub_mod hle]
        exact (Nat.mod_eq_of_lt (by (try dsimp only [orderL] at *); omega)).symm
      · rw [ite_eq_right hle]
        exact (Nat.mod_eq_of_lt (by (try dsimp only [orderL] at *); omega)).symm

-- Constant-time modular double-and-add-bit `(2 * acc + bit) mod orderL`.
public mp def scDblBitModL (acc : &mut Arr (Labeled ℓ UInt64) 8) (bit : Labeled ℓ UInt64)
    requires Sc8Bound acc ∧ scVal acc < orderL ∧ (bit = 0 ∨ bit = 1)
    ensures Sc8Bound acc' ∧ scVal acc' < orderL ∧
      scVal acc' = (2 * scVal acc + bit) % orderL : Unit := do
  let mut dbl : Arr (Labeled ℓ UInt64) 8 := .replicate 8 0
  let mut carry : Labeled ℓ UInt64 := bit
  for i in 0...<8 invariant pref _ =>
      carry'.toNat < 2 ∧ Sc8Bound dbl' ∧
      scPref dbl' pref.length + 2 ^ (32 * pref.length) * carry'.toNat =
        2 * scPref acc pref.length + bit.toNat do
    let t := (acc[i] <<< 1) +% carry
    dbl[i] := t &&& 0xffffffff
    carry := t >>> 32
  acc := dbl
  let _ge := scCondSubL (&mut acc)

mp prove scDblBitModL by
  mp_vcgen
  all_goals try dsimp only [scDblBitModL.Pre, scDblBitModL.Post, scCondSubL.Pre, scCondSubL.Post] at *
  mp_case loop_entry =>
    have _h0 : (0 : UInt64).toNat = 0 := rfl
    have _h1 : (1 : UInt64).toNat = 1 := rfl
    refine ⟨by rcases h_pre.2.2 with h | h <;> (try rw [h]) <;> omega, fun j hj => by
      match j with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => decide +revert
      | _ + 8 => omega,
      by simp [scPref]⟩
  mp_case obligation.loop_step =>
    exfalso; have := Range.split_usize hsplit
    have _ : (1 : UInt64).toNat = 1 := rfl
    have _ : (32 : UInt64).toNat = 32 := rfl
    (try simp only [Scalar.toNat_u64] at *); omega
  mp_case loop_step =>
    have hsp := Range.split_usize hsplit
    have hi8 : i < 8 := by omega
    have hs := scDbl_step acc[i] carry' (h_pre.1 i hi8) hinv.1
    have hlen : (pref ++ [i]).length = i + 1 := by
      rw [List.length_append, List.length_singleton, ← hsp.1]
    refine ⟨hs.1, ?_, ?_⟩
    · intro j hj; rw [Vector.getElem_set]; split <;> first | exact hs.2.1 | exact hinv.2.1 j hj
    · rw [hlen]; rw [← hsp.1] at hinv
      have hset : scPref (dbl'.set i (((acc[i] <<< 1) + carry') &&& 0xffffffff)) (i + 1) =
          scPref dbl' i + 2 ^ (32 * i) * (((acc[i] <<< 1) + carry') &&& 0xffffffff).toNat := by
        dsimp only [scPref]
        rw [scPref_set_le _ hi8 _ (Nat.le_refl _), dif_pos hi8, Vector.getElem_set_self]
      have ha1 : scPref acc (i + 1) = scPref acc i + 2 ^ (32 * i) * acc[i].toNat := by
        dsimp only [scPref]; rw [dif_pos hi8]
      rw [hset, ha1, show 2 ^ (32 * (i + 1)) = 2 ^ (32 * i) * 2 ^ 32 by rw [Nat.mul_add, Nat.mul_one, Nat.pow_add]]
      have hinv_s := hinv.2.2
      have hstep := hs.2.2
      let lo := (((acc[i] <<< 1) + carry') &&& 0xffffffff).toNat
      let hi := (((acc[i] <<< 1) + carry') >>> 32).toNat
      change lo + 2 ^ 32 * hi = 2 * acc[i].toNat + carry'.toNat at hstep
      change scPref dbl' i + 2 ^ (32 * i) * lo + 2 ^ (32 * i) * 2 ^ 32 * hi =
        2 * (scPref acc i + 2 ^ (32 * i) * acc[i].toNat) + bit.toNat
      calc scPref dbl' i + 2 ^ (32 * i) * lo + 2 ^ (32 * i) * 2 ^ 32 * hi
          = scPref dbl' i + 2 ^ (32 * i) * (lo + 2 ^ 32 * hi) := by
            simp only [Nat.mul_add, Nat.mul_assoc]; omega
        _ = scPref dbl' i + 2 ^ (32 * i) * (2 * acc[i].toNat + carry'.toNat) := by rw [hstep]
        _ = (scPref dbl' i + 2 ^ (32 * i) * carry'.toNat) + 2 ^ (32 * i) * (2 * acc[i].toNat) := by
            simp only [Nat.mul_add]; omega
        _ = 2 * scPref acc i + bit.toNat + 2 * (2 ^ (32 * i) * acc[i].toNat) := by
            rw [hinv_s, show 2 ^ (32 * i) * (2 * acc[i].toNat) = 2 * (2 ^ (32 * i) * acc[i].toNat) by ac_rfl]
        _ = 2 * (scPref acc i + 2 ^ (32 * i) * acc[i].toNat) + bit.toNat := by omega
  mp_case pre => exact hinv.2.1
  mp_case loop_exit =>
    have hlen := length_range_usize 8
    rw [hlen, scPref_eight, scPref_eight] at hinv
    have _h0 : (0 : UInt64).toNat = 0 := rfl
    have _h1 : (1 : UInt64).toNat = 1 := rfl
    have hbit : bit.toNat ≤ 1 := by rcases h_pre.2.2 with h | h <;> (try rw [h]) <;> omega
    have hdbl : scVal dbl' = 2 * scVal acc + bit.toNat := by
      have hs := hinv.2.2
      have hlt : 2 * scVal acc + bit.toNat < 2 ^ 256 := by
        have := two_mul_orderL_lt; (try dsimp only [orderL] at *); omega
      have hc : carry'.toNat = 0 := by
        by_cases hnz : carry'.toNat = 0
        · exact hnz
        · exfalso
          have h1 : carry'.toNat = 1 := by have := hinv.1; omega
          rw [h1, Nat.mul_one] at hs
          have : (2 ^ (32 * 8) : Nat) = 2 ^ 256 := by decide
          omega
      rw [hc, Nat.mul_zero, Nat.add_zero] at hs
      exact hs
    rcases h_scCondSubL with ⟨_, _, hw, hval⟩
    refine ⟨hw, ?_, ?_⟩
    · rw [hval]; split <;> (try dsimp only [orderL] at *) <;> omega
    · rw [hval, hdbl]; by_cases hle : orderL ≤ 2 * scVal acc + bit.toNat
      · rw [ite_eq_left hle, Nat.mod_eq_sub_mod hle]
        have hlt2 : 2 * scVal acc + bit.toNat < 2 * orderL := by
          rcases h_pre.2.2 with h | h <;> (try rw [h]) <;> (try dsimp only [orderL] at *) <;> omega
        exact (Nat.mod_eq_of_lt (by (try dsimp only [orderL] at *); omega)).symm
      · rw [ite_eq_right hle]
        exact (Nat.mod_eq_of_lt (by (try dsimp only [orderL] at *); omega)).symm

-- Constant-time 512-bit reduction `leNum h % orderL`.
public mp def scReduce64 (out : &mut Arr (Labeled ℓ UInt64) 8) (h : &Arr (Labeled ℓ UInt8) 64)
    ensures Sc8Bound out' ∧ scVal out' < orderL ∧ scVal out' = leNum h.toList % orderL : Unit := do
  out := .replicate 8 0
  for i in 0...<512 invariant pref _ =>
      Sc8Bound out' ∧ scVal out' < orderL ∧
      scVal out' = (leNum h.toList / 2 ^ (512 - pref.length)) % orderL do
    let k := 511 - i
    let b : Labeled ℓ UInt64 := (h[k / 8].toUInt64 >>> (k % 8).toUInt64) &&& 1
    scDblBitModL (&mut out) b

mp prove scReduce64 by
  mp_vcgen
  all_goals try dsimp only [scReduce64.Pre, scReduce64.Post, scDblBitModL.Pre, scDblBitModL.Post] at *
  mp_case loop_entry =>
    have hb : Sc8Bound (Vector.mk { toList := [0, 0, 0, 0, 0, 0, 0, 0] } rfl) := fun j hj => by
      match j with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => decide +revert
      | _ + 8 => omega
    have hv : scVal (Vector.mk { toList := [0, 0, 0, 0, 0, 0, 0, 0] } rfl) = 0 := by
      simp [scVal, val8]
    have hlt := leNum_lt h.toList
    rw [Vector.length_toList, show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul] at hlt
    refine ⟨hb, by simpa [hv] using Nat.add_pos_right (2 ^ 252) (by decide : 0 < 27742317777372353535851937790883648493), ?_⟩
    rw [List.length_nil, Nat.sub_zero, Nat.div_eq_of_lt hlt, Nat.zero_mod]
    exact hv
  mp_case obligation.loop_step =>
    exfalso; have := Range.split_usize hsplit
    have _ : (8 : Nat) ≤ sizeMax := by decide
    have _hsz8 : (8 : Nat) < UInt64.size := by decide
    (try simp only [Scalar.toNat_usize] at *)
    have hmod : (511 - i) % 8 ≤ sizeMax := by omega
    have hsh : ((UInt64.ofNat ((511 - i) % 8))).toNat < 64 := by
      rw [UInt64.toNat_ofNat_of_lt' (by omega)]; omega
    first | contradiction | omega
  mp_case pre =>
    have := Range.split_usize hsplit
    have hlb := leNum_bit h (by omega : 511 - i < 8 * 64)
    refine ⟨hinv.1, hinv.2.1, ?_⟩
    rcases Nat.lt_or_ge ((leNum h.toList / 2 ^ (511 - i)) % 2) 1 with h0 | h1
    · left; rw [hlb]; exact Nat.eq_zero_of_le_zero (by omega)
    · right; rw [hlb]; have := Nat.mod_lt (leNum h.toList / 2 ^ (511 - i)) (by decide : 0 < 2); omega
  mp_case loop_step =>
    have hsp := Range.split_usize hsplit
    have hlb := leNum_bit h (by omega : 511 - i < 8 * 64)
    have hm1 : 512 - pref.length = (511 - i) + 1 := by omega
    have hm2 : 512 - (pref ++ [i]).length = 511 - i := by
      rw [List.length_append, List.length_singleton]; omega
    refine ⟨h_scDblBitModL.1, h_scDblBitModL.2.1, ?_⟩
    rw [hm2, h_scDblBitModL.2.2, hinv.2.2, hm1, hlb]
    let q := leNum h.toList / 2 ^ (511 - i)
    have hq_def : leNum h.toList / 2 ^ (511 - i) = q := rfl
    have hq2 : leNum h.toList / 2 ^ ((511 - i) + 1) = q / 2 := by
      rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul]
    rw [hq2, hq_def, Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod,
      Nat.div_add_mod]
  mp_case loop_exit =>
    have hlen := length_range_usize 512
    simp only [hlen, Nat.sub_self, Nat.pow_zero, Nat.div_one] at hinv
    exact hinv

-- Constant-time modular multiply `(leNum s * scVal a) mod orderL`.
public mp def scMulModL (out : &mut Arr (Labeled ℓ UInt64) 8) (a : &Arr (Labeled ℓ UInt64) 8)
    (s : &Arr (Labeled ℓ UInt8) 32)
    requires Sc8Bound a ∧ scVal a < orderL
    ensures Sc8Bound out' ∧ scVal out' < orderL ∧ scVal out' = (leNum s.toList * scVal a) % orderL : Unit := do
  out := .replicate 8 0
  let mut add : Arr (Labeled ℓ UInt64) 8 := .replicate 8 0
  for i in 0...<256 invariant pref _ =>
      Sc8Bound out' ∧ scVal out' < orderL ∧
      scVal out' = ((leNum s.toList / 2 ^ (256 - pref.length)) * scVal a) % orderL do
    let k := 255 - i
    let b : Labeled ℓ UInt64 := (s[k / 8].toUInt64 >>> (k % 8).toUInt64) &&& 1
    scDblBitModL (&mut out) 0
    add := out
    scAddModL (&mut add) (&a)
    scCmov (&mut out) (&add) b

mp prove scMulModL by
  mp_vcgen
  all_goals try dsimp only [scMulModL.Pre, scMulModL.Post, scDblBitModL.Pre, scDblBitModL.Post,
    scAddModL.Pre, scAddModL.Post, scCmov.Pre, scCmov.Post] at *
  mp_case loop_entry =>
    have hb : Sc8Bound (Vector.mk { toList := [0, 0, 0, 0, 0, 0, 0, 0] } rfl) := fun j hj => by
      match j with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => decide +revert
      | _ + 8 => omega
    have hv : scVal (Vector.mk { toList := [0, 0, 0, 0, 0, 0, 0, 0] } rfl) = 0 := by
      simp [scVal, val8]
    have hlt := leNum_lt s.toList
    rw [Vector.length_toList, show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul] at hlt
    refine ⟨hb, by simpa [hv] using Nat.add_pos_right (2 ^ 252) (by decide : 0 < 27742317777372353535851937790883648493), ?_⟩
    rw [List.length_nil, Nat.sub_zero, Nat.div_eq_of_lt hlt, Nat.zero_mul, Nat.zero_mod]
    exact hv
  mp_case obligation.loop_step =>
    exfalso; have := Range.split_usize hsplit
    have _ : (8 : Nat) ≤ sizeMax := by decide
    have _hsz8 : (8 : Nat) < UInt64.size := by decide
    (try simp only [Scalar.toNat_usize] at *)
    have hmod : (255 - i) % 8 ≤ sizeMax := by omega
    have hsh : ((UInt64.ofNat ((255 - i) % 8))).toNat < 64 := by
      rw [UInt64.toNat_ofNat_of_lt' (by omega)]; omega
    first | contradiction | omega
  mp_case pre =>
    have := Range.split_usize hsplit
    have hlb := leNum_bit s (by omega : 255 - i < 8 * 32)
    first
    | exact ⟨hinv.1, hinv.2.1, Or.inl rfl⟩
    | exact ⟨h_scDblBitModL.1, h_pre.1, h_scDblBitModL.2.1, h_pre.2⟩
    | (rcases Nat.lt_or_ge ((leNum s.toList / 2 ^ (255 - i)) % 2) 1 with h0 | h1
       · left; rw [hlb]; exact Nat.eq_zero_of_le_zero (by omega)
       · right; rw [hlb]; have := Nat.mod_lt (leNum s.toList / 2 ^ (255 - i)) (by decide : 0 < 2); omega)
  mp_case loop_step =>
    have hsp := Range.split_usize hsplit
    have hlb := leNum_bit s (by omega : 255 - i < 8 * 32)
    have hm1 : 256 - pref.length = (255 - i) + 1 := by omega
    have hm2 : 256 - (pref ++ [i]).length = 255 - i := by
      rw [List.length_append, List.length_singleton]; omega
    let q := leNum s.toList / 2 ^ (255 - i)
    have hq_def : leNum s.toList / 2 ^ (255 - i) = q := rfl
    have hq2 : leNum s.toList / 2 ^ ((255 - i) + 1) = q / 2 := by
      rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul]
    have hdbl := h_scDblBitModL.2.2
    rw [show (0 : UInt64).toNat = 0 by rfl, Nat.add_zero, hinv.2.2, hm1, hq2,
      Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc] at hdbl
    constructor
    · rw [h_scCmov]; split <;> first | exact h_scDblBitModL.1 | exact h_scAddModL.1
    · constructor
      · rw [h_scCmov]; split <;> first | exact h_scDblBitModL.2.1 | exact h_scAddModL.2.1
      · rw [hm2, h_scCmov, hq_def]
        by_cases hb0 : q % 2 = 0
        · have hb0n : ((s[(255 - i) / 8].toUInt64 >>> (UInt64.ofNat ((255 - i) % 8))) &&& 1).toNat = 0 := by
            rw [hlb]; exact hb0
          rw [ite_eq_left hb0n, hdbl]
          conv => rhs; rw [show q = 2 * (q / 2) by omega]
        · have hb1n : ((s[(255 - i) / 8].toUInt64 >>> (UInt64.ofNat ((255 - i) % 8))) &&& 1).toNat = 1 := by
            have := Nat.mod_lt q (by decide : 0 < 2); rw [hlb]; omega
          rw [ite_eq_right (by omega), h_scAddModL.2.2, hdbl, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
            show q * scVal a = 2 * (q / 2) * scVal a + scVal a by
              have hq1 : q = 2 * (q / 2) + 1 := by have := Nat.mod_lt q (by decide : 0 < 2); omega
              conv => lhs; rw [hq1, Nat.add_mul, Nat.one_mul]]
  mp_case loop_exit =>
    have hlen := length_range_usize 256
    simp only [hlen, Nat.sub_self, Nat.pow_zero, Nat.div_one] at hinv
    exact hinv

-- Constant-time encode 8-limb scalar into 32 little-endian bytes.
public mp def scEncode32 (out : &mut Arr (Labeled ℓ UInt8) 32) (a : &Arr (Labeled ℓ UInt64) 8)
    requires Sc8Bound a
    ensures out'.toList = leBytes 32 (scVal a) ∧ leNum out'.toList = scVal a : Unit := do
  for i in 0...<32 invariant pref _ =>
      ∀ j (hj : j < 32), out'[j] = if j < pref.length then
        UInt8.ofNat ((scVal a / 256 ^ j) % 256) else out[j] do
    out[i] := ((a[i / 4] >>> ((i % 4).toUInt64 *% 8)) &&& 0xff).toUInt8

mp prove scEncode32 by
  mp_vcgen
  all_goals try dsimp only [scEncode32.Pre, scEncode32.Post] at *
  mp_case loop_entry => grind
  mp_case obligation.loop_step =>
    exfalso; have := Range.split_usize hsplit
    have _ : (8 : UInt64).toNat = 8 := rfl
    have _ : (4 : Nat) ≤ sizeMax := by decide
    (try simp only [Scalar.toNat_usize, Scalar.toNat_u64] at *)
    have hmod : i % 4 ≤ sizeMax := by omega
    have hsh : ((UInt64.ofNat (i % 4)) * 8).toNat < 64 := by
      have _hsz32 : (32 : Nat) < UInt64.size := by decide
      have h4 : (UInt64.ofNat (i % 4)).toNat = i % 4 :=
        UInt64.toNat_ofNat_of_lt' (by omega)
      rw [u64_mul_lt (by rw [h4, show (8 : UInt64).toNat = 8 by rfl]; omega), h4,
        show (8 : UInt64).toNat = 8 by rfl]; omega
    have hlt256 : (((a[i / 4] >>> ((UInt64.ofNat (i % 4)) * 8)) &&& 0xff)).toNat < 256 := by
      rw [UInt64.toNat_and, show (0xff : UInt64).toNat = 2 ^ 8 - 1 by decide,
        Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_lt _ (by decide)
    first | contradiction | omega
  mp_case loop_step =>
    have hsp := Range.split_usize hsplit
    intro j hj
    rw [Vector.getElem_set]
    by_cases hji : j = pref.length
    · subst hji; rw [List.length_append, List.length_singleton]
      simp only [hsp.1, ↓reduceIte, show pref.length < pref.length + 1 by omega]
      exact scEncode32_byte a h_pre (by omega)
    · rw [List.length_append, List.length_singleton, hinv j hj]
      simp only [hsp.1, show ¬(pref.length = j) from fun h => hji h.symm, ↓reduceIte]
      by_cases hlt : j < pref.length
      · have hlt1 : j < pref.length + 1 := by omega
        simp [hlt, hlt1]
      · have hlt1 : ¬(j < pref.length + 1) := by omega
        simp [hlt, hlt1]
  mp_case loop_exit =>
    have hlen := length_range_usize 32
    have hlist : out'.toList = leBytes 32 (scVal a) := by
      refine List.ext_getElem (by rw [Vector.length_toList, leBytes_length]) fun i hi _ => ?_
      have hi32 : i < 32 := by simpa using hi
      have hg := hinv i hi32; rw [hlen] at hg
      rw [Vector.getElem_toList, hg, ite_eq_left hi32, leBytes_getElem 32 (scVal a) i hi32]
    refine ⟨hlist, ?_⟩
    rw [hlist, leNum_leBytes, Nat.mod_eq_of_lt]
    exact Nat.lt_of_lt_of_eq (scVal_lt a h_pre) (by decide)

-- Constant-time decode 32 little-endian bytes into an 8-limb scalar.
public mp def scDecode32 (out : &mut Arr (Labeled ℓ UInt64) 8) (bs : &Arr (Labeled ℓ UInt8) 32)
    ensures Sc8Bound out' ∧ scVal out' = leNum bs.toList : Unit := do
  out := .replicate 8 0
  for i in 0...<32 invariant pref _ =>
      (∀ j (hj : j < 8), out'[j].toNat < 2 ^ (8 * min 4 (pref.length - 4 * j))) ∧
      scPref out' 8 = leNum (bs.toList.take pref.length) do
    let sh : UInt64 := (i % 4).toUInt64 *% 8
    let b : Labeled ℓ UInt64 := bs[i].toUInt64 <<< sh
    out[i / 4] := out[i / 4] +% b

mp prove scDecode32 by
  mp_vcgen
  all_goals try dsimp only [scDecode32.Pre, scDecode32.Post] at *
  mp_case loop_entry =>
    exact ⟨fun j hj => by
      match j with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => decide +revert
      | _ + 8 => omega,
      by rw [List.length_nil, List.take_zero, scPref_eight]; decide⟩
  mp_case obligation.loop_step =>
    exfalso; have := Range.split_usize hsplit
    have _ : (8 : UInt64).toNat = 8 := rfl
    have _ : (4 : Nat) ≤ sizeMax := by decide
    (try simp only [Scalar.toNat_usize, Scalar.toNat_u64] at *)
    have hmod : i % 4 ≤ sizeMax := by omega
    have hsh : ((UInt64.ofNat (i % 4)) * 8).toNat < 64 := by
      have hsz32 : (32 : Nat) < UInt64.size := by decide
      have h4 : (UInt64.ofNat (i % 4)).toNat = i % 4 :=
        UInt64.toNat_ofNat_of_lt' (by omega)
      rw [u64_mul_lt (by rw [h4, show (8 : UInt64).toNat = 8 by rfl]; omega), h4,
        show (8 : UInt64).toNat = 8 by rfl]; omega
    first | contradiction | omega
  mp_case loop_step =>
    have hsp := Range.split_usize hsplit
    have hi32 : i < 32 := by omega
    have hi8 : i / 4 < 8 := by omega
    have hr : i % 4 < 4 := Nat.mod_lt _ (by decide)
    have hsz32 : (32 : Nat) < UInt64.size := by decide
    have hsz232 : 2 ^ 32 < UInt64.size := by decide
    have hsh : (UInt64.ofNat (i % 4) * 8).toNat = 8 * (i % 4) := by
      have h4 : (UInt64.ofNat (i % 4)).toNat = i % 4 :=
        UInt64.toNat_ofNat_of_lt' (Nat.lt_of_lt_of_le hr (by decide))
      rw [u64_mul_lt (by rw [h4, show (8 : UInt64).toNat = 8 by rfl]; omega), h4,
        show (8 : UInt64).toNat = 8 by rfl]; omega
    have hsh_mod : (UInt64.ofNat (i % 4) * 8).toNat % 64 = 8 * (i % 4) := by
      rw [hsh]; exact Nat.mod_eq_of_lt (by omega)
    have hlt32 : bs[i].toNat * 2 ^ (8 * (i % 4)) < 2 ^ 32 := by
      have hlt256 : bs[i].toNat < 2 ^ 8 := bs[i].toNat_lt
      have h232 : 2 ^ 8 * 2 ^ (8 * (i % 4)) ≤ 2 ^ 32 := by
        rw [← Nat.pow_add, Nat.pow_le_pow_iff_right (by decide)]; omega
      have hmul := Nat.mul_lt_mul_of_pos_right hlt256 (Nat.pow_pos (by decide : 0 < 2) (n := 8 * (i % 4)))
      exact Nat.lt_of_lt_of_le hmul h232
    have hb_eq : (bs[i].toUInt64 <<< (UInt64.ofNat (i % 4) * 8)).toNat =
        bs[i].toNat * 2 ^ (8 * (i % 4)) := by
      rw [UInt64.toNat_shiftLeft, hsh_mod, Nat.shiftLeft_eq, UInt8.toNat_toUInt64]
      exact Nat.mod_eq_of_lt (Nat.lt_trans hlt32 (by decide))
    have hcur_lt : out'[i / 4].toNat < 2 ^ (8 * (i % 4)) := by
      have := hinv.1 (i / 4) hi8
      rw [← hsp.1, show min 4 (i - 4 * (i / 4)) = i % 4 by omega] at this
      exact this
    have hsum_eq : (out'[i / 4] + bs[i].toUInt64 <<< (UInt64.ofNat (i % 4) * 8)).toNat =
        out'[i / 4].toNat + bs[i].toNat * 2 ^ (8 * (i % 4)) := by
      have hlt2 : out'[i / 4].toNat + (bs[i].toUInt64 <<< (UInt64.ofNat (i % 4) * 8)).toNat < 2 ^ 32 := by
        rw [hb_eq]
        have hlt256 := bs[i].toNat_lt
        have h232 : 2 ^ (8 * (i % 4)) * 256 ≤ 2 ^ 32 := by
          rw [← show (2 ^ 8 : Nat) = 256 by decide, ← Nat.pow_add, Nat.pow_le_pow_iff_right (by decide)]; omega
        have hmul : bs[i].toNat * 2 ^ (8 * (i % 4)) ≤ 255 * 2 ^ (8 * (i % 4)) :=
          Nat.mul_le_mul_right _ (by omega)
        have _hadd : 2 ^ (8 * (i % 4)) + 255 * 2 ^ (8 * (i % 4)) = 2 ^ (8 * (i % 4)) * 256 := by omega
        omega
      rw [u64_add_lt (Nat.lt_trans hlt2 hsz232), hb_eq]
    rw [List.length_append, List.length_singleton, ← hsp.1]
    rw [← hsp.1] at hinv
    constructor
    · intro j hj
      rw [Vector.getElem_set]
      by_cases hji : j = i / 4
      · subst hji; rw [ite_eq_left rfl, hsum_eq]
        rw [show min 4 (i + 1 - 4 * (i / 4)) = i % 4 + 1 by omega, Nat.mul_add, Nat.mul_one, Nat.pow_add]
        have hlt256 := bs[i].toNat_lt
        have hmul : bs[i].toNat * 2 ^ (8 * (i % 4)) ≤ 255 * 2 ^ (8 * (i % 4)) :=
          Nat.mul_le_mul_right _ (by omega)
        have _h256 : (2 ^ 8 : Nat) = 256 := by decide
        omega
      · rw [ite_eq_right (fun h => hji h.symm)]
        have := hinv.1 j hj
        have hle : min 4 (i - 4 * j) ≤ min 4 (i + 1 - 4 * j) := by omega
        exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 8 hle))
    · have hsc : scPref (out'.set (i / 4) (out'[i / 4] + bs[i].toUInt64 <<< (UInt64.ofNat (i % 4) * 8))) 8 =
          scPref out' 8 + 2 ^ (32 * (i / 4)) * (bs[i].toNat * 2 ^ (8 * (i % 4))) := by
        have h8 : ∀ v : Arr UInt64 8, scPref v 8 = v[0].toNat + 2 ^ 32 * v[1].toNat +
            2 ^ 64 * v[2].toNat + 2 ^ 96 * v[3].toNat + 2 ^ 128 * v[4].toNat +
            2 ^ 160 * v[5].toNat + 2 ^ 192 * v[6].toNat + 2 ^ 224 * v[7].toNat := by
          intro v; rw [scPref_eight]; rfl
        rw [h8, h8]
        have helem : ∀ k (hk : k < 8),
            (out'.set (i / 4) (out'[i / 4] + bs[i].toUInt64 <<< (UInt64.ofNat (i % 4) * 8)))[k].toNat =
              out'[k].toNat + if k = i / 4 then bs[i].toNat * 2 ^ (8 * (i % 4)) else 0 := by
          intro k hk
          rw [Vector.getElem_set]
          by_cases hki : k = i / 4
          · subst hki; rw [ite_eq_left rfl, ite_eq_left rfl, hsum_eq]
          · rw [ite_eq_right (fun h => hki h.symm), ite_eq_right hki, Nat.add_zero]
        rw [helem 0 (by decide), helem 1 (by decide), helem 2 (by decide), helem 3 (by decide),
          helem 4 (by decide), helem 5 (by decide), helem 6 (by decide), helem 7 (by decide)]
        rcases (by omega : i / 4 = 0 ∨ i / 4 = 1 ∨ i / 4 = 2 ∨ i / 4 = 3 ∨
            i / 4 = 4 ∨ i / 4 = 5 ∨ i / 4 = 6 ∨ i / 4 = 7) with hq | hq | hq | hq | hq | hq | hq | hq <;>
          simp [hq] <;> omega
      have h256 : 256 ^ i = 2 ^ (32 * (i / 4)) * 2 ^ (8 * (i % 4)) := by
        rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul, ← Nat.pow_add]; congr 1; omega
      rw [hsc, hinv.2, leNum_take_succ bs.toList (by rw [Vector.length_toList]; exact hi32),
        Vector.getElem_toList, h256,
        show 2 ^ (32 * (i / 4)) * (bs[i].toNat * 2 ^ (8 * (i % 4))) =
          (2 ^ (32 * (i / 4)) * 2 ^ (8 * (i % 4))) * bs[i].toNat by ac_rfl]
      (try omega)
  mp_case loop_exit =>
    have hlen := length_range_usize 32
    rw [hlen] at hinv
    refine ⟨fun j hj => ?_, ?_⟩
    · have := hinv.1 j hj
      rw [show min 4 (32 - 4 * j) = 4 by omega] at this
      exact this
    · rw [← scPref_eight, hinv.2, List.take_of_length_le (by simp)]

-- Constant-time canonical scalar check: returns `1` iff `leNum bs < orderL`.
public mp def scLtL (bs : &Arr (Labeled ℓ UInt8) 32)
    ensures (result = 0 ∨ result = 1) ∧ (result = 1 ↔ leNum bs.toList < orderL)
      : Labeled ℓ UInt64 := do
  let mut limbs : Arr (Labeled ℓ UInt64) 8 := .replicate 8 0
  scDecode32 (&mut limbs) (&bs)
  return 1 -% scCondSubL (&mut limbs)

mp prove scLtL by
  mp_vcgen
  all_goals try dsimp only [scLtL.Pre, scLtL.Post, scDecode32.Pre, scDecode32.Post,
    scCondSubL.Pre, scCondSubL.Post] at *
  mp_case pre => exact h_scDecode32.1
  mp_case post =>
    exact scLtL_post _ _ h_scCondSubL.1 (by simpa [h_scDecode32.2] using h_scCondSubL.2.1)

-- Constant-time RFC 8032 section 5.1.5 secret scalar clamping of the lower 32 digest bytes.
public mp def clampScalarBytes (out : &mut Arr (Labeled ℓ UInt8) 32)
    (src : &Arr (Labeled ℓ UInt8) 64)
    ensures leNum out'.toList = clampScalar (src.toList.take 32) : Unit := do
  for i in 0...<32 invariant pref _ =>
      ∀ j (hj : j < 32), out'[j] = if j < pref.length then src[j] else out[j] do
    out[i] := src[i]
  out[0] := out[0] &&& 248
  out[31] := (out[31] &&& 127) ||| 64

mp prove clampScalarBytes by
  mp_vcgen
  all_goals try dsimp only [clampScalarBytes.Pre, clampScalarBytes.Post] at *
  mp_case loop_entry => grind
  mp_case obligation.loop_step =>
    exfalso; have := Range.split_usize hsplit; (try simp only [Scalar.toNat_usize] at *); omega
  mp_case loop_step =>
    have hsp := Range.split_usize hsplit
    intro j hj; rw [Vector.getElem_set]
    by_cases hji : j = pref.length
    · subst hji; rw [List.length_append, List.length_singleton]
      simp only [hsp.1, ↓reduceIte, show pref.length < pref.length + 1 by omega]
    · rw [List.length_append, List.length_singleton, hinv j hj]
      simp only [hsp.1, show ¬(pref.length = j) from fun h => hji h.symm, ↓reduceIte]
      by_cases hlt : j < pref.length
      · rw [ite_eq_left hlt, ite_eq_left (by omega : j < pref.length + 1)]
      · rw [ite_eq_right hlt, ite_eq_right (by omega : ¬(j < pref.length + 1))]
  mp_case obligation.loop_exit => exfalso; omega
  mp_case loop_exit =>
    have hlen := length_range_usize 32
    rw [hlen] at hinv
    have heq : out'.toList = src.toList.take 32 := by
      refine List.ext_getElem (by simp) fun i hi _ => ?_
      have hi32 : i < 32 := by simpa using hi
      have hg := hinv i hi32
      rw [ite_eq_left hi32] at hg
      rw [Vector.getElem_toList, List.getElem_take, Vector.getElem_toList, hg]
    rw [← heq]
    exact clampScalar_bytes_eq out'

-- Constant-time 64-bit right rotation `(x >>> n) ||| (x <<< (64 - n))`.
public mp def rotr64Ct (x : Labeled ℓ UInt64) (n : UInt64)
    requires 0 < n ∧ n < 64
    ensures result = (rotr64 (UInt64.ofNat x) (UInt64.ofNat n)).toNat : Labeled ℓ UInt64 := do
  return (x >>> n) ||| (x <<< (64 -% n))

mp prove rotr64Ct by
  mp_vcgen
  all_goals try dsimp only [rotr64Ct.Pre, rotr64Ct.Post] at *
  mp_case post => simp only [rotr64, UInt64.ofNat_toNat]
  all_goals (
    exfalso
    have h64 : (64 : UInt64).toNat = 64 := rfl
    have hle : n ≤ (64 : UInt64) := by rw [UInt64.le_iff_toNat_le, h64]; omega
    have hsub : (64 - n).toNat = 64 - n.toNat := by rw [UInt64.toNat_sub_of_le 64 n hle, h64]
    simp only [Scalar.toNat_u64] at *; omega)

-- Big-endian 64-bit load at word slot `j` in a 128-byte SHA-512 block.
public mp def beWord64At (blk : &Arr (Labeled ℓ UInt8) 128) (j : usize)
    requires j < 16
    ensures result = (beWord64 blk.toList (j * 8)).toNat : Labeled ℓ UInt64 := do
  let base := j * 8
  let mut w : Labeled ℓ UInt64 := 0
  for k in 0...<8 invariant pref _ =>
      w' = (List.range pref.length).foldl (fun (acc : UInt64) idx =>
        (acc <<< 8) ||| (blk.toList.getD (j * 8 + idx) 0).toUInt64) 0 do
    w := (w <<< 8) ||| blk[base + k].toUInt64
  return w

mp prove beWord64At by
  mp_vcgen
  all_goals try dsimp only [beWord64At.Pre, beWord64At.Post] at *
  mp_case loop_entry => rfl
  mp_case obligation.loop_step =>
    exfalso; have := Range.split_usize hsplit
    have _ : (8 : UInt64).toNat = 8 := rfl
    simp only [Scalar.toNat_usize, Scalar.toNat_u64, Scalar.bound_usize, sizeMax] at *
    first | contradiction | omega
  mp_case loop_step =>
    have hsp := Range.split_usize hsplit
    have hlt128 : j * 8 + k < 128 := by omega
    rw [List.length_append, List.length_singleton, List.range_succ, List.foldl_append,
      List.foldl_cons, List.foldl_nil, hinv, ← hsp.1]
    have hget : blk.toList.getD (j * 8 + k) 0 = blk[j * 8 + k] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega),
        Option.getD_some, Vector.getElem_toList]
    rw [hget]
  mp_case loop_exit =>
    rw [length_range_usize 8] at hinv
    rw [hinv]; rfl
  mp_case obligation =>
    exfalso; simp only [Scalar.toNat_usize, Scalar.bound_usize, sizeMax] at *; omega

-- Single constant-time SHA-512 round updating working state `st` and schedule `w`.
public mp def sha512RoundCt (st : &mut Arr (Labeled ℓ UInt64) 8)
    (w : &mut Arr (Labeled ℓ UInt64) 16) (ktab : &Arr UInt64 80) (t : usize)
    requires t < 80 ∧ ktab = sha512K
    ensures (st', w') = sha512Round t st w : Unit := do
  if 16 ≤ t then
    let w15 := w[(t + 1) % 16]
    let w2 := w[(t + 14) % 16]
    let s0 := rotr64Ct w15 1 ^^^ rotr64Ct w15 8 ^^^ (w15 >>> 7)
    let s1 := rotr64Ct w2 19 ^^^ rotr64Ct w2 61 ^^^ (w2 >>> 6)
    let idx := t % 16
    w[idx] := w[idx] +% s0 +% w[(t + 9) % 16] +% s1
  let a := st[0]; let b := st[1]; let c := st[2]; let d := st[3]
  let e := st[4]; let f := st[5]; let g := st[6]; let h := st[7]
  let s1 := rotr64Ct e 14 ^^^ rotr64Ct e 18 ^^^ rotr64Ct e 41
  let ch := (e &&& f) ^^^ (~~~e &&& g)
  let t1 := h +% s1 +% ch +% ktab[t] +% w[t % 16]
  let s0 := rotr64Ct a 28 ^^^ rotr64Ct a 34 ^^^ rotr64Ct a 39
  let maj := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
  let t2 := s0 +% maj
  st := #v[t1 +% t2, a, b, c, d +% t1, e, f, g]

mp prove sha512RoundCt by
  mp_vcgen [rotr64Ct.spec]
  all_goals try dsimp only [sha512RoundCt.Pre, sha512RoundCt.Post,
    rotr64Ct.Pre, rotr64Ct.Post] at *
  mp_case pre => exact ⟨by decide, by decide⟩
  mp_case post.then =>
    have ht80 : t < 80 := h_pre.1
    try simp only [decide_eq_true_eq] at *
    have _hnot : ¬ (t < 16) := by omega
    have hk_eq : ktab[t] = sha512K.getD t 0 := by simp [h_pre.2, Vector.getD, ht80]
    try simp only [UInt64.toNat_inj, UInt64.ofNat_toNat] at *
    simp only [sha512Round, ite_eq_right (fun h => _hnot h), hk_eq,
      h_rotr64Ct, h_rotr64Ct_2, h_rotr64Ct_3, h_rotr64Ct_4, h_rotr64Ct_5, h_rotr64Ct_6,
      h_rotr64Ct_7, h_rotr64Ct_8, h_rotr64Ct_9, h_rotr64Ct_10]
    try rfl
  mp_case post.else =>
    have ht80 : t < 80 := h_pre.1
    try simp only [decide_eq_true_eq] at *
    have hlt16 : t < 16 := by omega
    have hk_eq : ktab[t] = sha512K.getD t 0 := by simp [h_pre.2, Vector.getD, ht80]
    try simp only [UInt64.toNat_inj, UInt64.ofNat_toNat] at *
    simp only [sha512Round, ite_eq_left hlt16, hk_eq,
      h_rotr64Ct, h_rotr64Ct_2, h_rotr64Ct_3, h_rotr64Ct_4, h_rotr64Ct_5, h_rotr64Ct_6]
    try rfl
  all_goals (
    exfalso
    have _ : (14 : Nat) < sizeMax := by decide
    have _ : ∀ x : Nat, x % 16 < 16 := fun x => Nat.mod_lt _ (by decide)
    try simp only [Scalar.toNat, Scalar.bound, id_eq, sizeMax, decide_eq_true_eq] at *
    first | contradiction | omega)

-- Constant-time SHA-512 single-block compression of `blk` into `hv`.
public mp def sha512Compress (hv : &mut Arr (Labeled ℓ UInt64) 8)
    (blk : &Arr (Labeled ℓ UInt8) 128) (ktab : &Arr UInt64 80)
    requires ktab = sha512K
    ensures hv' = sha512OneBlock blk hv : Unit := do
  let mut w : Arr (Labeled ℓ UInt64) 16 := .replicate 16 0
  for j in 0...<16 invariant pref _ =>
      ∀ k (hk : k < 16), k < pref.length → w'[k] = beWord64 blk.toList (k * 8) do
    w[j] := beWord64At (&blk) j
  let mut st : Arr (Labeled ℓ UInt64) 8 := #v[hv[0], hv[1], hv[2], hv[3], hv[4], hv[5], hv[6], hv[7]]
  for t in 0...<80 invariant pref _ =>
      sha512Rounds (80 - pref.length) st' w' =
        sha512Rounds 80 hv (Vector.ofFn fun k => beWord64 blk.toList (k.1 * 8)) do
    sha512RoundCt (&mut st) (&mut w) (&ktab) t
  for i in 0...<8 invariant pref _ =>
      ∀ k (hk : k < 8), hv'[k] = if k < pref.length then hv[k] +% st[k] else hv[k] do
    hv[i] := hv[i] +% st[i]

mp prove sha512Compress by
  mp_vcgen [beWord64At.spec, sha512RoundCt.spec]
  all_goals try dsimp only [sha512Compress.Pre, sha512Compress.Post,
    beWord64At.Pre, beWord64At.Post, sha512RoundCt.Pre, sha512RoundCt.Post] at *
  mp_case loop_entry.j =>
    exfalso; have : ([] : List Nat).length = 0 := rfl; omega
  mp_case pre.Millipede.Lib.Crypto.Ed25519.beWord64At =>
    have := Range.split_usize hsplit
    have _ : (16 : Nat) < 2 ^ 32 := by decide
    omega
  mp_case obligation.loop_step.j =>
    exfalso; have := Range.split_usize hsplit
    try simp only [Scalar.toNat_usize, Scalar.bound_usize, sizeMax] at *
    omega
  mp_case obligation.loop_exit.j =>
    exfalso; omega
  mp_case loop_step.j =>
    have hsp := Range.split_usize hsplit
    intro k hk hlt
    rw [List.length_append, List.length_singleton, ← hsp.1] at hlt
    rw [Vector.getElem_set]
    by_cases hkj : k = j
    · subst hkj; rw [ite_eq_left rfl]
      exact UInt64.toNat_inj.mp h_beWord64At
    · rw [ite_eq_right (fun h => hkj h.symm)]
      exact hinv k hk (by rw [← hsp.1]; omega)
  mp_case loop_entry.t =>
    have hlen := length_range_usize 16
    rw [hlen] at hinv
    rw [List.length_nil, Nat.sub_zero]
    exact congr
      (congrArg (sha512Rounds 80)
        (Vector.ext fun k hk => by
          rcases k with _ | _ | _ | _ | _ | _ | _ | _ | k <;> first | rfl | omega))
      (Vector.ext fun k hk => by
        rw [Vector.getElem_ofFn]
        exact hinv k hk hk)
  mp_case pre.Millipede.Lib.Crypto.Ed25519.sha512RoundCt =>
    have := Range.split_usize hsplit
    have _ : (80 : Nat) < 2 ^ 32 := by decide
    exact ⟨by omega, h_pre, by omega⟩
  mp_case loop_step.t =>
    have hsp := Range.split_usize hsplit
    have ht80 : t < 80 := by omega
    have ha := fst_eq_of_pair_eq h_sha512RoundCt
    have hb := snd_eq_of_pair_eq h_sha512RoundCt
    rw [List.length_append, List.length_singleton, ← hsp.1, ha, hb]
    rw [← hsp.1] at hinv
    rw [sha512Rounds_step t ht80] at hinv
    exact hinv
  mp_case loop_entry.i =>
    rw [List.length_nil, ite_eq_right (Nat.not_lt_zero _)]
  mp_case obligation.loop_step.i =>
    exfalso; have := Range.split_usize hsplit
    try simp only [Scalar.toNat_usize, Scalar.bound_usize, sizeMax] at *
    omega
  mp_case loop_step.i =>
    have hsp := Range.split_usize hsplit
    intro k hk
    rw [List.length_append, List.length_singleton, ← hsp.1, Vector.getElem_set]
    by_cases hki : k = i
    · subst k; rw [ite_eq_left rfl, ite_eq_left (by omega : i < i + 1)]
      have hg := hinv i hk
      rw [ite_eq_right (by rw [← hsp.1]; exact Nat.lt_irrefl _)] at hg
      rw [hg]
    · rw [ite_eq_right (fun h => hki h.symm), hinv k hk]
      by_cases hlt : k < pref.length
      · rw [ite_eq_left hlt, ite_eq_left (by rw [hsp.1]; omega)]
      · rw [ite_eq_right hlt, ite_eq_right (by rw [hsp.1]; omega)]
  mp_case loop_exit.i =>
    simp only [length_range_usize, Nat.sub_self, sha512Rounds_zero] at *
    dsimp only [sha512OneBlock]
    ext k hk
    have hkv := hinv k hk
    rw [ite_eq_left hk] at hkv
    rw [hkv, Vector.getElem_ofFn]
    refine congrArg (fun x : Arr UInt64 8 => hv[k] + x[k]) ?_
    assumption

-- Streaming SHA-512 single-byte update.
public mp def sha512FeedByte (hv : &mut Arr (Labeled ℓ UInt64) 8)
    (blk : &mut Arr (Labeled ℓ UInt8) 128) (pos : &mut usize)
    (ktab : &Arr UInt64 80) (b : Labeled ℓ UInt8)
    requires pos < 128 ∧ ktab = sha512K
    ensures pos' < 128 ∧ (hv', blk', pos') = sha512Step (hv, blk, pos) (UInt8.ofNat b) : Unit := do
  blk[pos] := b
  pos := pos + 1
  if pos == 128 then
    sha512Compress (&mut hv) (&blk) (&ktab)
    pos := 0

mp prove sha512FeedByte by
  mp_vcgen [sha512Compress.spec]
  all_goals try dsimp only [sha512FeedByte.Pre, sha512FeedByte.Post,
    sha512Compress.Pre, sha512Compress.Post] at *
  mp_case pre.Millipede.Lib.Crypto.Ed25519.sha512Compress.then => exact h_pre.2
  mp_case post.then =>
    dsimp only [sha512Step]; rw [dite_eq_left h_pre.1]
    simp only [beq_iff_eq] at h_then
    rw [ite_eq_left (by simp [h_then])]
    simp only [UInt8.ofNat_toNat] at *; exact ⟨by decide, by rw [h_sha512Compress]⟩
  mp_case post.else =>
    dsimp only [sha512Step]; rw [dite_eq_left h_pre.1]
    simp only [beq_iff_eq] at h_else
    rw [ite_eq_right (by simp only [beq_iff_eq]; omega)]
    simp only [UInt8.ofNat_toNat] at *
    refine ⟨by omega, ?_⟩
    first | trivial | rfl
  mp_case obligation =>
    exfalso
    have _ : (128 : Nat) < sizeMax := by decide
    first
    | omega
    | (simp only [Scalar.toNat, Scalar.bound, id_eq, sizeMax] at *; omega)

-- Streaming SHA-512 update over a slice of bytes.
public mp def sha512FeedSlice (hv : &mut Arr (Labeled ℓ UInt64) 8)
    (blk : &mut Arr (Labeled ℓ UInt8) 128) (pos : &mut usize)
    (ktab : &Arr UInt64 80) (s : &[Labeled ℓ UInt8])
    requires pos < 128 ∧ ktab = sha512K
    ensures pos' < 128 ∧ (hv', blk', pos') = s.toList.foldl sha512Step (hv, blk, pos) : Unit := do
  for b in s invariant pref _ =>
      pos' < 128 ∧ (hv', blk', pos') = (s.toList.take pref.length).foldl sha512Step (hv, blk, pos) do
    sha512FeedByte (&mut hv) (&mut blk) (&mut pos) (&ktab) b

mp prove sha512FeedSlice by
  mp_vcgen [sha512FeedByte.spec]
  all_goals try dsimp only [sha512FeedSlice.Pre, sha512FeedSlice.Post,
    sha512FeedByte.Pre, sha512FeedByte.Post] at *
  mp_case loop_limit.b =>
    have := s.bounded
    have _ : sizeMax = 4294967295 := rfl
    simp only [Scalar.toNat, id_eq] at *
    omega
  mp_case loop_entry => exact ⟨h_pre.1, rfl⟩
  mp_case pre => exact ⟨hinv.1, h_pre.2⟩
  mp_case obligation.loop_step.b =>
    exfalso; have := Range.split_usize hsplit; omega
  mp_case loop_step =>
    have hsp := Range.split_usize hsplit
    refine ⟨h_sha512FeedByte.1, ?_⟩
    rw [List.length_append, List.length_singleton, List.take_succ_eq_append_getElem (by omega),
      List.foldl_append, List.foldl_cons, List.foldl_nil, ← hinv.2, h_sha512FeedByte.2]
    simp only [UInt8.ofNat_toNat, Nat.zero_add, ← hsp.1]
    rfl
  mp_case loop_exit =>
    rw [length_range_usize s.toList.length, List.take_of_length_le (Nat.le_refl _)] at hinv
    exact hinv

-- Streaming SHA-512 update feeding `n` zero padding bytes (`n ≤ 136`).
public mp def sha512FeedZeros (hv : &mut Arr (Labeled ℓ UInt64) 8)
    (blk : &mut Arr (Labeled ℓ UInt8) 128) (pos : &mut usize)
    (ktab : &Arr UInt64 80) (n : usize)
    requires pos < 128 ∧ ktab = sha512K ∧ n ≤ 136
    ensures pos' < 128 ∧ (hv', blk', pos') = (List.replicate n 0).foldl sha512Step (hv, blk, pos) : Unit := do
  for _ in 0...<min n 136 invariant pref _ =>
      pos' < 128 ∧ (hv', blk', pos') =
        (List.replicate (min pref.length n) 0).foldl sha512Step (hv, blk, pos) do
    sha512FeedByte (&mut hv) (&mut blk) (&mut pos) (&ktab) 0

mp prove sha512FeedZeros by
  mp_vcgen [sha512FeedByte.spec]
  all_goals try dsimp only [sha512FeedZeros.Pre, sha512FeedZeros.Post,
    sha512FeedByte.Pre, sha512FeedByte.Post] at *
  mp_case loop_entry => exact ⟨h_pre.1, rfl⟩
  mp_case pre => exact ⟨hinv.1, h_pre.2.1⟩
  mp_case loop_step.then =>
    have hle : n ≤ cur := decide_eq_true_eq.mp h_then
    rw [min_range_of_le hsplit hle]
    exact hinv
  mp_case loop_step.else =>
    have hsp := Range.split_usize hsplit
    simp only [decide_eq_true_eq] at h_else
    refine ⟨h_sha512FeedByte.1, ?_⟩
    have hmin1 : min pref.length n = pref.length := Nat.min_eq_left (by omega)
    have hmin2 : min (pref.length + 1) n = pref.length + 1 := Nat.min_eq_left (by omega)
    rw [List.length_append, List.length_singleton, hmin2, List.replicate_succ', List.foldl_append,
      List.foldl_cons, List.foldl_nil, ← hmin1, ← hinv.2, h_sha512FeedByte.2]
    rfl
  mp_case loop_exit =>
    rw [length_range_usize 136, Nat.min_eq_right h_pre.2.2.1] at hinv
    exact hinv

-- Streaming SHA-512 update feeding one big-endian 64-bit length word.
public mp def sha512FeedBe64 (hv : &mut Arr (Labeled ℓ UInt64) 8)
    (blk : &mut Arr (Labeled ℓ UInt8) 128) (pos : &mut usize)
    (ktab : &Arr UInt64 80) (w : Labeled ℓ UInt64)
    requires pos < 128 ∧ ktab = sha512K
    ensures pos' < 128 ∧ (hv', blk', pos') =
      ((List.range 8).map fun k => ((UInt64.ofNat w >>> UInt64.ofNat ((7 - k) * 8)) &&& 255).toUInt8).foldl
        sha512Step (hv, blk, pos) : Unit := do
  for k in 0...<8 invariant pref _ =>
      pos' < 128 ∧ (hv', blk', pos') =
        ((List.range pref.length).map fun i => ((w >>> UInt64.ofNat ((7 - i) * 8)) &&& 255).toUInt8).foldl
          sha512Step (hv, blk, pos) do
    let sh : UInt64 := (7 -% k.toUInt64) *% 8
    sha512FeedByte (&mut hv) (&mut blk) (&mut pos) (&ktab) ((w >>> sh) &&& 255).toUInt8

mp prove sha512FeedBe64 by
  mp_vcgen [sha512FeedByte.spec]
  all_goals try dsimp only [sha512FeedBe64.Pre, sha512FeedBe64.Post,
    sha512FeedByte.Pre, sha512FeedByte.Post] at *
  mp_case loop_entry => exact ⟨h_pre.1, rfl⟩
  mp_case obligation.loop_step =>
    exfalso; have := Range.split_usize hsplit
    have _ : (256 : Nat) ≤ sizeMax := by decide
    have h256 := u64_and_255_lt (w >>> ((7 - UInt64.ofNat k) * 8))
    have hsh : ((7 - UInt64.ofNat k) * 8).toNat = (7 - k) * 8 := by
      rcases k with _ | _ | _ | _ | _ | _ | _ | _ | k <;> first | rfl | omega
    simp only [Scalar.toNat, sizeMax] at *
    omega
  mp_case pre => exact ⟨hinv.1, h_pre.2⟩
  mp_case loop_step =>
    have hsp := Range.split_usize hsplit
    refine ⟨h_sha512FeedByte.1, ?_⟩
    rw [List.length_append, List.length_singleton, List.range_succ, List.map_append,
      List.foldl_append, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil,
      ← hinv.2, h_sha512FeedByte.2, ← hsp.1]
    simp only [UInt8.ofNat_toNat]
    have hsh : ((7 : UInt64) - UInt64.ofNat k) * 8 = UInt64.ofNat ((7 - k) * 8) := by
      have hk8 : k < 8 := by omega
      rcases k with _ | _ | _ | _ | _ | _ | _ | _ | k <;> first | decide | omega
    rw [hsh]
  mp_case loop_exit =>
    rw [length_range_usize 8] at hinv
    simpa only [UInt64.ofNat_toNat] using hinv

-- Unpack eight 64-bit SHA-512 state words into 64 big-endian digest bytes.
public mp def sha512Unpack (out : &mut Arr (Labeled ℓ UInt8) 64)
    (hv : &Arr (Labeled ℓ UInt64) 8)
    ensures out'.toList = hv.toList.flatMap fun w =>
      (List.range 8).map fun k => ((w >>> UInt64.ofNat ((7 - k) * 8)) &&& 255).toUInt8 : Unit := do
  for idx in 0...<64 invariant pref _ =>
      ∀ j (hj : j < 64), j < pref.length →
        out'[j] = ((hv[j / 8] >>> UInt64.ofNat ((7 - j % 8) * 8)) &&& 255).toUInt8 do
    let sh : UInt64 := (7 -% (idx % 8).toUInt64) *% 8
    out[idx] := ((hv[idx / 8] >>> sh) &&& 255).toUInt8

mp prove sha512Unpack by
  mp_vcgen
  all_goals try dsimp only [sha512Unpack.Pre, sha512Unpack.Post] at *
  mp_case loop_entry =>
    exfalso; have : ([] : List Nat).length = 0 := rfl; omega
  mp_case obligation.loop_step =>
    exfalso; have := Range.split_usize hsplit
    have _ : (256 : Nat) ≤ sizeMax := by decide
    have h256 := u64_and_255_lt (hv[idx / 8] >>> ((7 - UInt64.ofNat (idx % 8)) * 8))
    have hsh : ((7 - UInt64.ofNat (idx % 8)) * 8).toNat = (7 - idx % 8) * 8 := by
      rcases hmod : idx % 8 with _ | _ | _ | _ | _ | _ | _ | _ | m <;>
        first | rfl | (exfalso; have := Nat.mod_lt idx (by decide : 0 < 8); omega)
    try simp only [Scalar.toNat_usize, Scalar.toNat_u64] at *
    omega
  mp_case loop_step =>
    have hsp := Range.split_usize hsplit
    intro j hj hlt
    rw [List.length_append, List.length_singleton, ← hsp.1] at hlt
    rw [Vector.getElem_set]
    by_cases hji : j = idx
    · subst hji; rw [ite_eq_left rfl]
      have hsh : ((7 : UInt64) - UInt64.ofNat (j % 8)) * 8 = UInt64.ofNat ((7 - j % 8) * 8) := by
        rcases hmod : j % 8 with _ | _ | _ | _ | _ | _ | _ | _ | m <;>
          first | decide | (exfalso; have := Nat.mod_lt j (by decide : 0 < 8); omega)
      rw [hsh]
    · rw [ite_eq_right (fun h => hji h.symm)]; exact hinv j hj (by rw [← hsp.1]; omega)
  mp_case loop_exit =>
    rw [length_range_usize 64] at hinv
    have hlen64 : (hv.toList.flatMap fun w =>
        (List.range 8).map fun k => ((w >>> UInt64.ofNat ((7 - k) * 8)) &&& 255).toUInt8).length = 64 := by
      rw [flatMap_eight_length]; simp
    refine List.ext_getElem (by simpa [Vector.length_toList] using hlen64.symm) fun j hj _ => ?_
    have hj64 : j < 64 := by simpa using hj
    rw [Vector.getElem_toList, hinv j hj64 hj64, flatMap_eight_getElem hv.toList _ j (by simp [hj64])]
    simp

-- Constant-time SHA-512 hash over three concatenated slices `p0 ++ p1 ++ msg`.
public mp def sha512Hash3 (out : &mut Arr (Labeled ℓ UInt8) 64)
    (p0 p1 msg : &[Labeled ℓ UInt8])
    requires p0.len + p1.len + msg.len ≤ 2 ^ 30
    ensures out'.toList = sha512Spec (p0.toList ++ p1.toList ++ msg.toList) : Unit := do
  let ktab := sha512K.make ()
  let mut hv : Arr (Labeled ℓ UInt64) 8 := #v[
    0x6a09e667f3bcc908, 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1,
    0x510e527fade682d1, 0x9b05688c2b3e6c1f, 0x1f83d9abfb41bd6b, 0x5be0cd19137e2179]
  let mut blk : Arr (Labeled ℓ UInt8) 128 := .replicate 128 0
  let mut pos : usize := 0
  sha512FeedSlice (&mut hv) (&mut blk) (&mut pos) (&ktab) p0
  sha512FeedSlice (&mut hv) (&mut blk) (&mut pos) (&ktab) p1
  sha512FeedSlice (&mut hv) (&mut blk) (&mut pos) (&ktab) msg
  sha512FeedByte (&mut hv) (&mut blk) (&mut pos) (&ktab) 0x80
  let total := p0.len + p1.len + msg.len
  let zeros := (240 - (total + 1) % 128) % 128
  sha512FeedZeros (&mut hv) (&mut blk) (&mut pos) (&ktab) (zeros + 8)
  let bitLen : Labeled ℓ UInt64 := total.toUInt64 *% 8
  sha512FeedBe64 (&mut hv) (&mut blk) (&mut pos) (&ktab) bitLen
  sha512Unpack (&mut out) (&hv)

mp prove sha512Hash3 by
  mp_vcgen [sha512FeedSlice.spec, sha512FeedByte.spec, sha512FeedZeros.spec,
    sha512FeedBe64.spec, sha512Unpack.spec]
  all_goals try dsimp only [sha512Hash3.Pre, sha512Hash3.Post,
    sha512K.make.Pre, sha512K.make.Post,
    sha512FeedSlice.Pre, sha512FeedSlice.Post,
    sha512FeedByte.Pre, sha512FeedByte.Post,
    sha512FeedZeros.Pre, sha512FeedZeros.Post,
    sha512FeedBe64.Pre, sha512FeedBe64.Post,
    sha512Unpack.Pre, sha512Unpack.Post] at *
  mp_case pre.Millipede.Lib.Crypto.Ed25519.sha512FeedSlice =>
    first
    | exact ⟨by decide, h_make⟩
    | exact ⟨h_sha512FeedSlice.1, h_make⟩
    | exact ⟨h_sha512FeedSlice_2.1, h_make⟩
  mp_case pre.Millipede.Lib.Crypto.Ed25519.sha512FeedByte => exact ⟨h_sha512FeedSlice_3.1, h_make⟩
  mp_case pre.Millipede.Lib.Crypto.Ed25519.sha512FeedZeros => refine ⟨h_sha512FeedByte.1, h_make, ?_, ?_⟩ <;> omega
  mp_case pre.Millipede.Lib.Crypto.Ed25519.sha512FeedBe64 => exact ⟨h_sha512FeedZeros.1, h_make⟩
  mp_case post =>
    first
    | (refine ⟨by omega, ?_⟩
       first | exact p0.bounded | exact p1.bounded | exact msg.bounded)
    | (simp_all only [and_self, ↓reduceIte, Slice.toList_toVector]
       have hst := h_sha512FeedBe64.2
       have hfold := congrArg Prod.fst hst
       have hstep : ∀ st b, sha512Step st b = [b].foldl sha512Step st := fun _ _ => rfl
       simp only [hstep, ← List.foldl_append, List.append_assoc] at hfold
       have hlen_eq : (p0.toList ++ p1.toList ++ msg.toList).length =
           p0.toList.length + p1.toList.length + msg.toList.length := by
         simp [Nat.add_assoc]
       have h8 : UInt64.ofNat (UInt64.ofNat (p0.toList.length + p1.toList.length + msg.toList.length) * 8).toNat =
           UInt64.ofNat ((p0.toList.length + p1.toList.length + msg.toList.length) * 8) := by
         rw [UInt64.ofNat_toNat, show (8 : UInt64) = UInt64.ofNat 8 from rfl, ← UInt64.ofNat_mul]
       simp only [h8, UInt8.ofNat_toNat] at hfold
       have hpad : p0.toList ++ (p1.toList ++ (msg.toList ++ ([(128 : UInt8)] ++
           (List.replicate ((240 - (p0.toList.length + p1.toList.length + msg.toList.length + 1) % 128) % 128 + 8) 0 ++
             (List.range 8).map fun k => ((UInt64.ofNat ((p0.toList.length + p1.toList.length + msg.toList.length) * 8) >>> UInt64.ofNat ((7 - k) * 8)) &&& 255).toUInt8)))) =
           sha512Pad (p0.toList ++ p1.toList ++ msg.toList) := by
         dsimp only [sha512Pad]
         rw [hlen_eq]
         simp only [List.append_assoc]
       rw [hpad] at hfold
       have hiv : #v[0x6a09e667f3bcc908, 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b,
           0xa54ff53a5f1d36f1, 0x510e527fade682d1, 0x9b05688c2b3e6c1f,
           0x1f83d9abfb41bd6b, 0x5be0cd19137e2179] = sha512IV := rfl
       rw [hiv, sha512BufInv_pad] at hfold
       rw [hfold]; try rfl)
  mp_case obligation =>
    exfalso
    have _ : (2 ^ 30 : Nat) < sizeMax := by decide
    have _ : (240 : Nat) ≤ sizeMax := by decide
    first
    | omega
    | (dsimp only [Slice.len] at *; omega)
    | (simp only [Slice.len, Scalar.toNat, Scalar.bound, id_eq, sizeMax] at *; omega)

-- Derive the 32-byte RFC 8032 Ed25519 public key `pk` from the 32-byte secret seed `sk`.
public mp def edDerivePk (pk : &mut Arr (Labeled ℓ UInt8) 32) (sk : &Arr (Labeled ℓ UInt8) 32)
    ensures some pk'.toList = edDerivePkSpec sk.toList : Unit := do
  let z : Arr (Labeled ℓ UInt8) 1 := #v[0]
  let mut h : Arr (Labeled ℓ UInt8) 64 := .replicate 64 0
  sha512Hash3 (&mut h) (&z[0...<0]) (&z[0...<0]) (&sk[0...<32])
  let mut s : Arr (Labeled ℓ UInt8) 32 := .replicate 32 0
  clampScalarBytes (&mut s) (&h)
  let zeroPt : Labeled ℓ ExtPt := ⟨⟨0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩⟩
  let mut base := zeroPt
  edBaseCt (&mut base)
  let mut ptA := zeroPt
  edScalarMul (&mut ptA) (&s) (&base)
  edEncodeCt (&mut pk) (&ptA)

mp prove edDerivePk by
  mp_vcgen
  all_goals try dsimp only [edDerivePk.Pre, edDerivePk.Post,
    sha512Hash3.Pre, sha512Hash3.Post, clampScalarBytes.Pre, clampScalarBytes.Post,
    edBaseCt.Pre, edBaseCt.Post, edScalarMul.Pre, edScalarMul.Post,
    edEncodeCt.Pre, edEncodeCt.Post, Slice.len] at *
  mp_case pre =>
    first
    | exact h_edBaseCt.1
    | exact h_edScalarMul.1
    | (simp_all only [show (0 - 0 = 1) = False from by decide, and_false, and_self,
         ↓reduceIte, Nat.sub_zero, List.take_zero, List.length_nil, Vector.length_toList]
       omega)
  mp_case post =>
    first
    | exact ⟨by decide, by simp [sizeMax]⟩
    | (simp_all only [show (0 - 0 = 1) = False from by decide, and_false, and_self,
         ↓reduceIte, Nat.sub_zero, List.take_zero, List.nil_append]
       rw [edEncode_ptMod h_edScalarMul.2]
       dsimp only [edDerivePkSpec]
       rw [ite_eq_right (by simp [Vector.length_toList])])
  mp_case obligation =>
    exfalso
    have _ : (1 : Nat) ≤ sizeMax := by decide
    have _ : (32 : Nat) ≤ sizeMax := by decide
    simp only [sizeMax] at *
    omega

-- Sign `msg` using the 32-byte secret key `sk`, writing the 64-byte RFC 8032 signature into `sig`.
public mp def edSign (sig : &mut Arr (Labeled ℓ UInt8) 64)
    (sk : &Arr (Labeled ℓ UInt8) 32) (msg : &[Labeled ℓ UInt8])
    requires msg.len ≤ 2 ^ 30 - 64
    ensures some sig'.toList = edSignSpec sk.toList msg.toList : Unit := do
  let z : Arr (Labeled ℓ UInt8) 1 := #v[0]
  let zeroPt : Labeled ℓ ExtPt := ⟨⟨0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩⟩
  let mut h : Arr (Labeled ℓ UInt8) 64 := .replicate 64 0
  sha512Hash3 (&mut h) (&z[0...<0]) (&z[0...<0]) (&sk[0...<32])
  let mut sBytes : Arr (Labeled ℓ UInt8) 32 := .replicate 32 0
  clampScalarBytes (&mut sBytes) (&h)
  let mut base := zeroPt
  edBaseCt (&mut base)
  let mut ptA := zeroPt
  edScalarMul (&mut ptA) (&sBytes) (&base)
  let mut pk : Arr (Labeled ℓ UInt8) 32 := .replicate 32 0
  edEncodeCt (&mut pk) (&ptA)
  let mut hMsg : Arr (Labeled ℓ UInt8) 64 := .replicate 64 0
  sha512Hash3 (&mut hMsg) (&z[0...<0]) (&h[32...<64]) msg
  let mut rLimbs : Arr (Labeled ℓ UInt64) 8 := .replicate 8 0
  scReduce64 (&mut rLimbs) (&hMsg)
  let mut rScal : Arr (Labeled ℓ UInt8) 32 := .replicate 32 0
  scEncode32 (&mut rScal) (&rLimbs)
  let mut ptR := zeroPt
  edScalarMul (&mut ptR) (&rScal) (&base)
  let mut rBytes : Arr (Labeled ℓ UInt8) 32 := .replicate 32 0
  edEncodeCt (&mut rBytes) (&ptR)
  let mut hK : Arr (Labeled ℓ UInt8) 64 := .replicate 64 0
  sha512Hash3 (&mut hK) (&rBytes[0...<32]) (&pk[0...<32]) msg
  let mut kLimbs : Arr (Labeled ℓ UInt64) 8 := .replicate 8 0
  scReduce64 (&mut kLimbs) (&hK)
  let mut ks : Arr (Labeled ℓ UInt64) 8 := .replicate 8 0
  scMulModL (&mut ks) (&kLimbs) (&sBytes)
  scAddModL (&mut rLimbs) (&ks)
  let mut sigS : Arr (Labeled ℓ UInt8) 32 := .replicate 32 0
  scEncode32 (&mut sigS) (&rLimbs)
  for i in 0...<32 invariant pref _ =>
      ∀ j (hj : j < 32), j < pref.length → sig'[j] = rBytes[j] ∧ sig'[32 + j] = sigS[j] do
    sig[i] := rBytes[i]
    sig[32 + i] := sigS[i]

mp prove edSign by
  mp_vcgen
  all_goals try dsimp only [edSign.Pre, edSign.Post,
    sha512Hash3.Pre, sha512Hash3.Post, clampScalarBytes.Pre, clampScalarBytes.Post,
    edBaseCt.Pre, edBaseCt.Post, edScalarMul.Pre, edScalarMul.Post,
    edEncodeCt.Pre, edEncodeCt.Post, scReduce64.Pre, scReduce64.Post,
    scEncode32.Pre, scEncode32.Post, scMulModL.Pre, scMulModL.Post,
    scAddModL.Pre, scAddModL.Post, Slice.len] at *
  mp_case loop_entry =>
    exfalso; have : ([] : List Nat).length = 0 := rfl; omega
  mp_case loop_step =>
    have hsp := Range.split_usize hsplit
    intro j hj hlt
    rw [List.length_append, List.length_singleton, ← hsp.1] at hlt
    simp only [Vector.getElem_set]
    by_cases hji : j = i
    · subst j
      refine ⟨?_, ?_⟩
      · rw [ite_eq_right (by omega), ite_eq_left rfl]
      · rw [ite_eq_left rfl]
    · refine ⟨?_, ?_⟩
      · rw [ite_eq_right (by omega), ite_eq_right (fun h => hji h.symm)]
        exact (hinv j hj (by rw [← hsp.1]; omega)).1
      · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        exact (hinv j hj (by rw [← hsp.1]; omega)).2
  mp_case loop_exit =>
    rw [length_range_usize 32] at hinv
    simp_all only [show (0 = 1) = False from by decide,
      show (32 = 0 ∧ 64 - 32 = 64) = False from by decide,
      and_false, and_self, ↓reduceIte, Nat.sub_zero, List.take_zero, List.nil_append,
      Slice.toList_toVector]
    have hdrop : List.take (64 - 32) (List.drop 32 (sha512Spec sk.toList)) =
        List.drop 32 (sha512Spec sk.toList) := by
      rw [List.take_of_length_le]; rw [List.length_drop, ← h_sha512Hash3]; simp
    have hs2 := vec64_eq_append fun j hj => hinv j hj trivial
    rw [hs2, h_edEncodeCt_2, h_scEncode32_2.1, edEncode_ptMod h_edScalarMul_2.2,
      ← h_scEncode32.1, h_scEncode32.2, edEncode_ptMod h_edScalarMul.2]
    dsimp only [edSignSpec, orderL]
    rw [ite_eq_right (by simp [Vector.length_toList]), hdrop, add_mod_mul_mod]
    done
  mp_case pre =>
    first
    | exact h_edBaseCt.1
    | exact h_edScalarMul.1
    | exact ⟨h_scReduce64.1, h_scReduce64.2.1⟩
    | exact h_scEncode32.1
    | exact h_edScalarMul_2.1
    | exact ⟨h_scReduce64_2.1, h_scReduce64_2.2.1⟩
    | exact ⟨h_scReduce64.1, h_scMulModL.1, h_scReduce64.2.1, h_scMulModL.2.1⟩
    | (simp_all only [show (0 - 0 = 1) = False from by decide,
         show (32 = 0 ∧ 64 - 32 = 64) = False from by decide,
         and_false, and_self, ↓reduceIte, Nat.sub_zero, List.take_zero, List.length_nil,
         Vector.length_toList, List.length_take, List.length_drop, Slice.toList_toVector]
       first
       | done
       | (try rw [← h_edEncodeCt_2]
          try rw [← h_edEncodeCt]
          try simp only [Vector.length_toList]
          have _h32 : 32 ≤ sizeMax := (by decide)
          omega))
  mp_case post =>
    first
    | omega
    | (rw [sizeMax_eq]; omega)
    | refine ⟨by omega, msg.bounded⟩
  mp_case obligation =>
    exfalso
    try have _ := Range.split_usize hsplit
    have _ : (1 : Nat) ≤ sizeMax := by decide
    have _ : (64 : Nat) ≤ sizeMax := by decide
    first
    | omega
    | (simp only [Scalar.toNat, Scalar.bound, id_eq, sizeMax] at *; omega)

-- Constant-time cofactored RFC 8032 Ed25519 signature verification; returns `1` iff valid.
public mp def edVerify (pk : &Arr (Labeled ℓ UInt8) 32) (msg : &[Labeled ℓ UInt8])
    (sig : &Arr (Labeled ℓ UInt8) 64)
    requires msg.len ≤ 2 ^ 30 - 64
    ensures (result = 0 ∨ result = 1) ∧
      (result = 1 ↔ edVerifySpec pk.toList msg.toList sig.toList = true) : Labeled ℓ UInt64 := do
  let mut rBytes : Arr (Labeled ℓ UInt8) 32 := .replicate 32 0
  let mut sBytes : Arr (Labeled ℓ UInt8) 32 := .replicate 32 0
  for i in 0...<32 invariant pref _ =>
      ∀ j (hj : j < 32), j < pref.length → rBytes'[j] = sig[j] ∧ sBytes'[j] = sig[32 + j] do
    rBytes[i] := sig[i]
    sBytes[i] := sig[32 + i]
  let zeroPt : Labeled ℓ ExtPt := ⟨⟨0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩⟩
  let mut neut := zeroPt
  edNeutralCt (&mut neut)
  let mut ptA := zeroPt
  let okPk := edDecodeCt (&mut ptA) (&pk)
  ptCmov (&mut ptA) (&neut) (1 -% okPk)
  let mut ptR := zeroPt
  let okR := edDecodeCt (&mut ptR) (&rBytes)
  ptCmov (&mut ptR) (&neut) (1 -% okR)
  let okS := scLtL (&sBytes)
  let mut h : Arr (Labeled ℓ UInt8) 64 := .replicate 64 0
  sha512Hash3 (&mut h) (&rBytes[0...<32]) (&pk[0...<32]) msg
  let mut kLimbs : Arr (Labeled ℓ UInt64) 8 := .replicate 8 0
  scReduce64 (&mut kLimbs) (&h)
  let mut kScal : Arr (Labeled ℓ UInt8) 32 := .replicate 32 0
  scEncode32 (&mut kScal) (&kLimbs)
  let mut base := zeroPt
  edBaseCt (&mut base)
  let mut lhs := zeroPt
  edScalarMul (&mut lhs) (&sBytes) (&base)
  let mut kA := zeroPt
  edScalarMul (&mut kA) (&kScal) (&ptA)
  let mut rhs := zeroPt
  edAddCt (&mut rhs) (&ptR) (&kA)
  let mut nrhs := zeroPt
  edNegCt (&mut nrhs) (&rhs)
  let mut diff := zeroPt
  edAddCt (&mut diff) (&lhs) (&nrhs)
  let mut d1 := zeroPt
  edDblCt (&mut d1) (&diff)
  let mut d2 := zeroPt
  edDblCt (&mut d2) (&d1)
  let mut d4 := zeroPt
  edDblCt (&mut d4) (&d2)
  let eqNeut := edEqCt (&d4) (&neut)
  return okPk &&& okR &&& okS &&& eqNeut

mp prove edVerify by
  mp_vcgen
  all_goals try dsimp only [edVerify.Pre, edVerify.Post,
    edNeutralCt.Pre, edNeutralCt.Post, edDecodeCt.Pre, edDecodeCt.Post,
    ptCmov.Pre, ptCmov.Post, scLtL.Pre, scLtL.Post,
    sha512Hash3.Pre, sha512Hash3.Post, scReduce64.Pre, scReduce64.Post,
    scEncode32.Pre, scEncode32.Post, edBaseCt.Pre, edBaseCt.Post,
    edScalarMul.Pre, edScalarMul.Post, edAddCt.Pre, edAddCt.Post,
    edNegCt.Pre, edNegCt.Post, edDblCt.Pre, edDblCt.Post,
    edEqCt.Pre, edEqCt.Post, Slice.len] at *
  mp_case loop_entry =>
    exfalso; have : ([] : List Nat).length = 0 := rfl; omega
  mp_case loop_step =>
    have hsp := Range.split_usize hsplit
    intro j hj hlt
    rw [List.length_append, List.length_singleton, ← hsp.1] at hlt
    simp only [Vector.getElem_set]
    by_cases hji : j = i
    · subst j
      rw [ite_eq_left rfl, ite_eq_left rfl]
      exact ⟨rfl, rfl⟩
    · rw [ite_eq_right (fun h => hji h.symm), ite_eq_right (fun h => hji h.symm)]
      exact hinv j hj (by rw [← hsp.1]; omega)
  mp_case pre =>
    first
    | exact (u64_one_sub_bit h_edDecodeCt.1).1
    | exact (u64_one_sub_bit h_edDecodeCt_2.1).1
    | exact h_scReduce64.1
    | exact h_edBaseCt.1
    | (rw [h_ptCmov]
       exact ptWeak_cmov_decode h_edDecodeCt.1 (fun h => (h_edDecodeCt.2.2 h).1) h_edNeutralCt.1)
    | (rw [h_ptCmov_2]
       exact ⟨ptWeak_cmov_decode h_edDecodeCt_2.1 (fun h => (h_edDecodeCt_2.2.2 h).1) h_edNeutralCt.1, h_edScalarMul_2.1⟩)
    | exact h_edAddCt.1
    | exact ⟨h_edScalarMul.1, h_edNegCt.1⟩
    | exact h_edAddCt_2.1
    | exact h_edDblCt.1
    | exact h_edDblCt_2.1
    | exact ⟨h_edDblCt_3.1, h_edNeutralCt.1⟩
    | (simp_all only [and_self, ↓reduceIte, Vector.length_toList]
       omega)
  mp_case loop_exit =>
    first
    | (rw [sizeMax_eq]; omega)
    | (rw [length_range_usize 32] at hinv
       simp_all only [and_self, ↓reduceIte, Slice.toList_toVector]
       have hrBytes : rBytes'.toList = sig.toList.take 32 := by
         refine List.ext_getElem (by simp) fun j hj _ => ?_
         have hj32 : j < 32 := by simpa using hj
         rw [Vector.getElem_toList, List.getElem_take, Vector.getElem_toList]
         exact (hinv j hj32 trivial).1
       have hsBytes : sBytes'.toList = sig.toList.drop 32 := by
         refine List.ext_getElem (by simp) fun j hj _ => ?_
         have hj32 : j < 32 := by simpa using hj
         rw [Vector.getElem_toList, List.getElem_drop, Vector.getElem_toList]
         exact (hinv j hj32 trivial).2
       have hand := ct_and4_bit h_edDecodeCt.1 h_edDecodeCt_2.1 h_scLtL.1 (eq01_of_ite h_edEqCt)
       refine ⟨hand.1, hand.2.trans ?_⟩
       dsimp only [edVerifySpec]
       rw [ite_eq_right (by simp [Vector.length_toList]), ← hrBytes, ← hsBytes]
       constructor
       · rintro ⟨hokA, hokR, hokS, heq⟩
         obtain ⟨decA, hdecA⟩ := Option.isSome_iff_exists.mp (h_edDecodeCt.2.1.mp hokA)
         obtain ⟨decR, hdecR⟩ := Option.isSome_iff_exists.mp (h_edDecodeCt_2.2.1.mp hokR)
         have hlt : ¬ (orderL ≤ leNum sBytes'.toList) := Nat.not_le_of_lt (h_scLtL.2.mp hokS)
         rw [hdecA, hdecR]; dsimp only
         rw [ite_eq_right hlt]
         have hptA := ptMod_cmov_decode h_ptCmov h_edDecodeCt.1 hokA ((h_edDecodeCt.2.2 hokA).2 decA hdecA)
         have hptR := ptMod_cmov_decode h_ptCmov_2 h_edDecodeCt_2.1 hokR ((h_edDecodeCt_2.2.2 hokR).2 decR hdecR)
         have hkA := ptMod_trans h_edScalarMul_2.2 (by rw [← h_scEncode32.1, h_scEncode32.2]; exact edMul_ptMod _ hptA)
         have hlhs := h_edScalarMul.2
         have hrhs := ptMod_trans h_edAddCt.2 (edAdd_ptMod hptR hkA)
         have hnrhs := ptMod_trans h_edNegCt.2 (edNeg_ptMod hrhs)
         have hdiff := ptMod_trans h_edAddCt_2.2 (edAdd_ptMod hlhs hnrhs)
         have hd4 := ptMod_trans h_edDblCt_3.2 (edDbl_ptMod
           (ptMod_trans h_edDblCt_2.2 (edDbl_ptMod (ptMod_trans h_edDblCt.2 (edDbl_ptMod hdiff)))))
         have heqBridge := edEq_ptMod hd4 (ptMod_refl edNeutral)
         exact heqBridge.symm.trans (bool_true_of_ite_eq_one h_edEqCt heq)
       · intro hv
         cases hda : edDecode pk.toList with
         | none => rw [hda] at hv; simp at hv
         | some decA =>
           cases hdr : edDecode rBytes'.toList with
           | none => rw [hda, hdr] at hv; simp at hv
           | some decR =>
             rw [hda, hdr] at hv; dsimp only at hv
             by_cases hle : orderL ≤ leNum sBytes'.toList
             · rw [ite_eq_left hle] at hv; simp at hv
             · rw [ite_eq_right hle] at hv
               have hokA : _ = 1 := h_edDecodeCt.2.1.mpr (by simp [hda])
               have hokR : _ = 1 := h_edDecodeCt_2.2.1.mpr (by simp [hdr])
               have hokS : _ = 1 := h_scLtL.2.mpr (Nat.lt_of_not_le hle)
               have hptA := ptMod_cmov_decode h_ptCmov h_edDecodeCt.1 hokA ((h_edDecodeCt.2.2 hokA).2 decA hda)
               have hptR := ptMod_cmov_decode h_ptCmov_2 h_edDecodeCt_2.1 hokR ((h_edDecodeCt_2.2.2 hokR).2 decR hdr)
               have hkA := ptMod_trans h_edScalarMul_2.2 (by rw [← h_scEncode32.1, h_scEncode32.2]; exact edMul_ptMod _ hptA)
               have hlhs := h_edScalarMul.2
               have hrhs := ptMod_trans h_edAddCt.2 (edAdd_ptMod hptR hkA)
               have hnrhs := ptMod_trans h_edNegCt.2 (edNeg_ptMod hrhs)
               have hdiff := ptMod_trans h_edAddCt_2.2 (edAdd_ptMod hlhs hnrhs)
               have hd4 := ptMod_trans h_edDblCt_3.2 (edDbl_ptMod
                 (ptMod_trans h_edDblCt_2.2 (edDbl_ptMod (ptMod_trans h_edDblCt.2 (edDbl_ptMod hdiff)))))
               have heqBridge := edEq_ptMod hd4 (ptMod_refl edNeutral)
               have heq := ite_eq_one_of_bool_true h_edEqCt (heqBridge.trans hv)
               exact ⟨hokA, hokR, hokS, heq⟩)
  mp_case obligation =>
    exfalso
    try have _ := Range.split_usize hsplit
    have _ : (32 : Nat) ≤ sizeMax := by decide
    have _ : (64 : Nat) ≤ sizeMax := by decide
    first
    | omega
    | (simp only [Scalar.toNat, Scalar.bound, id_eq, sizeMax] at *; omega)

end

end Millipede.Lib.Crypto.Ed25519

mp unit

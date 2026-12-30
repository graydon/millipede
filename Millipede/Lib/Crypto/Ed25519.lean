module

public import Millipede.Lib.Crypto.Field25519
public import Millipede.Lib.Crypto.Sha512

/-!
# Constant-time Ed25519

This module implements RFC 8032 Ed25519 key derivation, signing, and signature verification in
constant-time mode with `mp.constantTime true` enabled, built on the verified `GF(2^255 - 19)`
arithmetic in `Millipede.Lib.Crypto.Field25519` and the verified streaming SHA-512 implementation
in `Millipede.Lib.Crypto.Sha512`.

It pairs pure Lean mathematical specifications for extended twisted Edwards coordinates
`(X : Y : Z : T)` and scalar arithmetic modulo `L` with constant-time `mp def` implementations and
`mp prove` functional correctness theorems.

## Theorem map

- Extended point primitives `edNeutralCt`, `edBaseCt`, `ptCmov`, `edNegCt`, `edDblCt`, `edAddCt`,
  `edEqCt`, and `edScalarMul` match their pure `EdPt` specifications up to `ptMod`.
- Point codecs `edEncodeCt` and `edDecodeCt` implement RFC 8032 sections 5.1.2 and 5.1.3.
- Scalar operations `scCmov`, `scCondSubL`, `scAddModL`, `scDblBitModL`, `scReduce64`,
  `scMulModL`, `scEncode32`, `scDecode32`, `scLtL`, and `clampScalarBytes` implement constant-time
  arithmetic modulo `orderL`.
- Protocol operations `sha512Hash3`, `edDerivePk`, `edSign`, and `edVerify` satisfy `sha512Spec`,
  `edDerivePkSpec`, `edSignSpec`, and `edVerifySpec`.
-/

set_option experimental.vcgen true
set_option mp.constantTime true

namespace Millipede.Lib.Crypto.Ed25519

open Millipede
open Millipede.Lib.Crypto.Field25519

/-! ## Constants -/

/-- The prime order `L` of the Ed25519 base point subgroup. -/
public abbrev orderL : Nat :=
  2 ^ 252 + 27742317777372353535851937790883648493

/-- The Edwards curve parameter `d = -121665 / 121666 mod p`. -/
public abbrev curveD : Nat :=
  37095705934669439343138083508754565189542113879843219016388785533085940283555

/-- Twice the curve parameter `2 * d mod p`, used in unified point addition. -/
public abbrev curveD2 : Nat :=
  16295367250680780974490674513165176452449235426866156013048779062215315747161

/-- A square root of `-1` modulo `prime`, `2^((p - 1) / 4) mod p`. -/
public abbrev sqrtM1 : Nat :=
  19681161376707505956807079304988542015446066515923890162744021073123829784752

/-- The x-coordinate of the Ed25519 base point `B`. -/
public abbrev baseX : Nat :=
  15112221349535400772501151409588531511454012693041857206046113283949847762202

/-- The y-coordinate `4 / 5 mod p` of the Ed25519 base point `B`. -/
public abbrev baseY : Nat :=
  46316835694926478169428394003475163141307993866256225615783033603165251855960

/-- The extended coordinate `baseX * baseY mod p` of the Ed25519 base point `B`. -/
public abbrev baseT : Nat :=
  46827403850823179245072216630277197565144205554125654976674165829533817101731

/-! ## Pure Mathematical Specification -/

/-- Natural number represented by eight 32-bit limbs, least significant first. -/
@[expose]
public def val8 (l0 l1 l2 l3 l4 l5 l6 l7 : Nat) : Nat :=
  l0 + 2 ^ 32 * l1 + 2 ^ 64 * l2 + 2 ^ 96 * l3 + 2 ^ 128 * l4 + 2 ^ 160 * l5 + 2 ^ 192 * l6 +
    2 ^ 224 * l7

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
@[expose]
public def edNeutral : EdPt :=
  ⟨0, 1, 1, 0⟩

/-- The Ed25519 base point `B`. -/
@[expose]
public def edBase : EdPt :=
  ⟨baseX, baseY, 1, baseT⟩

/-- Curve equation `-X^2 * Z^2 + Y^2 * Z^2 ≡ Z^4 + d * X^2 * Y^2 (mod p)`, `Z ≢ 0`, `X*Y ≡ T*Z`. -/
@[expose]
public def edOnCurve (pt : EdPt) : Prop :=
  let x2 := fmul pt.x pt.x
  let y2 := fmul pt.y pt.y
  let z2 := fmul pt.z pt.z
  pt.z % prime ≠ 0 ∧
    fmul pt.x pt.y = fmul pt.t pt.z ∧
    fmul (fsub y2 x2) z2 = fadd (fmul z2 z2) (fmul curveD (fmul x2 y2))

instance (pt : EdPt) : Decidable (edOnCurve pt) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- Projective equality of two extended points. -/
@[expose]
public def edEq (p q : EdPt) : Bool :=
  (fmul p.x q.z == fmul q.x p.z) && (fmul p.y q.z == fmul q.y p.z)

/-- Negation of an extended point. -/
@[expose]
public def edNeg (p : EdPt) : EdPt :=
  ⟨fneg p.x, p.y % prime, p.z % prime, fneg p.t⟩

/-- Point doubling (`dbl-2008-hwcd`, RFC 8032 section 5.1.4) in extended coordinates. -/
@[expose]
public def edDbl (p : EdPt) : EdPt :=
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
@[expose]
public def edAdd (p q : EdPt) : EdPt :=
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
@[expose]
public def edMulLoop (p : EdPt) (s : Nat) : Nat → EdPt → EdPt
  | 0, acc => acc
  | n + 1, acc =>
    let dbl := edDbl acc
    let next := if (s / 2 ^ n) % 2 = 1 then edAdd dbl p else dbl
    edMulLoop p s n next

/-- Scalar multiplication `[s]p` over 256 scalar bits. -/
@[expose]
public def edMul (s : Nat) (p : EdPt) : EdPt :=
  edMulLoop p s 256 edNeutral

/-- RFC 8032 section 5.1.2 encoding of an extended point into 32 bytes. -/
@[expose]
public def edEncode (p : EdPt) : List UInt8 :=
  let zi := finv p.z
  let x := fmul p.x zi
  let y := fmul p.y zi
  let bs := leBytes 32 y
  let b31 := bs.getD 31 0
  bs.set 31 (b31 ||| UInt8.ofNat ((x % 2) * 128))

/-- Core algebraic decoding step after computing candidate `cand` and check value `chk`. -/
@[expose]
public def edDecodeCore (y sign u chk cand : Nat) : Option EdPt :=
  let x? := if chk == u then some cand else if chk == fneg u then some (fmul cand sqrtM1) else none
  match x? with
  | none => none
  | some x =>
    if x == 0 && sign == 1 then none
    else
      let xf := if x % 2 != sign then fneg x else x
      some ⟨xf, y, 1, fmul xf y⟩

/-- RFC 8032 section 5.1.3 point decoding from 32 bytes, rejecting non-canonical `y ≥ p`,
non-square residues, and `x = 0` with sign bit `1`. -/
@[expose]
public def edDecode (bs : List UInt8) : Option EdPt :=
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
@[expose]
public def clampScalar (bs : List UInt8) : Nat :=
  leNum bs % 2 ^ 255 / 8 * 8 % 2 ^ 254 + 2 ^ 254

/-- Pure Lean SHA-512 digest of `msg` as 64 bytes, delegating to `Sha512.sha512BytesSpec`. -/
@[expose]
public def sha512Spec (msg : List UInt8) : List UInt8 :=
  Sha512.sha512BytesSpec msg

/-- Pure RFC 8032 Ed25519 public key derivation from a 32-byte secret key. -/
@[expose]
public def edDerivePkSpec (sk : List UInt8) : Option (List UInt8) :=
  if sk.length != 32 then none
  else
    let h := sha512Spec sk
    let s := clampScalar (h.take 32)
    some (edEncode (edMul s edBase))

/-- Pure RFC 8032 Ed25519 signing of `msg` under 32-byte secret key `sk`. -/
@[expose]
public def edSignSpec (sk msg : List UInt8) : Option (List UInt8) :=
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
@[expose]
public def edVerifySpec (pk msg sig : List UInt8) : Bool :=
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

private theorem fmul_mod_left (a b : Nat) : fmul (a % prime) b = fmul a b :=
  mod_mul_left a b

private theorem fmul_mod_right (a b : Nat) : fmul a (b % prime) = fmul a b :=
  mod_mul_right a b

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
    have key :
      fsub (if b + a < prime then b + a else b + a - prime)
          (if a ≤ b then b - a else b + prime - a) =
        if 2 * a < prime then 2 * a else 2 * a - prime := by
      by_cases h1 : b + a < prime <;> by_cases h2 : a ≤ b <;> by_cases h3 : 2 * a < prime <;>
        simp only [h1, h2, h3, ↓reduceIte] <;>
        rw [fsub_cases (by omega) (by omega)] <;>
        split <;>
        omega
    rw [key]
    split
    · exact (Nat.mod_eq_of_lt (by omega)).symm
    · rw [Nat.mod_eq_sub_mod (by omega)]
      exact (Nat.mod_eq_of_lt (by omega)).symm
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
public theorem edEq_refl (pt : EdPt) : edEq pt pt = true := by simp [edEq, fmul]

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
    simp only [fadd]
    rw [← Nat.add_mod, show pt.z + pt.z = 2 * pt.z by omega]
  simp only [edAdd, edNeutral, h1, h2, hm1, hm0, Nat.mod_eq_of_lt (hfsub_lt _ _),
    Nat.mod_eq_of_lt (hfadd_lt _ _), hd, hsub0, hadd0, fsub_fadd_fsub, fadd_fadd_fsub]
  simp only [edEq, Bool.and_eq_true, beq_iff_eq, fmul, mod_mul_left, mod_mul_right]
  constructor
  · congr 1
    ac_rfl
  · congr 1
    ac_rfl

/-- Encoding and decoding the neutral point is an exact round trip. -/
public theorem edDecode_edEncode_neutral : edDecode (edEncode edNeutral) = some edNeutral := by
  decide +kernel

/-- Encoding and decoding the base point `B` is an exact round trip. -/
public theorem edDecode_edEncode_base : edDecode (edEncode edBase) = some edBase := by
  decide +kernel

/-! ## Constant-Time Twisted Edwards25519 Arithmetic -/

/-- Extended twisted Edwards point in four 51-bit-limb field elements. This is data. -/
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
@[expose]
public def ptVal (p : ExtPt) : EdPt :=
  ⟨feVal p.x, feVal p.y, feVal p.z, feVal p.t⟩

/-- Weak 52-bit limb bound invariant across all four coordinates of `p`. -/
@[expose]
public def PtWeak (p : ExtPt) : Prop :=
  FeWeak p.x ∧ FeWeak p.y ∧ FeWeak p.z ∧ FeWeak p.t

/-- Coordinatewise congruence modulo `prime` between two extended points. -/
@[expose]
public def ptMod (p q : EdPt) : Prop :=
  p.x % prime = q.x % prime ∧
    p.y % prime = q.y % prime ∧ p.z % prime = q.z % prime ∧ p.t % prime = q.t % prime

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

private theorem fmul_mod_out (a b : Nat) : fmul a b % prime = fmul a b :=
  Nat.mod_mod _ _

private theorem fneg_mod_out (a : Nat) : fneg a % prime = fneg a :=
  Nat.mod_mod _ _

private theorem fadd_cong {a b a' b' : Nat} (ha : a % prime = a') (hb : b % prime = b') :
    fadd a b = fadd a' b' := by rw [← fadd_mod_left, ← fadd_mod_right (a % prime), ha, hb]

private theorem fsub_cong {a b a' b' : Nat} (ha : a % prime = a') (hb : b % prime = b') :
    fsub a b = fsub a' b' := by rw [← fsub_mod_left, ← fsub_mod_right (a % prime), ha, hb]

private theorem fmul_cong {a b a' b' : Nat} (ha : a % prime = a') (hb : b % prime = b') :
    fmul a b = fmul a' b' := by rw [← fmul_mod_left, ← fmul_mod_right (a % prime), ha, hb]

private theorem ptMod_refl (p : EdPt) : ptMod p p :=
  ⟨rfl, rfl, rfl, rfl⟩

private theorem ptMod_trans {p q r : EdPt} (h1 : ptMod p q) (h2 : ptMod q r) : ptMod p r :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.1.trans h2.2.2.1, h1.2.2.2.trans h2.2.2.2⟩

private theorem edDbl_ptMod {p q : EdPt} (h : ptMod p q) : ptMod (edDbl p) (edDbl q) := by
  rcases h with ⟨hx, hy, hz, _⟩
  simp only [ptMod, edDbl]
  rw [fmul_cong hx hx, fmul_cong hy hy, fmul_cong hz hz, fadd_cong hx hy]
  simp only [fmul_mod_left, fmul_mod_right, fadd_mod_left, fadd_mod_right, and_self]

private theorem edAdd_ptMod {p₁ q₁ p₂ q₂ : EdPt} (h1 : ptMod p₁ q₁) (h2 : ptMod p₂ q₂) :
    ptMod (edAdd p₁ p₂) (edAdd q₁ q₂) := by
  rcases h1 with ⟨hx1, hy1, hz1, ht1⟩
  rcases h2 with ⟨hx2, hy2, hz2, ht2⟩
  simp only [ptMod, edAdd]
  have hpt : fmul (fmul p₁.t curveD2) p₂.t = fmul (fmul q₁.t curveD2) q₂.t := by
    have h1' : fmul p₁.t curveD2 = fmul q₁.t curveD2 := by
      rw [fmul_cong ht1 (rfl : curveD2 % prime = _), fmul_mod_left, fmul_mod_right]
    rw [fmul_cong (by rw [h1']) ht2, fmul_mod_left, fmul_mod_right]
  rw [fsub_cong hy1 hx1, fsub_cong hy2 hx2, fadd_cong hy1 hx1, fadd_cong hy2 hx2, hpt,
    fmul_cong hz1 hz2]
  simp only [fsub_mod_left, fsub_mod_right, fadd_mod_left, fadd_mod_right, fmul_mod_left,
    fmul_mod_right, and_self]

private theorem edMulLoop_ptMod (p : EdPt) (s : Nat) :
    ∀ (n : Nat) {a b : EdPt}, ptMod a b → ptMod (edMulLoop p s n a) (edMulLoop p s n b)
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
  conv =>
    lhs
    rw [Nat.mul_mod, ha, hb, ← Nat.mul_mod]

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
  rcases h1 with ⟨hx1, hy1, hz1, _⟩
  rcases h2 with ⟨hx2, hy2, hz2, _⟩
  simp only [edEq, fmul_mod_eq hx1 hz2, fmul_mod_eq hx2 hz1, fmul_mod_eq hy1 hz2,
    fmul_mod_eq hy2 hz1]

private theorem edEncode_ptMod {p q : EdPt} (h : ptMod p q) : edEncode p = edEncode q := by
  rcases h with ⟨hx, hy, hz, _⟩
  have hzi : finv p.z % prime = finv q.z % prime := congrArg (· % prime) (finv_mod_eq hz)
  simp only [edEncode, fmul_mod_eq hx hzi, fmul_mod_eq hy hzi]

private theorem u64_one_sub_bit {x : UInt64} (hx : x.toNat = 0 ∨ x.toNat = 1) :
    ((1 - x).toNat = 0 ∨ (1 - x).toNat = 1) ∧ ((1 - x).toNat = 0 ↔ x.toNat = 1) := by
  rcases hx with h | h
  · have hx0 : x = 0 := UInt64.toNat_inj.mp h
    subst hx0
    decide
  · have hx1 : x = 1 := UInt64.toNat_inj.mp h
    subst hx1
    decide

private theorem ct_and4_bit {a b c d : UInt64} (ha : a.toNat = 0 ∨ a.toNat = 1)
    (hb : b.toNat = 0 ∨ b.toNat = 1) (hc : c.toNat = 0 ∨ c.toNat = 1)
    (hd : d.toNat = 0 ∨ d.toNat = 1) :
    ((a &&& b &&& c &&& d).toNat = 0 ∨ (a &&& b &&& c &&& d).toNat = 1) ∧
      ((a &&& b &&& c &&& d).toNat = 1 ↔
        a.toNat = 1 ∧ b.toNat = 1 ∧ c.toNat = 1 ∧ d.toNat = 1) := by
  have to01 : ∀ x : UInt64, x.toNat = 0 ∨ x.toNat = 1 → x = 0 ∨ x = 1 := fun x hx => by
    rcases hx with h | h
    · exact Or.inl (UInt64.toNat_inj.mp h)
    · exact Or.inr (UInt64.toNat_inj.mp h)
  rcases to01 a ha with rfl | rfl <;> rcases to01 b hb with rfl | rfl <;>
    rcases to01 c hc with rfl | rfl <;>
    rcases to01 d hd with rfl | rfl <;>
    decide

private theorem ptWeak_cmov_decode {x : UInt64} {p n : ExtPt} (hx : x.toNat = 0 ∨ x.toNat = 1)
    (hp : x.toNat = 1 → PtWeak p) (hn : PtWeak n) :
    PtWeak (if (1 - x).toNat = 0 then p else n) := by
  by_cases h : (1 - x).toNat = 0
  · rw [ite_eq_left h]
    exact hp ((u64_one_sub_bit hx).2.mp h)
  · rw [ite_eq_right h]
    exact hn

private theorem vec64_eq_append {s : Vector UInt8 64} {a b : Vector UInt8 32}
    (h : ∀ j (hj : j < 32), s[j]'(by omega) = a[j] ∧ s[32 + j]'(by omega) = b[j]) :
    s.toList = a.toList ++ b.toList := by
  refine List.ext_getElem (by simp) fun j hj _ => ?_
  by_cases hj32 : j < 32
  · have hjLen : j < a.toList.length := by
      simp
      exact hj32
    rw [List.getElem_append_left hjLen, Vector.getElem_toList, Vector.getElem_toList]
    exact (h j hj32).1
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 32 ≤ j by omega)
    rw [List.getElem_append_right (by simp), Vector.getElem_toList, Vector.getElem_toList]
    simp only [Vector.length_toList, Nat.add_sub_cancel_left]
    have hk32 : k < 32 := by
      simp at hj
      omega
    exact (h k hk32).2

private theorem eq01_of_ite {n : Nat} {b : Bool} (h : n = if b = true then 1 else 0) :
    n = 0 ∨ n = 1 := by
  subst h
  cases b <;> simp

private theorem ptMod_cmov_decode {x : UInt64} {p n : ExtPt} {dec : EdPt}
    (hx : x.toNat = 0 ∨ x.toNat = 1) (hok : x.toNat = 1) (hp : ptMod (ptVal p) dec) :
    ptMod (ptVal (if (1 - x).toNat = 0 then p else n)) dec := by
  rw [ite_eq_left ((u64_one_sub_bit hx).2.mpr hok)]
  exact hp

private theorem bool_true_of_ite_eq_one {n : Nat} {b : Bool} (hn : n = if b = true then 1 else 0)
    (h1 : n = 1) : b = true := by cases b <;> simp_all

private theorem ite_eq_one_of_bool_true {n : Nat} {b : Bool} (hn : n = if b = true then 1 else 0)
    (hb : b = true) : n = 1 := by simp [hn, hb]

private theorem add_mod_mul_mod (a b c m : Nat) :
    (a % m + b * (c % m) % m) % m = (a % m + (c % m) * b) % m := by
  rw [Nat.mul_comm b (c % m)]
  conv =>
    lhs
    lhs
    lhs
    rw [← Nat.mod_mod a m]
  exact (Nat.add_mod (a % m) (c % m * b) m).symm

private theorem leNum_lt (xs : List UInt8) : leNum xs < 256 ^ xs.length := by
  induction xs with
  | nil => simp [leNum]
  | cons x xs ih =>
    have hx := x.toNat_lt
    simp only [leNum, List.foldr_cons, List.length_cons, Nat.pow_succ] at ih ⊢
    omega

private theorem leNum_bit {n : Nat} (bs : Arr UInt8 n) {k : Nat} (hk : k < 8 * n) :
    ((bs[k / 8].toUInt64 >>> UInt64.ofNat (k % 8)) &&& 1).toNat =
      (leNum bs.toList / 2 ^ k) % 2 := by
  have hi : k / 8 < bs.toList.length := by
    rw [Vector.length_toList]
    omega
  have hr : k % 8 < 8 := Nat.mod_lt k (by decide)
  have hsplit : bs.toList = bs.toList.take (k / 8) ++ bs[k / 8] :: bs.toList.drop (k / 8 + 1) := by
    have h1 := List.take_append_drop (k / 8) bs.toList
    have h2 : bs.toList.drop (k / 8) = bs.toList[k / 8] :: bs.toList.drop (k / 8 + 1) :=
      List.drop_eq_getElem_cons hi
    simpa only [Vector.getElem_toList, h2] using h1.symm
  have hle :
    leNum bs.toList =
      leNum (bs.toList.take (k / 8)) +
        2 ^ (8 * (k / 8)) * (bs[k / 8].toNat + 256 * leNum (bs.toList.drop (k / 8 + 1))) := by
    conv =>
      lhs
      rw [hsplit, leNum_append]
    rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hi),
      show (256 : Nat) ^ (k / 8) = 2 ^ (8 * (k / 8)) by
        rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul]]
    simp only [leNum, List.foldr_cons]
  have hlt_pref : leNum (bs.toList.take (k / 8)) < 2 ^ (8 * (k / 8)) := by
    have h1 := leNum_lt (bs.toList.take (k / 8))
    rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hi),
      show (256 : Nat) ^ (k / 8) = 2 ^ (8 * (k / 8)) by
        rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul]] at h1
    exact h1
  have hk_eq : k = 8 * (k / 8) + k % 8 := by omega
  have hdiv :
    leNum bs.toList / 2 ^ k =
      (bs[k / 8].toNat + 256 * leNum (bs.toList.drop (k / 8 + 1))) / 2 ^ (k % 8) := by
    conv =>
      lhs
      rw [hk_eq, Nat.pow_add, ← Nat.div_div_eq_div_mul, hle]
    rw [Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide : 0 < 2)), Nat.div_eq_of_lt hlt_pref,
      Nat.zero_add]
  have h256 : 256 = 2 ^ (k % 8) * (2 * 2 ^ (7 - k % 8)) := by
    rw [← Nat.pow_succ', ← Nat.pow_add, show k % 8 + (7 - k % 8 + 1) = 8 by omega]
  have hmul :
    2 ^ (k % 8) * (2 * 2 ^ (7 - k % 8)) * leNum (bs.toList.drop (k / 8 + 1)) =
      2 ^ (k % 8) * (2 * (2 ^ (7 - k % 8) * leNum (bs.toList.drop (k / 8 + 1)))) := by
    ac_rfl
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
    conv =>
      lhs
      rw [← h1, leNum_append]
    rw [List.length_take, Nat.min_eq_left (by omega), show (256 : Nat) ^ 31 = 2 ^ 248 by decide]
    simp [leNum]
  have hget : bs.getD 31 0 = bs[31] := by simp [List.getD, hi]
  rw [hget, hle, show (255 : Nat) = 248 + 7 by rfl, Nat.pow_add, ← Nat.div_div_eq_div_mul,
    Nat.add_mul_div_left _ _ (by decide : 0 < 2 ^ 248),
    Nat.div_eq_of_lt (Nat.lt_of_lt_of_eq hlt (by decide : 256 ^ 31 = 2 ^ 248)), Nat.zero_add,
    show (2 ^ 7 : Nat) = 128 by decide]

private theorem feVal_mod_two (f : Fe) : feVal f % 2 = f.l0.toNat % 2 := by
  dsimp only [feVal, val]
  have h2 : ∀ k ≥ 1, 2 ^ k = 2 * 2 ^ (k - 1) := fun k hk => by
    rw [← Nat.pow_succ']
    congr 1
    omega
  rw [h2 51 (by decide), h2 102 (by decide), h2 153 (by decide), h2 204 (by decide)]
  omega

/-- Field element literal `1`. -/
public abbrev feOneLit : Fe :=
  ⟨1, 0, 0, 0, 0⟩

/-- Field element literal `curveD`. -/
public abbrev feCurveDLit : Fe :=
  ⟨0x34dca135978a3, 0x1a8283b156ebd, 0x5e7a26001c029, 0x739c663a03cbb, 0x52036cee2b6ff⟩

/-- Field element literal `2 * curveD`. -/
public abbrev feCurveD2Lit : Fe :=
  ⟨0x69b9426b2f159, 0x35050762add7a, 0x3cf44c0038052, 0x6738cc7407977, 0x2406d9dc56dff⟩

/-- Field element literal `sqrt(-1)`. -/
public abbrev feSqrtM1Lit : Fe :=
  ⟨0x61b274a0ea0b0, 0x0d5a5fc8f189d, 0x7ef5e9cbd0c60, 0x78595a6804c9e, 0x2b8324804fc1d⟩

/-- Field element literal `baseX`. -/
public abbrev feBaseXLit : Fe :=
  ⟨0x62d608f25d51a, 0x412a4b4f6592a, 0x75b7171a4b31d, 0x1ff60527118fe, 0x216936d3cd6e5⟩

/-- Field element literal `baseY`. -/
public abbrev feBaseYLit : Fe :=
  ⟨0x6666666666658, 0x4cccccccccccc, 0x1999999999999, 0x3333333333333, 0x6666666666666⟩

/-- Field element literal `baseT`. -/
public abbrev feBaseTLit : Fe :=
  ⟨0x68ab3a5b7dda3, 0x00eea2a5eadbb, 0x2af8df483c27e, 0x332b375274732, 0x67875f0fd78b7⟩

private theorem feWeak_feZeroLit : FeWeak ⟨0, 0, 0, 0, 0⟩ := by
  dsimp only [FeWeak, FeBound, Scalar.toNat_u64]
  exact ⟨by decide, by decide, by decide, by decide, by decide⟩

private theorem feWeak_feOneLit : FeWeak feOneLit := by
  dsimp only [FeWeak, FeBound, Scalar.toNat_u64]
  exact ⟨by decide, by decide, by decide, by decide, by decide⟩

private theorem feVal_feOneLit : feVal feOneLit = 1 := by decide

private theorem feVal_feCurveD : feVal feCurveDLit = curveD := by decide

private theorem feWeak_feCurveD : FeWeak feCurveDLit := by
  dsimp only [FeWeak, FeBound, Scalar.toNat_u64]
  exact ⟨by decide, by decide, by decide, by decide, by decide⟩

private theorem feVal_feCurveD2 : feVal feCurveD2Lit = curveD2 := by decide

private theorem feWeak_feCurveD2 : FeWeak feCurveD2Lit := by
  dsimp only [FeWeak, FeBound, Scalar.toNat_u64]
  exact ⟨by decide, by decide, by decide, by decide, by decide⟩

private theorem feVal_feSqrtM1 : feVal feSqrtM1Lit = sqrtM1 := by decide

private theorem feWeak_feSqrtM1 : FeWeak feSqrtM1Lit := by
  dsimp only [FeWeak, FeBound, Scalar.toNat_u64]
  exact ⟨by decide, by decide, by decide, by decide, by decide⟩

private theorem ptVal_feBase : ptVal ⟨feBaseXLit, feBaseYLit, feOneLit, feBaseTLit⟩ = edBase := by
  decide

private theorem ptWeak_feBase : PtWeak ⟨feBaseXLit, feBaseYLit, feOneLit, feBaseTLit⟩ := by
  dsimp only [PtWeak, FeWeak, FeBound, Scalar.toNat_u64]
  refine
    ⟨⟨by decide, by decide, by decide, by decide, by decide⟩,
      ⟨by decide, by decide, by decide, by decide, by decide⟩,
      ⟨by decide, by decide, by decide, by decide, by decide⟩,
      ⟨by decide, by decide, by decide, by decide, by decide⟩⟩

private theorem u64_bit0_shl7_lt (w : UInt64) : ((w &&& 1) <<< 7).toNat < 256 := by
  rw [UInt64.toNat_shiftLeft, show (7 : UInt64).toNat % 64 = 7 by decide, UInt64.toNat_and,
    show (1 : UInt64).toNat = 2 ^ 1 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftLeft_eq]
  have : w.toNat % 2 < 2 := Nat.mod_lt _ (by decide)
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

private theorem u64_bit0_shl7_eq (w : UInt64) (n : Nat) (h : w.toNat % 2 = n % 2) :
    ((w &&& 1) <<< 7).toUInt8 = UInt8.ofNat ((n % 2) * 128) := by
  apply UInt8.toNat_inj.mp
  rw [UInt8.toNat_ofNat', UInt64.toNat_toUInt8, UInt64.toNat_shiftLeft,
    show (7 : UInt64).toNat % 64 = 7 by decide, UInt64.toNat_and,
    show (1 : UInt64).toNat = 2 ^ 1 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftLeft_eq,
    h]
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
  · left
    have h0n : (0 : UInt64).toNat = 0 := rfl
    exact UInt64.toNat_inj.mp (by omega)
  · right
    have h1n : (1 : UInt64).toNat = 1 := rfl
    exact UInt64.toNat_inj.mp (by omega)

private theorem u64_toNat_ite01 {r : UInt64} {P : Prop} [Decidable P]
    (h : r.toNat = if P then 1 else 0) : r.toNat = 0 ∨ r.toNat = 1 := by
  by_cases hp : P
  · right
    rw [h, ite_eq_left hp]
  · left
    rw [h, ite_eq_right hp]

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

/-- Constant-time boolean validity flags computed during `edDecodeCt`. This is data. -/
private structure DecodeFlags where
  /-- `1` iff decoded `y < prime`. -/
  canonY : UInt64
  /-- Sign bit from bit 255 of the encoded point. -/
  sign : UInt64
  /-- `1` iff `v * cand^2 ≡ u (mod prime)`. -/
  isU : UInt64
  /-- `1` iff `v * cand^2 ≡ -u (mod prime)`. -/
  isNegU : UInt64
  /-- `1` iff canonical candidate `x = 0`. -/
  isZeroX : UInt64

/-- Combined validity word computed by `edDecodeCt`. -/
private def DecodeFlags.ok (fl : DecodeFlags) : UInt64 :=
  fl.canonY &&& (fl.isU ||| fl.isNegU) &&& (1 - (fl.isZeroX &&& fl.sign))

/-- Proof-only evidence that every flag in `fl` is `0` or `1`. -/
private structure DecodeFlags.Valid (fl : DecodeFlags) : Prop where
  /-- `canonY` is a bit. -/
  canonY : fl.canonY.toNat = 0 ∨ fl.canonY.toNat = 1
  /-- `isU` is a bit. -/
  isU : fl.isU.toNat = 0 ∨ fl.isU.toNat = 1
  /-- `isNegU` is a bit. -/
  isNegU : fl.isNegU.toNat = 0 ∨ fl.isNegU.toNat = 1
  /-- `isZeroX` is a bit. -/
  isZeroX : fl.isZeroX.toNat = 0 ∨ fl.isZeroX.toNat = 1
  /-- `sign` is a bit. -/
  sign : fl.sign.toNat = 0 ∨ fl.sign.toNat = 1

private theorem ct_decode_flags (fl : DecodeFlags) (h : fl.Valid) :
    (fl.ok.toNat = 0 ∨ fl.ok.toNat = 1) ∧
      (fl.ok.toNat = 1 ↔
        fl.canonY.toNat = 1 ∧
          (fl.isU.toNat = 1 ∨ fl.isNegU.toNat = 1) ∧
          ¬(fl.isZeroX.toNat = 1 ∧ fl.sign.toNat = 1)) := by
  have to01 : ∀ x : UInt64, x.toNat = 0 ∨ x.toNat = 1 → x = 0 ∨ x = 1 := fun x hx => by
    rcases hx with hx0 | hx1
    · exact Or.inl (UInt64.toNat_inj.mp hx0)
    · exact Or.inr (UInt64.toNat_inj.mp hx1)
  have hcy := to01 fl.canonY h.canonY
  have hiu := to01 fl.isU h.isU
  have hinu := to01 fl.isNegU h.isNegU
  have hiz := to01 fl.isZeroX h.isZeroX
  have hsg := to01 fl.sign h.sign
  dsimp only [DecodeFlags.ok]
  rcases hcy with h1 | h1 <;> rcases hiu with h2 | h2 <;> rcases hinu with h3 | h3 <;>
    rcases hiz with h4 | h4 <;>
    rcases hsg with h5 | h5 <;>
    simp only [h1, h2, h3, h4, h5] <;>
    decide

/-- Inputs to the core decoding bridge relating concrete field elements to `edDecodeCore`.
This is data. -/
private structure DecodeCoreIn where
  /-- Spec `y` coordinate. -/
  ySpec : Nat
  /-- Spec sign bit. -/
  sSpec : Nat
  /-- Spec `u = y^2 - 1`. -/
  uSpec : Nat
  /-- Spec square-root candidate. -/
  candSpec : Nat
  /-- Spec check value `v * cand^2`. -/
  chkSpec : Nat
  /-- Boolean validity flags. -/
  fl : DecodeFlags
  /-- Decoded `y` field element. -/
  y : Fe
  /-- Candidate `x` field element. -/
  cand : Fe
  /-- Candidate multiplied by `sqrt(-1)`. -/
  candM1 : Fe
  /-- Selected candidate before canonicalization. -/
  xCand0 : Fe
  /-- Canonicalized candidate `x`. -/
  xCanon : Fe
  /-- Negated candidate `-x`. -/
  negX : Fe
  /-- Sign-adjusted `x` coordinate. -/
  xCand1 : Fe
  /-- Output extended coordinate `T = x * y`. -/
  outT : Fe

/-- Spec result of `edDecodeCore` guarded by `prime ≤ ySpec`. -/
private def DecodeCoreIn.specOpt (d : DecodeCoreIn) : Option EdPt :=
  if prime ≤ d.ySpec then none else edDecodeCore d.ySpec d.sSpec d.uSpec d.chkSpec d.candSpec

/-- Selected square-root candidate before sign adjustment. -/
private def DecodeCoreIn.x1Spec (d : DecodeCoreIn) : Nat :=
  if d.chkSpec = d.uSpec then d.candSpec else fmul d.candSpec sqrtM1

/-- Proof-only hypotheses discharged by the constant-time operations in `edDecodeCt`. -/
private structure DecodeCoreHyp (d : DecodeCoreIn) : Prop where
  /-- `y` is strictly reduced. -/
  redY : FeReduced d.y
  /-- `sign` is a bit. -/
  sgn01 : d.fl.sign.toNat = 0 ∨ d.fl.sign.toNat = 1
  /-- `canonY` is a bit. -/
  can01 : d.fl.canonY.toNat = 0 ∨ d.fl.canonY.toNat = 1
  /-- `feVal y` matches `ySpec`. -/
  yv : feVal d.y = d.ySpec
  /-- `sign` matches `sSpec`. -/
  sgnv : d.fl.sign.toNat = d.sSpec
  /-- `canonY = 1` iff `ySpec < prime`. -/
  canIff : d.fl.canonY.toNat = 1 ↔ d.ySpec < prime
  /-- `cand` matches `candSpec` modulo `prime`. -/
  cand : feVal d.cand % prime = d.candSpec
  /-- `candSpec` is canonical. -/
  candLt : d.candSpec < prime
  /-- `isU` indicates `chkSpec = uSpec`. -/
  isU : d.fl.isU.toNat = if d.chkSpec = d.uSpec then 1 else 0
  /-- `isNegU` indicates `chkSpec = fneg uSpec`. -/
  isNegU : d.fl.isNegU.toNat = if d.chkSpec = fneg d.uSpec then 1 else 0
  /-- `candM1` equals `cand * sqrt(-1)` modulo `prime`. -/
  candM1 : feVal d.candM1 % prime = fmul (feVal d.cand) (feVal feSqrtM1Lit)
  /-- `xCand0` conditionally selects `candM1` when `¬isU ∧ isNegU`. -/
  x0 : d.xCand0 = if ((1 - d.fl.isU) &&& d.fl.isNegU).toNat = 0 then d.cand else d.candM1
  /-- `xCanon` is strictly reduced. -/
  redXCanon : FeReduced d.xCanon
  /-- `feVal xCanon` is strictly below `prime`. -/
  ltXCanon : feVal d.xCanon < prime
  /-- `xCanon` equals `xCand0 % prime`. -/
  valXCanon : feVal d.xCanon = feVal d.xCand0 % prime
  /-- `isZeroX` indicates `xCanon ≡ 0`. -/
  zx : d.fl.isZeroX.toNat = if feVal d.xCanon % prime = 0 then 1 else 0
  /-- `negX` is weakly reduced. -/
  wNegX : FeWeak d.negX
  /-- `negX` equals `-xCanon` modulo `prime`. -/
  negX : feVal d.negX % prime = fneg (feVal d.xCanon)
  /-- `xCand1` flips sign when parity differs from `sign`. -/
  x1 : d.xCand1 = if (d.xCanon.l0 &&& 1 ^^^ d.fl.sign).toNat = 0 then d.xCanon else d.negX
  /-- `outT` is weakly reduced. -/
  wOutT : FeWeak d.outT
  /-- `outT` equals `xCand1 * y` modulo `prime`. -/
  outT : feVal d.outT % prime = fmul (feVal d.xCand1) (feVal d.y)

private theorem DecodeCoreHyp.flagsValid {d : DecodeCoreIn} (h : DecodeCoreHyp d) : d.fl.Valid :=
  ⟨h.can01, u64_toNat_ite01 h.isU, u64_toNat_ite01 h.isNegU, u64_toNat_ite01 h.zx, h.sgn01⟩

private theorem DecodeCoreHyp.chk_eq_fneg {d : DecodeCoreIn} (h : DecodeCoreHyp d)
    (hsq : d.fl.isU.toNat = 1 ∨ d.fl.isNegU.toNat = 1) (hne : d.chkSpec ≠ d.uSpec) :
    d.chkSpec = fneg d.uSpec := by
  rcases hsq with hu1 | hnu1
  · have hu0 : d.fl.isU.toNat = 0 := by rw [h.isU, ite_eq_right hne]
    omega
  · by_cases hn : d.chkSpec = fneg d.uSpec
    · exact hn
    · rw [h.isNegU, ite_eq_right hn] at hnu1
      omega

private theorem edDecodeCore_xCanon {d : DecodeCoreIn} (h : DecodeCoreHyp d)
    (hsq : d.fl.isU.toNat = 1 ∨ d.fl.isNegU.toNat = 1) :
    feVal d.xCanon = if d.chkSpec = d.uSpec then d.candSpec else fmul d.candSpec sqrtM1 := by
  have hisU : d.fl.isU = if d.chkSpec = d.uSpec then 1 else 0 := by
    apply UInt64.toNat_inj.mp
    rw [h.isU]
    by_cases hu : d.chkSpec = d.uSpec <;> simp [hu]
  have hisNegU : d.fl.isNegU = if d.chkSpec = fneg d.uSpec then 1 else 0 := by
    apply UInt64.toNat_inj.mp
    rw [h.isNegU]
    by_cases hn : d.chkSpec = fneg d.uSpec <;> simp [hn]
  have hcandM1' : feVal d.candM1 % prime = fmul d.candSpec sqrtM1 := by
    refine h.candM1.trans (fmul_cong h.cand ?_)
    rw [feVal_feSqrtM1]
    exact Nat.mod_eq_of_lt (by decide)
  rw [h.valXCanon, h.x0]
  by_cases hu : d.chkSpec = d.uSpec
  · have huse : ((1 - d.fl.isU) &&& d.fl.isNegU).toNat = 0 := by
      rw [hisU, ite_eq_left hu]
      simp
    rw [ite_eq_left hu, ite_eq_left huse]
    exact h.cand
  · have h0u : d.fl.isU = 0 := by rw [hisU, ite_eq_right hu]
    have hnu : d.chkSpec = fneg d.uSpec := h.chk_eq_fneg hsq hu
    have huse : ((1 - d.fl.isU) &&& d.fl.isNegU).toNat ≠ 0 := by
      rw [h0u, hisNegU, ite_eq_left hnu]
      decide
    rw [ite_eq_right hu, ite_eq_right huse]
    exact hcandM1'

private theorem edDecodeCore_isSome_of_ok {d : DecodeCoreIn} (h : DecodeCoreHyp d)
    (hok : d.fl.ok.toNat = 1) : d.specOpt.isSome = true := by
  have hfl := ct_decode_flags d.fl h.flagsValid
  rcases hfl.2.mp hok with ⟨hc1, hsq1, hbz0⟩
  have hylt : d.ySpec < prime := h.canIff.mp hc1
  have hynle : ¬(prime ≤ d.ySpec) := by omega
  dsimp only [DecodeCoreIn.specOpt]
  rw [ite_eq_right hynle]
  dsimp only [edDecodeCore]
  have hx1 := edDecodeCore_xCanon h hsq1
  by_cases hu : d.chkSpec = d.uSpec
  · have hx0 : ¬(d.candSpec = 0 ∧ d.sSpec = 1) := by
      rintro ⟨hc0, hs1⟩
      apply hbz0
      have hzx : feVal d.xCanon % prime = 0 := by
        rw [hx1, ite_eq_left hu, hc0]
        simp
      exact ⟨by rw [h.zx, ite_eq_left hzx], by rw [h.sgnv, hs1]⟩
    simp only [beq_iff_eq]
    rw [ite_eq_left hu]
    dsimp only
    simp only [Bool.and_eq_true, beq_iff_eq]
    rw [ite_eq_right hx0]
    rfl
  · have hnu : d.chkSpec = fneg d.uSpec := h.chk_eq_fneg hsq1 hu
    have hx0 : ¬(fmul d.candSpec sqrtM1 = 0 ∧ d.sSpec = 1) := by
      rintro ⟨hc0, hs1⟩
      apply hbz0
      have hzx : feVal d.xCanon % prime = 0 := by
        rw [hx1, ite_eq_right hu, hc0]
        simp
      exact ⟨by rw [h.zx, ite_eq_left hzx], by rw [h.sgnv, hs1]⟩
    simp only [beq_iff_eq]
    rw [ite_eq_right hu, ite_eq_left hnu]
    dsimp only
    simp only [Bool.and_eq_true, beq_iff_eq]
    rw [ite_eq_right hx0]
    rfl

private theorem edDecodeCore_ok_of_isSome {d : DecodeCoreIn} (h : DecodeCoreHyp d)
    (hdec : d.specOpt.isSome = true) : d.fl.ok.toNat = 1 := by
  have hfl := ct_decode_flags d.fl h.flagsValid
  dsimp only [DecodeCoreIn.specOpt] at hdec
  by_cases hyn : prime ≤ d.ySpec
  · rw [ite_eq_left hyn] at hdec
    simp at hdec
  have hc1 : d.fl.canonY.toNat = 1 := h.canIff.mpr (by omega)
  rw [ite_eq_right hyn] at hdec
  dsimp only [edDecodeCore] at hdec
  have hsq1 : d.fl.isU.toNat = 1 ∨ d.fl.isNegU.toNat = 1 := by
    by_cases hu : d.chkSpec = d.uSpec
    · exact Or.inl (by rw [h.isU, ite_eq_left hu])
    · by_cases hnu : d.chkSpec = fneg d.uSpec
      · exact Or.inr (by rw [h.isNegU, ite_eq_left hnu])
      · simp only [beq_iff_eq] at hdec
        rw [ite_eq_right hu, ite_eq_right hnu] at hdec
        simp at hdec
  have hx1 := edDecodeCore_xCanon h hsq1
  have hbz0 : ¬(d.fl.isZeroX.toNat = 1 ∧ d.fl.sign.toNat = 1) := by
    rintro ⟨hz, hs⟩
    have hzx : feVal d.xCanon % prime = 0 := by
      rw [h.zx] at hz
      by_cases h0 : feVal d.xCanon % prime = 0 <;>
        first
        | exact h0
        | simp [h0] at hz
    have hs1 : d.sSpec = 1 := by rw [← h.sgnv, hs]
    by_cases hu : d.chkSpec = d.uSpec
    · have hc0 : d.candSpec = 0 := by rwa [hx1, ite_eq_left hu, Nat.mod_eq_of_lt h.candLt] at hzx
      simp only [beq_iff_eq] at hdec
      rw [ite_eq_left hu] at hdec
      dsimp only at hdec
      simp only [Bool.and_eq_true, beq_iff_eq, hc0, hs1, and_self, ↓reduceIte] at hdec
      simp at hdec
    · have hnu : d.chkSpec = fneg d.uSpec := h.chk_eq_fneg hsq1 hu
      have hc0 : fmul d.candSpec sqrtM1 = 0 := by
        have hlt : fmul d.candSpec sqrtM1 < prime := Nat.mod_lt _ (by decide)
        rwa [hx1, ite_eq_right hu, Nat.mod_eq_of_lt hlt] at hzx
      simp only [beq_iff_eq] at hdec
      rw [ite_eq_right hu, ite_eq_left hnu] at hdec
      dsimp only at hdec
      simp only [Bool.and_eq_true, beq_iff_eq, hc0, hs1, and_self, ↓reduceIte] at hdec
      simp at hdec
  exact hfl.2.mpr ⟨hc1, hsq1, hbz0⟩

/-- Proof-only field equations for a successfully decoded Edwards point `pt`. -/
private structure DecodeSomeFields (d : DecodeCoreIn) (pt : EdPt) : Prop where
  /-- Decoded `x` coordinate after sign adjustment. -/
  xEq : pt.x = if d.x1Spec % 2 ≠ d.sSpec then fneg d.x1Spec else d.x1Spec
  /-- Decoded `y` coordinate equals `d.ySpec`. -/
  yEq : pt.y = d.ySpec
  /-- Decoded `z` coordinate equals `1`. -/
  zEq : pt.z = 1
  /-- Decoded `t` coordinate equals `pt.x * d.ySpec mod p`. -/
  tEq : pt.t = fmul pt.x d.ySpec

private theorem edDecodeCore_some_fields {d : DecodeCoreIn} (h : DecodeCoreHyp d)
    (hok : d.fl.ok.toNat = 1) {pt : EdPt} (hpt : d.specOpt = some pt) : DecodeSomeFields d pt := by
  have hfl := ct_decode_flags d.fl h.flagsValid
  rcases hfl.2.mp hok with ⟨hc1, hsq1, _⟩
  have hynle : ¬(prime ≤ d.ySpec) := by
    have := h.canIff.mp hc1
    omega
  dsimp only [DecodeCoreIn.specOpt] at hpt
  rw [ite_eq_right hynle] at hpt
  dsimp only [edDecodeCore] at hpt
  by_cases hu : d.chkSpec = d.uSpec
  · simp only [beq_iff_eq] at hpt
    rw [ite_eq_left hu] at hpt
    dsimp only at hpt
    simp only [Bool.and_eq_true, beq_iff_eq] at hpt
    split at hpt
    · simp at hpt
    · simp only [Option.some.injEq] at hpt
      subst hpt
      refine ⟨?_, rfl, rfl, rfl⟩
      dsimp only [DecodeCoreIn.x1Spec]
      simp only [hu, ↓reduceIte]
      by_cases hc : d.candSpec % 2 = d.sSpec <;> simp [hc]
  · have hnu : d.chkSpec = fneg d.uSpec := h.chk_eq_fneg hsq1 hu
    simp only [beq_iff_eq] at hpt
    rw [ite_eq_right hu, ite_eq_left hnu] at hpt
    dsimp only at hpt
    simp only [Bool.and_eq_true, beq_iff_eq] at hpt
    split at hpt
    · simp at hpt
    · simp only [Option.some.injEq] at hpt
      subst hpt
      refine ⟨?_, rfl, rfl, rfl⟩
      dsimp only [DecodeCoreIn.x1Spec]
      simp only [hu, ↓reduceIte]
      by_cases hc : fmul d.candSpec sqrtM1 % 2 = d.sSpec <;> simp [hc]

private theorem edDecodeCore_ptMod {d : DecodeCoreIn} (h : DecodeCoreHyp d)
    (hok : d.fl.ok.toNat = 1) :
    PtWeak ⟨d.xCand1, d.y, feOneLit, d.outT⟩ ∧
      ∀ pt, d.specOpt = some pt → ptMod (ptVal ⟨d.xCand1, d.y, feOneLit, d.outT⟩) pt := by
  have hfl := ct_decode_flags d.fl h.flagsValid
  rcases hfl.2.mp hok with ⟨_, hsq1, _⟩
  have hw_x1 : FeWeak d.xCand1 := by
    rw [h.x1]
    split <;>
      first
      | exact feWeak_of_reduced h.redXCanon
      | exact h.wNegX
  refine ⟨⟨hw_x1, feWeak_of_reduced h.redY, feWeak_feOneLit, h.wOutT⟩, ?_⟩
  intro pt hpt
  have hx1 := edDecodeCore_xCanon h hsq1
  have hpt_eq := edDecodeCore_some_fields h hok hpt
  have hx_par : (d.xCanon.l0 &&& 1).toNat = feVal d.xCanon % 2 := by
    rw [feVal_mod_two, UInt64.toNat_and, show (1 : UInt64).toNat = 2 ^ 1 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod]
  have hflip : ((d.xCanon.l0 &&& 1 ^^^ d.fl.sign).toNat = 0) ↔ feVal d.xCanon % 2 = d.sSpec := by
    rw [← h.sgnv, ← hx_par]
    have hs01 : d.fl.sign = 0 ∨ d.fl.sign = 1 := by
      rcases h.sgn01 with hs | hs
      · exact Or.inl (UInt64.toNat_inj.mp hs)
      · exact Or.inr (UInt64.toNat_inj.mp hs)
    rcases u64_and1_bit d.xCanon.l0 with h0 | h1 <;> rcases hs01 with s0 | s1 <;> simp [*]
  have hx2m : feVal d.xCand1 % prime = pt.x % prime := by
    rw [h.x1, hpt_eq.xEq]
    dsimp only [DecodeCoreIn.x1Spec]
    simp only [← hx1]
    by_cases hfl2 : (d.xCanon.l0 &&& 1 ^^^ d.fl.sign).toNat = 0
    · have heq : ¬(feVal d.xCanon % 2 ≠ d.sSpec) := fun hc => hc (hflip.mp hfl2)
      rw [ite_eq_left hfl2, ite_eq_right heq]
    · have hne : feVal d.xCanon % 2 ≠ d.sSpec := fun hc => hfl2 (hflip.mpr hc)
      rw [ite_eq_right hfl2, ite_eq_left hne, h.negX, fneg_mod_out]
  have hym : feVal d.y % prime = pt.y % prime := by rw [h.yv, hpt_eq.yEq]
  have hzm : feVal feOneLit % prime = pt.z % prime := by rw [feVal_feOneLit, hpt_eq.zEq]
  have htm : feVal d.outT % prime = pt.t % prime := by
    rw [h.outT, hpt_eq.tEq]
    refine (fmul_cong hx2m hym).trans ?_
    rw [hpt_eq.yEq, fmul_mod_left, fmul_mod_right, fmul_mod_out]
  exact ⟨hx2m, hym, hzm, htm⟩

/-- Proof-only postcondition bundle connecting `edDecodeCt` to `edDecodeCore`. -/
private structure DecodeBridgeOut (d : DecodeCoreIn) : Prop where
  /-- Validity flag is `0` or `1`. -/
  okBit : d.fl.ok.toNat = 0 ∨ d.fl.ok.toNat = 1
  /-- Validity flag is `1` iff `edDecodeCore` returns `some`. -/
  okIff : d.fl.ok.toNat = 1 ↔ d.specOpt.isSome = true
  /-- On success, the decoded extended point is weak and matches `edDecodeCore`. -/
  ptOk :
    d.fl.ok.toNat = 1 →
      PtWeak ⟨d.xCand1, d.y, feOneLit, d.outT⟩ ∧
        ∀ pt, d.specOpt = some pt → ptMod (ptVal ⟨d.xCand1, d.y, feOneLit, d.outT⟩) pt

private theorem edDecodeCore_bridge {d : DecodeCoreIn} (h : DecodeCoreHyp d) : DecodeBridgeOut d :=
  ⟨(ct_decode_flags d.fl h.flagsValid).1,
    ⟨edDecodeCore_isSome_of_ok h, edDecodeCore_ok_of_isSome h⟩, edDecodeCore_ptMod h⟩

/-- Proof-only unpacked postcondition of `feDecode255`. -/
private structure FeDecode255Out (bs : Arr UInt8 32) (y : Fe) (sign ok : UInt64) : Prop where
  /-- Decoded `y` coordinate is strictly reduced. -/
  redY : FeReduced y
  /-- Sign bit is `0` or `1`. -/
  sgn01 : sign.toNat = 0 ∨ sign.toNat = 1
  /-- Canonical flag is `0` or `1`. -/
  can01 : ok.toNat = 0 ∨ ok.toNat = 1
  /-- Value of `y` equals the low 255 bits of `bs`. -/
  yv : feVal y = leNum bs.toList % 2 ^ 255
  /-- Value of `sign` equals bit 255 of `bs`. -/
  sgnv : sign.toNat = leNum bs.toList / 2 ^ 255
  /-- Canonical flag is `1` iff `y < prime`. -/
  canIff : ok.toNat = 1 ↔ leNum bs.toList % 2 ^ 255 < prime

private theorem feDecode255_unpack {bs : Arr UInt8 32} {y0 y : Fe} {sign0 sign ok : UInt64}
    (h : feDecode255.Post y0 sign0 bs ok y sign) : FeDecode255Out bs y sign ok := by
  dsimp only [feDecode255.Post] at h
  have ⟨hred, hsgn01, hr1⟩ := h
  have ⟨hcan01, hyv, hr2⟩ := hr1
  have ⟨hsgnv, hcanIff⟩ := hr2
  exact ⟨hred, hsgn01, hcan01, hyv, hsgnv, hcanIff⟩

/-- Spec `y^2 - 1 mod p` for RFC 8032 decompression. -/
private def edDecU (y0 : Nat) : Nat :=
  fsub (fmul y0 y0) 1

/-- Spec `d * y^2 + 1 mod p` for RFC 8032 decompression. -/
private def edDecV (y0 : Nat) : Nat :=
  fadd (fmul curveD (fmul y0 y0)) 1

/-- Spec square-root candidate `(u * v^3) * (u * v^7)^((p - 5) / 8) mod p`. -/
private def edDecCand (y0 : Nat) : Nat :=
  let u0 := edDecU y0
  let v0 := edDecV y0
  let v30 := fmul v0 (fmul v0 v0)
  let v70 := fmul v0 (fmul v30 v30)
  fmul (fmul u0 v30) (fpow2523 (fmul u0 v70))

/-- Spec check term `v * cand^2 mod p`. -/
private def edDecChk (y0 : Nat) : Nat :=
  fmul (edDecV y0) (fmul (edDecCand y0) (edDecCand y0))

/-- Intermediate field registers computed during RFC 8032 decompression. This is data. -/
private structure DecodeAlgRegs where
  /-- `y` coordinate. -/
  y : Fe
  /-- `y^2`. -/
  y2 : Fe
  /-- `u = y^2 - 1`. -/
  u : Fe
  /-- `d * y^2`. -/
  dy2 : Fe
  /-- `v = d * y^2 + 1`. -/
  v : Fe
  /-- `v^2`. -/
  v2 : Fe
  /-- `v^3`. -/
  v3 : Fe
  /-- `v^6`. -/
  v6 : Fe
  /-- `v^7`. -/
  v7 : Fe
  /-- `u * v^3`. -/
  uv3 : Fe
  /-- `u * v^7`. -/
  uv7 : Fe
  /-- `(u * v^7)^((p - 5) / 8)`. -/
  pow7 : Fe
  /-- Candidate `x`. -/
  cand : Fe
  /-- `cand^2`. -/
  cand2 : Fe
  /-- Check value `v * cand^2`. -/
  chk : Fe
  /-- Negated `u`. -/
  negU : Fe

/-- Proof-only modular equations linking the field operations in `edDecodeCt`. -/
private structure DecodeAlgHyp (r : DecodeAlgRegs) (y0 : Nat) : Prop where
  /-- `feVal y = y0`. -/
  yv : feVal r.y = y0
  /-- `y2 ≡ y * y`. -/
  y2 : feVal r.y2 % prime = fmul (feVal r.y) (feVal r.y)
  /-- `u ≡ y2 - 1`. -/
  u : feVal r.u % prime = fsub (feVal r.y2) (feVal feOneLit)
  /-- `dy2 ≡ d * y2`. -/
  dy2 : feVal r.dy2 % prime = fmul (feVal feCurveDLit) (feVal r.y2)
  /-- `v ≡ dy2 + 1`. -/
  v : feVal r.v % prime = fadd (feVal r.dy2) (feVal feOneLit)
  /-- `v2 ≡ v * v`. -/
  v2 : feVal r.v2 % prime = fmul (feVal r.v) (feVal r.v)
  /-- `v3 ≡ v * v2`. -/
  v3 : feVal r.v3 % prime = fmul (feVal r.v) (feVal r.v2)
  /-- `v6 ≡ v3 * v3`. -/
  v6 : feVal r.v6 % prime = fmul (feVal r.v3) (feVal r.v3)
  /-- `v7 ≡ v * v6`. -/
  v7 : feVal r.v7 % prime = fmul (feVal r.v) (feVal r.v6)
  /-- `uv3 ≡ u * v3`. -/
  uv3 : feVal r.uv3 % prime = fmul (feVal r.u) (feVal r.v3)
  /-- `uv7 ≡ u * v7`. -/
  uv7 : feVal r.uv7 % prime = fmul (feVal r.u) (feVal r.v7)
  /-- `pow7 ≡ fpow2523 uv7`. -/
  pow7 : feVal r.pow7 % prime = fpow2523 (feVal r.uv7)
  /-- `cand ≡ uv3 * pow7`. -/
  cand : feVal r.cand % prime = fmul (feVal r.uv3) (feVal r.pow7)
  /-- `cand2 ≡ cand * cand`. -/
  cand2 : feVal r.cand2 % prime = fmul (feVal r.cand) (feVal r.cand)
  /-- `chk ≡ v * cand2`. -/
  chk : feVal r.chk % prime = fmul (feVal r.v) (feVal r.cand2)
  /-- `negU ≡ -u`. -/
  negU : feVal r.negU % prime = fneg (feVal r.u)

/-- Proof-only summary of the algebraic check terms for `edDecodeCt`. -/
private structure DecodeAlgOut (u cand chk negU : Fe) (y0 : Nat) : Prop where
  /-- `u ≡ edDecU y0`. -/
  uEq : feVal u % prime = edDecU y0
  /-- `cand ≡ edDecCand y0`. -/
  candEq : feVal cand % prime = edDecCand y0
  /-- `chk ≡ edDecChk y0`. -/
  chkEq : feVal chk % prime = edDecChk y0
  /-- `negU ≡ -edDecU y0`. -/
  negUEq : feVal negU % prime = fneg (edDecU y0)

private theorem edDecodeCt_alg_chain
    {y y2 u dy2 v v2 v3 v6 v7 uv3 uv7 pow7 cand cand2 chk negU : Fe} {y0 : Nat}
    (h :
      DecodeAlgHyp ⟨y, y2, u, dy2, v, v2, v3, v6, v7, uv3, uv7, pow7, cand, cand2, chk, negU⟩ y0) :
    DecodeAlgOut u cand chk negU y0 := by
  have hy2' := h.y2.trans (congrArg (fun t => fmul t t) h.yv)
  have huSpec : feVal u % prime = edDecU y0 :=
    h.u.trans
      ((congrArg (fsub _) feVal_feOneLit).trans (fsub_cong hy2' (Nat.mod_eq_of_lt (by decide))))
  have hdy :=
    h.dy2.trans
      ((congrArg (fun t => fmul t _) feVal_feCurveD).trans
        (fmul_cong (Nat.mod_eq_of_lt (by decide)) hy2'))
  have hvSpec : feVal v % prime = edDecV y0 :=
    h.v.trans
      ((congrArg (fadd _) feVal_feOneLit).trans (fadd_cong hdy (Nat.mod_eq_of_lt (by decide))))
  have hv3Spec := h.v3.trans (fmul_cong hvSpec (h.v2.trans (fmul_cong hvSpec hvSpec)))
  have hv7Spec := h.v7.trans (fmul_cong hvSpec (h.v6.trans (fmul_cong hv3Spec hv3Spec)))
  have hpowMod : ∀ x, fpow2523 x = fpow2523 (x % prime) := fun _ => by
    simp only [fpow2523, Nat.mod_mod]
  have hpow7Spec :=
    h.pow7.trans ((hpowMod _).trans (congrArg fpow2523 (h.uv7.trans (fmul_cong huSpec hv7Spec))))
  have hcandSpec : feVal cand % prime = edDecCand y0 :=
    h.cand.trans (fmul_cong (h.uv3.trans (fmul_cong huSpec hv3Spec)) hpow7Spec)
  have hchkSpec : feVal chk % prime = edDecChk y0 :=
    h.chk.trans (fmul_cong hvSpec (h.cand2.trans (fmul_cong hcandSpec hcandSpec)))
  have hnegU : feVal negU % prime = fneg (edDecU y0) :=
    h.negU.trans ((fneg_mod _).symm.trans (congrArg fneg huSpec))
  exact ⟨huSpec, hcandSpec, hchkSpec, hnegU⟩

/-- Proof-only hypotheses for the trailing constant-time selection steps of `edDecodeCt`. -/
private structure DecodeTailHyp (fl : DecodeFlags)
    (y u cand chk negU candM1 xCand0 xCanon negX xCand1 outT : Fe) : Prop where
  /-- `isU` compares `chk` against `u`. -/
  isU : fl.isU.toNat = if feVal chk % prime = feVal u % prime then 1 else 0
  /-- `isNegU` compares `chk` against `negU`. -/
  isNegU : fl.isNegU.toNat = if feVal chk % prime = feVal negU % prime then 1 else 0
  /-- `candM1 ≡ cand * sqrt(-1)`. -/
  candM1Eq : feVal candM1 % prime = fmul (feVal cand) (feVal feSqrtM1Lit)
  /-- `xCand0` selects `candM1` when `¬isU ∧ isNegU`. -/
  x0 : xCand0 = if ((1 - fl.isU) &&& fl.isNegU).toNat = 0 then cand else candM1
  /-- `xCanon` is strictly reduced. -/
  redXCanon : FeReduced xCanon
  /-- `feVal xCanon < prime`. -/
  ltXCanon : feVal xCanon < prime
  /-- `feVal xCanon = feVal xCand0 % prime`. -/
  valXCanon : feVal xCanon = feVal xCand0 % prime
  /-- `isZeroX` checks `xCanon ≡ 0`. -/
  zx : fl.isZeroX.toNat = if feVal xCanon % prime = 0 then 1 else 0
  /-- `negX` is weakly reduced. -/
  wNegX : FeWeak negX
  /-- `negX ≡ -xCanon`. -/
  negXEq : feVal negX % prime = fneg (feVal xCanon)
  /-- `xCand1` flips sign when parity differs from `sign`. -/
  x1 : xCand1 = if (xCanon.l0 &&& 1 ^^^ fl.sign).toNat = 0 then xCanon else negX
  /-- `outT` is weakly reduced. -/
  wOutT : FeWeak outT
  /-- `outT ≡ xCand1 * y`. -/
  outT : feVal outT % prime = fmul (feVal xCand1) (feVal y)

/-- Postcondition predicate matching `edDecodeCt.Post`. -/
private def EdDecodePost (bs : Arr UInt8 32) (out : ExtPt) (res : UInt64) : Prop :=
  (res.toNat = 0 ∨ res.toNat = 1) ∧
    (res.toNat = 1 ↔ (edDecode bs.toList).isSome = true) ∧
    (res.toNat = 1 → PtWeak out ∧ ∀ pt, edDecode bs.toList = some pt → ptMod (ptVal out) pt)

private theorem edDecodeCt_post {bs : Arr UInt8 32}
    {y u cand chk negU candM1 xCand0 xCanon negX xCand1 outT : Fe}
    {canonY sign isU isNegU isZeroX : UInt64} (hdec : FeDecode255Out bs y sign canonY)
    (halg : DecodeAlgOut u cand chk negU (leNum bs.toList % 2 ^ 255))
    (htail :
      DecodeTailHyp ⟨canonY, sign, isU, isNegU, isZeroX⟩ y u cand chk negU candM1 xCand0 xCanon negX
        xCand1 outT) :
    EdDecodePost bs ⟨xCand1, y, feOneLit, outT⟩
      (canonY &&& (isU ||| isNegU) &&& (1 - (isZeroX &&& sign))) := by
  let y0 := leNum bs.toList % 2 ^ 255
  let d : DecodeCoreIn :=
    { ySpec := y0, sSpec := (bs.toList.getD 31 0).toNat / 128, uSpec := edDecU y0,
      candSpec := edDecCand y0, chkSpec := edDecChk y0, fl := ⟨canonY, sign, isU, isNegU, isZeroX⟩,
      y, cand, candM1, xCand0, xCanon, negX, xCand1, outT }
  have hsign_get : sign.toNat = (bs.toList.getD 31 0).toNat / 128 :=
    hdec.sgnv.trans (leNum32_hi_bit bs.toList (by rw [Vector.length_toList]))
  have hcore :=
    edDecodeCore_bridge (d := d)
      { redY := hdec.redY, sgn01 := hdec.sgn01, can01 := hdec.can01, yv := hdec.yv,
        sgnv := hsign_get, canIff := hdec.canIff, cand := halg.candEq,
        candLt := Nat.mod_lt _ (by decide), isU := by rw [htail.isU, halg.chkEq, halg.uEq],
        isNegU := by rw [htail.isNegU, halg.chkEq, halg.negUEq], candM1 := htail.candM1Eq,
        x0 := htail.x0, redXCanon := htail.redXCanon, ltXCanon := htail.ltXCanon,
        valXCanon := htail.valXCanon, zx := htail.zx, wNegX := htail.wNegX, negX := htail.negXEq,
        x1 := htail.x1, wOutT := htail.wOutT, outT := htail.outT }
  dsimp only [EdDecodePost, edDecode]
  rw [ite_eq_right (by simp [Vector.length_toList])]
  exact ⟨hcore.okBit, hcore.okIff, hcore.ptOk⟩

private theorem edScalarMul_bit01 (s : Arr UInt8 32) {k : Nat} (hk : k < 256) :
    ((s[k / 8]'(by omega)).toUInt64 >>> UInt64.ofNat (k % 8) &&& 1).toNat = 0 ∨
      ((s[k / 8]'(by omega)).toUInt64 >>> UInt64.ofNat (k % 8) &&& 1).toNat = 1 := by
  have hlb := leNum_bit s hk
  rcases Nat.lt_or_ge ((leNum s.toList / 2 ^ k) % 2) 1 with h0 | h1
  · left
    rw [hlb]
    exact Nat.eq_zero_of_le_zero (by omega)
  · right
    rw [hlb]
    have := Nat.mod_lt (leNum s.toList / 2 ^ k) (by decide : 0 < 2)
    omega

/-- Proof-only step evidence for one constant-time double-and-add iteration in `edScalarMul`. -/
private structure EdScalarMulStepHyp (s : Arr UInt8 32) (p out dbl add : ExtPt) (k : Nat) :
    Prop where
  /-- Bit index `k` is below 256. -/
  kLt : k < 256
  /-- Loop invariant before processing bit `k`. -/
  invMod :
    ptMod (edMulLoop (ptVal p) (leNum s.toList) (k + 1) (ptVal out))
      (edMul (leNum s.toList) (ptVal p))
  /-- Doubled accumulator is weak and matches `edDbl`. -/
  dblOk : PtWeak dbl ∧ ptMod (ptVal dbl) (edDbl (ptVal out))
  /-- Added accumulator is weak and matches `edAdd dbl p`. -/
  addOk : PtWeak add ∧ ptMod (ptVal add) (edAdd (ptVal dbl) (ptVal p))

/-- Selected extended point after processing scalar bit `k` in `edScalarMul`. -/
private def edScalarMulNext (s : Arr UInt8 32) (dbl add : ExtPt) (k : Nat) (hk : k < 256) : ExtPt :=
  if ((s[k / 8]'(by omega)).toUInt64 >>> UInt64.ofNat (k % 8) &&& 1).toNat = 0 then dbl else add

private theorem edScalarMul_step {s : Arr UInt8 32} {p out dbl add : ExtPt} {k : Nat}
    (h : EdScalarMulStepHyp s p out dbl add k) :
    PtWeak (edScalarMulNext s dbl add k h.kLt) ∧
      ptMod (edMulLoop (ptVal p) (leNum s.toList) k (ptVal (edScalarMulNext s dbl add k h.kLt)))
        (edMul (leNum s.toList) (ptVal p)) := by
  have hk := h.kLt
  have hlb := leNum_bit s hk
  have hinv2 := h.invMod
  dsimp only [edMulLoop] at hinv2
  dsimp only [edScalarMulNext]
  constructor
  · split
    · exact h.dblOk.1
    · exact h.addOk.1
  · apply ptMod_trans (edMulLoop_ptMod _ _ _ ?_) hinv2
    by_cases hb0 : ((s[k / 8]'(by omega)).toUInt64 >>> UInt64.ofNat (k % 8) &&& 1).toNat = 0
    · have hbne : (leNum s.toList / 2 ^ k) % 2 ≠ 1 := by omega
      rw [ite_eq_left hb0, ite_eq_right hbne]
      exact h.dblOk.2
    · have hb1' : (leNum s.toList / 2 ^ k) % 2 = 1 := by
        have := Nat.mod_lt (leNum s.toList / 2 ^ k) (by decide : 0 < 2)
        omega
      rw [ite_eq_right hb0, ite_eq_left hb1']
      exact ptMod_trans h.addOk.2 (edAdd_ptMod h.dblOk.2 (ptMod_refl _))

section

set_option mp.autoProve false
-- Secrecy label shared by the compiled constant-time Edwards point operations.
variable {ℓ : Secrecy}

-- Write the neutral Edwards25519 point `(0, 1, 1, 0)` into `out`.
public mp def edNeutralCt (out : &mut Labeled ℓ ExtPt) ensures
  PtWeak out' ∧ ptVal out' = edNeutral : Unit := do
  out := ⟨⟨0, 0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩⟩

mp prove edNeutralCt by
  mp_vcgen
  mp_case post =>
    dsimp only [edNeutralCt.Post]
    exact ⟨⟨feWeak_feZeroLit, feWeak_feOneLit, feWeak_feOneLit, feWeak_feZeroLit⟩, rfl⟩

-- Write the Edwards25519 base point `B` into `out`.
public mp def edBaseCt (out : &mut Labeled ℓ ExtPt) ensures PtWeak out' ∧ ptVal out' = edBase :
  Unit := do
  out :=
    ⟨⟨0x62d608f25d51a, 0x412a4b4f6592a, 0x75b7171a4b31d, 0x1ff60527118fe, 0x216936d3cd6e5⟩,
      ⟨0x6666666666658, 0x4cccccccccccc, 0x1999999999999, 0x3333333333333, 0x6666666666666⟩,
      ⟨1, 0, 0, 0, 0⟩,
      ⟨0x68ab3a5b7dda3, 0x00eea2a5eadbb, 0x2af8df483c27e, 0x332b375274732, 0x67875f0fd78b7⟩⟩

mp prove edBaseCt by
  mp_vcgen
  mp_case post =>
    dsimp only [edBaseCt.Post]
    exact ⟨ptWeak_feBase, ptVal_feBase⟩

-- Constant-time conditional move: set `dst` to `src` if `c = 1`, leaving it unchanged if `c = 0`.
public mp def ptCmov (dst : &mut Labeled ℓ ExtPt) (src : &Labeled ℓ ExtPt)
  (c : Labeled ℓ UInt64) requires c = 0 ∨ c = 1 ensures dst' = if c = 0 then dst else src : Unit :=
  do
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
    cases dst
    cases src
    split <;> rfl

-- Constant-time extended point negation `(-X : Y : Z : -T)` into `out`.
public mp def edNegCt (out : &mut Labeled ℓ ExtPt) (p : &Labeled ℓ ExtPt) requires PtWeak p ensures
  PtWeak out' ∧ ptMod (ptVal out') (edNeg (ptVal p)) : Unit := do
  feNeg (&mut out.x) (&p.x)
  out.y := p.y
  out.z := p.z
  feNeg (&mut out.t) (&p.t)

mp prove edNegCt by
  mp_vcgen
  all_goals try dsimp only [edNegCt.Pre, edNegCt.Post, PtWeak, feNeg.Pre, feNeg.Post] at *
  mp_case pre =>
    first
    | exact h_pre.1
    | exact h_pre.2.2.2
  mp_case post =>
    refine ⟨⟨h_feNeg.1, h_pre.2.1, h_pre.2.2.1, h_feNeg_2.1⟩, ?_⟩
    simp only [ptMod, ptVal, edNeg, fneg_mod_out, Nat.mod_mod, h_feNeg.2, h_feNeg_2.2, and_self]

-- Constant-time extended point doubling (`dbl-2008-hwcd`) into `out`.
public mp def edDblCt (out : &mut Labeled ℓ ExtPt) (p : &Labeled ℓ ExtPt) requires PtWeak p ensures
  PtWeak out' ∧ ptMod (ptVal out') (edDbl (ptVal p)) : Unit := do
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
  all_goals
    try
      dsimp only [edDblCt.Pre, edDblCt.Post, PtWeak, feSq.Pre, feSq.Post, feAdd.Pre, feAdd.Post,
        feSub.Pre, feSub.Post, feMul.Pre, feMul.Post] at *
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
    exact
      ⟨h_feMul.2.trans (fmul_cong he hf), h_feMul_2.2.trans (fmul_cong hg hh),
        h_feMul_3.2.trans (fmul_cong hf hg), h_feMul_4.2.trans (fmul_cong he hh)⟩

-- Constant-time unified extended point addition (`add-2008-hwcd-3`) into `out`.
public mp def edAddCt (out : &mut Labeled ℓ ExtPt) (p q : &Labeled ℓ ExtPt) requires
  PtWeak p ∧ PtWeak q ensures PtWeak out' ∧ ptMod (ptVal out') (edAdd (ptVal p) (ptVal q)) : Unit :=
  do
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
  all_goals
    try
      dsimp only [edAddCt.Pre, edAddCt.Post, PtWeak, feSub.Pre, feSub.Post, feMul.Pre, feMul.Post,
        feAdd.Pre, feAdd.Post] at *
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
    have hc :=
      (h_feMul_4.2.trans (fmul_cong htd (rfl : feVal q.t % prime = _))).trans (fmul_mod_right _ _)
    have hd0 := h_feMul_5.2
    have hd := h_feAdd_3.2.trans (fadd_cong hd0 hd0)
    have he := h_feSub_3.2.trans (fsub_cong hb ha)
    have hf := h_feSub_4.2.trans (fsub_cong hd hc)
    have hg := h_feAdd_4.2.trans (fadd_cong hd hc)
    have hh := h_feAdd_5.2.trans (fadd_cong hb ha)
    refine ⟨⟨h_feMul_6.1, h_feMul_7.1, h_feMul_8.1, h_feMul_9.1⟩, ?_⟩
    simp only [ptMod, ptVal, edAdd, fmul_mod_out]
    exact
      ⟨h_feMul_6.2.trans (fmul_cong he hf), h_feMul_7.2.trans (fmul_cong hg hh),
        h_feMul_8.2.trans (fmul_cong hf hg), h_feMul_9.2.trans (fmul_cong he hh)⟩

-- Constant-time projective equality check: `1` iff `X1*Z2 ≡ X2*Z1` and `Y1*Z2 ≡ Y2*Z1 (mod p)`.
public mp def edEqCt (p q : &Labeled ℓ ExtPt) requires PtWeak p ∧ PtWeak q ensures
  result = if edEq (ptVal p) (ptVal q) then 1 else 0 : Labeled ℓ UInt64 := do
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
  all_goals
    try
      dsimp only [edEqCt.Pre, edEqCt.Post, PtWeak, feMul.Pre, feMul.Post, feEq.Pre, feEq.Post] at *
  mp_case pre =>
    first
    | exact ⟨feLoose_of_weak h_pre.1.1, feLoose_of_weak h_pre.2.2.2.1⟩
    | exact ⟨feLoose_of_weak h_pre.2.1, feLoose_of_weak h_pre.1.2.2.1⟩
    | exact ⟨feLoose_of_weak h_pre.1.2.1, feLoose_of_weak h_pre.2.2.2.1⟩
    | exact ⟨feLoose_of_weak h_pre.2.2.1, feLoose_of_weak h_pre.1.2.2.1⟩
    | exact ⟨h_feMul.1, h_feMul_2.1⟩
    | exact ⟨h_feMul_3.1, h_feMul_4.1⟩
  mp_case
    post =>
    rw [UInt64.toNat_and, h_feEq, h_feEq_2, h_feMul.2, h_feMul_2.2, h_feMul_3.2, h_feMul_4.2]
    dsimp only [edEq, ptVal]
    by_cases hx : fmul (feVal p.x) (feVal q.z) = fmul (feVal q.x) (feVal p.z) <;>
      by_cases hy : fmul (feVal p.y) (feVal q.z) = fmul (feVal q.y) (feVal p.z) <;>
      simp [hx, hy]

-- Constant-time 256-bit MSB-to-LSB scalar multiplication `[s]p`.
public mp def edScalarMul (out : &mut Labeled ℓ ExtPt) (s : &Arr (Labeled ℓ UInt8) 32)
  (p : &Labeled ℓ ExtPt) requires PtWeak p ensures
  PtWeak out' ∧ ptMod (ptVal out') (edMul (leNum s.toList) (ptVal p)) : Unit := do
  edNeutralCt (&mut out)
  let mut dbl : Labeled ℓ ExtPt :=
    ⟨⟨0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩⟩
  let mut add : Labeled ℓ ExtPt :=
    ⟨⟨0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩⟩
  for i in 0...<256
      invariant pref _ =>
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
  all_goals
    try
      dsimp only [edScalarMul.Pre, edScalarMul.Post, edNeutralCt.Post, edDblCt.Pre, edDblCt.Post,
        edAddCt.Pre, edAddCt.Post, ptCmov.Pre, ptCmov.Post] at *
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
      rw [Scalar.toNat_u64, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      omega
    first
    | contradiction
    | omega
  mp_case pre =>
    first
    | trivial
    | exact hinv.1
    | exact ⟨h_edDblCt.1, h_pre⟩
    | exact edScalarMul_bit01 s (by omega)
  mp_case loop_step =>
    have hsp := Range.split_usize hsplit
    have hm1 : 256 - pref.length = (255 - i) + 1 := by omega
    have hm2 : 256 - (pref ++ [i]).length = 255 - i := by
      rw [List.length_append, List.length_singleton]
      omega
    have hinv2 := hinv.2
    rw [hm1] at hinv2
    have hstep := edScalarMul_step (s := s) (k := 255 - i) ⟨by omega, hinv2, h_edDblCt, h_edAddCt⟩
    dsimp only [edScalarMulNext] at hstep
    rw [hm2, h_ptCmov]
    exact hstep
  mp_case loop_exit =>
    have hlen := length_range_usize 256
    simp only [hlen, Nat.sub_self, edMulLoop] at hinv
    exact hinv

-- Constant-time RFC 8032 section 5.1.2 encoding of `p` into 32 bytes.
public mp def edEncodeCt (out : &mut Arr (Labeled ℓ UInt8) 32) (p : &Labeled ℓ ExtPt) requires
  PtWeak p ensures out'.toList = edEncode (ptVal p) : Unit := do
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
  all_goals
    try
      dsimp only [edEncodeCt.Pre, edEncodeCt.Post, PtWeak, feInvert.Pre, feInvert.Post, feMul.Pre,
        feMul.Post, feCanon.Pre, feCanon.Post, feEncode.Pre, feEncode.Post] at *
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
    have hbit :=
      u64_bit0_shl7_eq _ (fmul (feVal p.x) (finv (feVal p.z))) (by rw [← feVal_mod_two, hx_eq])
    have hvec31 : ∀ (v : Arr UInt8 32) (h : 31 < 32), v[31] = v.toList[31]'(by simpa using h) :=
      fun _ _ => rfl
    dsimp only [edEncode, ptVal]
    rw [Vector.toList_set, hvec31 _ _]
    simp [hbs, hbit, List.getD, hlen]

-- Constant-time RFC 8032 section 5.1.3 decoding from 32 bytes into `out`, returning `1` iff valid.
public mp def edDecodeCt (out : &mut Labeled ℓ ExtPt) (bs : &Arr (Labeled ℓ UInt8) 32) ensures
  (result = 0 ∨ result = 1) ∧
    (result = 1 ↔ (edDecode bs.toList).isSome = true) ∧
    (result = 1 → PtWeak out' ∧ ∀ pt, edDecode bs.toList = some pt → ptMod (ptVal out') pt) :
  Labeled ℓ UInt64 := do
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
  all_goals
    try
      dsimp only [edDecodeCt.Pre, edDecodeCt.Post, PtWeak, feDecode255.Pre, feSq.Pre, feSq.Post,
        feSub.Pre, feSub.Post, feMul.Pre, feMul.Post, feAdd.Pre, feAdd.Post, fePow2523.Pre,
        fePow2523.Post, feEq.Pre, feEq.Post, feNeg.Pre, feNeg.Post, feCmov.Pre, feCmov.Post,
        feCanon.Pre, feCanon.Post, feIsZero.Pre, feIsZero.Post] at *
  mp_case pre =>
    have hdec := feDecode255_unpack h_feDecode255
    have hw_y := feWeak_of_reduced hdec.redY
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
    | ( rw [h_feCmov]
        split
        · exact h_feMul_6.1
        · exact h_feMul_8.1)
    | exact feWeak_of_reduced h_feCanon.1
    | exact u64_toNat_xor_toNat (u64_and1_toNat _) hdec.sgn01
    | ( refine ⟨feLoose_of_weak ?_, feLoose_of_weak hw_y⟩
        rw [h_feCmov_2]
        split
        · exact feWeak_of_reduced h_feCanon.1
        · exact h_feNeg_2.1)
  mp_case post =>
    have hdec := feDecode255_unpack h_feDecode255
    have halg :=
      edDecodeCt_alg_chain
        ⟨hdec.yv, h_feSq.2, h_feSub.2, h_feMul.2, h_feAdd.2, h_feSq_2.2, h_feMul_2.2, h_feSq_3.2,
          h_feMul_3.2, h_feMul_4.2, h_feMul_5.2, h_fePow2523.2, h_feMul_6.2, h_feSq_4.2,
          h_feMul_7.2, h_feNeg.2⟩
    exact
      edDecodeCt_post hdec halg
        ⟨h_feEq, h_feEq_2, h_feMul_8.2, h_feCmov, h_feCanon.1, h_feCanon.2.1, h_feCanon.2.2,
          h_feIsZero, h_feNeg_2.1, h_feNeg_2.2, h_feCmov_2, h_feMul_9.1, h_feMul_9.2⟩

end

/-! ## Scalar Arithmetic Modulo `orderL` -/

/-- Mathematical value of an 8 × 32-bit-limb scalar. -/
@[expose]
public def scVal (v : Arr UInt64 8) : Nat :=
  val8 v[0].toNat v[1].toNat v[2].toNat v[3].toNat v[4].toNat v[5].toNat v[6].toNat v[7].toNat

/-- Each of the 8 scalar limbs fits in 32 bits. -/
@[expose]
public def Sc8Bound (v : Arr UInt64 8) : Prop :=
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
  | 0 => decide +revert
  | 1 => decide +revert
  | 2 => decide +revert
  | 3 => decide +revert
  | 4 => decide +revert
  | 5 => decide +revert
  | 6 => decide +revert
  | 7 => decide +revert
  | n + 8 => omega

private theorem scPref_eight (v : Arr UInt64 8) : scPref v 8 = scVal v := by
  dsimp only [scPref, scVal, val8]
  simp only [show (0 < 8) = True by decide, show (1 < 8) = True by decide,
    show (2 < 8) = True by decide, show (3 < 8) = True by decide, show (4 < 8) = True by decide,
    show (5 < 8) = True by decide, show (6 < 8) = True by decide, show (7 < 8) = True by decide,
    ↓reduceDIte]
  omega

private theorem scPref_set_le (v : Arr UInt64 8) {i : Nat} (hi : i < 8) (x : UInt64) {k : Nat}
    (hk : k ≤ i) : scPref (v.set i x) k = scPref v k := by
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
        rw [Nat.mul_add, Nat.mul_one] at hmul
        omega
    · have : 2 ^ (32 * k) ≤ 2 ^ (32 * k) * 2 ^ 32 := Nat.le_mul_of_pos_right _ (by decide)
      omega

private theorem scVal_lt (v : Arr UInt64 8) (hv : Sc8Bound v) : scVal v < 2 ^ 256 := by
  rw [← scPref_eight]
  exact scPref_lt hv 8

private theorem scSub_step (x l b : UInt64) (hx : x.toNat < 2 ^ 32) (hl : l.toNat < 2 ^ 32)
    (hb : b = 0 ∨ b = 1) :
    let t := (0x100000000 : UInt64) + x - l - b
    let d := t &&& 0xffffffff
    let b' := (1 : UInt64) - (t >>> 32)
    (b' = 0 ∨ b' = 1) ∧
      d.toNat < 2 ^ 32 ∧ d.toNat + l.toNat + b.toNat = x.toNat + 2 ^ 32 * b'.toNat := by
  have hb_lt : b.toNat ≤ 1 := by rcases hb with rfl | rfl <;> decide
  have h232 : (0x100000000 : UInt64).toNat = 2 ^ 32 := by decide
  have h1 : ((0x100000000 : UInt64) + x).toNat = 2 ^ 32 + x.toNat := by
    rw [u64_add_lt (by omega), h232]
  have h2 : ((0x100000000 : UInt64) + x - l).toNat = 2 ^ 32 + x.toNat - l.toNat := by
    rw [u64_sub_le (by omega), h1]
  have h3 : ((0x100000000 : UInt64) + x - l - b).toNat = 2 ^ 32 + x.toNat - l.toNat - b.toNat := by
    rw [u64_sub_le (by omega), h2]
  let t := (0x100000000 : UInt64) + x - l - b
  have ht_lt : t.toNat < 2 * 2 ^ 32 := by
    rw [h3]
    omega
  have hd : (t &&& 0xffffffff).toNat = t.toNat % 2 ^ 32 := by
    rw [UInt64.toNat_and, show (0xffffffff : UInt64).toNat = 2 ^ 32 - 1 by decide]
    exact Nat.and_two_pow_sub_one_eq_mod _ 32
  have hq : (t >>> 32).toNat = t.toNat / 2 ^ 32 := by
    rw [UInt64.toNat_shiftRight, show (32 : UInt64).toNat % 64 = 32 by decide,
      Nat.shiftRight_eq_div_pow]
  have hq_le : (t >>> 32).toNat ≤ 1 := by
    rw [hq]
    omega
  have h1n : (1 : UInt64).toNat = 1 := rfl
  have hb'_eq : ((1 : UInt64) - (t >>> 32)).toNat = 1 - t.toNat / 2 ^ 32 := by
    rw [u64_sub_le (by omega), hq, h1n]
  have hb'_01 : ((1 : UInt64) - (t >>> 32)) = 0 ∨ ((1 : UInt64) - (t >>> 32)) = 1 := by
    have h0n : (0 : UInt64).toNat = 0 := rfl
    rcases Nat.lt_or_ge ((1 : UInt64) - (t >>> 32)).toNat 1 with h0 | h1'
    · exact Or.inl (UInt64.toNat_inj.mp (by omega))
    · exact Or.inr (UInt64.toNat_inj.mp (by omega))
  have hdiv : t.toNat = t.toNat % 2 ^ 32 + 2 ^ 32 * (t.toNat / 2 ^ 32) := by
    have := Nat.div_add_mod t.toNat (2 ^ 32)
    omega
  have ht3 : t.toNat = 2 ^ 32 + x.toNat - l.toNat - b.toNat := h3
  have hq_nat : t.toNat / 2 ^ 32 ≤ 1 := by
    rw [← hq]
    exact hq_le
  have hmul_q : 2 ^ 32 * (1 - t.toNat / 2 ^ 32) + 2 ^ 32 * (t.toNat / 2 ^ 32) = 2 ^ 32 := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hq_nat, Nat.mul_one]
  refine ⟨hb'_01, ?_, ?_⟩
  · rw [hd]
    exact Nat.mod_lt _ (by decide)
  · rw [hd, hb'_eq]
    omega

private theorem scAdd_step (a b c : UInt64) (ha : a.toNat < 2 ^ 32) (hb : b.toNat < 2 ^ 32)
    (hc : c.toNat < 2) :
    let t := a + b + c
    let d := t &&& 0xffffffff
    let c' := t >>> 32
    c'.toNat < 2 ∧
      d.toNat < 2 ^ 32 ∧ d.toNat + 2 ^ 32 * c'.toNat = a.toNat + b.toNat + c.toNat := by
  have h1 : (a + b).toNat = a.toNat + b.toNat := u64_add_lt (by omega)
  have h2 : (a + b + c).toNat = a.toNat + b.toNat + c.toNat := by rw [u64_add_lt (by omega), h1]
  have hd : ((a + b + c) &&& 0xffffffff).toNat = (a + b + c).toNat % 2 ^ 32 := by
    rw [UInt64.toNat_and, show (0xffffffff : UInt64).toNat = 2 ^ 32 - 1 by decide]
    exact Nat.and_two_pow_sub_one_eq_mod _ 32
  have hc' : ((a + b + c) >>> 32).toNat = (a + b + c).toNat / 2 ^ 32 := by
    rw [UInt64.toNat_shiftRight, show (32 : UInt64).toNat % 64 = 32 by decide,
      Nat.shiftRight_eq_div_pow]
  have hdm := Nat.div_add_mod (a + b + c).toNat (2 ^ 32)
  exact ⟨by omega, by omega, by omega⟩

private theorem scDbl_step (a c : UInt64) (ha : a.toNat < 2 ^ 32) (hc : c.toNat < 2) :
    let t := (a <<< 1) + c
    let d := t &&& 0xffffffff
    let c' := t >>> 32
    c'.toNat < 2 ∧ d.toNat < 2 ^ 32 ∧ d.toNat + 2 ^ 32 * c'.toNat = 2 * a.toNat + c.toNat := by
  have h1 : (a <<< 1).toNat = 2 * a.toNat := by
    rw [UInt64.toNat_shiftLeft, show (1 : UInt64).toNat % 64 = 1 by decide, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by omega)]
    omega
  have h2 : ((a <<< 1) + c).toNat = 2 * a.toNat + c.toNat := by rw [u64_add_lt (by omega), h1]
  have hd : (((a <<< 1) + c) &&& 0xffffffff).toNat = ((a <<< 1) + c).toNat % 2 ^ 32 := by
    rw [UInt64.toNat_and, show (0xffffffff : UInt64).toNat = 2 ^ 32 - 1 by decide]
    exact Nat.and_two_pow_sub_one_eq_mod _ 32
  have hc' : (((a <<< 1) + c) >>> 32).toNat = ((a <<< 1) + c).toNat / 2 ^ 32 := by
    rw [UInt64.toNat_shiftRight, show (32 : UInt64).toNat % 64 = 32 by decide,
      Nat.shiftRight_eq_div_pow]
  have hdm := Nat.div_add_mod ((a <<< 1) + c).toNat (2 ^ 32)
  exact ⟨by omega, by omega, by omega⟩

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
      calc
        v = 256 * (v / 256) + v % 256 := hv1.symm
        _ = 256 * (256 ^ n * (v / 256 / 256 ^ n) + v / 256 % 256 ^ n) + v % 256 := by rw [hv2]
        _ = v % 256 + 256 * (v / 256 % 256 ^ n) + (256 * 256 ^ n) * (v / 256 / 256 ^ n) := by
          rw [Nat.mul_add, Nat.mul_assoc]
          omega
    conv =>
      rhs
      rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

private theorem scVal_div_pow32 (a : Arr UInt64 8) (ha : Sc8Bound a) {q : Nat} (hq : q < 8) :
    (scVal a / 2 ^ (32 * q)) % 2 ^ 32 = a[q].toNat := by
  have h0 := ha 0 (by decide)
  have h1 := ha 1 (by decide)
  have h2 := ha 2 (by decide)
  have h3 := ha 3 (by decide)
  have h4 := ha 4 (by decide)
  have h5 := ha 5 (by decide)
  have h6 := ha 6 (by decide)
  have h7 := ha 7 (by decide)
  dsimp only [scVal, val8]
  match q, hq with
  | 0, _ =>
    simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one]
    omega
  | 1, _ =>
    simp only [show 32 * 1 = 32 by decide]
    omega
  | 2, _ =>
    simp only [show 32 * 2 = 64 by decide]
    omega
  | 3, _ =>
    simp only [show 32 * 3 = 96 by decide]
    omega
  | 4, _ =>
    simp only [show 32 * 4 = 128 by decide]
    omega
  | 5, _ =>
    simp only [show 32 * 5 = 160 by decide]
    omega
  | 6, _ =>
    simp only [show 32 * 6 = 192 by decide]
    omega
  | 7, _ =>
    simp only [show 32 * 7 = 224 by decide]
    omega

private theorem scEncode32_byte (a : Arr UInt64 8) (ha : Sc8Bound a) {i : Nat} (hi : i < 32) :
    ((a[i / 4] >>> ((i % 4 : Nat).toUInt64 * 8)) &&& 0xff).toUInt8 =
      UInt8.ofNat ((scVal a / 256 ^ i) % 256) := by
  have hq : i / 4 < 8 := by omega
  have hr : i % 4 < 4 := Nat.mod_lt _ (by decide)
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h4 : ((i % 4 : Nat).toUInt64).toNat = i % 4 :=
    UInt64.toNat_ofNat_of_lt' (Nat.lt_of_lt_of_le hr (by decide))
  have hsh : ((i % 4 : Nat).toUInt64 * 8).toNat = 8 * (i % 4) := by
    have hlt : ((i % 4 : Nat).toUInt64).toNat * (8 : UInt64).toNat < 2 ^ 64 := by
      rw [h4, h8]
      omega
    rw [u64_mul_lt hlt, h4, h8]
    omega
  have hsh_lt : 8 * (i % 4) < 64 := by omega
  have hval :
    ((a[i / 4] >>> ((i % 4 : Nat).toUInt64 * 8)) &&& 0xff).toNat =
      (a[i / 4].toNat / 2 ^ (8 * (i % 4))) % 256 := by
    rw [UInt64.toNat_and, show (0xff : UInt64).toNat = 2 ^ 8 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod, UInt64.toNat_shiftRight, hsh, Nat.mod_eq_of_lt hsh_lt,
      Nat.shiftRight_eq_div_pow]
  rw [← scVal_div_pow32 a ha hq] at hval
  let x := scVal a / 2 ^ (32 * (i / 4))
  have hpow32 : 2 ^ 32 = 2 ^ (8 * (i % 4)) * (256 * 2 ^ (8 * (3 - i % 4))) := by
    rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_add, ← Nat.pow_add]
    congr 1
    omega
  have h256 : 256 ^ i = 2 ^ (32 * (i / 4)) * 2 ^ (8 * (i % 4)) := by
    rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul, ← Nat.pow_add]
    congr 1
    omega
  have hdiv_x : (x % 2 ^ 32) / 2 ^ (8 * (i % 4)) % 256 = (x / 2 ^ (8 * (i % 4))) % 256 := by
    have hdx := Nat.div_add_mod x (2 ^ 32)
    have hmul :
      2 ^ 32 * (x / 2 ^ 32) =
        2 ^ (8 * (i % 4)) * ((256 * 2 ^ (8 * (3 - i % 4))) * (x / 2 ^ 32)) := by
      rw [← Nat.mul_assoc]
      congr 1
    have hdiv_a :
      x / 2 ^ (8 * (i % 4)) =
        (256 * 2 ^ (8 * (3 - i % 4))) * (x / 2 ^ 32) + (x % 2 ^ 32) / 2 ^ (8 * (i % 4)) := by
      conv =>
        lhs
        rw [← hdx, hmul, Nat.mul_add_div (Nat.pow_pos (by decide : 0 < 2))]
    rw [hdiv_a, Nat.mul_assoc, Nat.mul_add_mod]
  rw [h256, ← Nat.div_div_eq_div_mul]
  apply UInt8.toNat_inj.mp
  rw [UInt64.toNat_toUInt8, UInt8.toNat_ofNat', hval, hdiv_x, show (2 ^ 8 : Nat) = 256 by decide,
    Nat.mod_mod]

private theorem scLtL_post (ge : UInt64) (s : Nat) (h01 : ge.toNat = 0 ∨ ge.toNat = 1)
    (hiff : ge.toNat = 1 ↔ orderL ≤ s) :
    ((1 - ge).toNat = 0 ∨ (1 - ge).toNat = 1) ∧ ((1 - ge).toNat = 1 ↔ s < orderL) := by
  have h1n : (1 : UInt64).toNat = 1 := rfl
  rcases h01 with h0 | h1
  · have h1' : (1 - ge).toNat = 1 := by rw [u64_sub_le (by omega), h1n, h0]
    have hlt : s < orderL := by
      by_cases h : s < orderL
      · exact h
      · have h1e := hiff.mpr (by omega)
        omega
    exact ⟨Or.inr h1', by simp [h1', hlt]⟩
  · have h0' : (1 - ge).toNat = 0 := by rw [u64_sub_le (by omega), h1n, h1]
    have hge : ¬(s < orderL) := by
      have := hiff.mp h1
      omega
    exact ⟨Or.inl h0', by simp [h0', hge]⟩

private theorem u8_clamp_lo (x : UInt8) : (x &&& 248).toNat = x.toNat / 8 * 8 := by
  have hall :
    (List.range 256).all (fun k => ((UInt8.ofNat k &&& 248).toNat == k / 8 * 8)) = true := by
    decide +kernel
  have hm := List.all_eq_true.mp hall x.toNat (List.mem_range.mpr x.toNat_lt)
  simpa [UInt8.ofNat_toNat] using hm

private theorem u8_clamp_hi (x : UInt8) : ((x &&& 127) ||| 64).toNat = x.toNat % 64 + 64 := by
  have hall :
    (List.range 256).all (fun k => (((UInt8.ofNat k &&& 127) ||| 64).toNat == k % 64 + 64)) =
      true := by
    decide +kernel
  have hm := List.all_eq_true.mp hall x.toNat (List.mem_range.mpr x.toNat_lt)
  simpa [UInt8.ofNat_toNat] using hm

private theorem leNum32_split (w : Vector UInt8 32) :
    leNum w.toList =
      w[0].toNat + 256 * leNum (w.toList.drop 1 |>.take 30) + 2 ^ 248 * w[31].toNat := by
  have hmid_len : (w.toList.drop 1 |>.take 30).length = 30 := by simp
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
    conv =>
      lhs
      rw [hd0]
      rhs
      rw [← ht, hlast]
  have hcons : ∀ (b : UInt8) (bs : List UInt8), leNum (b :: bs) = b.toNat + 256 * leNum bs :=
    fun _ _ => rfl
  conv =>
    lhs
    rw [h0]
  rw [hcons, leNum_append, hmid_len]
  simp only [leNum, List.foldr_cons, List.foldr_nil, show (256 : Nat) ^ 30 = 2 ^ 240 by decide]
  omega

private theorem clampScalar_arith (b0 mid b31 : Nat) (hb0 : b0 < 256) (hmid : mid < 2 ^ 240)
    (_hb31 : b31 < 256) :
    b0 / 8 * 8 + 256 * mid + 2 ^ 248 * (b31 % 64 + 64) =
      (b0 + 256 * mid + 2 ^ 248 * b31) % 2 ^ 255 / 8 * 8 % 2 ^ 254 + 2 ^ 254 := by
  have h255 : (2 ^ 255 : Nat) = 2 ^ 248 * 128 := by decide
  have h254 : (2 ^ 254 : Nat) = 2 ^ 248 * 64 := by decide
  have h248 : (2 ^ 248 : Nat) = 256 * 2 ^ 240 := by decide
  have h245 : (2 ^ 248 : Nat) = 8 * 2 ^ 245 := by decide
  have hm_lt : b0 + 256 * mid < 2 ^ 248 := by omega
  have hlo_lt : b0 / 8 * 8 + 256 * mid < 2 ^ 248 := by omega
  have hb31_eq : b31 = b31 % 128 + 128 * (b31 / 128) := by
    have := Nat.div_add_mod b31 128
    omega
  have hmod255_lt : b0 + 256 * mid + 2 ^ 248 * (b31 % 128) < 2 ^ 255 := by omega
  have hmod255 :
    (b0 + 256 * mid + 2 ^ 248 * b31) % 2 ^ 255 = b0 + 256 * mid + 2 ^ 248 * (b31 % 128) := by
    have hsplit :
      b0 + 256 * mid + 2 ^ 248 * b31 =
        (b0 + 256 * mid + 2 ^ 248 * (b31 % 128)) + 2 ^ 255 * (b31 / 128) := by
      omega
    rw [hsplit, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hmod255_lt]
  have hdiv8 :
    (b0 + 256 * mid + 2 ^ 248 * (b31 % 128)) / 8 * 8 =
      b0 / 8 * 8 + 256 * mid + 2 ^ 248 * (b31 % 128) := by
    have hd :
      (b0 + 256 * mid + 2 ^ 248 * (b31 % 128)) / 8 = b0 / 8 + 32 * mid + 2 ^ 245 * (b31 % 128) := by
      have hs :
        b0 + 256 * mid + 2 ^ 248 * (b31 % 128) =
          b0 % 8 + 8 * (b0 / 8 + 32 * mid + 2 ^ 245 * (b31 % 128)) := by
        omega
      rw [hs, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt (Nat.mod_lt b0 (by decide)),
        Nat.zero_add]
    rw [hd]
    omega
  have hb64_mod : b31 % 128 % 64 = b31 % 64 := Nat.mod_mod_of_dvd b31 (by decide : 64 ∣ 128)
  have hmod254_lt : b0 / 8 * 8 + 256 * mid + 2 ^ 248 * (b31 % 64) < 2 ^ 254 := by omega
  have hin :
    b0 / 8 * 8 + 256 * mid + 2 ^ 248 * (b31 % 128) =
      (b0 / 8 * 8 + 256 * mid + 2 ^ 248 * (b31 % 64)) + 2 ^ 254 * (b31 % 128 / 64) := by
    have := Nat.div_add_mod (b31 % 128) 64
    omega
  rw [hmod255, hdiv8, hin, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hmod254_lt, Nat.mul_add, ←
    h254]
  simp only [Nat.add_assoc]

private theorem clampScalar_bytes_eq (v : Vector UInt8 32) :
    let v1 := v.set 0 (v[0] &&& 248)
    let v2 := v1.set 31 ((v1[31] &&& 127) ||| 64)
    leNum v2.toList = clampScalar v.toList := by
  intro v1 v2
  have hmid_len : (v.toList.drop 1 |>.take 30).length = 30 := by simp
  have hmid_lt : leNum (v.toList.drop 1 |>.take 30) < 2 ^ 240 := by
    have h := leNum_lt (v.toList.drop 1 |>.take 30)
    rw [hmid_len, show (256 : Nat) ^ 30 = 2 ^ 240 by decide] at h
    exact h
  have hmid2 : (v2.toList.drop 1 |>.take 30) = (v.toList.drop 1 |>.take 30) := by
    refine List.ext_getElem (by simp) fun i hi _ => ?_
    simp only [List.length_take, List.length_drop, Vector.length_toList] at hi
    simp only [List.getElem_take, List.getElem_drop, Vector.getElem_toList, v2, v1,
      Vector.getElem_set]
    have h0 : (0 : Nat) ≠ 1 + i := by omega
    have h31 : (31 : Nat) ≠ 1 + i := by omega
    simp [h0, h31]
  have hv2_0 : v2[0] = v[0] &&& 248 := by simp [v2, v1]
  have hv2_31 : v2[31] = (v[31] &&& 127) ||| 64 := by simp [v2, v1]
  dsimp only [clampScalar]
  rw [leNum32_split v, leNum32_split v2, hmid2, hv2_0, hv2_31, u8_clamp_lo, u8_clamp_hi]
  exact
    clampScalar_arith v[0].toNat (leNum (v.toList.drop 1 |>.take 30)) v[31].toNat v[0].toNat_lt
      hmid_lt v[31].toNat_lt

private theorem scPref_set_add (v : Arr UInt64 8) {q : Nat} (hq : q < 8) (d : UInt64)
    (hadd : (v[q] + d).toNat = v[q].toNat + d.toNat) :
    scPref (v.set q (v[q] + d)) 8 = scPref v 8 + 2 ^ (32 * q) * d.toNat := by
  have hgen :
    ∀ k,
      scPref (v.set q (v[q] + d)) k = scPref v k + if q < k then 2 ^ (32 * q) * d.toNat else 0 := by
    intro k
    induction k with
    | zero => simp [scPref]
    | succ k ih =>
      simp only [scPref, ih]
      by_cases hqk : q = k
      · subst hqk
        simp only [dite_eq_left hq, Vector.getElem_set_self, hadd, Nat.mul_add,
          ite_eq_right (Nat.lt_irrefl q), ite_eq_left (Nat.lt_succ_self q)]
        omega
      · have hlt : (q < k + 1) ↔ (q < k) := by omega
        simp only [hlt]
        by_cases hk8 : k < 8
        · simp only [dite_eq_left hk8, Vector.getElem_set, ite_eq_right hqk]
          omega
        · simp only [dite_eq_right hk8]
          omega
  rw [hgen 8, ite_eq_left hq]

/-- Loop invariant for decoding 32 little-endian bytes into an 8-limb scalar. -/
private def ScDecodeInv (out : Arr UInt64 8) (bs : Arr UInt8 32) (i : Nat) : Prop :=
  (∀ j (hj : j < 8), out[j].toNat < 2 ^ (8 * min 4 (i - 4 * j))) ∧
    scPref out 8 = leNum (bs.toList.take i)

/-- One byte-accumulation step of `scDecode32` on the 8-limb scalar buffer `out`. -/
private def scDecodeStepVec (out : Arr UInt64 8) (bs : Arr UInt8 32) (i : Nat) (hi : i < 32) :
    Arr UInt64 8 :=
  out.set (i / 4) (out[i / 4] + bs[i].toUInt64 <<< (UInt64.ofNat (i % 4) * 8))

private theorem scDecode_byte_shift (b : UInt8) {k : Nat} (hk : k < 4) :
    (b.toUInt64 <<< (UInt64.ofNat k * 8)).toNat = b.toNat * 2 ^ (8 * k) := by
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h4 : (UInt64.ofNat k).toNat = k :=
    UInt64.toNat_ofNat_of_lt' (Nat.lt_of_lt_of_le hk (by decide))
  have hsh : (UInt64.ofNat k * 8).toNat = 8 * k := by
    have hlt : (UInt64.ofNat k).toNat * (8 : UInt64).toNat < 2 ^ 64 := by
      rw [h4, h8]
      omega
    rw [u64_mul_lt hlt, h4, h8]
    omega
  have hsh_mod : (UInt64.ofNat k * 8).toNat % 64 = 8 * k := by
    rw [hsh]
    exact Nat.mod_eq_of_lt (by omega)
  have h232 : 2 ^ 8 * 2 ^ (8 * k) ≤ 2 ^ 32 := by
    rw [← Nat.pow_add, Nat.pow_le_pow_iff_right (by decide)]
    omega
  have hlt32 : b.toNat * 2 ^ (8 * k) < 2 ^ 32 :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right b.toNat_lt (Nat.two_pow_pos _)) h232
  rw [UInt64.toNat_shiftLeft, hsh_mod, Nat.shiftLeft_eq, UInt8.toNat_toUInt64]
  exact Nat.mod_eq_of_lt (Nat.lt_trans hlt32 (by decide))

private theorem scDecode32_step (out : Arr UInt64 8) (bs : Arr UInt8 32) {i : Nat} (hi : i < 32)
    (hinv : ScDecodeInv out bs i) : ScDecodeInv (scDecodeStepVec out bs i hi) bs (i + 1) := by
  have hi8 : i / 4 < 8 := by omega
  have hb_eq := scDecode_byte_shift bs[i] (k := i % 4) (Nat.mod_lt _ (by decide))
  have hcur_lt : out[i / 4].toNat < 2 ^ (8 * (i % 4)) := by
    have h := hinv.1 (i / 4) hi8
    rwa [show min 4 (i - 4 * (i / 4)) = i % 4 by omega] at h
  have hsum_lt : out[i / 4].toNat + bs[i].toNat * 2 ^ (8 * (i % 4)) < 2 ^ (8 * (i % 4 + 1)) := by
    have h256 : 256 * 2 ^ (8 * (i % 4)) = 2 ^ (8 * (i % 4 + 1)) := by
      rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_add]
      congr 1
      omega
    calc
      out[i / 4].toNat + bs[i].toNat * 2 ^ (8 * (i % 4)) <
          2 ^ (8 * (i % 4)) + bs[i].toNat * 2 ^ (8 * (i % 4)) :=
        Nat.add_lt_add_right hcur_lt _
      _ = (bs[i].toNat + 1) * 2 ^ (8 * (i % 4)) := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      _ ≤ 256 * 2 ^ (8 * (i % 4)) := Nat.mul_le_mul_right _ bs[i].toNat_lt
      _ = 2 ^ (8 * (i % 4 + 1)) := h256
  have hpow32 : 2 ^ (8 * (i % 4 + 1)) ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) (by omega)
  have hadd_lt :
    out[i / 4].toNat + (bs[i].toUInt64 <<< (UInt64.ofNat (i % 4) * 8)).toNat < 2 ^ 64 := by
    rw [hb_eq]
    exact Nat.lt_trans (Nat.lt_of_lt_of_le hsum_lt hpow32) (by decide)
  have hadd := u64_add_lt hadd_lt
  dsimp only [scDecodeStepVec, ScDecodeInv]
  constructor
  · intro j hj
    rw [Vector.getElem_set]
    by_cases hji : j = i / 4
    · subst hji
      rw [ite_eq_left rfl, hadd, hb_eq, show min 4 (i + 1 - 4 * (i / 4)) = i % 4 + 1 by omega]
      exact hsum_lt
    · rw [ite_eq_right (fun h => hji h.symm)]
      have hle : min 4 (i - 4 * j) ≤ min 4 (i + 1 - 4 * j) := by omega
      exact
        Nat.lt_of_lt_of_le (hinv.1 j hj)
          (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 8 hle))
  · have h256 : 256 ^ i = 2 ^ (32 * (i / 4)) * 2 ^ (8 * (i % 4)) := by
      rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul, ← Nat.pow_add]
      congr 1
      omega
    have hiLen : i < bs.toList.length := by
      rw [Vector.length_toList]
      exact hi
    rw [scPref_set_add out hi8 _ hadd, hb_eq, hinv.2, leNum_take_succ bs.toList hiLen,
      Vector.getElem_toList, h256,
      show
        2 ^ (32 * (i / 4)) * (bs[i].toNat * 2 ^ (8 * (i % 4))) =
          (2 ^ (32 * (i / 4)) * 2 ^ (8 * (i % 4))) * bs[i].toNat
        by ac_rfl]

private theorem scBound_zero8 : Sc8Bound (Vector.mk { toList := [0, 0, 0, 0, 0, 0, 0, 0] } rfl) :=
  fun j hj => by
  match j with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => decide +revert
  | _ + 8 => omega

private theorem scByte_shift_lt {i : Nat} (_hi : i < 32) :
    ((UInt64.ofNat (i % 4)) * 8).toNat < 64 := by
  have _hsz32 : (32 : Nat) < UInt64.size := by decide
  have h4 : (UInt64.ofNat (i % 4)).toNat = i % 4 := UInt64.toNat_ofNat_of_lt' (by omega)
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hlt : (UInt64.ofNat (i % 4)).toNat * (8 : UInt64).toNat < 2 ^ 64 := by
    rw [h4, h8]
    omega
  rw [u64_mul_lt hlt, h4, h8]
  omega

private theorem scBit01 {n : Nat} (s : Arr UInt8 n) {k : Nat} (hk : k < 8 * n) :
    ((s[k / 8]'(by omega)).toUInt64 >>> UInt64.ofNat (k % 8) &&& 1).toNat = 0 ∨
      ((s[k / 8]'(by omega)).toUInt64 >>> UInt64.ofNat (k % 8) &&& 1).toNat = 1 := by
  have hlb := leNum_bit s hk
  rcases Nat.lt_or_ge ((leNum s.toList / 2 ^ k) % 2) 1 with h0 | h1
  · left
    rw [hlb]
    exact Nat.eq_zero_of_le_zero (by omega)
  · right
    rw [hlb]
    have := Nat.mod_lt (leNum s.toList / 2 ^ k) (by decide : 0 < 2)
    omega

private theorem u64_one_sub_bit01 {b : UInt64} (hb : b = 0 ∨ b = 1) :
    (1 - b).toNat = 0 ∨ (1 - b).toNat = 1 := by
  rcases hb with rfl | rfl
  · right
    decide
  · left
    decide

/-- Loop invariant for conditional subtraction `x - orderL` in `scCondSubL`. -/
private def ScCondSubInv (x diff : Arr UInt64 8) (borrow : UInt64) (n : Nat) : Prop :=
  (borrow = 0 ∨ borrow = 1) ∧
    Sc8Bound diff ∧ scPref diff n + scPref orderLVec n = scPref x n + 2 ^ (32 * n) * borrow.toNat

/-- Updated difference limbs after limb step `i` of `scCondSubL`. -/
private def scCondSubDiff (x diff : Arr UInt64 8) (borrow : UInt64) (i : Nat) (hi : i < 8) :
    Arr UInt64 8 :=
  diff.set i (((0x100000000 : UInt64) + x[i] - orderLVec[i] - borrow) &&& 0xffffffff)

/-- Updated borrow bit after limb step `i` of `scCondSubL`. -/
private def scCondSubBorrow (x : Arr UInt64 8) (borrow : UInt64) (i : Nat) (hi : i < 8) : UInt64 :=
  (1 : UInt64) - (((0x100000000 : UInt64) + x[i] - orderLVec[i] - borrow) >>> 32)

private theorem scCondSubL_step {x diff : Arr UInt64 8} {borrow : UInt64} {i : Nat} (hi : i < 8)
    (hx : Sc8Bound x) (hinv : ScCondSubInv x diff borrow i) :
    ScCondSubInv x (scCondSubDiff x diff borrow i hi) (scCondSubBorrow x borrow i hi) (i + 1) := by
  have hs := scSub_step x[i] orderLVec[i] borrow (hx i hi) (scBound_orderL i hi) hinv.1
  dsimp only [ScCondSubInv, scCondSubDiff, scCondSubBorrow]
  refine ⟨hs.1, ?_, ?_⟩
  · intro j hj
    rw [Vector.getElem_set]
    split <;>
      first
      | exact hs.2.1
      | exact hinv.2.1 j hj
  · dsimp only [scPref]
    simp only [dite_eq_left hi]
    rw [scPref_set_le diff hi _ (Nat.le_refl _), Vector.getElem_set_self]
    have hpow : 2 ^ (32 * (i + 1)) = 2 ^ (32 * i) * 2 ^ 32 := by
      rw [Nat.mul_add, Nat.mul_one, Nat.pow_add]
    rw [hpow]
    have hstep := hs.2.2
    have hinv_sum := hinv.2.2
    let dv := (((0x100000000 : UInt64) + x[i] - orderLVec[i] - borrow) &&& 0xffffffff).toNat
    let bv :=
      ((1 : UInt64) - (((0x100000000 : UInt64) + x[i] - orderLVec[i] - borrow) >>> 32)).toNat
    change dv + orderLVec[i].toNat + borrow.toNat = x[i].toNat + 2 ^ 32 * bv at hstep
    change scPref diff i + scPref orderLVec i = scPref x i + 2 ^ (32 * i) * borrow.toNat at hinv_sum
    change
      scPref diff i + 2 ^ (32 * i) * dv + (scPref orderLVec i + 2 ^ (32 * i) * orderLVec[i].toNat) =
        scPref x i + 2 ^ (32 * i) * x[i].toNat + 2 ^ (32 * i) * 2 ^ 32 * bv
    calc
      scPref diff i + 2 ^ (32 * i) * dv + (scPref orderLVec i + 2 ^ (32 * i) * orderLVec[i].toNat) =
          (scPref diff i + scPref orderLVec i) + 2 ^ (32 * i) * (dv + orderLVec[i].toNat) :=
        by
        simp only [Nat.mul_add]
        omega
      _ = (scPref x i + 2 ^ (32 * i) * borrow.toNat) + 2 ^ (32 * i) * (dv + orderLVec[i].toNat) :=
        by rw [hinv_sum]
      _ = scPref x i + 2 ^ (32 * i) * (dv + orderLVec[i].toNat + borrow.toNat) := by
        simp only [Nat.mul_add]
        omega
      _ = scPref x i + 2 ^ (32 * i) * (x[i].toNat + 2 ^ 32 * bv) := by rw [hstep]
      _ = scPref x i + 2 ^ (32 * i) * x[i].toNat + 2 ^ (32 * i) * 2 ^ 32 * bv := by
        simp only [Nat.mul_add, Nat.mul_assoc]
        omega

/-- Postcondition predicate matching `scCondSubL.Post`. -/
private def ScCondSubPost (x out : Arr UInt64 8) (ge : UInt64) : Prop :=
  (ge.toNat = 0 ∨ ge.toNat = 1) ∧
    (ge.toNat = 1 ↔ orderL ≤ scVal x) ∧
    Sc8Bound out ∧ scVal out = if orderL ≤ scVal x then scVal x - orderL else scVal x

private theorem scCondSubL_exit {x diff : Arr UInt64 8} {borrow : UInt64} (hx : Sc8Bound x)
    (hinv : ScCondSubInv x diff borrow 8) :
    ScCondSubPost x (if (1 - borrow).toNat = 0 then x else diff) (1 - borrow) := by
  dsimp only [ScCondSubInv] at hinv
  rw [scPref_eight, scPref_eight, scPref_eight, scVal_orderL] at hinv
  have hdx := scVal_lt diff hinv.2.1
  have hxx := scVal_lt x hx
  have hge01 := u64_one_sub_bit01 hinv.1
  have hge_iff : (1 - borrow).toNat = 1 ↔ orderL ≤ scVal x := by
    rcases hinv.1 with rfl | rfl
    · have hge1 : ((1 : UInt64) - 0).toNat = 1 := by decide
      have h0 : (0 : UInt64).toNat = 0 := rfl
      dsimp only [orderL] at *
      omega
    · have hge0 : ((1 : UInt64) - 1).toNat = 0 := by decide
      have h1 : (1 : UInt64).toNat = 1 := rfl
      dsimp only [orderL] at *
      omega
  refine ⟨hge01, hge_iff, ?_, ?_⟩
  · split <;>
      first
      | exact hx
      | exact hinv.2.1
  · by_cases hle : orderL ≤ scVal x
    · have h1 : (1 - borrow).toNat = 1 := hge_iff.mpr hle
      rw [ite_eq_right (by omega), ite_eq_left hle]
      rcases hinv.1 with rfl | rfl
      · have h0 : (0 : UInt64).toNat = 0 := rfl
        dsimp only [orderL] at *
        omega
      · have : ((1 : UInt64) - 1).toNat = 0 := by decide
        omega
    · have h0 : (1 - borrow).toNat = 0 := by
        rcases hge01 with h | h
        · exact h
        · exact absurd (hge_iff.mp h) hle
      rw [ite_eq_left h0, ite_eq_right hle]

/-- Loop invariant for 8-limb scalar addition in `scAddModL`. -/
private def ScAddInv (a b sum : Arr UInt64 8) (carry : UInt64) (n : Nat) : Prop :=
  carry.toNat < 2 ∧
    Sc8Bound sum ∧ scPref sum n + 2 ^ (32 * n) * carry.toNat = scPref a n + scPref b n

/-- Updated sum limbs after limb step `i` of `scAddModL`. -/
private def scAddSum (a b sum : Arr UInt64 8) (carry : UInt64) (i : Nat) (hi : i < 8) :
    Arr UInt64 8 :=
  sum.set i ((a[i] + b[i] + carry) &&& 0xffffffff)

/-- Updated carry after limb step `i` of `scAddModL`. -/
private def scAddCarry (a b : Arr UInt64 8) (carry : UInt64) (i : Nat) (hi : i < 8) : UInt64 :=
  (a[i] + b[i] + carry) >>> 32

/-- Proof-only limb-step hypotheses for `scAddModL`. -/
private structure ScAddStepHyp (a b sum : Arr UInt64 8) (carry : UInt64) (i : Nat) : Prop where
  /-- Left operand limbs fit in 32 bits. -/
  boundA : Sc8Bound a
  /-- Right operand limbs fit in 32 bits. -/
  boundB : Sc8Bound b
  /-- Addition loop invariant holds through limb `i`. -/
  inv : ScAddInv a b sum carry i

private theorem scAddModL_step {a b sum : Arr UInt64 8} {carry : UInt64} {i : Nat} (hi : i < 8)
    (h : ScAddStepHyp a b sum carry i) :
    ScAddInv a b (scAddSum a b sum carry i hi) (scAddCarry a b carry i hi) (i + 1) := by
  have hs := scAdd_step a[i] b[i] carry (h.boundA i hi) (h.boundB i hi) h.inv.1
  dsimp only [ScAddInv, scAddSum, scAddCarry]
  refine ⟨hs.1, ?_, ?_⟩
  · intro j hj
    rw [Vector.getElem_set]
    split <;>
      first
      | exact hs.2.1
      | exact h.inv.2.1 j hj
  · have hset :
      scPref (sum.set i ((a[i] + b[i] + carry) &&& 0xffffffff)) (i + 1) =
        scPref sum i + 2 ^ (32 * i) * ((a[i] + b[i] + carry) &&& 0xffffffff).toNat := by
      dsimp only [scPref]
      rw [scPref_set_le _ hi _ (Nat.le_refl _), dite_eq_left hi, Vector.getElem_set_self]
    have ha1 : scPref a (i + 1) = scPref a i + 2 ^ (32 * i) * a[i].toNat := by
      dsimp only [scPref]
      rw [dite_eq_left hi]
    have hb1 : scPref b (i + 1) = scPref b i + 2 ^ (32 * i) * b[i].toNat := by
      dsimp only [scPref]
      rw [dite_eq_left hi]
    rw [hset, ha1, hb1,
      show 2 ^ (32 * (i + 1)) = 2 ^ (32 * i) * 2 ^ 32 by rw [Nat.mul_add, Nat.mul_one, Nat.pow_add]]
    have hinv_s := h.inv.2.2
    let lo := ((a[i] + b[i] + carry) &&& 0xffffffff).toNat
    let hiw := ((a[i] + b[i] + carry) >>> 32).toNat
    have hstep' : lo + 2 ^ 32 * hiw = a[i].toNat + b[i].toNat + carry.toNat := hs.2.2
    change
      scPref sum i + 2 ^ (32 * i) * lo + 2 ^ (32 * i) * 2 ^ 32 * hiw =
        scPref a i + 2 ^ (32 * i) * a[i].toNat + (scPref b i + 2 ^ (32 * i) * b[i].toNat)
    calc
      scPref sum i + 2 ^ (32 * i) * lo + 2 ^ (32 * i) * 2 ^ 32 * hiw =
          scPref sum i + 2 ^ (32 * i) * (lo + 2 ^ 32 * hiw) :=
        by
        simp only [Nat.mul_add, Nat.mul_assoc]
        omega
      _ = scPref sum i + 2 ^ (32 * i) * (a[i].toNat + b[i].toNat + carry.toNat) := by rw [hstep']
      _ =
          (scPref sum i + 2 ^ (32 * i) * carry.toNat) + 2 ^ (32 * i) * a[i].toNat +
            2 ^ (32 * i) * b[i].toNat :=
        by
        simp only [Nat.mul_add]
        omega
      _ = scPref a i + scPref b i + 2 ^ (32 * i) * a[i].toNat + 2 ^ (32 * i) * b[i].toNat := by
        rw [hinv_s]
      _ = scPref a i + 2 ^ (32 * i) * a[i].toNat + (scPref b i + 2 ^ (32 * i) * b[i].toNat) := by
        omega

/-- Postcondition predicate matching `scAddModL.Post`. -/
private def ScAddPost (a b out : Arr UInt64 8) : Prop :=
  Sc8Bound out ∧ scVal out < orderL ∧ scVal out = (scVal a + scVal b) % orderL

/-- Proof-only exit hypotheses for `scAddModL` after `scCondSubL`. -/
private structure ScAddExitHyp (a b sum out : Arr UInt64 8) (carry : UInt64) : Prop where
  /-- Left operand value is below `orderL`. -/
  ltA : scVal a < orderL
  /-- Right operand value is below `orderL`. -/
  ltB : scVal b < orderL
  /-- Addition loop invariant holds after all 8 limbs. -/
  inv : ScAddInv a b sum carry 8
  /-- Conditional subtraction output limbs fit in 32 bits. -/
  boundOut : Sc8Bound out
  /-- Conditional subtraction output equals `sum - orderL` when `orderL ≤ scVal sum`. -/
  valOut : scVal out = if orderL ≤ scVal sum then scVal sum - orderL else scVal sum

private theorem scAddModL_exit {a b sum out : Arr UInt64 8} {carry : UInt64}
    (h : ScAddExitHyp a b sum out carry) : ScAddPost a b out := by
  have hinv := h.inv
  dsimp only [ScAddInv] at hinv
  rw [scPref_eight, scPref_eight, scPref_eight] at hinv
  have hsum : scVal sum = scVal a + scVal b := by
    have hs := hinv.2.2
    have hlt : scVal a + scVal b < 2 ^ 256 := by
      have := two_mul_orderL_lt
      have := h.ltA
      have := h.ltB
      dsimp only [orderL] at *
      omega
    have hc : carry.toNat = 0 := by
      by_cases hnz : carry.toNat = 0
      · exact hnz
      · exfalso
        have h1 : carry.toNat = 1 := by
          have := hinv.1
          omega
        rw [h1, Nat.mul_one] at hs
        have : (2 ^ (32 * 8) : Nat) = 2 ^ 256 := by decide
        omega
    rw [hc, Nat.mul_zero, Nat.add_zero] at hs
    exact hs
  have hlt2 : scVal sum < 2 * orderL := by
    have := h.ltA
    have := h.ltB
    dsimp only [orderL] at *
    omega
  refine ⟨h.boundOut, ?_, ?_⟩
  · rw [h.valOut]
    dsimp only [orderL] at *
    split <;> omega
  · rw [h.valOut, hsum]
    by_cases hle : orderL ≤ scVal a + scVal b
    · rw [ite_eq_left hle, Nat.mod_eq_sub_mod hle]
      have hlt : scVal a + scVal b - orderL < orderL := by
        dsimp only [orderL] at *
        omega
      exact (Nat.mod_eq_of_lt hlt).symm
    · rw [ite_eq_right hle]
      have hlt : scVal a + scVal b < orderL := by
        dsimp only [orderL] at *
        omega
      exact (Nat.mod_eq_of_lt hlt).symm

/-- Loop invariant for 8-limb scalar doubling in `scDblBitModL`. -/
private def ScDblInv (acc dbl : Arr UInt64 8) (bit carry : UInt64) (n : Nat) : Prop :=
  carry.toNat < 2 ∧
    Sc8Bound dbl ∧ scPref dbl n + 2 ^ (32 * n) * carry.toNat = 2 * scPref acc n + bit.toNat

/-- Updated doubled limbs after limb step `i` of `scDblBitModL`. -/
private def scDblArr (acc dbl : Arr UInt64 8) (carry : UInt64) (i : Nat) (hi : i < 8) :
    Arr UInt64 8 :=
  dbl.set i (((acc[i] <<< 1) + carry) &&& 0xffffffff)

/-- Updated carry after limb step `i` of `scDblBitModL`. -/
private def scDblCarry (acc : Arr UInt64 8) (carry : UInt64) (i : Nat) (hi : i < 8) : UInt64 :=
  ((acc[i] <<< 1) + carry) >>> 32

private theorem scDblBitModL_step {acc dbl : Arr UInt64 8} {bit carry : UInt64} {i : Nat}
    (hi : i < 8) (hacc : Sc8Bound acc) (hinv : ScDblInv acc dbl bit carry i) :
    ScDblInv acc (scDblArr acc dbl carry i hi) bit (scDblCarry acc carry i hi) (i + 1) := by
  have hs := scDbl_step acc[i] carry (hacc i hi) hinv.1
  dsimp only [ScDblInv, scDblArr, scDblCarry]
  refine ⟨hs.1, ?_, ?_⟩
  · intro j hj
    rw [Vector.getElem_set]
    split <;>
      first
      | exact hs.2.1
      | exact hinv.2.1 j hj
  · have hset :
      scPref (dbl.set i (((acc[i] <<< 1) + carry) &&& 0xffffffff)) (i + 1) =
        scPref dbl i + 2 ^ (32 * i) * (((acc[i] <<< 1) + carry) &&& 0xffffffff).toNat := by
      dsimp only [scPref]
      rw [scPref_set_le _ hi _ (Nat.le_refl _), dite_eq_left hi, Vector.getElem_set_self]
    have ha1 : scPref acc (i + 1) = scPref acc i + 2 ^ (32 * i) * acc[i].toNat := by
      dsimp only [scPref]
      rw [dite_eq_left hi]
    rw [hset, ha1,
      show 2 ^ (32 * (i + 1)) = 2 ^ (32 * i) * 2 ^ 32 by rw [Nat.mul_add, Nat.mul_one, Nat.pow_add]]
    have hinv_s := hinv.2.2
    have hstep := hs.2.2
    let lo := (((acc[i] <<< 1) + carry) &&& 0xffffffff).toNat
    let hiw := (((acc[i] <<< 1) + carry) >>> 32).toNat
    change lo + 2 ^ 32 * hiw = 2 * acc[i].toNat + carry.toNat at hstep
    change
      scPref dbl i + 2 ^ (32 * i) * lo + 2 ^ (32 * i) * 2 ^ 32 * hiw =
        2 * (scPref acc i + 2 ^ (32 * i) * acc[i].toNat) + bit.toNat
    calc
      scPref dbl i + 2 ^ (32 * i) * lo + 2 ^ (32 * i) * 2 ^ 32 * hiw =
          scPref dbl i + 2 ^ (32 * i) * (lo + 2 ^ 32 * hiw) :=
        by
        simp only [Nat.mul_add, Nat.mul_assoc]
        omega
      _ = scPref dbl i + 2 ^ (32 * i) * (2 * acc[i].toNat + carry.toNat) := by rw [hstep]
      _ = (scPref dbl i + 2 ^ (32 * i) * carry.toNat) + 2 ^ (32 * i) * (2 * acc[i].toNat) := by
        simp only [Nat.mul_add]
        omega
      _ = 2 * scPref acc i + bit.toNat + 2 * (2 ^ (32 * i) * acc[i].toNat) := by
        rw [hinv_s,
          show 2 ^ (32 * i) * (2 * acc[i].toNat) = 2 * (2 ^ (32 * i) * acc[i].toNat) by ac_rfl]
      _ = 2 * (scPref acc i + 2 ^ (32 * i) * acc[i].toNat) + bit.toNat := by omega

/-- Postcondition predicate matching `scDblBitModL.Post`. -/
private def ScDblPost (acc out : Arr UInt64 8) (bit : UInt64) : Prop :=
  Sc8Bound out ∧ scVal out < orderL ∧ scVal out = (2 * scVal acc + bit.toNat) % orderL

/-- Proof-only exit hypotheses for `scDblBitModL` after `scCondSubL`. -/
private structure ScDblExitHyp (acc dbl out : Arr UInt64 8) (bit carry : UInt64) : Prop where
  /-- Accumulator value is below `orderL`. -/
  ltAcc : scVal acc < orderL
  /-- Incoming bit is `0` or `1`. -/
  bit01 : bit.toNat = 0 ∨ bit.toNat = 1
  /-- Doubling loop invariant holds after all 8 limbs. -/
  inv : ScDblInv acc dbl bit carry 8
  /-- Conditional subtraction output limbs fit in 32 bits. -/
  boundOut : Sc8Bound out
  /-- Conditional subtraction output equals `dbl - orderL` when `orderL ≤ scVal dbl`. -/
  valOut : scVal out = if orderL ≤ scVal dbl then scVal dbl - orderL else scVal dbl

private theorem scDblBitModL_exit {acc dbl out : Arr UInt64 8} {bit carry : UInt64}
    (h : ScDblExitHyp acc dbl out bit carry) : ScDblPost acc out bit := by
  have hinv := h.inv
  dsimp only [ScDblInv] at hinv
  rw [scPref_eight, scPref_eight] at hinv
  have hbit : bit.toNat ≤ 1 := by rcases h.bit01 with hb | hb <;> omega
  have hdbl : scVal dbl = 2 * scVal acc + bit.toNat := by
    have hs := hinv.2.2
    have hlt : 2 * scVal acc + bit.toNat < 2 ^ 256 := by
      have := two_mul_orderL_lt
      have := h.ltAcc
      dsimp only [orderL] at *
      omega
    have hc : carry.toNat = 0 := by
      by_cases hnz : carry.toNat = 0
      · exact hnz
      · exfalso
        have h1 : carry.toNat = 1 := by
          have := hinv.1
          omega
        rw [h1, Nat.mul_one] at hs
        have : (2 ^ (32 * 8) : Nat) = 2 ^ 256 := by decide
        omega
    rw [hc, Nat.mul_zero, Nat.add_zero] at hs
    exact hs
  refine ⟨h.boundOut, ?_, ?_⟩
  · rw [h.valOut]
    have := h.ltAcc
    dsimp only [orderL] at *
    split <;> omega
  · rw [h.valOut, hdbl]
    have := h.ltAcc
    by_cases hle : orderL ≤ 2 * scVal acc + bit.toNat
    · rw [ite_eq_left hle, Nat.mod_eq_sub_mod hle]
      have hlt : 2 * scVal acc + bit.toNat - orderL < orderL := by
        dsimp only [orderL] at *
        omega
      exact (Nat.mod_eq_of_lt hlt).symm
    · rw [ite_eq_right hle]
      have hlt : 2 * scVal acc + bit.toNat < orderL := by
        dsimp only [orderL] at *
        omega
      exact (Nat.mod_eq_of_lt hlt).symm

private theorem scReduce64_step (h : Arr UInt8 64) {prev out : Arr UInt64 8} {k : Nat}
    (hk : k < 512) (hprev : scVal prev = (leNum h.toList / 2 ^ (k + 1)) % orderL)
    (hdbl :
      scVal out =
        (2 * scVal prev + ((h[k / 8]'(by omega)).toUInt64 >>> UInt64.ofNat (k % 8) &&& 1).toNat) %
          orderL) :
    scVal out = (leNum h.toList / 2 ^ k) % orderL := by
  have hlb := leNum_bit h (by omega : k < 8 * 64)
  rw [hdbl, hprev, hlb]
  let q := leNum h.toList / 2 ^ k
  have hq_def : leNum h.toList / 2 ^ k = q := rfl
  have hq2 : leNum h.toList / 2 ^ (k + 1) = q / 2 := by rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul]
  rw [hq2, hq_def, Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod,
    Nat.div_add_mod]

/-- Proof-only step evidence for one constant-time bit iteration in `scMulModL`. -/
private structure ScMulStepHyp (a out dbl add : Arr UInt64 8) (s : Arr UInt8 32) (k : Nat) :
    Prop where
  /-- Bit index `k` is below 256. -/
  kLt : k < 256
  /-- Loop invariant value before processing bit `k`. -/
  invVal : scVal out = ((leNum s.toList / 2 ^ (k + 1)) * scVal a) % orderL
  /-- Doubled accumulator limbs fit in 32 bits. -/
  dblBound : Sc8Bound dbl
  /-- Doubled accumulator value is below `orderL`. -/
  dblLt : scVal dbl < orderL
  /-- Doubled accumulator equals `2 * out mod orderL`. -/
  dblVal : scVal dbl = (2 * scVal out + 0) % orderL
  /-- Added accumulator limbs fit in 32 bits. -/
  addBound : Sc8Bound add
  /-- Added accumulator value is below `orderL`. -/
  addLt : scVal add < orderL
  /-- Added accumulator equals `(dbl + a) mod orderL`. -/
  addVal : scVal add = (scVal dbl + scVal a) % orderL

/-- Proof-only loop invariant for one bit step of `scMulModL`. -/
private structure ScMulInv (a out : Arr UInt64 8) (s : Arr UInt8 32) (k : Nat) : Prop where
  /-- Accumulator limbs fit in 32 bits. -/
  bound : Sc8Bound out
  /-- Accumulator value is below `orderL`. -/
  ltL : scVal out < orderL
  /-- Accumulator value equals the shifted scalar product modulo `orderL`. -/
  valEq : scVal out = ((leNum s.toList / 2 ^ k) * scVal a) % orderL

/-- Selected accumulator after processing scalar bit `k` in `scMulModL`. -/
private def scMulNext (s : Arr UInt8 32) (dbl add : Arr UInt64 8) (k : Nat) (hk : k < 256) :
    Arr UInt64 8 :=
  if ((s[k / 8]'(by omega)).toUInt64 >>> UInt64.ofNat (k % 8) &&& 1).toNat = 0 then dbl else add

private theorem scMulModL_step {a out dbl add : Arr UInt64 8} {s : Arr UInt8 32} {k : Nat}
    (h : ScMulStepHyp a out dbl add s k) : ScMulInv a (scMulNext s dbl add k h.kLt) s k := by
  have hk := h.kLt
  have hlb := leNum_bit s (by omega : k < 8 * 32)
  let q := leNum s.toList / 2 ^ k
  have hq_def : leNum s.toList / 2 ^ k = q := rfl
  have hq2 : leNum s.toList / 2 ^ (k + 1) = q / 2 := by rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul]
  have hdbl := h.dblVal
  rw [Nat.add_zero, h.invVal, hq2, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc] at hdbl
  dsimp only [scMulNext]
  refine ⟨?_, ?_, ?_⟩
  · split <;>
      first
      | exact h.dblBound
      | exact h.addBound
  · split <;>
      first
      | exact h.dblLt
      | exact h.addLt
  · rw [hq_def]
    by_cases hb0 : q % 2 = 0
    · have hb0n : ((s[k / 8]'(by omega)).toUInt64 >>> UInt64.ofNat (k % 8) &&& 1).toNat = 0 := by
        rw [hlb]
        exact hb0
      rw [ite_eq_left hb0n, hdbl]
      conv =>
        rhs
        rw [show q = 2 * (q / 2) by omega]
    · have hb1n : ((s[k / 8]'(by omega)).toUInt64 >>> UInt64.ofNat (k % 8) &&& 1).toNat = 1 := by
        have := Nat.mod_lt q (by decide : 0 < 2)
        rw [hlb]
        omega
      have hq1 : q = 2 * (q / 2) + 1 := by
        have := Nat.mod_lt q (by decide : 0 < 2)
        omega
      have hqmul : q * scVal a = 2 * (q / 2) * scVal a + scVal a := by
        conv =>
          lhs
          rw [hq1, Nat.add_mul, Nat.one_mul]
      rw [ite_eq_right (by omega), h.addVal, hdbl, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, hqmul]

/-- Loop invariant for copying `(rBytes, sigS)` into the 64-byte signature buffer in `edSign`. -/
private def EdSignCopyInv (sig : Arr UInt8 64) (rBytes sigS : Arr UInt8 32) (n : Nat) : Prop :=
  ∀ j (hj : j < 32), j < n → sig[j] = rBytes[j] ∧ sig[32 + j] = sigS[j]

private theorem edSign_copy_step {sig : Arr UInt8 64} {rBytes sigS : Arr UInt8 32} {i : Nat}
    (hi : i < 32) (hinv : EdSignCopyInv sig rBytes sigS i) :
    EdSignCopyInv ((sig.set i rBytes[i]).set (32 + i) sigS[i]) rBytes sigS (i + 1) := by
  intro j hj hlt
  simp only [Vector.getElem_set]
  by_cases hji : j = i
  · subst j
    refine ⟨?_, ?_⟩
    · rw [ite_eq_right (by omega), ite_eq_left rfl]
    · rw [ite_eq_left rfl]
  · refine ⟨?_, ?_⟩
    · rw [ite_eq_right (by omega), ite_eq_right (fun h => hji h.symm)]
      exact (hinv j hj (by omega)).1
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      exact (hinv j hj (by omega)).2

/-- Loop invariant for splitting a 64-byte signature into `(rBytes, sBytes)` in `edVerify`. -/
private def EdVerifySplitInv (rBytes sBytes : Arr UInt8 32) (sig : Arr UInt8 64) (n : Nat) : Prop :=
  ∀ j (hj : j < 32), j < n → rBytes[j] = sig[j] ∧ sBytes[j] = sig[32 + j]

private theorem edVerify_split_step {rBytes sBytes : Arr UInt8 32} {sig : Arr UInt8 64} {i : Nat}
    (hi : i < 32) (hinv : EdVerifySplitInv rBytes sBytes sig i) :
    EdVerifySplitInv (rBytes.set i sig[i]) (sBytes.set i sig[32 + i]) sig (i + 1) := by
  intro j hj hlt
  simp only [Vector.getElem_set]
  by_cases hji : j = i
  · subst j
    rw [ite_eq_left rfl, ite_eq_left rfl]
    exact ⟨rfl, rfl⟩
  · rw [ite_eq_right (fun h => hji h.symm), ite_eq_right (fun h => hji h.symm)]
    exact hinv j hj (by omega)

private theorem edVerify_split_lists {rBytes sBytes : Arr UInt8 32} {sig : Arr UInt8 64}
    (hinv : EdVerifySplitInv rBytes sBytes sig 32) :
    rBytes.toList = sig.toList.take 32 ∧ sBytes.toList = sig.toList.drop 32 := by
  constructor
  · refine List.ext_getElem (by simp) fun j hj _ => ?_
    have hj32 : j < 32 := by simpa using hj
    rw [Vector.getElem_toList, List.getElem_take, Vector.getElem_toList]
    exact (hinv j hj32 hj32).1
  · refine List.ext_getElem (by simp) fun j hj _ => ?_
    have hj32 : j < 32 := by simpa using hj
    rw [Vector.getElem_toList, List.getElem_drop, Vector.getElem_toList]
    exact (hinv j hj32 hj32).2

/-- Inputs and intermediate points of `edVerify`'s algebraic verification bridge. This is data. -/
private structure EdVerifyIn where
  /-- Public key bytes. -/
  pk : Arr UInt8 32
  /-- Signature `R` bytes. -/
  rBytes : Arr UInt8 32
  /-- Signature `S` bytes. -/
  sBytes : Arr UInt8 32
  /-- Full 64-byte signature. -/
  sig : Arr UInt8 64
  /-- Message byte list. -/
  msg : List UInt8
  /-- Decoded public key point before conditional move. -/
  ptA0 : ExtPt
  /-- Decoded signature point `R` before conditional move. -/
  ptR0 : ExtPt
  /-- Neutral point used as fallback on failed decoding. -/
  neut : ExtPt
  /-- Scalar multiple `[s]B`. -/
  lhs : ExtPt
  /-- Scalar multiple `[k]A`. -/
  kA : ExtPt
  /-- Right-hand side `R + [k]A`. -/
  rhs : ExtPt
  /-- Negated right-hand side `-(R + [k]A)`. -/
  nrhs : ExtPt
  /-- Difference `[s]B - (R + [k]A)`. -/
  diff : ExtPt
  /-- First doubling `2 * diff`. -/
  d1 : ExtPt
  /-- Second doubling `4 * diff`. -/
  d2 : ExtPt
  /-- Third doubling `8 * diff`. -/
  d4 : ExtPt
  /-- Flag `1` iff `pk` decoded. -/
  okPk : UInt64
  /-- Flag `1` iff `rBytes` decoded. -/
  okR : UInt64
  /-- Flag `1` iff `leNum sBytes < orderL`. -/
  okS : UInt64
  /-- Flag `1` iff `d4` equals neutral. -/
  eqNeut : UInt64

/-- Proof-only postcondition bundle for `edVerify`'s algebraic verification bridge. -/
private structure EdVerifyBridgeHyp (v : EdVerifyIn) : Prop where
  /-- Split `rBytes` equals first 32 bytes of `sig`. -/
  rList : v.rBytes.toList = v.sig.toList.take 32
  /-- Split `sBytes` equals last 32 bytes of `sig`. -/
  sList : v.sBytes.toList = v.sig.toList.drop 32
  /-- Public key decoding postcondition. -/
  decPk : EdDecodePost v.pk v.ptA0 v.okPk
  /-- Signature `R` decoding postcondition. -/
  decR : EdDecodePost v.rBytes v.ptR0 v.okR
  /-- `okS` is a bit. -/
  okSBit : v.okS.toNat = 0 ∨ v.okS.toNat = 1
  /-- `okS = 1` iff `leNum sBytes < orderL`. -/
  okSIff : v.okS.toNat = 1 ↔ leNum v.sBytes.toList < orderL
  /-- `lhs` matches `edMul s edBase`. -/
  lhsMod : ptMod (ptVal v.lhs) (edMul (leNum v.sBytes.toList) edBase)
  /-- `kA` matches `edMul (k % orderL) ptA`. -/
  kAMod :
    ptMod (ptVal v.kA)
      (edMul (leNum (sha512Spec (v.rBytes.toList ++ v.pk.toList ++ v.msg)) % orderL)
        (ptVal (if (1 - v.okPk).toNat = 0 then v.ptA0 else v.neut)))
  /-- `rhs` matches `edAdd ptR kA`. -/
  rhsMod :
    ptMod (ptVal v.rhs)
      (edAdd (ptVal (if (1 - v.okR).toNat = 0 then v.ptR0 else v.neut)) (ptVal v.kA))
  /-- `nrhs` matches `edNeg rhs`. -/
  nrhsMod : ptMod (ptVal v.nrhs) (edNeg (ptVal v.rhs))
  /-- `diff` matches `edAdd lhs nrhs`. -/
  diffMod : ptMod (ptVal v.diff) (edAdd (ptVal v.lhs) (ptVal v.nrhs))
  /-- `d1` matches `edDbl diff`. -/
  d1Mod : ptMod (ptVal v.d1) (edDbl (ptVal v.diff))
  /-- `d2` matches `edDbl d1`. -/
  d2Mod : ptMod (ptVal v.d2) (edDbl (ptVal v.d1))
  /-- `d4` matches `edDbl d2`. -/
  d4Mod : ptMod (ptVal v.d4) (edDbl (ptVal v.d2))
  /-- `eqNeut` compares `d4` against `edNeutral`. -/
  eqNeutVal : v.eqNeut.toNat = if edEq (ptVal v.d4) edNeutral = true then 1 else 0

/-- Postcondition predicate matching `edVerify.Post`. -/
private def EdVerifyPost (pk : Arr UInt8 32) (msg : List UInt8) (sig : Arr UInt8 64)
    (res : UInt64) : Prop :=
  (res.toNat = 0 ∨ res.toNat = 1) ∧ (res.toNat = 1 ↔ edVerifySpec pk.toList msg sig.toList = true)

/-- Proof-only witness that both `pk` and `rBytes` decoded successfully in `edVerify`. -/
private structure EdVerifyDecOk (v : EdVerifyIn) (decA decR : EdPt) : Prop where
  /-- Decoding `pk` returns `some decA`. -/
  decPkEq : edDecode v.pk.toList = some decA
  /-- Decoding `rBytes` returns `some decR`. -/
  decREq : edDecode v.rBytes.toList = some decR
  /-- Public key decode flag is `1`. -/
  okPkOne : v.okPk.toNat = 1
  /-- Signature `R` decode flag is `1`. -/
  okROne : v.okR.toNat = 1

private theorem edVerify_d4_eq {v : EdVerifyIn} (h : EdVerifyBridgeHyp v) {decA decR : EdPt}
    (hdec : EdVerifyDecOk v decA decR) :
    edEq (ptVal v.d4) edNeutral =
      edEq
        (edDbl
          (edDbl
            (edDbl
              (edAdd (edMul (leNum v.sBytes.toList) edBase)
                (edNeg
                  (edAdd decR
                    (edMul (leNum (sha512Spec (v.rBytes.toList ++ v.pk.toList ++ v.msg)) % orderL)
                      decA)))))))
        edNeutral := by
  have hptA :=
    ptMod_cmov_decode (n := v.neut) h.decPk.1 hdec.okPkOne
      ((h.decPk.2.2 hdec.okPkOne).2 decA hdec.decPkEq)
  have hptR :=
    ptMod_cmov_decode (n := v.neut) h.decR.1 hdec.okROne
      ((h.decR.2.2 hdec.okROne).2 decR hdec.decREq)
  have hkA := ptMod_trans h.kAMod (edMul_ptMod _ hptA)
  have hrhs := ptMod_trans h.rhsMod (edAdd_ptMod hptR hkA)
  have hdiff :=
    ptMod_trans h.diffMod (edAdd_ptMod h.lhsMod (ptMod_trans h.nrhsMod (edNeg_ptMod hrhs)))
  have hd4 :=
    ptMod_trans h.d4Mod
      (edDbl_ptMod (ptMod_trans h.d2Mod (edDbl_ptMod (ptMod_trans h.d1Mod (edDbl_ptMod hdiff)))))
  exact edEq_ptMod hd4 (ptMod_refl edNeutral)

private theorem edVerify_post_bridge {pk rBytes sBytes : Arr UInt8 32} {sig : Arr UInt8 64}
    {msg : List UInt8} {ptA0 ptR0 neut lhs kA rhs nrhs diff d1 d2 d4 : ExtPt}
    {okPk okR okS eqNeut : UInt64}
    (h :
      EdVerifyBridgeHyp
        ⟨pk, rBytes, sBytes, sig, msg, ptA0, ptR0, neut, lhs, kA, rhs, nrhs, diff, d1, d2, d4, okPk,
          okR, okS, eqNeut⟩) :
    EdVerifyPost pk msg sig (okPk &&& okR &&& okS &&& eqNeut) := by
  have hand := ct_and4_bit h.decPk.1 h.decR.1 h.okSBit (eq01_of_ite h.eqNeutVal)
  refine ⟨hand.1, hand.2.trans ?_⟩
  dsimp only [edVerifySpec]
  rw [ite_eq_right (by simp [Vector.length_toList]), ← h.rList, ← h.sList]
  constructor
  · intro hall
    have ⟨hokA, hokR, hrest⟩ := hall
    have ⟨hokS, heq⟩ := hrest
    obtain ⟨decA, hdecA⟩ := Option.isSome_iff_exists.mp (h.decPk.2.1.mp hokA)
    obtain ⟨decR, hdecR⟩ := Option.isSome_iff_exists.mp (h.decR.2.1.mp hokR)
    have hlt : ¬(orderL ≤ leNum sBytes.toList) := Nat.not_le_of_lt (h.okSIff.mp hokS)
    rw [hdecA, hdecR]
    dsimp only
    rw [ite_eq_right hlt]
    exact
      (edVerify_d4_eq h ⟨hdecA, hdecR, hokA, hokR⟩).symm.trans
        (bool_true_of_ite_eq_one h.eqNeutVal heq)
  · intro hv
    cases hda : edDecode pk.toList with
    | none =>
      rw [hda] at hv
      simp at hv
    | some decA =>
      cases hdr : edDecode rBytes.toList with
      | none =>
        rw [hda, hdr] at hv
        simp at hv
      | some decR =>
        rw [hda, hdr] at hv
        dsimp only at hv
        by_cases hle : orderL ≤ leNum sBytes.toList
        · rw [ite_eq_left hle] at hv
          simp at hv
        · rw [ite_eq_right hle] at hv
          have hokA : okPk.toNat = 1 := h.decPk.2.1.mpr (by simp [hda])
          have hokR : okR.toNat = 1 := h.decR.2.1.mpr (by simp [hdr])
          have hokS : okS.toNat = 1 := h.okSIff.mpr (Nat.lt_of_not_le hle)
          exact
            ⟨hokA, hokR, hokS,
              ite_eq_one_of_bool_true h.eqNeutVal
                ((edVerify_d4_eq h ⟨hda, hdr, hokA, hokR⟩).trans hv)⟩

private theorem scCmov_step {dst cur src : Arr UInt64 8} {c : UInt64} {i : Nat} (hi : i < 8)
    (hc : c.toNat = 0 ∨ c.toNat = 1)
    (hinv :
      ∀ j (hj : j < 8), cur[j] = if j < i then (if c = 0 then dst[j] else src[j]) else dst[j]) :
    ∀ j (hj : j < 8),
      (cur.set i (((0 - c) &&& (cur[i] ^^^ src[i])) ^^^ cur[i]))[j] =
        if j < i + 1 then (if c = 0 then dst[j] else src[j]) else dst[j] := by
  have hcb : c = 0 ∨ c = 1 := by
    rcases hc with h | h
    · exact Or.inl (UInt64.toNat_inj.mp h)
    · exact Or.inr (UInt64.toNat_inj.mp h)
  intro j hj
  rw [Vector.getElem_set]
  by_cases hji : j = i
  · subst hji
    simp only [↓reduceIte, show j < j + 1 by omega]
    have h0 : cur[j] = dst[j] := by
      have h := hinv j hj
      rw [ite_eq_right (Nat.lt_irrefl _)] at h
      exact h
    rw [h0, ct_xor_select c hcb]
  · rw [ite_eq_right (fun h => hji h.symm), hinv j hj]
    by_cases hlt : j < i
    · rw [ite_eq_left hlt, ite_eq_left (by omega : j < i + 1)]
    · rw [ite_eq_right hlt, ite_eq_right (by omega : ¬(j < i + 1))]

private theorem edVerify_kA_mod {kScal : Arr UInt8 32} {v : Nat} {ptA kA : ExtPt}
    (h1 : kScal.toList = leBytes 32 v) (h2 : leNum kScal.toList = v)
    (h3 : ptMod (ptVal kA) (edMul (leNum (leBytes 32 v)) (ptVal ptA))) :
    ptMod (ptVal kA) (edMul v (ptVal ptA)) := by rwa [← h1, h2] at h3

private theorem edSign_drop32 {sk : Arr UInt8 32} {h : Arr UInt8 64}
    (hh : h.toList = sha512Spec sk.toList) :
    List.take (64 - 32) (List.drop 32 (sha512Spec sk.toList)) =
      List.drop 32 (sha512Spec sk.toList) := by
  rw [List.take_of_length_le]
  rw [List.length_drop, ← hh]
  simp

section

set_option mp.autoProve false
-- Secrecy label shared by the compiled constant-time scalar and Ed25519 protocol operations.
variable {ℓ : Secrecy}

-- Constant-time conditional overwrite of an 8-limb scalar (`if c = 0 then dst else src`).
public mp def scCmov (dst : &mut Arr (Labeled ℓ UInt64) 8) (src : &Arr (Labeled ℓ UInt64) 8)
  (c : Labeled ℓ UInt64) requires c = 0 ∨ c = 1 ensures dst' = if c = 0 then dst else src : Unit :=
  do
  let mask := 0 -% c
  for i in 0...<8
      invariant pref _ =>
      ∀ j (hj : j < 8),
        dst'[j] = if j < pref.length then (if c = 0 then dst[j] else src[j]) else dst[j] do
    dst[i] := (mask &&& (dst[i] ^^^ src[i])) ^^^ dst[i]

mp prove scCmov by
  mp_vcgen
  all_goals try dsimp only [scCmov.Pre, scCmov.Post] at *
  mp_case loop_entry => grind
  mp_case obligation.loop_step =>
    exfalso
    have := Range.split_usize hsplit
    try simp only [Scalar.toNat_usize] at *
    omega
  mp_case loop_step =>
    have hsp := Range.split_usize hsplit
    rw [List.length_append, List.length_singleton, ← hsp.1]
    rw [← hsp.1] at hinv
    exact scCmov_step (by omega) h_pre hinv
  mp_case loop_exit =>
    have hlen := length_range_usize 8
    rw [hlen] at hinv
    split
    · rename_i hc0
      have hcu : c = 0 := by
        first
        | exact hc0
        | exact UInt64.toNat_inj.mp hc0
      exact
        Vector.ext fun j hj => by
          have h := hinv j hj
          rw [ite_eq_left hj, ite_eq_left hcu] at h
          exact h
    · rename_i hne
      have hcne : c ≠ 0 := fun h => by
        apply hne
        subst h
        first
        | rfl
        | exact rfl
      exact
        Vector.ext fun j hj => by
          have h := hinv j hj
          rw [ite_eq_left hj, ite_eq_right hcne] at h
          exact h

-- Constant-time conditional subtraction of `orderL` (`x ← x - L` if `L ≤ x`), returning `1` iff `L ≤ x`.
public mp def scCondSubL (x : &mut Arr (Labeled ℓ UInt64) 8) requires Sc8Bound x ensures
  (result = 0 ∨ result = 1) ∧
    (result = 1 ↔ orderL ≤ scVal x) ∧
    Sc8Bound x' ∧ scVal x' = if orderL ≤ scVal x then scVal x - orderL else scVal x :
  Labeled ℓ UInt64 := do
  let lv : Arr (Labeled ℓ UInt64) 8 :=
    #v[0x5cf5d3ed, 0x5812631a, 0xa2f79cd6, 0x14def9de, 0, 0, 0, 0x10000000]
  let mut diff : Arr (Labeled ℓ UInt64) 8 := .replicate 8 0
  let mut borrow : Labeled ℓ UInt64 := 0
  for i in 0...<8
      invariant pref _ =>
      (borrow' = 0 ∨ borrow' = 1) ∧
        Sc8Bound diff' ∧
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
  mp_case loop_entry => exact ⟨Or.inl rfl, scBound_zero8, by simp [scPref]⟩
  mp_case obligation.loop_step =>
    exfalso
    have := Range.split_usize hsplit
    have _ : (32 : UInt64).toNat = 32 := rfl
    try simp only [Scalar.toNat_u64] at *
    omega
  mp_case loop_step =>
    have hsp := Range.split_usize hsplit
    rw [List.length_append, List.length_singleton, ← hsp.1]
    rw [← hsp.1] at hinv
    exact scCondSubL_step (by omega) h_pre hinv
  mp_case pre => exact u64_one_sub_bit01 hinv.1
  mp_case loop_exit =>
    rw [length_range_usize 8] at hinv
    rw [h_scCmov]
    exact scCondSubL_exit h_pre hinv

-- Constant-time modular addition `(a + b) mod orderL`.
public mp def scAddModL (a : &mut Arr (Labeled ℓ UInt64) 8) (b : &Arr (Labeled ℓ UInt64) 8) requires
  Sc8Bound a ∧ Sc8Bound b ∧ scVal a < orderL ∧ scVal b < orderL ensures
  Sc8Bound a' ∧ scVal a' < orderL ∧ scVal a' = (scVal a + scVal b) % orderL : Unit := do
  let mut sum : Arr (Labeled ℓ UInt64) 8 := .replicate 8 0
  let mut carry : Labeled ℓ UInt64 := 0
  for i in 0...<8
      invariant pref _ =>
      carry'.toNat < 2 ∧
        Sc8Bound sum' ∧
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
  mp_case loop_entry => exact ⟨by decide, scBound_zero8, by simp [scPref]⟩
  mp_case obligation.loop_step =>
    exfalso
    have := Range.split_usize hsplit
    have _ : (32 : UInt64).toNat = 32 := rfl
    try simp only [Scalar.toNat_u64] at *
    omega
  mp_case loop_step =>
    have hsp := Range.split_usize hsplit
    rw [List.length_append, List.length_singleton, ← hsp.1]
    rw [← hsp.1] at hinv
    exact scAddModL_step (by omega) ⟨h_pre.1, h_pre.2.1, hinv⟩
  mp_case pre => exact hinv.2.1
  mp_case loop_exit =>
    rw [length_range_usize 8] at hinv
    have ⟨_, hrest⟩ := h_pre
    have ⟨_, hltA, hltB⟩ := hrest
    have ⟨_, _, hsub⟩ := h_scCondSubL
    exact scAddModL_exit ⟨hltA, hltB, hinv, hsub.1, hsub.2⟩

-- Constant-time modular double-and-add-bit `(2 * acc + bit) mod orderL`.
public mp def scDblBitModL (acc : &mut Arr (Labeled ℓ UInt64) 8) (bit : Labeled ℓ UInt64) requires
  Sc8Bound acc ∧ scVal acc < orderL ∧ (bit = 0 ∨ bit = 1) ensures
  Sc8Bound acc' ∧ scVal acc' < orderL ∧ scVal acc' = (2 * scVal acc + bit) % orderL : Unit := do
  let mut dbl : Arr (Labeled ℓ UInt64) 8 := .replicate 8 0
  let mut carry : Labeled ℓ UInt64 := bit
  for i in 0...<8
      invariant pref _ =>
      carry'.toNat < 2 ∧
        Sc8Bound dbl' ∧
        scPref dbl' pref.length + 2 ^ (32 * pref.length) * carry'.toNat =
          2 * scPref acc pref.length + bit.toNat do
    let t := (acc[i] <<< 1) +% carry
    dbl[i] := t &&& 0xffffffff
    carry := t >>> 32
  acc := dbl
  let _ge := scCondSubL (&mut acc)

mp prove scDblBitModL by
  mp_vcgen
  all_goals
    try dsimp only [scDblBitModL.Pre, scDblBitModL.Post, scCondSubL.Pre, scCondSubL.Post] at *
  mp_case loop_entry =>
    have hlt2 : bit.toNat < 2 := by rcases h_pre.2.2 with h | h <;> omega
    exact ⟨hlt2, scBound_zero8, by simp [scPref]⟩
  mp_case obligation.loop_step =>
    exfalso
    have := Range.split_usize hsplit
    have _ : (1 : UInt64).toNat = 1 := rfl
    have _ : (32 : UInt64).toNat = 32 := rfl
    try simp only [Scalar.toNat_u64] at *
    omega
  mp_case loop_step =>
    have hsp := Range.split_usize hsplit
    rw [List.length_append, List.length_singleton, ← hsp.1]
    rw [← hsp.1] at hinv
    exact scDblBitModL_step (by omega) h_pre.1 hinv
  mp_case pre => exact hinv.2.1
  mp_case loop_exit =>
    rw [length_range_usize 8] at hinv
    have ⟨_, hltAcc, hbit⟩ := h_pre
    have ⟨_, _, hsub⟩ := h_scCondSubL
    exact scDblBitModL_exit ⟨hltAcc, hbit, hinv, hsub.1, hsub.2⟩

-- Constant-time 512-bit reduction `leNum h % orderL`.
public mp def scReduce64 (out : &mut Arr (Labeled ℓ UInt64) 8)
  (h : &Arr (Labeled ℓ UInt8) 64) ensures
  Sc8Bound out' ∧ scVal out' < orderL ∧ scVal out' = leNum h.toList % orderL : Unit := do
  out := .replicate 8 0
  for i in 0...<512
      invariant pref _ =>
      Sc8Bound out' ∧
        scVal out' < orderL ∧ scVal out' = (leNum h.toList / 2 ^ (512 - pref.length)) % orderL do
    let k := 511 - i
    let b : Labeled ℓ UInt64 := (h[k / 8].toUInt64 >>> (k % 8).toUInt64) &&& 1
    scDblBitModL (&mut out) b

mp prove scReduce64 by
  mp_vcgen
  all_goals
    try dsimp only [scReduce64.Pre, scReduce64.Post, scDblBitModL.Pre, scDblBitModL.Post] at *
  mp_case
    loop_entry =>
    have hv : scVal (Vector.mk { toList := [0, 0, 0, 0, 0, 0, 0, 0] } rfl) = 0 := by
      simp [scVal, val8]
    have hlt := leNum_lt h.toList
    rw [Vector.length_toList, show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul] at hlt
    refine
      ⟨scBound_zero8, by
        simpa [hv] using
          Nat.add_pos_right (2 ^ 252) (by decide : 0 < 27742317777372353535851937790883648493),
        ?_⟩
    rw [List.length_nil, Nat.sub_zero, Nat.div_eq_of_lt hlt, Nat.zero_mod]
    exact hv
  mp_case obligation.loop_step =>
    exfalso
    have := Range.split_usize hsplit
    have _ : (8 : Nat) ≤ sizeMax := by decide
    have _hsz8 : (8 : Nat) < UInt64.size := by decide
    try simp only [Scalar.toNat_usize] at *
    have hmod : (511 - i) % 8 ≤ sizeMax := by omega
    have hsh : ((UInt64.ofNat ((511 - i) % 8))).toNat < 64 := by
      rw [UInt64.toNat_ofNat_of_lt' (by omega)]
      omega
    first
    | contradiction
    | omega
  mp_case pre =>
    have := Range.split_usize hsplit
    exact ⟨hinv.1, hinv.2.1, scBit01 h (by omega)⟩
  mp_case loop_step =>
    have hsp := Range.split_usize hsplit
    have hm1 : 512 - pref.length = (511 - i) + 1 := by omega
    have hm2 : 512 - (pref ++ [i]).length = 511 - i := by
      rw [List.length_append, List.length_singleton]
      omega
    rw [hm1] at hinv
    rw [hm2]
    exact
      ⟨h_scDblBitModL.1, h_scDblBitModL.2.1,
        scReduce64_step h (by omega) hinv.2.2 h_scDblBitModL.2.2⟩
  mp_case loop_exit =>
    have hlen := length_range_usize 512
    simp only [hlen, Nat.sub_self, Nat.pow_zero, Nat.div_one] at hinv
    exact hinv

-- Constant-time modular multiply `(leNum s * scVal a) mod orderL`.
public mp def scMulModL (out : &mut Arr (Labeled ℓ UInt64) 8) (a : &Arr (Labeled ℓ UInt64) 8)
  (s : &Arr (Labeled ℓ UInt8) 32) requires Sc8Bound a ∧ scVal a < orderL ensures
  Sc8Bound out' ∧ scVal out' < orderL ∧ scVal out' = (leNum s.toList * scVal a) % orderL : Unit :=
  do
  out := .replicate 8 0
  let mut add : Arr (Labeled ℓ UInt64) 8 := .replicate 8 0
  for i in 0...<256
      invariant pref _ =>
      Sc8Bound out' ∧
        scVal out' < orderL ∧
        scVal out' = ((leNum s.toList / 2 ^ (256 - pref.length)) * scVal a) % orderL do
    let k := 255 - i
    let b : Labeled ℓ UInt64 := (s[k / 8].toUInt64 >>> (k % 8).toUInt64) &&& 1
    scDblBitModL (&mut out) 0
    add := out
    scAddModL (&mut add) (&a)
    scCmov (&mut out) (&add) b

mp prove scMulModL by
  mp_vcgen
  all_goals
    try
      dsimp only [scMulModL.Pre, scMulModL.Post, scDblBitModL.Pre, scDblBitModL.Post, scAddModL.Pre,
        scAddModL.Post, scCmov.Pre, scCmov.Post] at *
  mp_case
    loop_entry =>
    have hv : scVal (Vector.mk { toList := [0, 0, 0, 0, 0, 0, 0, 0] } rfl) = 0 := by
      simp [scVal, val8]
    have hlt := leNum_lt s.toList
    rw [Vector.length_toList, show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul] at hlt
    refine
      ⟨scBound_zero8, by
        simpa [hv] using
          Nat.add_pos_right (2 ^ 252) (by decide : 0 < 27742317777372353535851937790883648493),
        ?_⟩
    rw [List.length_nil, Nat.sub_zero, Nat.div_eq_of_lt hlt, Nat.zero_mul, Nat.zero_mod]
    exact hv
  mp_case obligation.loop_step =>
    exfalso
    have := Range.split_usize hsplit
    have _ : (8 : Nat) ≤ sizeMax := by decide
    have _hsz8 : (8 : Nat) < UInt64.size := by decide
    try simp only [Scalar.toNat_usize] at *
    have hmod : (255 - i) % 8 ≤ sizeMax := by omega
    have hsh : ((UInt64.ofNat ((255 - i) % 8))).toNat < 64 := by
      rw [UInt64.toNat_ofNat_of_lt' (by omega)]
      omega
    first
    | contradiction
    | omega
  mp_case pre =>
    have := Range.split_usize hsplit
    first
    | exact ⟨hinv.1, hinv.2.1, Or.inl rfl⟩
    | exact ⟨h_scDblBitModL.1, h_pre.1, h_scDblBitModL.2.1, h_pre.2⟩
    | exact scBit01 s (by omega)
  mp_case loop_step =>
    have hsp := Range.split_usize hsplit
    have hm1 : 256 - pref.length = (255 - i) + 1 := by omega
    have hm2 : 256 - (pref ++ [i]).length = 255 - i := by
      rw [List.length_append, List.length_singleton]
      omega
    rw [hm1] at hinv
    have ⟨hd1, hd2, hd3⟩ := h_scDblBitModL
    have ⟨ha1, ha2, ha3⟩ := h_scAddModL
    have hstep := scMulModL_step ⟨by omega, hinv.2.2, hd1, hd2, hd3, ha1, ha2, ha3⟩
    dsimp only [scMulNext] at hstep
    rw [hm2, h_scCmov]
    exact ⟨hstep.bound, hstep.ltL, hstep.valEq⟩
  mp_case loop_exit =>
    have hlen := length_range_usize 256
    simp only [hlen, Nat.sub_self, Nat.pow_zero, Nat.div_one] at hinv
    exact hinv

-- Constant-time encode 8-limb scalar into 32 little-endian bytes.
public mp def scEncode32 (out : &mut Arr (Labeled ℓ UInt8) 32)
  (a : &Arr (Labeled ℓ UInt64) 8) requires Sc8Bound a ensures
  out'.toList = leBytes 32 (scVal a) ∧ leNum out'.toList = scVal a : Unit := do
  for i in 0...<32
      invariant pref _ =>
      ∀ j (hj : j < 32),
        out'[j] = if j < pref.length then UInt8.ofNat ((scVal a / 256 ^ j) % 256) else out[j] do
    out[i] := ((a[i / 4] >>> ((i % 4).toUInt64 *% 8)) &&& 0xff).toUInt8

mp prove scEncode32 by
  mp_vcgen
  all_goals try dsimp only [scEncode32.Pre, scEncode32.Post] at *
  mp_case loop_entry => grind
  mp_case obligation.loop_step =>
    exfalso
    have := Range.split_usize hsplit
    have _ : (8 : UInt64).toNat = 8 := rfl
    have _ : (4 : Nat) ≤ sizeMax := by decide
    try simp only [Scalar.toNat_usize, Scalar.toNat_u64] at *
    have hmod : i % 4 ≤ sizeMax := by omega
    have hsh := scByte_shift_lt (i := i) (by omega)
    have hlt256 : (((a[i / 4] >>> ((UInt64.ofNat (i % 4)) * 8)) &&& 0xff)).toNat < 256 := by
      rw [UInt64.toNat_and, show (0xff : UInt64).toNat = 2 ^ 8 - 1 by decide,
        Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_lt _ (by decide)
    first
    | contradiction
    | omega
  mp_case loop_step =>
    have hsp := Range.split_usize hsplit
    intro j hj
    rw [Vector.getElem_set]
    by_cases hji : j = pref.length
    · subst hji
      rw [List.length_append, List.length_singleton]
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
      have hg := hinv i hi32
      rw [hlen] at hg
      rw [Vector.getElem_toList, hg, ite_eq_left hi32, leBytes_getElem 32 (scVal a) i hi32]
    refine ⟨hlist, ?_⟩
    rw [hlist, leNum_leBytes, Nat.mod_eq_of_lt]
    exact Nat.lt_of_lt_of_eq (scVal_lt a h_pre) (by decide)

-- Constant-time decode 32 little-endian bytes into an 8-limb scalar.
public mp def scDecode32 (out : &mut Arr (Labeled ℓ UInt64) 8)
  (bs : &Arr (Labeled ℓ UInt8) 32) ensures Sc8Bound out' ∧ scVal out' = leNum bs.toList : Unit := do
  out := .replicate 8 0
  for i in 0...<32
      invariant pref _ =>
      (∀ j (hj : j < 8), out'[j].toNat < 2 ^ (8 * min 4 (pref.length - 4 * j))) ∧
        scPref out' 8 = leNum (bs.toList.take pref.length) do
    let sh : UInt64 := (i % 4).toUInt64 *% 8
    let b : Labeled ℓ UInt64 := bs[i].toUInt64 <<< sh
    out[i / 4] := out[i / 4] +% b

mp prove scDecode32 by
  mp_vcgen
  all_goals try dsimp only [scDecode32.Pre, scDecode32.Post] at *
  mp_case loop_entry =>
    refine ⟨fun j hj => ?_, ?_⟩
    · match j with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => decide +revert
      | _ + 8 => omega
    · rw [List.length_nil, List.take_zero, scPref_eight]
      decide
  mp_case obligation.loop_step =>
    exfalso
    have := Range.split_usize hsplit
    have _ : (8 : UInt64).toNat = 8 := rfl
    have _ : (4 : Nat) ≤ sizeMax := by decide
    try simp only [Scalar.toNat_usize, Scalar.toNat_u64] at *
    have hmod : i % 4 ≤ sizeMax := by omega
    have hsh := scByte_shift_lt (i := i) (by omega)
    first
    | contradiction
    | omega
  mp_case loop_step =>
    have hsp := Range.split_usize hsplit
    rw [List.length_append, List.length_singleton, ← hsp.1]
    rw [← hsp.1] at hinv
    have hs := scDecode32_step out' bs (by omega) hinv
    dsimp only [scDecodeStepVec, ScDecodeInv] at hs
    exact hs
  mp_case loop_exit =>
    have hlen := length_range_usize 32
    rw [hlen] at hinv
    refine ⟨fun j hj => ?_, ?_⟩
    · have := hinv.1 j hj
      rw [show min 4 (32 - 4 * j) = 4 by omega] at this
      exact this
    · rw [← scPref_eight, hinv.2, List.take_of_length_le (by simp)]

-- Constant-time canonical scalar check: returns `1` iff `leNum bs < orderL`.
public mp def scLtL (bs : &Arr (Labeled ℓ UInt8) 32) ensures
  (result = 0 ∨ result = 1) ∧ (result = 1 ↔ leNum bs.toList < orderL) : Labeled ℓ UInt64 := do
  let mut limbs : Arr (Labeled ℓ UInt64) 8 := .replicate 8 0
  scDecode32 (&mut limbs) (&bs)
  return 1 -% scCondSubL (&mut limbs)

mp prove scLtL by
  mp_vcgen
  all_goals
    try
      dsimp only [scLtL.Pre, scLtL.Post, scDecode32.Pre, scDecode32.Post, scCondSubL.Pre,
        scCondSubL.Post] at *
  mp_case pre => exact h_scDecode32.1
  mp_case post =>
    exact scLtL_post _ _ h_scCondSubL.1 (by simpa [h_scDecode32.2] using h_scCondSubL.2.1)

-- Constant-time RFC 8032 section 5.1.5 secret scalar clamping of the lower 32 digest bytes.
public mp def clampScalarBytes (out : &mut Arr (Labeled ℓ UInt8) 32)
  (src : &Arr (Labeled ℓ UInt8) 64) ensures leNum out'.toList = clampScalar (src.toList.take 32) :
  Unit := do
  for i in 0...<32
      invariant pref _ => ∀ j (hj : j < 32), out'[j] = if j < pref.length then src[j] else out[j] do
    out[i] := src[i]
  out[0] := out[0] &&& 248
  out[31] := (out[31] &&& 127) ||| 64

mp prove clampScalarBytes by
  mp_vcgen
  all_goals try dsimp only [clampScalarBytes.Pre, clampScalarBytes.Post] at *
  mp_case loop_entry => grind
  mp_case obligation.loop_step =>
    exfalso
    have := Range.split_usize hsplit
    try simp only [Scalar.toNat_usize] at *
    omega
  mp_case loop_step =>
    have hsp := Range.split_usize hsplit
    intro j hj
    rw [Vector.getElem_set]
    by_cases hji : j = pref.length
    · subst hji
      rw [List.length_append, List.length_singleton]
      simp only [hsp.1, ↓reduceIte, show pref.length < pref.length + 1 by omega]
    · rw [List.length_append, List.length_singleton, hinv j hj]
      simp only [hsp.1, show ¬(pref.length = j) from fun h => hji h.symm, ↓reduceIte]
      by_cases hlt : j < pref.length
      · rw [ite_eq_left hlt, ite_eq_left (by omega : j < pref.length + 1)]
      · rw [ite_eq_right hlt, ite_eq_right (by omega : ¬(j < pref.length + 1))]
  mp_case obligation.loop_exit =>
    exfalso
    omega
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

-- Constant-time SHA-512 hash over three concatenated slices `p0 ++ p1 ++ msg`, delegating to
-- `Sha512.hash3`.
public mp def sha512Hash3 (out : &mut Arr (Labeled ℓ UInt8) 64)
  (p0 p1 msg : &[Labeled ℓ UInt8]) requires p0.len + p1.len + msg.len ≤ 2 ^ 30 ensures
  out'.toList = sha512Spec (p0.toList ++ p1.toList ++ msg.toList) : Unit :=
  Sha512.hash3 (&mut out) p0 p1 msg

mp prove sha512Hash3 by
  mp_vcgen [Sha512.hash3.spec]
  all_goals
    try
      dsimp only [sha512Hash3.Pre, sha512Hash3.Post, Sha512.hash3.Pre, Sha512.hash3.Post,
        Sha512.maxLen3] at *
  mp_case pre =>
    simp only [and_self, ↓reduceIte, Slice.toList_toVector, Slice.len] at *
    simp_all only
  mp_case post =>
    first
    | ( refine ⟨by omega, ?_⟩
        first
        | exact p0.bounded
        | exact p1.bounded
        | exact msg.bounded)
    | ( simp only [and_self, ↓reduceIte, Slice.toList_toVector] at *
        have h := Sha512.toList_eq_of_bytes8Arr_eq h_hash3
        simp_all [sha512Spec, Sha512.sha512BytesSpec, Sha512.bytes8, List.map_append])

-- Derive the 32-byte RFC 8032 Ed25519 public key `pk` from the 32-byte secret seed `sk`.
public mp def edDerivePk (pk : &mut Arr (Labeled ℓ UInt8) 32)
  (sk : &Arr (Labeled ℓ UInt8) 32) ensures some pk'.toList = edDerivePkSpec sk.toList : Unit := do
  let z : Arr (Labeled ℓ UInt8) 1 := #v[0]
  let mut h : Arr (Labeled ℓ UInt8) 64 := .replicate 64 0
  sha512Hash3 (&mut h) (&z[0...<0]) (&z[0...<0]) (&sk[0...<32])
  let mut s : Arr (Labeled ℓ UInt8) 32 := .replicate 32 0
  clampScalarBytes (&mut s) (&h)
  let zeroPt : Labeled ℓ ExtPt :=
    ⟨⟨0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩⟩
  let mut base := zeroPt
  edBaseCt (&mut base)
  let mut ptA := zeroPt
  edScalarMul (&mut ptA) (&s) (&base)
  edEncodeCt (&mut pk) (&ptA)

mp prove edDerivePk by
  mp_vcgen
  all_goals
    try
      dsimp only [edDerivePk.Pre, edDerivePk.Post, sha512Hash3.Pre, sha512Hash3.Post,
        clampScalarBytes.Pre, clampScalarBytes.Post, edBaseCt.Pre, edBaseCt.Post, edScalarMul.Pre,
        edScalarMul.Post, edEncodeCt.Pre, edEncodeCt.Post, Slice.len] at *
  mp_case pre =>
    first
    | exact h_edBaseCt.1
    | exact h_edScalarMul.1
    | ( simp_all only [show (0 - 0 = 1) = False from by decide, and_false, and_self, ↓reduceIte,
          Nat.sub_zero, List.take_zero, List.length_nil, Vector.length_toList]
        omega)
  mp_case post =>
    first
    | exact ⟨by decide, by simp [sizeMax]⟩
    | ( simp_all only [show (0 - 0 = 1) = False from by decide, and_false, and_self, ↓reduceIte,
          Nat.sub_zero, List.take_zero, List.nil_append]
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
public mp def edSign (sig : &mut Arr (Labeled ℓ UInt8) 64) (sk : &Arr (Labeled ℓ UInt8) 32)
  (msg : &[Labeled ℓ UInt8]) requires msg.len ≤ 2 ^ 30 - 64 ensures
  some sig'.toList = edSignSpec sk.toList msg.toList : Unit := do
  let z : Arr (Labeled ℓ UInt8) 1 := #v[0]
  let zeroPt : Labeled ℓ ExtPt :=
    ⟨⟨0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩⟩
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
  for i in 0...<32
      invariant pref _ =>
      ∀ j (hj : j < 32), j < pref.length → sig'[j] = rBytes[j] ∧ sig'[32 + j] = sigS[j] do
    sig[i] := rBytes[i]
    sig[32 + i] := sigS[i]

mp prove edSign by
  mp_vcgen
  all_goals
    try
      dsimp only [edSign.Pre, edSign.Post, sha512Hash3.Pre, sha512Hash3.Post, clampScalarBytes.Pre,
        clampScalarBytes.Post, edBaseCt.Pre, edBaseCt.Post, edScalarMul.Pre, edScalarMul.Post,
        edEncodeCt.Pre, edEncodeCt.Post, scReduce64.Pre, scReduce64.Post, scEncode32.Pre,
        scEncode32.Post, scMulModL.Pre, scMulModL.Post, scAddModL.Pre, scAddModL.Post,
        Slice.len] at *
  mp_case loop_entry => simp at *
  mp_case loop_step =>
    have hsp := Range.split_usize hsplit
    rw [List.length_append, List.length_singleton, ← hsp.1]
    rw [← hsp.1] at hinv
    exact edSign_copy_step (by omega) hinv
  mp_case loop_exit =>
    rw [length_range_usize 32] at hinv
    simp_all only [show (0 = 1) = False from by decide,
      show (32 = 0 ∧ 64 - 32 = 64) = False from by decide, and_false, and_self, ↓reduceIte,
      Nat.sub_zero, List.take_zero, List.nil_append, Slice.toList_toVector]
    have hs2 := vec64_eq_append fun j hj => hinv j hj trivial
    rw [hs2, h_edEncodeCt_2, h_scEncode32_2.1, edEncode_ptMod h_edScalarMul_2.2, ← h_scEncode32.1,
      h_scEncode32.2, edEncode_ptMod h_edScalarMul.2]
    dsimp only [edSignSpec, orderL]
    rw [ite_eq_right (by simp [Vector.length_toList]), edSign_drop32 h_sha512Hash3, add_mod_mul_mod]
  mp_case pre =>
    first
    | grind
    | ( simp_all only [show (0 - 0 = 1) = False from by decide,
          show (32 = 0 ∧ 64 - 32 = 64) = False from by decide, and_false, and_self, ↓reduceIte,
          Nat.sub_zero, List.take_zero, List.length_nil, Vector.length_toList, List.length_take,
          List.length_drop, Slice.toList_toVector]
        first
        | done
        | ( try rw [← h_edEncodeCt_2]
            try rw [← h_edEncodeCt]
            try simp only [Vector.length_toList]
            have _h32 : 32 ≤ sizeMax := by decide
            omega))
  mp_case post =>
    first
    | omega
    | ( rw [sizeMax_eq]
        omega)
    | refine ⟨by omega, msg.bounded⟩
  mp_case obligation =>
    exfalso
    try have _ := Range.split_usize hsplit
    have _ : (1 : Nat) ≤ sizeMax := by decide
    have _ : (64 : Nat) ≤ sizeMax := by decide
    first
    | omega
    | ( simp only [Scalar.toNat, Scalar.bound, id_eq, sizeMax] at *
        omega)

-- Constant-time cofactored RFC 8032 Ed25519 signature verification; returns `1` iff valid.
public mp def edVerify (pk : &Arr (Labeled ℓ UInt8) 32) (msg : &[Labeled ℓ UInt8])
  (sig : &Arr (Labeled ℓ UInt8) 64) requires msg.len ≤ 2 ^ 30 - 64 ensures
  (result = 0 ∨ result = 1) ∧ (result = 1 ↔ edVerifySpec pk.toList msg.toList sig.toList = true) :
  Labeled ℓ UInt64 := do
  let mut rBytes : Arr (Labeled ℓ UInt8) 32 := .replicate 32 0
  let mut sBytes : Arr (Labeled ℓ UInt8) 32 := .replicate 32 0
  for i in 0...<32
      invariant pref _ =>
      ∀ j (hj : j < 32), j < pref.length → rBytes'[j] = sig[j] ∧ sBytes'[j] = sig[32 + j] do
    rBytes[i] := sig[i]
    sBytes[i] := sig[32 + i]
  let zeroPt : Labeled ℓ ExtPt :=
    ⟨⟨0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩⟩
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
  all_goals
    try
      dsimp only [edVerify.Pre, edVerify.Post, edNeutralCt.Pre, edNeutralCt.Post, edDecodeCt.Pre,
        edDecodeCt.Post, ptCmov.Pre, ptCmov.Post, scLtL.Pre, scLtL.Post, sha512Hash3.Pre,
        sha512Hash3.Post, scReduce64.Pre, scReduce64.Post, scEncode32.Pre, scEncode32.Post,
        edBaseCt.Pre, edBaseCt.Post, edScalarMul.Pre, edScalarMul.Post, edAddCt.Pre, edAddCt.Post,
        edNegCt.Pre, edNegCt.Post, edDblCt.Pre, edDblCt.Post, edEqCt.Pre, edEqCt.Post,
        Slice.len] at *
  mp_case loop_entry => simp at *
  mp_case loop_step =>
    have hsp := Range.split_usize hsplit
    rw [List.length_append, List.length_singleton, ← hsp.1]
    rw [← hsp.1] at hinv
    exact edVerify_split_step (by omega) hinv
  mp_case pre =>
    first
    | exact (u64_one_sub_bit h_edDecodeCt.1).1
    | exact (u64_one_sub_bit h_edDecodeCt_2.1).1
    | exact h_scReduce64.1
    | exact h_edBaseCt.1
    | ( rw [h_ptCmov]
        exact ptWeak_cmov_decode h_edDecodeCt.1 (fun h => (h_edDecodeCt.2.2 h).1) h_edNeutralCt.1)
    | ( rw [h_ptCmov_2]
        exact
          ⟨ptWeak_cmov_decode h_edDecodeCt_2.1 (fun h => (h_edDecodeCt_2.2.2 h).1) h_edNeutralCt.1,
            h_edScalarMul_2.1⟩)
    | exact h_edAddCt.1
    | exact ⟨h_edScalarMul.1, h_edNegCt.1⟩
    | exact h_edAddCt_2.1
    | exact h_edDblCt.1
    | exact h_edDblCt_2.1
    | exact ⟨h_edDblCt_3.1, h_edNeutralCt.1⟩
    | ( simp_all only [and_self, ↓reduceIte, Vector.length_toList]
        omega)
  mp_case
    loop_exit =>
    try
      rw [sizeMax_eq]
      omega
    all_goals
      rw [length_range_usize 32] at hinv
      simp_all only [and_self, ↓reduceIte, Slice.toList_toVector]
      have ⟨hrBytes, hsBytes⟩ := edVerify_split_lists fun j hj _ => hinv j hj trivial
      exact
        edVerify_post_bridge
          ⟨hrBytes, hsBytes, h_edDecodeCt, h_edDecodeCt_2, h_scLtL.1, h_scLtL.2, h_edScalarMul.2,
            edVerify_kA_mod h_scEncode32.1 h_scEncode32.2 h_edScalarMul_2.2, h_edAddCt.2,
            h_edNegCt.2, h_edAddCt_2.2, h_edDblCt.2, h_edDblCt_2.2, h_edDblCt_3.2, h_edEqCt⟩
  mp_case obligation =>
    exfalso
    try have _ := Range.split_usize hsplit
    have _ : (32 : Nat) ≤ sizeMax := by decide
    have _ : (64 : Nat) ≤ sizeMax := by decide
    first
    | omega
    | ( simp only [Scalar.toNat, Scalar.bound, id_eq, sizeMax] at *
        omega)

end

end Millipede.Lib.Crypto.Ed25519

mp unit

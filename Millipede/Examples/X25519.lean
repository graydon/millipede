module

public import Millipede.Examples.Field25519

/-!
# X25519

This module computes X25519 of RFC 7748 in constant-time mode, the Montgomery ladder on
Curve25519 over the field of `Examples/Field25519.lean`, with each scalar bit chosen by masks
rather than branches. `x25519` is the function of section 5, `publicKey` its product with the
base point, released, and `isZero` the check of a shared secret that section 6.1 allows a protocol
to make.
-/

set_option experimental.vcgen true
set_option mp.constantTime true

namespace Millipede.Examples.X25519

open Millipede Millipede.Examples.Ct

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

-- One step of the ladder: from the points `(x2, z2)` and `(x3, z3)`, whose difference has the
-- u-coordinate `x1`, the double of the first and the sum of the two.
mp def ladderStep (x1 : &Fe) (x2 z2 x3 z3 : &mut Fe) : Unit := do
  let mut a : Fe := #v[0, 0, 0, 0, 0]
  let mut aa : Fe := #v[0, 0, 0, 0, 0]
  let mut b : Fe := #v[0, 0, 0, 0, 0]
  let mut bb : Fe := #v[0, 0, 0, 0, 0]
  let mut e : Fe := #v[0, 0, 0, 0, 0]
  let mut c : Fe := #v[0, 0, 0, 0, 0]
  let mut d : Fe := #v[0, 0, 0, 0, 0]
  let mut da : Fe := #v[0, 0, 0, 0, 0]
  let mut cb : Fe := #v[0, 0, 0, 0, 0]
  let mut t : Fe := #v[0, 0, 0, 0, 0]
  let mut u : Fe := #v[0, 0, 0, 0, 0]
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

-- The ladder of section 5 of RFC 7748 over the low `bits` bits of the scalar `k`, from the top
-- one down, on the point whose u-coordinate is `x1`: `(x2, z2)` ends as the projective
-- u-coordinate of the product. The number of bits is a parameter rather than the constant 255,
-- since the proof that a body agrees with its Core term grows with a constant number of
-- iterations, and past the kernel's depth for a body as long as `ladderStep`'s.
mp def ladder (x2 z2 : &mut Fe) (k : &Arr (Secret UInt8) 32) (x1 : &Fe) (bits : usize)
    requires bits ≤ scalarBits : Unit := do
  x2 := #v[1, 0, 0, 0, 0]
  z2 := #v[0, 0, 0, 0, 0]
  let mut x3 : Fe := x1
  let mut z3 : Fe := #v[1, 0, 0, 0, 0]
  let mut swap : Secret UInt64 := 0
  for i in 0...<min bits scalarBits do
    let t := bits - 1 - i
    let kt := (k[t / 8].toUInt64 >>> (t % 8).toUInt64) &&& 1
    swap := swap ^^^ kt
    feCswap (&mut x2) (&mut x3) swap
    feCswap (&mut z2) (&mut z3) swap
    swap := kt
    ladderStep (&x1) (&mut x2) (&mut z2) (&mut x3) (&mut z3)
  feCswap (&mut x2) (&mut x3) swap
  feCswap (&mut z2) (&mut z3) swap

-- X25519 of RFC 7748: the 32 bytes of the u-coordinate of `scalar`, clamped, times the point
-- whose u-coordinate is `point`, into `out`.
mp def x25519 (out : &mut Arr (Secret UInt8) keyLen) (scalar : &Arr (Secret UInt8) keyLen)
    (point : &Arr UInt8 keyLen) : Unit := do
  let mut k : Arr (Secret UInt8) keyLen := scalar
  k[0] := k[0] &&& clampLow
  k[keyLen - 1] := (k[keyLen - 1] &&& clampHigh) ||| clampTop
  let mut x1 : Fe := #v[0, 0, 0, 0, 0]
  feDecode (&mut x1) (&point)
  let mut x2 : Fe := #v[0, 0, 0, 0, 0]
  let mut z2 : Fe := #v[0, 0, 0, 0, 0]
  ladder (&mut x2) (&mut z2) (&k) (&x1) scalarBits
  let mut zi : Fe := #v[0, 0, 0, 0, 0]
  feInvert (&mut zi) (&z2)
  let mut r : Fe := #v[0, 0, 0, 0, 0]
  feMul (&mut r) (&x2) (&zi)
  feEncode (&mut out) (&r)

-- The bytes of a public key, released, since a public key is what a peer is sent.
mp def releaseKey (k : &Arr (Secret UInt8) keyLen) (out : &mut Arr UInt8 keyLen) : Unit := do
  for i in 0...<keyLen do
    out[i] := declassify k[i]

-- The public key of the private key `scalar`: X25519 of the scalar and the base point 9, released
-- into `pub`.
mp def publicKey (scalar : &Arr (Secret UInt8) keyLen) (pub : &mut Arr UInt8 keyLen) : Unit := do
  let base : Arr UInt8 keyLen :=
    #x"0900000000000000000000000000000000000000000000000000000000000000"
  let mut k : Arr (Secret UInt8) keyLen := #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  x25519 (&mut k) (&scalar) (&base)
  releaseKey (&k) (&mut pub)

-- Whether the 32 bytes of `k` are all zero, released, since a shared secret of zero, from a point
-- of small order, is a failure the protocol reports. Its time does not depend on `k`.
mp def isZero (k : &Arr (Secret UInt8) keyLen) : Bool := do
  let mut acc : Secret UInt64 := 0
  for i in 0...<keyLen do
    acc := acc ||| k[i].toUInt64
  declassify (ctIsZero acc) != 0

end Millipede.Examples.X25519

mp unit

module

public import Millipede.Meta
public import Millipede.Examples.CtA
public import Millipede.Examples.Rfc7748

/-!
# The field of Curve25519

This module computes in the field of integers modulo `2^255 - 19`, over which X25519 of
`Examples/X25519.lean` works, in constant-time mode. A field element is ten limbs in 64-bit words, alternately of 26 and 25 bits,
so the limb `i` stands for its number times `2^⌈25.5 i⌉`. The product of two limbs of up to 28
bits is below `2^56`, and a column of the product sums ten of them, each times at most 38, which
stays below `2^64`, so no 128-bit product is needed. A product past `2^255` comes back times 19,
since `2^255` is 19 modulo the prime.

A field element is reduced when its limbs are within their widths, except the second, which may
exceed 25 bits by a little, and loose when every limb is below `3 * 2^26`. A product of two loose
elements is reduced, and a sum or difference of two reduced elements is loose, which is all the
ladder needs.
-/

set_option experimental.vcgen true
set_option mp.constantTime true

namespace Millipede.Examples.X25519

open Millipede Millipede.Examples.Ct

/-- A field element: ten limbs of 26 and 25 bits, each in a word, and secret. -/
public abbrev Fe := Arr (Secret UInt64) 10

-- The sum of `f` and `g`, limb by limb, without a carry.
mp def feAdd (h : &mut Fe) (f g : &Fe) : Unit := do
  h[0] := f[0] +% g[0]
  h[1] := f[1] +% g[1]
  h[2] := f[2] +% g[2]
  h[3] := f[3] +% g[3]
  h[4] := f[4] +% g[4]
  h[5] := f[5] +% g[5]
  h[6] := f[6] +% g[6]
  h[7] := f[7] +% g[7]
  h[8] := f[8] +% g[8]
  h[9] := f[9] +% g[9]

-- The difference of `f` and `g`, limb by limb, with twice the prime added so that no limb goes
-- below zero when `g` is reduced.
mp def feSub (h : &mut Fe) (f g : &Fe) : Unit := do
  h[0] := f[0] +% 0x7ffffda -% g[0]
  h[1] := f[1] +% 0x3fffffe -% g[1]
  h[2] := f[2] +% 0x7fffffe -% g[2]
  h[3] := f[3] +% 0x3fffffe -% g[3]
  h[4] := f[4] +% 0x7fffffe -% g[4]
  h[5] := f[5] +% 0x3fffffe -% g[5]
  h[6] := f[6] +% 0x7fffffe -% g[6]
  h[7] := f[7] +% 0x3fffffe -% g[7]
  h[8] := f[8] +% 0x7fffffe -% g[8]
  h[9] := f[9] +% 0x3fffffe -% g[9]

-- The limbs of `h` carried into their widths, the carry out of the top limb back into the bottom
-- one times 19, and the bottom one carried once more, so that only the second limb may exceed its
-- width.
mp def feCarry (h : &mut Fe) : Unit := do
  let mut h0 := h[0]
  let mut h1 := h[1]
  let mut h2 := h[2]
  let mut h3 := h[3]
  let mut h4 := h[4]
  let mut h5 := h[5]
  let mut h6 := h[6]
  let mut h7 := h[7]
  let mut h8 := h[8]
  let mut h9 := h[9]
  h1 := h1 +% (h0 >>> 26)
  h0 := h0 &&& 0x3ffffff
  h2 := h2 +% (h1 >>> 25)
  h1 := h1 &&& 0x1ffffff
  h3 := h3 +% (h2 >>> 26)
  h2 := h2 &&& 0x3ffffff
  h4 := h4 +% (h3 >>> 25)
  h3 := h3 &&& 0x1ffffff
  h5 := h5 +% (h4 >>> 26)
  h4 := h4 &&& 0x3ffffff
  h6 := h6 +% (h5 >>> 25)
  h5 := h5 &&& 0x1ffffff
  h7 := h7 +% (h6 >>> 26)
  h6 := h6 &&& 0x3ffffff
  h8 := h8 +% (h7 >>> 25)
  h7 := h7 &&& 0x1ffffff
  h9 := h9 +% (h8 >>> 26)
  h8 := h8 &&& 0x3ffffff
  h0 := h0 +% (h9 >>> 25) *% 19
  h9 := h9 &&& 0x1ffffff
  h1 := h1 +% (h0 >>> 26)
  h0 := h0 &&& 0x3ffffff
  h[0] := h0
  h[1] := h1
  h[2] := h2
  h[3] := h3
  h[4] := h4
  h[5] := h5
  h[6] := h6
  h[7] := h7
  h[8] := h8
  h[9] := h9

-- The product of `f` and `g`, reduced: the ten columns of the schoolbook product, each product
-- past `2^255` times 19 and each product of two odd limbs doubled, then carried.
set_option mp.autoProve false in
mp def feMul (h : &mut Fe) (f g : &Fe) : Unit := do
  let f0 := f[0]
  let f1 := f[1]
  let f2 := f[2]
  let f3 := f[3]
  let f4 := f[4]
  let f5 := f[5]
  let f6 := f[6]
  let f7 := f[7]
  let f8 := f[8]
  let f9 := f[9]
  let g0 := g[0]
  let g1 := g[1]
  let g2 := g[2]
  let g3 := g[3]
  let g4 := g[4]
  let g5 := g[5]
  let g6 := g[6]
  let g7 := g[7]
  let g8 := g[8]
  let g9 := g[9]
  let f1_2 := f1 *% 2
  let f3_2 := f3 *% 2
  let f5_2 := f5 *% 2
  let f7_2 := f7 *% 2
  let f9_2 := f9 *% 2
  let g1_19 := g1 *% 19
  let g2_19 := g2 *% 19
  let g3_19 := g3 *% 19
  let g4_19 := g4 *% 19
  let g5_19 := g5 *% 19
  let g6_19 := g6 *% 19
  let g7_19 := g7 *% 19
  let g8_19 := g8 *% 19
  let g9_19 := g9 *% 19
  h[0] := f0 *% g0 +% f1_2 *% g9_19 +% f2 *% g8_19 +% f3_2 *% g7_19 +% f4 *% g6_19 +%
    f5_2 *% g5_19 +% f6 *% g4_19 +% f7_2 *% g3_19 +% f8 *% g2_19 +% f9_2 *% g1_19
  h[1] := f0 *% g1 +% f1 *% g0 +% f2 *% g9_19 +% f3 *% g8_19 +% f4 *% g7_19 +% f5 *% g6_19 +%
    f6 *% g5_19 +% f7 *% g4_19 +% f8 *% g3_19 +% f9 *% g2_19
  h[2] := f0 *% g2 +% f1_2 *% g1 +% f2 *% g0 +% f3_2 *% g9_19 +% f4 *% g8_19 +% f5_2 *% g7_19 +%
    f6 *% g6_19 +% f7_2 *% g5_19 +% f8 *% g4_19 +% f9_2 *% g3_19
  h[3] := f0 *% g3 +% f1 *% g2 +% f2 *% g1 +% f3 *% g0 +% f4 *% g9_19 +% f5 *% g8_19 +%
    f6 *% g7_19 +% f7 *% g6_19 +% f8 *% g5_19 +% f9 *% g4_19
  h[4] := f0 *% g4 +% f1_2 *% g3 +% f2 *% g2 +% f3_2 *% g1 +% f4 *% g0 +% f5_2 *% g9_19 +%
    f6 *% g8_19 +% f7_2 *% g7_19 +% f8 *% g6_19 +% f9_2 *% g5_19
  h[5] := f0 *% g5 +% f1 *% g4 +% f2 *% g3 +% f3 *% g2 +% f4 *% g1 +% f5 *% g0 +% f6 *% g9_19 +%
    f7 *% g8_19 +% f8 *% g7_19 +% f9 *% g6_19
  h[6] := f0 *% g6 +% f1_2 *% g5 +% f2 *% g4 +% f3_2 *% g3 +% f4 *% g2 +% f5_2 *% g1 +% f6 *% g0 +%
    f7_2 *% g9_19 +% f8 *% g8_19 +% f9_2 *% g7_19
  h[7] := f0 *% g7 +% f1 *% g6 +% f2 *% g5 +% f3 *% g4 +% f4 *% g3 +% f5 *% g2 +% f6 *% g1 +%
    f7 *% g0 +% f8 *% g9_19 +% f9 *% g8_19
  h[8] := f0 *% g8 +% f1_2 *% g7 +% f2 *% g6 +% f3_2 *% g5 +% f4 *% g4 +% f5_2 *% g3 +% f6 *% g2 +%
    f7_2 *% g1 +% f8 *% g0 +% f9_2 *% g9_19
  h[9] := f0 *% g9 +% f1 *% g8 +% f2 *% g7 +% f3 *% g6 +% f4 *% g5 +% f5 *% g4 +% f6 *% g3 +%
    f7 *% g2 +% f8 *% g1 +% f9 *% g0
  feCarry (&mut h)

mp prove feMul by
  mp_vcgen
  all_goals simp_all [feCarry.Pre, feMul.Post]

-- The product of `f` and the constant 121665 of the ladder, reduced.
mp def feMulA24 (h : &mut Fe) (f : &Fe) : Unit := do
  h[0] := f[0] *% 121665
  h[1] := f[1] *% 121665
  h[2] := f[2] *% 121665
  h[3] := f[3] *% 121665
  h[4] := f[4] *% 121665
  h[5] := f[5] *% 121665
  h[6] := f[6] *% 121665
  h[7] := f[7] *% 121665
  h[8] := f[8] *% 121665
  h[9] := f[9] *% 121665
  feCarry (&mut h)

-- `a` and `b` exchanged when `swap` is 1 and left when it is 0, by masks.
mp def feCswap (a b : &mut Fe) (swap : Secret UInt64) : Unit := do
  let mask := 0 -% swap
  for i in 0...<10 do
    let t := mask &&& (a[i] ^^^ b[i])
    a[i] := a[i] ^^^ t
    b[i] := b[i] ^^^ t

-- `h` squared `n` times.
mp def feSqN (h : &mut Fe) (n : usize) requires n ≤ 100 : Unit := do
  let mut t : Fe := #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  for _ in 0...<min n 100 do
    feMul (&mut t) (&h) (&h)
    h := t

-- The inverse of `z`, `z^(p-2)` by the chain of squarings and products that computes the
-- exponent `2^255 - 21` from `z^11` and `z^(2^5 - 1)`.
mp def feInvert (out : &mut Fe) (z : &Fe) : Unit := do
  let mut t0 : Fe := #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  let mut t1 : Fe := #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  let mut t2 : Fe := #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  let mut t3 : Fe := #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  let mut t4 : Fe := #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  feMul (&mut t0) (&z) (&z)
  feMul (&mut t1) (&t0) (&t0)
  feSqN (&mut t1) 1
  feMul (&mut t2) (&z) (&t1)
  feMul (&mut t1) (&t0) (&t2)
  feMul (&mut t0) (&t1) (&t1)
  feMul (&mut t3) (&t2) (&t0)
  t0 := t3
  feSqN (&mut t0) 5
  feMul (&mut t2) (&t0) (&t3)
  t0 := t2
  feSqN (&mut t0) 10
  feMul (&mut t3) (&t0) (&t2)
  t0 := t3
  feSqN (&mut t0) 20
  feMul (&mut t4) (&t0) (&t3)
  t0 := t4
  feSqN (&mut t0) 10
  feMul (&mut t3) (&t0) (&t2)
  t0 := t3
  feSqN (&mut t0) 50
  feMul (&mut t4) (&t0) (&t3)
  t0 := t4
  feSqN (&mut t0) 100
  feMul (&mut t2) (&t0) (&t4)
  t0 := t2
  feSqN (&mut t0) 50
  feMul (&mut t4) (&t0) (&t3)
  t0 := t4
  feSqN (&mut t0) 5
  feMul (&mut out) (&t0) (&t1)

-- The little-endian word of the four bytes of `s` from `b`.
mp def load4 (s : &Arr UInt8 32) (b : usize) requires b ≤ 28 : UInt64 :=
  s[b].toUInt64 ||| (s[b + 1].toUInt64 <<< 8) ||| (s[b + 2].toUInt64 <<< 16) |||
    (s[b + 3].toUInt64 <<< 24)

-- The field element of the u-coordinate `s`, its top bit masked: each limb cut from the four
-- bytes that hold it.
mp def feDecode (h : &mut Fe) (s : &Arr UInt8 32) : Unit := do
  h[0] := load4 (&s) 0 &&& 0x3ffffff
  h[1] := (load4 (&s) 3 >>> 2) &&& 0x1ffffff
  h[2] := (load4 (&s) 6 >>> 3) &&& 0x3ffffff
  h[3] := (load4 (&s) 9 >>> 5) &&& 0x1ffffff
  h[4] := (load4 (&s) 12 >>> 6) &&& 0x3ffffff
  h[5] := load4 (&s) 16 &&& 0x1ffffff
  h[6] := (load4 (&s) 19 >>> 1) &&& 0x3ffffff
  h[7] := (load4 (&s) 22 >>> 3) &&& 0x1ffffff
  h[8] := (load4 (&s) 25 >>> 4) &&& 0x3ffffff
  h[9] := (load4 (&s) 28 >>> 6) &&& 0x1ffffff

-- The 32 bytes of the reduced element `f` modulo the prime. The carries of `f + 19` give `q`,
-- which is 1 exactly when `f` is at least the prime, and `f + 19 q` carried with its top carry
-- dropped is `f - q p`. The limbs are then packed into four words.
set_option mp.autoProve false in
mp def feEncode (out : &mut Arr (Secret UInt8) 32) (f : &Fe) : Unit := do
  let mut h0 := f[0]
  let mut h1 := f[1]
  let mut h2 := f[2]
  let mut h3 := f[3]
  let mut h4 := f[4]
  let mut h5 := f[5]
  let mut h6 := f[6]
  let mut h7 := f[7]
  let mut h8 := f[8]
  let mut h9 := f[9]
  let mut q := (h0 +% 19) >>> 26
  q := (h1 +% q) >>> 25
  q := (h2 +% q) >>> 26
  q := (h3 +% q) >>> 25
  q := (h4 +% q) >>> 26
  q := (h5 +% q) >>> 25
  q := (h6 +% q) >>> 26
  q := (h7 +% q) >>> 25
  q := (h8 +% q) >>> 26
  q := (h9 +% q) >>> 25
  h0 := h0 +% 19 *% q
  h1 := h1 +% (h0 >>> 26)
  h0 := h0 &&& 0x3ffffff
  h2 := h2 +% (h1 >>> 25)
  h1 := h1 &&& 0x1ffffff
  h3 := h3 +% (h2 >>> 26)
  h2 := h2 &&& 0x3ffffff
  h4 := h4 +% (h3 >>> 25)
  h3 := h3 &&& 0x1ffffff
  h5 := h5 +% (h4 >>> 26)
  h4 := h4 &&& 0x3ffffff
  h6 := h6 +% (h5 >>> 25)
  h5 := h5 &&& 0x1ffffff
  h7 := h7 +% (h6 >>> 26)
  h6 := h6 &&& 0x3ffffff
  h8 := h8 +% (h7 >>> 25)
  h7 := h7 &&& 0x1ffffff
  h9 := h9 +% (h8 >>> 26)
  h8 := h8 &&& 0x3ffffff
  h9 := h9 &&& 0x1ffffff
  let w0 := h0 ||| (h1 <<< 26) ||| (h2 <<< 51)
  let w1 := (h2 >>> 13) ||| (h3 <<< 13) ||| (h4 <<< 38)
  let w2 := h5 ||| (h6 <<< 25) ||| (h7 <<< 51)
  let w3 := (h7 >>> 13) ||| (h8 <<< 12) ||| (h9 <<< 38)
  for i in 0...<8 invariant _ _ => True do
    let sh := i.toUInt64 * 8
    out[i] := ((w0 >>> sh) &&& 255).toUInt8
    out[i + 8] := ((w1 >>> sh) &&& 255).toUInt8
    out[i + 16] := ((w2 >>> sh) &&& 255).toUInt8
    out[i + 24] := ((w3 >>> sh) &&& 255).toUInt8

mp prove feEncode by
  mp_vcgen
  all_goals try have := Range.split_usize ‹_ = _ ++ _ :: _›
  -- each byte cut from a word is below 256, and each shift below 64
  all_goals simp_all [feEncode.Post, UInt64.toNat_and, Lib.and_255_lt, Range.toList, sizeMax]
  all_goals omega

end Millipede.Examples.X25519

mp unit

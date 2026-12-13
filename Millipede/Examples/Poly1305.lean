module

public import Millipede.Examples.CtA
public import Millipede.Lib.Bytes

/-!
# Poly1305 in limbs of 26 bits

Poly1305 computes modulo the prime `2^130 - 5`, and its accumulator and key are numbers of 130
bits, which a machine word does not hold. Small C implementations keep each such number as five
limbs of 26 bits in 64-bit words, and this module does the same: the product of two limbs is below
`2^52`, and a sum of five such products, each times five at most, stays below `2^64`. A reduction
modulo the prime uses `2^130 = 5` modulo the prime, so a carry out of the top limb comes back into
the bottom one times five.
-/

set_option experimental.vcgen true
set_option mp.constantTime true

namespace Millipede.Examples.Aead

open Millipede Millipede.Lib Millipede.Examples.Ct

/-- A word masked to its low byte is below 256, the obligation of a byte cut from a word. -/
@[grind .] public theorem toNat_and_255_lt (x : UInt64) : (x &&& 255).toNat < 256 :=
  Nat.lt_of_le_of_lt (UInt64.toNat_and x 255 ▸ Nat.and_le_right) (by decide)

/-- A word masked to its low 32 bits is below `2^32`, the obligation of a field of four bytes. -/
@[grind .] public theorem toNat_and_32_lt (x : UInt64) : (x &&& 4294967295).toNat < 2 ^ 32 :=
  Nat.lt_of_le_of_lt (UInt64.toNat_and x 4294967295 ▸ Nat.and_le_right) (by decide)

/-- The state of a Poly1305 computation: the accumulator and the clamped `r` as five limbs of 26
bits, and `s`, the second half of the one-time key, as four words of 32 bits. This is data, and
every field is secret. -/
public structure Poly where
  /-- the accumulator, five limbs of 26 bits -/
  acc : Arr (Secret UInt64) 5
  /-- the multiplier `r`, clamped, five limbs of 26 bits -/
  r : Arr (Secret UInt64) 5
  /-- the number `s` added at the end, four words of 32 bits -/
  pad : Arr (Secret UInt64) 4
  deriving Data

-- The number a secret little-endian field of four bytes holds. `LE4.get` of the library takes a
-- public field, and a function cannot be generic over a label, so this is its secret copy.
mp def inline le32 (x : Secret LE4) : Secret UInt64 :=
  ((x.bytes[3].toUInt64 <<< 8 ||| x.bytes[2].toUInt64) <<< 8 ||| x.bytes[1].toUInt64) <<< 8 |||
    x.bytes[0].toUInt64

-- The state for the one-time key whose eight words are the first eight of `otk`: `r` from the
-- first four, clamped and cut into limbs, and `s` from the next four.
mp def polyInit (otk : &Arr (Secret UInt64) 16) (st : &mut Poly) : Unit := do
  let t0 := otk[0] &&& 0x0fffffff
  let t1 := otk[1] &&& 0x0ffffffc
  let t2 := otk[2] &&& 0x0ffffffc
  let t3 := otk[3] &&& 0x0ffffffc
  st.r[0] := t0 &&& 0x3ffffff
  st.r[1] := ((t0 >>> 26) ||| (t1 <<< 6)) &&& 0x3ffffff
  st.r[2] := ((t1 >>> 20) ||| (t2 <<< 12)) &&& 0x3ffffff
  st.r[3] := ((t2 >>> 14) ||| (t3 <<< 18)) &&& 0x3ffffff
  st.r[4] := t3 >>> 8
  st.pad[0] := otk[4]
  st.pad[1] := otk[5]
  st.pad[2] := otk[6]
  st.pad[3] := otk[7]
  st.acc[0] := 0
  st.acc[1] := 0
  st.acc[2] := 0
  st.acc[3] := 0
  st.acc[4] := 0

-- One block of 16 bytes, given as four words of 32 bits, with the bit above its 128: the block
-- added to the accumulator, and the sum multiplied by `r` modulo the prime, its limbs carried
-- back below 26 bits except the second, which may exceed them by a little.
mp def polyBlock (st : &mut Poly) (t0 t1 t2 t3 : Secret UInt64) : Unit := do
  let h0 := st.acc[0] +% (t0 &&& 0x3ffffff)
  let h1 := st.acc[1] +% (((t0 >>> 26) ||| (t1 <<< 6)) &&& 0x3ffffff)
  let h2 := st.acc[2] +% (((t1 >>> 20) ||| (t2 <<< 12)) &&& 0x3ffffff)
  let h3 := st.acc[3] +% (((t2 >>> 14) ||| (t3 <<< 18)) &&& 0x3ffffff)
  let h4 := st.acc[4] +% ((t3 >>> 8) ||| 0x1000000)
  let r0 := st.r[0]
  let r1 := st.r[1]
  let r2 := st.r[2]
  let r3 := st.r[3]
  let r4 := st.r[4]
  let s1 := r1 *% 5
  let s2 := r2 *% 5
  let s3 := r3 *% 5
  let s4 := r4 *% 5
  let d0 := h0 *% r0 +% h1 *% s4 +% h2 *% s3 +% h3 *% s2 +% h4 *% s1
  let d1 := h0 *% r1 +% h1 *% r0 +% h2 *% s4 +% h3 *% s3 +% h4 *% s2 +% (d0 >>> 26)
  let d2 := h0 *% r2 +% h1 *% r1 +% h2 *% r0 +% h3 *% s4 +% h4 *% s3 +% (d1 >>> 26)
  let d3 := h0 *% r3 +% h1 *% r2 +% h2 *% r1 +% h3 *% r0 +% h4 *% s4 +% (d2 >>> 26)
  let d4 := h0 *% r4 +% h1 *% r3 +% h2 *% r2 +% h3 *% r1 +% h4 *% r0 +% (d3 >>> 26)
  let e0 := (d0 &&& 0x3ffffff) +% (d4 >>> 26) *% 5
  st.acc[0] := e0 &&& 0x3ffffff
  st.acc[1] := (d1 &&& 0x3ffffff) +% (e0 >>> 26)
  st.acc[2] := d2 &&& 0x3ffffff
  st.acc[3] := d3 &&& 0x3ffffff
  st.acc[4] := d4 &&& 0x3ffffff

-- The little-endian word of the four bytes of `data` from `i`, a byte past the end of `data` read
-- as zero, which pads the last block.
mp def wordAt (data : &[UInt8]) (i : usize) requires i ≤ 65536 : UInt64 := do
  let mut b : Arr UInt8 4 := #v[0, 0, 0, 0]
  for k in 0...<4 do
    if i + k < data.len then b[k] := data[i + k]
  LE4.get ⟨b⟩

-- The blocks of `data`, the last one padded with zero bytes.
mp def polyPadded (st : &mut Poly) (data : &[UInt8]) requires data.len ≤ 65536 : Unit := do
  for j in 0...<min ((data.len + 15) / 16) 4096 do
    let i := j * 16
    let i4 := i + 4
    let i8 := i + 8
    let i12 := i + 12
    let t0 := wordAt data i
    let t1 := wordAt data i4
    let t2 := wordAt data i8
    let t3 := wordAt data i12
    polyBlock (&mut st) t0 t1 t2 t3

-- The tag of the state as four words of 32 bits: the accumulator carried fully, reduced modulo
-- the prime by a selection without a branch, and added to `s` modulo `2^128`.
mp def polyFinish (st : &Poly) (tag : &mut Arr (Secret UInt64) 4) : Unit := do
  -- carry every limb below 26 bits, the carry out of the top limb back into the bottom one
  let mut h0 := st.acc[0]
  let mut h1 := st.acc[1]
  let mut h2 := st.acc[2] +% (h1 >>> 26)
  h1 := h1 &&& 0x3ffffff
  let mut h3 := st.acc[3] +% (h2 >>> 26)
  h2 := h2 &&& 0x3ffffff
  let mut h4 := st.acc[4] +% (h3 >>> 26)
  h3 := h3 &&& 0x3ffffff
  h0 := h0 +% (h4 >>> 26) *% 5
  h4 := h4 &&& 0x3ffffff
  h1 := h1 +% (h0 >>> 26)
  h0 := h0 &&& 0x3ffffff
  -- `g` is the accumulator plus 5 minus `2^130`, whose top bit is set when the accumulator is
  -- below the prime
  let g0 := h0 +% 5
  let g1 := h1 +% (g0 >>> 26)
  let g2 := h2 +% (g1 >>> 26)
  let g3 := h3 +% (g2 >>> 26)
  let g4 := (h4 +% (g3 >>> 26)) -% 0x4000000
  let keep := ctIsZero (g4 >>> 63)
  h0 := ctSelect keep (g0 &&& 0x3ffffff) h0
  h1 := ctSelect keep (g1 &&& 0x3ffffff) h1
  h2 := ctSelect keep (g2 &&& 0x3ffffff) h2
  h3 := ctSelect keep (g3 &&& 0x3ffffff) h3
  h4 := ctSelect keep (g4 &&& 0x3ffffff) h4
  -- the four words of 32 bits of the accumulator, each added to the word of `s` with the carry
  -- of the word below
  let f0 := ((h0 ||| (h1 <<< 26)) &&& 0xffffffff) +% st.pad[0]
  let f1 := (((h1 >>> 6) ||| (h2 <<< 20)) &&& 0xffffffff) +% st.pad[1] +% (f0 >>> 32)
  let f2 := (((h2 >>> 12) ||| (h3 <<< 14)) &&& 0xffffffff) +% st.pad[2] +% (f1 >>> 32)
  let f3 := (((h3 >>> 18) ||| (h4 <<< 8)) &&& 0xffffffff) +% st.pad[3] +% (f2 >>> 32)
  tag[0] := f0 &&& 0xffffffff
  tag[1] := f1 &&& 0xffffffff
  tag[2] := f2 &&& 0xffffffff
  tag[3] := f3 &&& 0xffffffff

end Millipede.Examples.Aead

mp unit

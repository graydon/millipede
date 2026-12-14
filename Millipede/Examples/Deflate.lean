module

public import Millipede.Examples.Inflate
public import Millipede.Examples.Lz4Encode

/-!
# Deflate

`packBlock` compresses a block of at most 65535 bytes into one DEFLATE block, which `gzip` and
`inflate` read. It finds matches as the LZ4 compressor does: at each position it looks up the
last position with the same four-byte hash, takes a match there when the bytes agree and the
distance is at most 32768, and extends it up to 258 bytes with `matchLength`. It codes literals,
lengths and distances with the fixed Huffman codes of RFC 1951, so it writes no code tables, and
when the block comes out longer than the bytes themselves it writes them as a stored block
instead. `finishStream` ends the stream with an empty last block.

The compressor writes through a bit writer, a sticky writer of bytes and the bits that do not yet
fill a byte, which a program keeps between blocks, since a block need not end on a byte. Every
table the compressor reads is passed in `Tables`, which `tables` builds once, and an index into
one is reduced to its length, so any value of a table is safe and only the bytes written depend on
the tables being right.
-/

set_option experimental.vcgen true

namespace Millipede.Examples.Deflate

open Millipede Millipede.Lib

/-! ## The fixed codes -/

/-- The low `n` bits of `c` in the reverse order. A Huffman code is sent from its most significant
bit, and the bit writer sends the lowest bit first. -/
@[expose] public def reverseBits : Nat → Nat → Nat
  | _, 0 => 0
  | c, n + 1 => (c % 2) * 2 ^ n + reverseBits (c / 2) n

/-- The fixed code of the literal or length symbol `i`, RFC 1951 section 3.2.6. -/
@[expose] public def fixedCode (i : Nat) : Nat :=
  if i < 144 then 48 + i else if i < 256 then 400 + (i - 144) else if i < 280 then i - 256
  else 192 + (i - 280)

/-- Each literal and length symbol's fixed code as the bit writer sends it, with its length
above bit 16. -/
mp table fixedLitCodes : Arr UInt64 288 :=
  Arr.ofFn fun i => (reverseBits (fixedCode i) (fixedLength i) + fixedLength i * 65536).toUInt64

/-- Each distance code's fixed code of five bits as the bit writer sends it. -/
mp table fixedDistCodes : Arr UInt64 30 := Arr.ofFn fun i => (reverseBits i 5).toUInt64

/-- The index of the last entry of `bases` that is at most `x`. -/
@[expose] public def slotOf (bases : List Nat) (x : Nat) : Nat := (bases.filter (· ≤ x)).length - 1

/-- The length code, less 257, of each length from 0 to 258. -/
mp table lengthSlots : Arr UInt8 259 := Arr.ofFn fun i => (slotOf lengthBase i).toUInt8

/-- The distance code of each distance `d`, at `d - 1` when it is at most 256 and at
`256 + (d - 1) / 128` otherwise, since the codes above 256 change only at multiples of 128. -/
mp table distSlots : Arr UInt8 512 :=
  Arr.ofFn fun i => (slotOf distBase (if i < 256 then i + 1 else (i - 256) * 128 + 1)).toUInt8

/-- The tables the compressor reads. This is data. -/
public structure Tables where
  /-- `fixedLitCodes` -/
  lit : Arr UInt64 288
  /-- `fixedDistCodes` -/
  dist : Arr UInt64 30
  /-- `lengthSlots` -/
  lenSlot : Arr UInt8 259
  /-- `distSlots` -/
  distSlot : Arr UInt8 512
  /-- `lengthCodes` -/
  lens : Arr UInt64 29
  /-- `distCodes` -/
  dists : Arr UInt64 30
  deriving Data

mp def tables (t : &mut Tables) : Unit := do
  t.lit := fixedLitCodes.make ()
  t.dist := fixedDistCodes.make ()
  t.lenSlot := lengthSlots.make ()
  t.distSlot := distSlots.make ()
  t.lens := lengthCodes.make ()
  t.dists := distCodes.make ()

/-! ## Codes -/

-- The fixed code of the literal or length symbol `sym`.
mp def putSymbol (w : &mut Sticky UInt8) (o : &mut BitOut) (t : &Tables) (sym : usize)
    requires sym < 288 : Unit := do
  let e := t.lit[sym]
  BitOut.put (&mut w) (&mut o) (e % 65536) (e / 65536 % 32)

-- A copy of `len` bytes from `dist` bytes back: its length code and extra bits, then its
-- distance code and extra bits.
mp def putCopy (w : &mut Sticky UInt8) (o : &mut BitOut) (t : &Tables) (len : usize) (dist : usize)
    requires 3 ≤ len ∧ len ≤ 258 ∧ 1 ≤ dist ∧ dist ≤ 32768 : Unit := do
  let i := t.lenSlot[len].toUsize % 29
  putSymbol (&mut w) (&mut o) (&t) (257 + i)
  let lc := t.lens[i]
  BitOut.put (&mut w) (&mut o) (len.toUInt64 -% lc % 65536) (lc / 65536 % 32)
  let d := dist - 1
  let j := (if d < 256 then t.distSlot[d] else t.distSlot[256 + d / 128]).toUsize % 30
  BitOut.put (&mut w) (&mut o) t.dist[j] 5
  let dc := t.dists[j]
  BitOut.put (&mut w) (&mut o) (dist.toUInt64 -% dc % 65536) (dc / 65536 % 32)

/-! ## Blocks -/

-- The bytes of `src` as one block of fixed codes, which is not the last, written after the bits
-- `o` holds; gives the number of bytes written, or an error when `dst` is too short.
mp def fixedBlock (src : &[UInt8]) (hashes : &mut (Arr UInt64 16384)) (t : &Tables)
    (o : &mut BitOut) (dst : &mut (Arr UInt8 81920)) requires src.len ≤ 65535 :
    Result Unit usize := do
  let len := src.len
  let mut w := dst.sticky
  BitOut.put (&mut w) (&mut o) 2 3
  let mut pos : usize := 0
  for _ in 0...<min len 65535 do
    if pos > len || len - pos < 8 then break
    let v := Lz4.read4 src pos
    let h := ((v *% 2654435761) >>> 18) % 16384
    let cand := hashes[h.toUsize]
    hashes[h.toUsize] := pos.toUInt64
    if cand < pos.toUInt64 && pos.toUInt64 - cand ≤ 32768 && Lz4.read4 src cand.toUsize == v then
      let limit := if len - pos < 258 then len - pos else 258
      let mlen := Lz4.matchLength src cand.toUsize pos limit
      putCopy (&mut w) (&mut o) (&t) mlen (pos - cand.toUsize)
      pos := pos + mlen
    else
      putSymbol (&mut w) (&mut o) (&t) src[pos].toUsize
      pos := pos + 1
  if pos ≤ len then
    for k in 0...<min (len - pos) 8 do
      putSymbol (&mut w) (&mut o) (&t) src[pos + k].toUsize
  putSymbol (&mut w) (&mut o) (&t) 256
  w.finish

-- The bytes of `src` as one stored block, the last one when `last` holds.
mp def storedBlock (src : &[UInt8]) (o : &mut BitOut) (dst : &mut (Arr UInt8 81920)) (last : Bool)
    requires src.len ≤ 65535 : Result Unit usize := do
  let mut w := dst.sticky
  BitOut.put (&mut w) (&mut o) (if last then 1 else 0) 3
  BitOut.flush (&mut w) (&mut o)
  let n := src.len.toUInt64
  w.put (n % 256).toUInt8
  w.put (n / 256).toUInt8
  w.put ((n ^^^ 65535) % 256).toUInt8
  w.put ((n ^^^ 65535) / 256 % 256).toUInt8
  for k in 0...<min src.len 65535 do
    w.put src[k]
  w.finish

-- One block of the first `len` bytes of `raw`, the shorter of their fixed codes and the bytes
-- stored, into `dst`; gives the number of bytes written.
mp def packBlock (raw : &(Arr UInt8 65535)) (len : usize) (hashes : &mut (Arr UInt64 16384))
    (t : &Tables) (o : &mut BitOut) (dst : &mut (Arr UInt8 81920)) requires len ≤ 65535 :
    usize := do
  let saved := o
  match fixedBlock (&raw[0...<len]) (&mut hashes) (&t) (&mut o) (&mut dst) with
  | ok k => if k ≤ len + 5 then return k
  | err _ => ()
  o := saved
  match storedBlock (&raw[0...<len]) (&mut o) (&mut dst) false with
  | ok k => return k
  | err _ => return 0

-- An empty last block of fixed codes, the bits left padded to a byte, and the gzip trailer of
-- the CRC `crc`, before its final complement, and the length `size`; gives the number of bytes
-- written.
mp def finishStream (o : &mut BitOut) (dst : &mut (Arr UInt8 81920)) (crc : UInt64) (size : UInt64) :
    usize := do
  let mut w := dst.sticky
  BitOut.put (&mut w) (&mut o) 3 3
  BitOut.put (&mut w) (&mut o) 0 7
  BitOut.flush (&mut w) (&mut o)
  let check := (crc ^^^ 4294967295) % 4294967296
  for k in 0...<4 do
    w.put (check >>> (8 * k.toUInt64) % 256).toUInt8
  for k in 0...<4 do
    w.put (size >>> (8 * k.toUInt64) % 256).toUInt8
  match w.finish with
  | ok k => return k
  | err _ => return 0

end Millipede.Examples.Deflate

mp unit

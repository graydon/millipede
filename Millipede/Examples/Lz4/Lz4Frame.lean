module

public import Millipede.Examples.Lz4.Lz4Decode
public import Millipede.Examples.Lz4.Lz4Encode
public import Millipede.Examples.Net.Udp

/-!
# The frame of the LZ4 programs

A frame is a header, a run of blocks and a trailer. The header is the magic number `MLZ4` and the
largest block, each a little-endian field of four bytes. Each block is the length of its LZ4
data, a little-endian field of four bytes, followed by the data, which decompresses to at most
65536 bytes. A length of zero ends the blocks, and the trailer is the CRC-32 of all the
decompressed bytes, little-endian.

The functions of this module are pure, and each takes the arrays of a reactor's root that it
needs as references: `raw` for one block of decompressed bytes, `packed` for one block as it is
on the wire, `hashes` for the compressor's table and `field` for a field the decompressor has
read. `putHeader`, `packBlock` and `putTrailer` write the parts of a frame through writers, and
`checkHeader`, `blockLength`, `unpackBlock` and `checkTrailer` read them through read cursors,
each field through `takeField` as a byte-order field `LE4`. The CRC is `crc32` of
`Millipede.Examples.Net.Udp`, over the table that `mp table` computes. Each tests the lengths it
is given rather than requiring them, except that `packBlock` requires a block of at most
`blockMax` bytes, because a caller's proof needs a bound on every size it passes. `packBlock`,
`blockLength` and `unpackBlock` return `err` where they fail.
-/

set_option experimental.vcgen true

namespace Millipede.Examples.Lz4

open Millipede Millipede.Lib Millipede.Examples.Udp

/-- The bytes of a field of a frame: a block's length, the header's two fields and the trailer. -/
public abbrev fieldSize : Nat := 4

/-- The numbers a field of `fieldSize` bytes holds are below this. -/
public abbrev fieldRange : Nat := 0x1_0000_0000

/-- The bytes of a header: the magic number and the largest block, a field each. The decompressor
reads each block's length into an array of this size too. -/
public abbrev headerSize : Nat := 8

/-- The capacity of the array that holds a block as it is on the wire: its length field and its
LZ4 data, which `Spec.compressBound` of `blockMax` bounds, with room to spare. -/
public abbrev packedMax : Nat := 66064

/-- The CRC-32's starting value and the mask of its final complement. -/
public abbrev crcMask : UInt64 := 0xFFFFFFFF

/-- The header of a frame: the magic number and the largest block. This is data. -/
public structure FrameHeader where
  /-- `MLZ4` -/
  magic : LE4
  /-- the most bytes a block decompresses to, `blockMax` -/
  blockMax : LE4
  deriving Data

/-- The magic number, the bytes `MLZ4` read as a little-endian number. -/
public def frameMagic : UInt64 := 0x345A4C4D

/-! ## Writing a frame -/

-- the proof reads a field's bytes as its four elements
attribute [local grind =] toList_four in
mp def putField (w : &mut Writer UInt8) (x : &LE4) requires w.pos + fieldSize ≤ w.end
    ensures w'.written = w.written ++ x.bytes.toList.map UInt8.toNat : Unit := do
  w.put x.bytes[0]
  w.put x.bytes[1]
  w.put x.bytes[2]
  w.put x.bytes[3]

public mp def putHeader (packed : &mut (Arr UInt8 packedMax)) : usize := do
  let h : FrameHeader := ⟨LE4.of frameMagic, LE4.of blockMax⟩
  let mut w := packed.writer
  putField (&mut w) (&h.magic)
  putField (&mut w) (&h.blockMax)
  w.pos

mp def putLength (out : &mut [UInt8]) (k : usize) : Unit := do
  if out.len < fieldSize then return
  let size := LE4.of k.toUInt64
  let mut w := out.writer
  putField (&mut w) (&size)

public mp def putTrailer (packed : &mut (Arr UInt8 packedMax)) (crc : UInt64) : usize := do
  let ending := LE4.of 0
  let check := LE4.of ((crc ^^^ crcMask) % fieldRange)
  let mut w := packed.writer
  putField (&mut w) (&ending)
  putField (&mut w) (&check)
  w.pos

-- The block of the first `len` bytes of `raw`, with its length field, and the number of bytes it
-- takes in `packed`; `err` where it does not fit, which the bound of the format rules out.
public mp def packBlock (raw : &(Arr UInt8 blockMax)) (len : usize) (hashes : &mut (Arr UInt64 hashCount))
    (packed : &mut (Arr UInt8 packedMax)) (crc : &mut UInt64) requires len ≤ blockMax :
    Result Unit usize := do
  let tab := crcTab.make ()
  crc := crc32 (&tab) (&raw[0...<len]) crc
  match encodeBlock (&raw[0...<len]) (&mut hashes) (&mut packed[fieldSize...<packedMax]) with
  | ok k =>
    putLength (&mut packed) k
    return ok (k + fieldSize)
  | err e => return err e

/-! ## Reading a frame -/

mp def takeField (c : &mut Cursor UInt8) : Result Unit UInt64 := do
  if c.len < fieldSize then return err ()
  let x : LE4 := ⟨#v[c[0], c[1], c[2], c[3]]⟩
  c.advance fieldSize
  return ok (LE4.get x)

public mp def checkHeader (field : &(Arr UInt8 headerSize)) : Bool := do
  let mut c := field.cursor
  match takeField (&mut c) with
  | err _ => return false
  | ok magic =>
    match takeField (&mut c) with
    | err _ => return false
    | ok largest => return magic == frameMagic && largest == blockMax

public mp def blockLength (field : &(Arr UInt8 headerSize)) : Result Unit UInt64 := do
  let mut c := field.cursor
  return takeField (&mut c)

public mp def unpackBlock (packed : &(Arr UInt8 packedMax)) (size : UInt64)
    (raw : &mut (Arr UInt8 blockMax)) (crc : &mut UInt64) : Result Unit usize := do
  if size > packedMax then return err ()
  match decodeBlock (&packed) size.toUsize (&mut raw) with
  | err e => return err e
  | ok k =>
    if k > blockMax then return err ()
    let tab := crcTab.make ()
    crc := crc32 (&tab) (&raw[0...<k]) crc
    return ok k

public mp def checkTrailer (packed : &(Arr UInt8 packedMax)) (crc : UInt64) : Bool := do
  let mut c := packed.cursor
  match takeField (&mut c) with
  | err _ => return false
  | ok check => return check == (crc ^^^ crcMask) % fieldRange

end Millipede.Examples.Lz4

mp unit

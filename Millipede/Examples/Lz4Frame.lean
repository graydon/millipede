module

public import Millipede.Examples.Lz4Decode
public import Millipede.Examples.Lz4Encode
public import Millipede.Examples.Udp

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
`Millipede.Examples.Udp`, over the table that `mp table` computes. Each tests the lengths it
is given rather than requiring them, except that `packBlock` requires a block of at most 65536
bytes, because a caller's proof needs a bound on every size it passes.
-/

set_option experimental.vcgen true

namespace Millipede.Examples.Lz4

open Millipede Millipede.Lib Millipede.Examples.Udp

/-- The header of a frame: the magic number and the largest block. This is data. -/
public structure FrameHeader where
  /-- `MLZ4` -/
  magic : LE4
  /-- the most bytes a block decompresses to -/
  blockMax : LE4
  deriving Data

/-- The magic number, the bytes `MLZ4` read as a little-endian number. -/
public def frameMagic : UInt64 := 0x345A4C4D

/-! ## Writing a frame -/

-- the proof reads a field's bytes as its four elements
attribute [local grind =] toList_four in
mp def putField (w : &mut Writer UInt8) (x : &LE4) requires w.pos + 4 ≤ w.end
    ensures w'.written = w.written ++ x.bytes.toList.map UInt8.toNat : Unit := do
  w.put x.bytes[0]
  w.put x.bytes[1]
  w.put x.bytes[2]
  w.put x.bytes[3]

mp def putHeader (packed : &mut (Arr UInt8 66064)) : usize := do
  let h : FrameHeader := ⟨LE4.of frameMagic, LE4.of 65536⟩
  let mut w := packed.writer
  putField (&mut w) (&h.magic)
  putField (&mut w) (&h.blockMax)
  w.pos

mp def putLength (out : &mut [UInt8]) (k : usize) : Unit := do
  if out.len < 4 then return
  let size := LE4.of k.toUInt64
  let mut w := out.writer
  putField (&mut w) (&size)

mp def putTrailer (packed : &mut (Arr UInt8 66064)) (crc : UInt64) : usize := do
  let ending := LE4.of 0
  let check := LE4.of ((crc ^^^ 0xFFFFFFFF) % 4294967296)
  let mut w := packed.writer
  putField (&mut w) (&ending)
  putField (&mut w) (&check)
  w.pos

mp def packBlock (raw : &(Arr UInt8 65536)) (len : usize) (hashes : &mut (Arr UInt64 4096))
    (packed : &mut (Arr UInt8 66064)) (crc : &mut UInt64) requires len ≤ 65536 : usize := do
  if len == 0 then return 0
  let tab := crcTab.make ()
  crc := crc32 (&tab) (&raw[0...<len]) crc
  match encodeBlock (&raw[0...<len]) (&mut hashes) (&mut packed[4...<66064]) with
  | ok k =>
    putLength (&mut packed) k
    return k + 4
  | err _ => return 0

/-! ## Reading a frame -/

mp def takeField (c : &mut Cursor UInt8) : Result Unit UInt64 := do
  if c.len < 4 then return err ()
  let x : LE4 := ⟨#v[c[0], c[1], c[2], c[3]]⟩
  c.advance 4
  return ok (LE4.get x)

mp def checkHeader (field : &(Arr UInt8 8)) : Bool := do
  let mut c := field.cursor
  match takeField (&mut c) with
  | err _ => return false
  | ok magic =>
    match takeField (&mut c) with
    | err _ => return false
    | ok blockMax => return magic == frameMagic && blockMax == 65536

mp def blockLength (field : &(Arr UInt8 8)) : UInt64 := do
  let mut c := field.cursor
  match takeField (&mut c) with
  | err _ => return 66065
  | ok size => return size

mp def unpackBlock (packed : &(Arr UInt8 66064)) (size : UInt64) (raw : &mut (Arr UInt8 65536))
    (crc : &mut UInt64) : Result Unit usize := do
  if size > 66064 then return err ()
  match decodeBlock (&packed) size.toUsize (&mut raw) with
  | err e => return err e
  | ok k =>
    if k > 65536 then return err ()
    let tab := crcTab.make ()
    crc := crc32 (&tab) (&raw[0...<k]) crc
    return ok k

mp def checkTrailer (packed : &(Arr UInt8 66064)) (crc : UInt64) : Bool := do
  let mut c := packed.cursor
  match takeField (&mut c) with
  | err _ => return false
  | ok check => return check == (crc ^^^ 0xFFFFFFFF) % 4294967296

end Millipede.Examples.Lz4

mp unit

module

public import Millipede.Examples.Lz4Frame

/-!
# An LZ4 compressor and decompressor

`lz4c` compresses standard input into a frame of `Millipede.Examples.Lz4Frame` on standard
output, and `lz4d` decompresses such a frame. Both keep one block at a time in their root,
`Lz4Root`, and each step of `lz4c` reads up to 65536 bytes and writes their block, while each
step of `lz4d` reads one block and writes what it decompresses to. Every function here is
effectful and moves bytes between the root's arrays and the world, and the work is done by the
pure functions of the frame, which the steps call with the root's arrays one by one.

`lz4c` exits with status 0 when it has written the trailer, and with 3 when a block does not fit
the buffer it is compressed into, which the bound of the format rules out. `lz4d` exits with
status 0 when the trailer's CRC matches the bytes it wrote, with 1 when the frame is malformed or
ends early, and with 2 when the CRC does not match. It has written the blocks before the fault by
then, as a streaming decompressor does.

The programs read and write through `scripts/examples/bufio.c`, whose functions buffer 64 KiB in
each direction, and `mp_flush` writes out the output before each exit.
-/

set_option experimental.vcgen true

namespace Millipede.Examples.Lz4

open Millipede

/-- The root of the compressor and of the decompressor. This is data. -/
public structure Lz4Root where
  /-- the bytes of one block before compression or after decompression -/
  raw : Arr UInt8 65536
  /-- a block's length field and its LZ4 data, or the header or the trailer -/
  packed : Arr UInt8 66064
  /-- the compressor's last position for each hash of four bytes -/
  hashes : Arr UInt64 4096
  /-- the CRC of the decompressed bytes so far, before its final complement -/
  crc : UInt64
  /-- a field of four or eight bytes as the decompressor reads it -/
  field : Arr UInt8 8
  deriving Data

mp extern c "mp_getbyte" getByte (fd : UInt64) stack 64 cost 64 : UInt64
mp extern c "mp_putbyte" putByte (fd : UInt64) (b : UInt64) stack 64 cost 256 : UInt64
mp extern c "mp_flush" flush (fd : UInt64) stack 64 cost 1024 : UInt64
mp extern syscall 60 exit (status : UInt64) : UInt64

mp def finish (status : UInt64) : Unit := do
  let _ := flush 1
  let _ := exit status

/-! ## The compressor -/

mp def compressInit (r : &mut Lz4Root) : Unit := do
  r.crc := 0xFFFFFFFF
  let k := putHeader (&mut r.packed)
  for i in 0...<min k 66064 do
    let _ := putByte 1 r.packed[i].toUInt64

-- Each step reads a block, then writes its compressed form and, at the end of the input, the
-- trailer; every loop is a statement of the body itself, where the automation proves it.
mp def compressStep (r : &mut Lz4Root) : Unit := do
  let mut len : usize := 0
  let mut ended := false
  for i in 0...<65536 do
    let c := getByte 0
    if c > 255 then
      ended := true
      break
    r.raw[i] := c.toUInt8
    len := i + 1
  let mut k : usize := 0
  let mut status : UInt64 := 256
  if len > 0 && len ≤ 65536 then
    k := packBlock (&r.raw) len (&mut r.hashes) (&mut r.packed) (&mut r.crc)
    if k == 0 then status := 3
  for i in 0...<min k 66064 do
    let _ := putByte 1 r.packed[i].toUInt64
  let mut t : usize := 0
  if ended && status == 256 then
    t := putTrailer (&mut r.packed) r.crc
    status := 0
  for i in 0...<min t 66064 do
    let _ := putByte 1 r.packed[i].toUInt64
  if status < 256 then finish status

mp program lz4c units [Millipede.Lib.Bytes, Millipede.Lib.Writer,
  Millipede.Examples.Ipv4, Millipede.Examples.Udp, Millipede.Examples.Lz4Decode, Millipede.Examples.Lz4Encode,
  Millipede.Examples.Lz4Frame]
  (root : Lz4Root) init compressInit step compressStep invariant fun _ => True

/-! ## The decompressor -/

mp def decompressInit (r : &mut Lz4Root) : Unit := do
  r.crc := 0xFFFFFFFF
  for i in 0...<8 do
    let c := getByte 0
    if c > 255 then break
    r.field[i] := c.toUInt8
  if !checkHeader (&r.field) then finish 1

-- Each step reads a block's length and then the block, or the trailer after a length of zero,
-- then decides, then writes what the block decompresses to.
mp def decompressStep (r : &mut Lz4Root) : Unit := do
  let mut short := false
  for i in 0...<4 do
    let c := getByte 0
    if c > 255 then
      short := true
      break
    r.field[i] := c.toUInt8
  let size := blockLength (&r.field)
  let mut want : UInt64 := 0
  if !short && size ≤ 66064 then want := if size == 0 then 4 else size
  for i in 0...<min want.toUsize 66064 do
    let c := getByte 0
    if c > 255 then
      short := true
      break
    r.packed[i] := c.toUInt8
  let mut k : usize := 0
  let mut status : UInt64 := 256
  if short || size > 66064 then
    status := 1
  else if size == 0 then
    status := if checkTrailer (&r.packed) r.crc then 0 else 2
  else
    match unpackBlock (&r.packed) size (&mut r.raw) (&mut r.crc) with
    | ok n => k := n
    | err _ => status := 1
  for i in 0...<min k 65536 do
    let _ := putByte 1 r.raw[i].toUInt64
  if status < 256 then finish status

mp program lz4d units [Millipede.Lib.Bytes, Millipede.Lib.Writer,
  Millipede.Examples.Ipv4, Millipede.Examples.Udp, Millipede.Examples.Lz4Decode, Millipede.Examples.Lz4Encode,
  Millipede.Examples.Lz4Frame]
  (root : Lz4Root) init decompressInit step decompressStep invariant fun _ => True

end Millipede.Examples.Lz4

mp unit

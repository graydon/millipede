module

public import Millipede.Examples.Lz4Frame

/-!
# An LZ4 compressor and decompressor

`lz4c` compresses standard input into a frame of `Millipede.Examples.Lz4Frame` on standard
output, and `lz4d` decompresses such a frame. Both keep one block at a time in their root,
`Lz4Root`, and each step of `lz4c` reads up to `blockMax` bytes and writes their block, while each
step of `lz4d` reads one block and writes what it decompresses to. Every function here is
effectful and moves bytes between the root's arrays and the world, and the work is done by the
pure functions of the frame, which the steps call with the root's arrays one by one.

`lz4c` exits with status `exitOk`, 0, when it has written the trailer, and with `exitNoRoom`, 3,
when a block does not fit the buffer it is compressed into, which the bound of the format rules
out. `lz4d` exits with `exitOk` when the trailer's CRC matches the bytes it wrote, with
`exitMalformed`, 1, when the frame is malformed or ends early, and with `exitBadCrc`, 2, when the
CRC does not match. It has written the blocks before the fault by
then, as a streaming decompressor does.

The programs read and write through `scripts/examples/bufio.c`, whose functions buffer 64 KiB in
each direction, and `mp_flush` writes out the output before each exit.
-/

set_option experimental.vcgen true

namespace Millipede.Examples.Lz4

open Millipede

/-- The descriptor the programs read. -/
public abbrev stdin : UInt64 := 0

/-- The descriptor the programs write. -/
public abbrev stdout : UInt64 := 1

/-- What `getByte` returns at the end of the input or on an error; every byte is below it. -/
public abbrev endOfInput : UInt64 := 256

/-- The exit status of a program that has done its work. -/
public abbrev exitOk : UInt64 := 0

/-- The exit status of `lz4d` on a frame that is malformed or ends early. -/
public abbrev exitMalformed : UInt64 := 1

/-- The exit status of `lz4d` when the trailer's CRC does not match the bytes written. -/
public abbrev exitBadCrc : UInt64 := 2

/-- The exit status of `lz4c` when a block does not fit its buffer. -/
public abbrev exitNoRoom : UInt64 := 3

/-- The bytes of a header, as `decompressInit` reads it: the magic number and the largest block. -/
public abbrev headerSize : Nat := 8

/-- The root of the compressor and of the decompressor. This is data. -/
public structure Lz4Root where
  /-- the bytes of one block before compression or after decompression -/
  raw : Arr UInt8 blockMax
  /-- a block's length field and its LZ4 data, or the header or the trailer -/
  packed : Arr UInt8 packedMax
  /-- the compressor's last position for each hash of four bytes -/
  hashes : Arr UInt64 hashCount
  /-- the CRC of the decompressed bytes so far, before its final complement -/
  crc : UInt64
  /-- a field of four or eight bytes as the decompressor reads it -/
  field : Arr UInt8 headerSize
  deriving Data

mp extern c "mp_getbyte" getByte (fd : UInt64) stack 64 cost 64 : UInt64
mp extern c "mp_putbyte" putByte (fd : UInt64) (b : UInt64) stack 64 cost 256 : UInt64
mp extern c "mp_flush" flush (fd : UInt64) stack 64 cost 1024 : UInt64
mp extern syscall 60 exit (status : UInt64) : UInt64

mp def finish (status : UInt64) : Unit := do
  let _ := flush stdout
  let _ := exit status

/-! ## The compressor -/

mp def compressInit (r : &mut Lz4Root) : Unit := do
  r.crc := crcMask
  let k := putHeader (&mut r.packed)
  for i in 0...<min k packedMax do
    let _ := putByte stdout r.packed[i].toUInt64

-- Each step reads a block, then writes its compressed form and, at the end of the input, the
-- trailer; every loop is a statement of the body itself, where the automation proves it.
mp def compressStep (r : &mut Lz4Root) : Unit := do
  let mut len : usize := 0
  let mut ended := false
  for i in 0...<blockMax do
    let c := getByte stdin
    if c >= endOfInput then
      ended := true
      break
    r.raw[i] := c.toUInt8
    len := i + 1
  let mut k : usize := 0
  let mut noRoom := false
  if len > 0 && len ≤ blockMax then
    match packBlock (&r.raw) len (&mut r.hashes) (&mut r.packed) (&mut r.crc) with
    | ok n => k := n
    | err _ => noRoom := true
  for i in 0...<min k packedMax do
    let _ := putByte stdout r.packed[i].toUInt64
  let mut t : usize := 0
  if ended && !noRoom then t := putTrailer (&mut r.packed) r.crc
  for i in 0...<min t packedMax do
    let _ := putByte stdout r.packed[i].toUInt64
  if noRoom then finish exitNoRoom
  else if ended then finish exitOk

mp program lz4c units [Millipede.Lib.Bytes, Millipede.Lib.Writer,
  Millipede.Examples.Ipv4, Millipede.Examples.Udp, Millipede.Examples.Lz4Decode, Millipede.Examples.Lz4Encode,
  Millipede.Examples.Lz4Frame]
  (root : Lz4Root) init compressInit step compressStep invariant fun _ => True

/-! ## The decompressor -/

mp def decompressInit (r : &mut Lz4Root) : Unit := do
  r.crc := crcMask
  for i in 0...<headerSize do
    let c := getByte stdin
    if c >= endOfInput then break
    r.field[i] := c.toUInt8
  if !checkHeader (&r.field) then finish exitMalformed

-- Each step reads a block's length and then the block, or the trailer after a length of zero,
-- then decides, then writes what the block decompresses to.
mp def decompressStep (r : &mut Lz4Root) : Unit := do
  let mut short := false
  for i in 0...<fieldSize do
    let c := getByte stdin
    if c >= endOfInput then
      short := true
      break
    r.field[i] := c.toUInt8
  let mut size : UInt64 := 0
  match blockLength (&r.field) with
  | ok n => size := n
  | err _ => short := true
  -- a length of zero is followed by the trailer
  let mut want : UInt64 := 0
  if !short && size ≤ packedMax then want := if size == 0 then fieldSize else size
  for i in 0...<min want.toUsize packedMax do
    let c := getByte stdin
    if c >= endOfInput then
      short := true
      break
    r.packed[i] := c.toUInt8
  if short || size > packedMax then finish exitMalformed
  else if size == 0 then
    finish (if checkTrailer (&r.packed) r.crc then exitOk else exitBadCrc)
  else
    match unpackBlock (&r.packed) size (&mut r.raw) (&mut r.crc) with
    | ok k =>
      for i in 0...<min k blockMax do
        let _ := putByte stdout r.raw[i].toUInt64
    | err _ => finish exitMalformed

mp program lz4d units [Millipede.Lib.Bytes, Millipede.Lib.Writer,
  Millipede.Examples.Ipv4, Millipede.Examples.Udp, Millipede.Examples.Lz4Decode, Millipede.Examples.Lz4Encode,
  Millipede.Examples.Lz4Frame]
  (root : Lz4Root) init decompressInit step decompressStep invariant fun _ => True

end Millipede.Examples.Lz4

mp unit

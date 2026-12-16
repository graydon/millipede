module

public import Millipede.Examples.Gzip
public import Millipede.Examples.Deflate

/-!
# gunzip and gzip

`gunzip` decompresses a gzip file from standard input to standard output. Its root holds a buffer
of input, the window of output and the reader `Gunzip` of `Millipede.Examples.Gzip`. Each step
moves the unread input to the front of its buffer, fills the rest from standard input, lets
`readMember` decode what it can, writes out the bytes decoded with their CRC, and keeps the last
32768 of them for the copies of the next step. After a member's trailer it compares the CRC and
the length, and starts the next member when more input follows.

`gunzip` exits with status 0 when every member's trailer matches the bytes it wrote, with 1 when
the input is not a gzip file or ends early, and with 2 when a trailer does not match. It has
written the bytes before the fault by then, as a streaming decompressor does.

`gzip` compresses standard input into a gzip file of one member. It writes a header without a
name or a time, then for each 65535 bytes of input the block `packBlock` makes, and at the end of
the input an empty last block and the trailer. It keeps the bits of the last byte that a block
leaves unfinished in its root, so the next block continues that byte.

The programs read and write through `scripts/examples/bufio.c`, whose functions buffer 64 KiB in
each direction, and `mp_flush` writes out the output before each exit.
-/

set_option experimental.vcgen true

namespace Millipede.Examples.Deflate

open Millipede Millipede.Lib Millipede.Examples.Udp

/-- The root of `gunzip`. This is data. -/
public structure GunzipRoot where
  /-- the input not yet decoded -/
  inbuf : Arr UInt8 65536
  /-- the output, the last 32768 bytes of the previous steps first -/
  win : Arr UInt8 98304
  /-- the bytes a step writes out -/
  outbuf : Arr UInt8 65536
  /-- the reader -/
  g : Gunzip
  /-- the CRC of the current member's bytes written so far, before its final complement -/
  crc : UInt64
  /-- the number of the current member's bytes written so far -/
  size : UInt64
  deriving Data

mp extern c "mp_getbyte" getByte (fd : UInt64) stack 64 cost 64 : UInt64
mp extern c "mp_putbyte" putByte (fd : UInt64) (b : UInt64) stack 64 cost 256 : UInt64
mp extern c "mp_flush" flush (fd : UInt64) stack 64 cost 1024 : UInt64
mp extern syscall 60 exit (status : UInt64) : UInt64

mp def finish (status : UInt64) : Unit := do
  let _ := flush 1
  let _ := exit status

-- Appends a byte of input to the buffer, which has room for it.
mp def pushByte (src : &mut (Arr UInt8 65536)) (p : &mut Positions) (x : UInt64) : Unit := do
  if p.inLen < 65536 then
    src[p.inLen.toUsize] := (x % 256).toUInt8
    p.inLen := p.inLen + 1

-- Copies the `n` bytes of the window from `lo` to the front of `out`, and gives how many.
mp def stage (win : &(Arr UInt8 98304)) (lo : UInt64) (n : UInt64) (out : &mut (Arr UInt8 65536)) :
    usize := do
  if lo > 98304 || n > 98304 - lo || n > 65536 then return 0
  let base := lo.toUsize
  let count := n.toUsize
  for i in 0...<min count 65536 do
    out[i] := win[base + i]
  return count

-- Whether the input has been read to its end.
mp def drained (g : &Gunzip) : Bool :=
  g.pos.eof && g.pos.inPos == g.pos.inLen && g.z.bits.count < 8

public mp def gunzipInit (r : &mut GunzipRoot) : Unit := do
  startMember (&mut r.g)
  r.g.z.bits := ⟨0, 0, true⟩
  r.g.pos := ⟨0, 0, false, 0, 65536⟩
  r.crc := 4294967295
  r.size := 0

public mp def gunzipStep (r : &mut GunzipRoot) : Unit := do
  compact (&mut r.inbuf) (&mut r.g.pos)
  for _ in 0...<65536 do
    if r.g.pos.eof || r.g.pos.inLen >= 65536 then break
    let x := getByte 0
    if x > 255 then
      r.g.pos.eof := true
      break
    pushByte (&mut r.inbuf) (&mut r.g.pos) x
  let lo := r.g.pos.outPos
  let before := r.g.pos.inPos
  readMember (&mut r.g) (&r.inbuf) (&mut r.win)
  let hi := r.g.pos.outPos
  let mut n : UInt64 := 0
  if lo ≤ hi && hi ≤ 98304 then n := hi - lo
  r.crc := crcRange (&r.win) lo (lo +% n) r.crc
  r.size := r.size +% n
  let k := stage (&r.win) lo n (&mut r.outbuf)
  for i in 0...<min k 65536 do
    let _ := putByte 1 r.outbuf[i].toUInt64
  slide (&mut r.win) (&mut r.g.pos)
  let mut status : UInt64 := 256
  if r.g.phase == phaseError then
    status := 1
  else if r.g.phase == phaseCheck then
    status := verdict (&r.g.want) r.crc r.size
    if status == 0 && !drained (&r.g) then
      status := 256
      startMember (&mut r.g)
      r.crc := 4294967295
      r.size := 0
  else if r.g.pos.eof && n == 0 && r.g.pos.inPos == before then
    -- nothing more can be decoded, so the input ended inside a member
    status := 1
  if status < 256 then finish status

mp program gunzip units [Millipede.Lib.Bytes, Millipede.Lib.Writer, Millipede.Lib.BitCursor,
  Millipede.Examples.Ipv4, Millipede.Examples.Udp, Millipede.Examples.Lz4Encode,
  Millipede.Examples.Huffman, Millipede.Examples.Inflate, Millipede.Examples.Gzip,
  Millipede.Examples.Deflate]
  (root : GunzipRoot) init gunzipInit step gunzipStep invariant fun _ => True

/-! ## The compressor -/

/-- The root of `gzip`. This is data. -/
public structure GzipRoot where
  /-- the bytes of one block before compression -/
  raw : Arr UInt8 65535
  /-- the block as it is written -/
  packed : Arr UInt8 81920
  /-- the compressor's last position for each hash of four bytes -/
  hashes : Arr UInt64 16384
  /-- the compressor's tables -/
  tabs : Tables
  /-- the bits of the last byte the blocks so far leave unfinished -/
  bits : BitOut
  /-- the CRC of the bytes read so far, before its final complement -/
  crc : UInt64
  /-- the number of bytes read so far -/
  size : UInt64
  deriving Data

-- The CRC `crc` after the first `len` bytes of `raw`.
mp def crcBlock (raw : &(Arr UInt8 65535)) (len : usize) (crc : UInt64) : UInt64 := do
  if len > 65535 then return crc
  let tab := crcTab.make ()
  crc32 (&tab) (&raw[0...<len]) crc

-- The header of a member without a name or a time, made on Unix.
public mp def gzipInit (r : &mut GzipRoot) : Unit := do
  tables (&mut r.tabs)
  r.bits := ⟨0, 0⟩
  r.crc := 4294967295
  r.size := 0
  let _ := putByte 1 31
  let _ := putByte 1 139
  let _ := putByte 1 8
  for _ in 0...<6 do
    let _ := putByte 1 0
  let _ := putByte 1 3

-- Each step reads a block and writes its compressed form, and at the end of the input the last
-- block and the trailer; every loop is a statement of the body itself.
public mp def gzipStep (r : &mut GzipRoot) : Unit := do
  let mut len : usize := 0
  let mut ended := false
  for i in 0...<65535 do
    let x := getByte 0
    if x > 255 then
      ended := true
      break
    r.raw[i] := x.toUInt8
    len := i + 1
  let mut k : usize := 0
  if len > 0 && len ≤ 65535 then
    r.crc := crcBlock (&r.raw) len r.crc
    r.size := r.size +% len.toUInt64
    k := packBlock (&r.raw) len (&mut r.hashes) (&r.tabs) (&mut r.bits) (&mut r.packed)
  for i in 0...<min k 81920 do
    let _ := putByte 1 r.packed[i].toUInt64
  let mut t : usize := 0
  if ended then t := finishStream (&mut r.bits) (&mut r.packed) r.crc r.size
  for i in 0...<min t 81920 do
    let _ := putByte 1 r.packed[i].toUInt64
  if ended then finish 0

mp program gzip units [Millipede.Lib.Bytes, Millipede.Lib.Writer, Millipede.Lib.BitCursor,
  Millipede.Examples.Ipv4, Millipede.Examples.Udp, Millipede.Examples.Lz4Encode,
  Millipede.Examples.Huffman, Millipede.Examples.Inflate, Millipede.Examples.Gzip,
  Millipede.Examples.Deflate]
  (root : GzipRoot) init gzipInit step gzipStep invariant fun _ => True

end Millipede.Examples.Deflate

mp unit

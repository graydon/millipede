module

public import Millipede.Examples.Gzip.Inflate
public import Millipede.Examples.Net.Udp

/-!
# The gzip container

A gzip file (RFC 1952) is a run of members, each a header, a DEFLATE stream and a trailer of the
CRC-32 and the length modulo `2^32` of the bytes the stream decompresses to. The header is ten
bytes, the magic `1f 8b`, the method 8, a byte of flags, a time, two bytes the reader ignores, and
the optional fields the flags name: extra bytes after their two-byte length, a file name and a
comment each ended by a zero byte, and a CRC of the header in two bytes.

`readMember` reads members from a buffer of input into a window of output, through one bit
cursor, so a header, a stream and a trailer are read alike and a member may start in the middle
of a byte the stream's last block ended in. It stops where a decoder of a stream alone would, when the input
runs short of the longest block header or the window of room for the longest copy, and after a
trailer, so that a program writes out the member's bytes and checks them against the trailer
before it reads the next member. `Gunzip` holds the reader's state between calls: the phase of
the member, where its header is, the decoder, the positions in the two buffers, and the trailer.

The functions around it serve a program that streams: `compact` moves the unread input to the
front of its buffer, `crcRange` adds a stretch of the window to the CRC, `slide` keeps the last
32768 bytes of the window, as far as a distance reaches, and `verdict` compares a member's
trailer with what was written.
-/

set_option experimental.vcgen true

namespace Millipede.Examples.Deflate

open Millipede Millipede.Lib Millipede.Examples.Udp

/-! ## The reader's state -/

/-- The next bytes are a member's header. -/
@[expose] public def phaseHeader : UInt64 := 0
/-- The next bits are a member's DEFLATE stream. -/
@[expose] public def phaseData : UInt64 := 1
/-- The next bytes are a member's trailer. -/
@[expose] public def phaseTrailer : UInt64 := 2
/-- The member has been read, and its trailer waits to be checked. -/
@[expose] public def phaseCheck : UInt64 := 3
/-- The input is malformed. -/
@[expose] public def phaseError : UInt64 := 4

/-- Where a reader is in a member's header. This is data. -/
public structure GzHeader where
  /-- the next field: 0 to 9 the fixed bytes, 10 and 11 the length of the extra field, 12 its
  bytes, 13 the name, 14 the comment, 15 and 16 the header's CRC, 17 the end -/
  state : UInt64
  /-- the byte of flags -/
  flg : UInt64
  /-- the bytes of the extra field not yet read -/
  skip : UInt64
  deriving Data

/-- The positions in a program's two buffers. This is data. -/
public structure Positions where
  /-- the next byte of the input buffer to read -/
  inPos : UInt64
  /-- the number of bytes the input buffer holds -/
  inLen : UInt64
  /-- the input ends with the bytes the buffer holds -/
  eof : Bool
  /-- the next byte of the window to write -/
  outPos : UInt64
  /-- the position in the window at which a call stops writing -/
  limit : UInt64
  deriving Data

/-- What a member's trailer says. This is data. -/
public structure Trailer where
  /-- the CRC-32 of the member's bytes -/
  crc : UInt64
  /-- their number modulo `2^32` -/
  size : UInt64
  deriving Data

/-- A gzip reader between calls. This is data. -/
public structure Gunzip where
  /-- one of the phases above -/
  phase : UInt64
  /-- where the header is -/
  head : GzHeader
  /-- the DEFLATE decoder -/
  z : Inflate
  /-- the positions in the buffers -/
  pos : Positions
  /-- the trailer, once read -/
  want : Trailer
  deriving Data

/-! ## Headers and trailers -/

-- The first field from `s` on that the flags `flg` ask for, or the end of the header.
mp def fieldFrom (flg : UInt64) (s : UInt64) : UInt64 :=
  if s ≤ 10 && flg &&& 4 != 0 then 10
  else if s ≤ 13 && flg &&& 8 != 0 then 13
  else if s ≤ 14 && flg &&& 16 != 0 then 14
  else if s ≤ 15 && flg &&& 2 != 0 then 15
  else 17

-- One byte of a header; gives false when it is not one a header may hold there.
mp def headerByte (h : &mut GzHeader) (x : UInt64) : Bool := do
  let s := h.state
  if s == 0 then
    h.state := 1
    return x == 31
  if s == 1 then
    h.state := 2
    return x == 139
  if s == 2 then
    h.state := 3
    return x == 8
  if s == 3 then
    h.flg := x
    h.state := 4
    return x &&& 224 == 0
  if s < 9 then
    h.state := s + 1
  else if s == 9 then
    h.state := fieldFrom h.flg 10
  else if s == 10 then
    h.skip := x
    h.state := 11
  else if s == 11 then
    h.skip := h.skip % 256 + x % 256 * 256
    h.state := if h.skip == 0 then fieldFrom h.flg 13 else 12
  else if s == 12 then
    h.skip := h.skip -% 1
    if h.skip == 0 then h.state := fieldFrom h.flg 13
  else if s == 13 then
    if x == 0 then h.state := fieldFrom h.flg 14
  else if s == 14 then
    if x == 0 then h.state := fieldFrom h.flg 15
  else if s == 15 then
    h.state := 16
  else
    h.state := 17
  return true

-- The trailer, after the stream's last block, from the next whole byte.
mp def readTrailer (c : &mut Cursor UInt8) (b : &mut BitBuf) (t : &mut Trailer) : Unit := do
  BitBuf.align (&mut b)
  t.crc := BitBuf.take (&mut c) (&mut b) 32
  t.size := BitBuf.take (&mut c) (&mut b) 32

/-! ## The reader -/

-- Starts a member: its header from the first byte, and a new decoder.
public mp def startMember (g : &mut Gunzip) : Unit := do
  g.phase := phaseHeader
  g.head := ⟨0, 0, 0⟩
  start (&mut g.z)

-- Reads members from `src[g.pos.inPos]` up to `g.pos.inLen` into the window from `g.pos.outPos`
-- up to `g.pos.limit`, and leaves both positions after what it has done.
public mp def readMember (g : &mut Gunzip) (src : &(Arr UInt8 65536)) (win : &mut (Arr UInt8 98304)) :
    Unit := do
  let p := g.pos
  if p.inLen > 65536 || p.inPos > p.inLen || p.limit > 98304 || p.outPos > p.limit then
    g.phase := phaseError
    return
  let mut c := src.cursor
  c.dropBack (65536 - p.inLen.toUsize)
  c.advance p.inPos.toUsize
  let limit := p.limit.toUsize
  let mut out := p.outPos.toUsize
  -- each iteration reads a bit or ends a block, and a block's end is followed by a header
  let budget := c.len * 16 + 256
  for _ in 0...<min budget 1048832 do
    if g.phase > phaseTrailer then break
    if !p.eof && c.len < 1024 then break
    if out > limit || limit - out < 258 then break
    if g.phase == phaseHeader then
      let x := BitBuf.take (&mut c) (&mut g.z.bits) 8
      if !headerByte (&mut g.head) x then g.phase := phaseError
      if g.head.state == 17 then g.phase := phaseData
    else if g.phase == phaseData then
      out := inflate (&mut c) (&mut g.z.bits) (&mut g.z.block) (&mut g.z.codes) (&mut win) out limit
      if g.z.block.mode == modeEnd then g.phase := phaseTrailer
      if g.z.block.mode == modeError then g.phase := phaseError
    else
      readTrailer (&mut c) (&mut g.z.bits) (&mut g.want)
      g.phase := phaseCheck
    if !g.z.bits.ok then g.phase := phaseError
  let restLen := c.len
  let rest := restLen.toUInt64
  if rest > p.inLen || out > 98304 then
    g.phase := phaseError
    return
  g.pos.inPos := p.inLen - rest
  g.pos.outPos := out.toUInt64

/-! ## Around the reader -/

-- Moves the unread input to the front of the buffer.
public mp def compact (src : &mut (Arr UInt8 65536)) (p : &mut Positions) : Unit := do
  if p.inPos > p.inLen || p.inLen > 65536 then return
  let base := p.inPos.toUsize
  let n := p.inLen.toUsize - base
  for i in 0...<min n 65536 do
    src[i] := src[base + i]
  p.inLen := n.toUInt64
  p.inPos := 0

-- The CRC `crc` after the bytes of the window from `lo` up to `hi`, which are at most 65536.
public mp def crcRange (win : &(Arr UInt8 98304)) (lo : UInt64) (hi : UInt64) (crc : UInt64) :
    UInt64 := do
  if lo > hi || hi > 98304 || hi - lo > 65536 then return crc
  let tab := crcTab.make ()
  crc32 (&tab) (&win[lo.toUsize...<hi.toUsize]) crc

-- Keeps the last 32768 bytes of the window at its front, and sets the limit of the next call.
public mp def slide (win : &mut (Arr UInt8 98304)) (p : &mut Positions) : Unit := do
  if p.outPos > 98304 then return
  let out := p.outPos.toUsize
  if out > 32768 then
    let base := out - 32768
    for i in 0...<min out 32768 do
      win[i] := win[base + i]
    p.outPos := 32768
  p.limit := p.outPos + 65536

-- The exit status of a member whose trailer has been read: 0 when its CRC and length are those of
-- the bytes written, 2 when they are not.
public mp def verdict (want : &Trailer) (crc : UInt64) (size : UInt64) : UInt64 :=
  if want.crc == (crc ^^^ 4294967295) % 4294967296 && want.size == size % 4294967296 then 0 else 2

end Millipede.Examples.Deflate

mp unit

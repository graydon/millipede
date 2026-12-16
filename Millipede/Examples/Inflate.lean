module

public import Millipede.Examples.Huffman

/-!
# Inflate

A DEFLATE stream (RFC 1951) is a run of blocks, each a header of three bits followed by either
stored bytes or Huffman codes. A Huffman block's codes are literal bytes, the end of the block,
or a length and a distance, which copy `length` bytes from `distance` bytes back in the output.
The codes of a fixed block are the ones the RFC fixes, and a dynamic block's header gives the
lengths of its codes, themselves coded with a third Huffman code.

`inflate` decodes one part of a stream: a block's header, a stretch of a stored block, or one
code of a Huffman block. `Inflate` holds where the decoder is between calls: the mode, which says
what the next bits are, the bits read and not yet used, and the codes of the current block. A
caller decodes a stream of any size a buffer at a time by calling `inflate` in a loop of its own,
since it decides how the stream is framed and when its buffers are refilled and written out, as
`Millipede.Examples.Deflate.readMember` does for gzip. The cost of one call is bounded by the
longest header or copy, so the loop's cost is linear in its iterations.

The window holds the output, and a copy reads the bytes before its position, so the caller
writes out what `inflate` decodes and then moves the last 32768 bytes, as far as a distance
reaches, to the front. Every read and write is tested on the spot or follows from the room that
the precondition of `inflate` asks for, so the decoder is safe on every input, and a malformed
stream sets the mode to `modeError`.
-/

set_option experimental.vcgen true

namespace Millipede.Examples.Deflate

open Millipede Millipede.Lib

/-! ## The tables of RFC 1951 -/

/-- The least length of each length code from 257, RFC 1951 section 3.2.5. -/
@[expose] public def lengthBase : List Nat :=
  [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115,
    131, 163, 195, 227, 258]

/-- The extra bits of each length code from 257. -/
@[expose] public def lengthExtra : List Nat :=
  [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0]

/-- The least distance of each distance code. -/
@[expose] public def distBase : List Nat :=
  [1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537,
    2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577]

/-- The extra bits of each distance code. -/
@[expose] public def distExtra : List Nat :=
  [0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13,
    13]

/-- Each length code's least length, with its number of extra bits above bit 16. -/
mp table lengthCodes : Arr UInt64 29 :=
  Arr.ofFn fun i => (lengthBase.getD i 0 + lengthExtra.getD i 0 * 65536).toUInt64

/-- Each distance code's least distance, with its number of extra bits above bit 16. -/
mp table distCodes : Arr UInt64 30 :=
  Arr.ofFn fun i => (distBase.getD i 0 + distExtra.getD i 0 * 65536).toUInt64

/-- The order in which a dynamic header gives the lengths of the code-length code. -/
@[expose] public def codeLengthOrder : List Nat :=
  [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15]

/-- `codeLengthOrder` as a table. -/
mp table lengthOrder : Arr UInt64 19 := Arr.ofFn fun i => (codeLengthOrder.getD i 0).toUInt64

/-- The code lengths of a fixed block: 8, 9, 7 and 8 bits for the literals and lengths from 0, 144,
256 and 280, and 5 bits for each distance. -/
@[expose] public def fixedLength (i : Nat) : Nat :=
  if i < 144 then 8 else if i < 256 then 9 else if i < 280 then 7 else if i < 288 then 8 else 5

/-- `fixedLength` as a table, the literal and length code at 0 and the distance code at 288. -/
mp table fixedLengths : Arr UInt8 320 := Arr.ofFn fun i => (fixedLength i).toUInt8

/-! ## The decoder's state -/

/-- The next bits are a block's header. -/
@[expose] public def modeHeader : UInt64 := 0
/-- The next bits are the bytes of a stored block. -/
@[expose] public def modeStored : UInt64 := 1
/-- The next bits are the codes of a Huffman block. -/
@[expose] public def modeCodes : UInt64 := 2
/-- The last block has ended. -/
@[expose] public def modeEnd : UInt64 := 3
/-- The stream is malformed. -/
@[expose] public def modeError : UInt64 := 4

/-- What the next bits of a stream are. This is data. -/
public structure Block where
  /-- one of the modes above -/
  mode : UInt64
  /-- the current block is the last one -/
  last : Bool
  /-- the bytes of the current stored block not yet copied -/
  left : UInt64
  deriving Data

/-- The codes of the current block and the tables they are read with. This is data. -/
public structure Codes where
  /-- the literal and length code -/
  lit : Huffman
  /-- the distance code, and the code-length code while a header is read -/
  dist : Huffman
  /-- the code lengths of a header -/
  lens : Arr UInt8 320
  /-- `lengthCodes` -/
  lenTab : Arr UInt64 29
  /-- `distCodes` -/
  distTab : Arr UInt64 30
  deriving Data

/-- Where a decoder is between calls of `inflate`. This is data. -/
public structure Inflate where
  /-- what the next bits are -/
  block : Block
  /-- the bits read from the input and not yet decoded -/
  bits : BitBuf
  /-- the codes of the current block -/
  codes : Codes
  deriving Data

/-! ## Block headers -/

-- The codes of a fixed block.
mp def fixedCodes (k : &mut Codes) : Bool := do
  k.lens := fixedLengths.make ()
  let _ := fromLengths (&mut k.lit) (&k.lens) 0 288
  fromLengths (&mut k.dist) (&k.lens) 288 30

-- The number of times a code-length symbol of 16, 17 or 18 repeats a length.
mp def repeatOf (c : &mut Cursor UInt8) (b : &mut BitBuf) (sym : UInt64) ensures result ≤ 138 :
    UInt64 := do
  if sym == 16 then return 3 + BitBuf.take (&mut c) (&mut b) 2
  if sym == 17 then return 3 + BitBuf.take (&mut c) (&mut b) 3
  return 11 + BitBuf.take (&mut c) (&mut b) 7

-- The lengths of a dynamic block's codes, coded with the code-length code in `k.dist`, into
-- `k.lens`; gives false when they are malformed. Each iteration writes at least one length.
mp def readLengths (c : &mut Cursor UInt8) (b : &mut BitBuf) (k : &mut Codes) (total : usize)
    requires total ≤ 320 : Bool := do
  let mut i : usize := 0
  for _ in 0...<min total 320 do
    if i >= total then break
    let sym := decode (&mut c) (&mut b) (&k.dist)
    if !b.ok || sym > 18 then return false
    if sym < 16 then
      k.lens[i] := sym.toUInt8
      i := i + 1
    else
      if sym == 16 && i == 0 then return false
      let val : UInt8 := if sym == 16 then k.lens[i - 1] else 0
      let rep := (repeatOf (&mut c) (&mut b) sym).toUsize
      if i + rep > total then return false
      for j in 0...<min rep 138 do
        k.lens[i + j] := val
      i := i + rep
  return b.ok

-- The code-length code of a dynamic header into `k.dist`: the lengths of its first `count`
-- symbols in the order of `lengthOrder`, three bits each.
mp def lengthCode (c : &mut Cursor UInt8) (b : &mut BitBuf) (k : &mut Codes) (count : usize) :
    Bool := do
  for i in 0...<19 do
    k.lens[i] := 0
  let order := lengthOrder.make ()
  for i in 0...<min count 19 do
    k.lens[(order[i] % 19).toUsize] := (BitBuf.take (&mut c) (&mut b) 3).toUInt8
  fromLengths (&mut k.dist) (&k.lens) 0 19

-- The header of a dynamic block after its first three bits: the numbers of codes, the
-- code-length code, and the lengths of the literal and length code and of the distance code.
mp def dynamicCodes (c : &mut Cursor UInt8) (b : &mut BitBuf) (k : &mut Codes) : Bool := do
  let nlen := BitBuf.take (&mut c) (&mut b) 5 + 257
  let ndist := BitBuf.take (&mut c) (&mut b) 5 + 1
  let ncode := BitBuf.take (&mut c) (&mut b) 4 + 4
  if nlen > 286 || ndist > 30 then return false
  if !lengthCode (&mut c) (&mut b) (&mut k) ncode.toUsize then return false
  let n := nlen.toUsize
  if !readLengths (&mut c) (&mut b) (&mut k) (n + ndist.toUsize) then return false
  if k.lens[256] == 0 then return false
  if !fromLengths (&mut k.lit) (&k.lens) 0 n then return false
  fromLengths (&mut k.dist) (&k.lens) n ndist.toUsize

-- A block's header: the flag of the last block, the kind, and what the kind puts before the data.
mp def header (c : &mut Cursor UInt8) (b : &mut BitBuf) (blk : &mut Block) (k : &mut Codes) :
    Unit := do
  let last := BitBuf.take (&mut c) (&mut b) 1
  let kind := BitBuf.take (&mut c) (&mut b) 2
  blk.last := last == 1
  let mut ok := false
  if kind == 0 then
    BitBuf.align (&mut b)
    let len := BitBuf.take (&mut c) (&mut b) 16
    let check := BitBuf.take (&mut c) (&mut b) 16
    blk.left := len
    ok := len ^^^ check == 65535
    blk.mode := modeStored
  else if kind == 1 then
    ok := fixedCodes (&mut k)
    blk.mode := modeCodes
  else if kind == 2 then
    ok := dynamicCodes (&mut c) (&mut b) (&mut k)
    blk.mode := modeCodes
  if !ok then blk.mode := modeError

-- The mode after the current block.
mp def blockEnd (blk : &mut Block) : Unit := do
  blk.mode := if blk.last then modeEnd else modeHeader

/-! ## Block data -/

-- One code of a Huffman block at `out`, where the window has room for the longest copy; gives the
-- position after what it writes.
mp def code (c : &mut Cursor UInt8) (b : &mut BitBuf) (blk : &mut Block) (k : &Codes)
    (win : &mut (Arr UInt8 98304)) (out : usize) requires out + 258 ≤ 98304 : usize := do
  let sym := decode (&mut c) (&mut b) (&k.lit)
  if sym < 256 then
    win[out] := sym.toUInt8
    return out + 1
  if sym == 256 then
    blockEnd (&mut blk)
    return out
  if sym > 285 then
    blk.mode := modeError
    return out
  let lc := k.lenTab[(sym - 257).toUsize]
  let len := lc % 65536 +% BitBuf.take (&mut c) (&mut b) (lc / 65536 % 32)
  let dsym := decode (&mut c) (&mut b) (&k.dist)
  if dsym > 29 then
    blk.mode := modeError
    return out
  let dc := k.distTab[dsym.toUsize]
  let dist := dc % 65536 +% BitBuf.take (&mut c) (&mut b) (dc / 65536 % 32)
  if !b.ok || dist == 0 || dist > out.toUInt64 || len > 258 then
    blk.mode := modeError
    return out
  let back := dist.toUsize
  for j in 0...<min len.toUsize 258 do
    win[out + j] := win[out + j - back]
  return out + len.toUsize

-- A stretch of a stored block at `out`, up to `room` bytes; gives the position after it. A byte
-- the bit buffer holds is read from it, and the rest straight from the cursor.
mp def stored (c : &mut Cursor UInt8) (b : &mut BitBuf) (blk : &mut Block)
    (win : &mut (Arr UInt8 98304)) (out : usize) (room : usize) requires out + room ≤ 98304 :
    usize := do
  if blk.left == 0 then
    blockEnd (&mut blk)
    return out
  if room == 0 then return out
  if b.count >= 8 then
    win[out] := (BitBuf.take (&mut c) (&mut b) 8).toUInt8
    blk.left := blk.left - 1
    return out + 1
  let mut n := c.len
  if blk.left < n.toUInt64 then n := blk.left.toUsize
  if room < n then n := room
  for j in 0...<min n 65536 do
    win[out + j] := c[j]
  c.advance n
  blk.left := blk.left - n.toUInt64
  if n == 0 then b.ok := false
  return out + n

/-! ## The decoder -/

-- Starts a stream at the next bit of `z.bits`, which a caller sets, since a stream may start in
-- the middle of its input.
public mp def start (z : &mut Inflate) : Unit := do
  z.block := ⟨modeHeader, false, 0⟩
  z.codes.lenTab := lengthCodes.make ()
  z.codes.distTab := distCodes.make ()

-- One part of a stream at `out`: a block's header, a stretch of a stored block up to `limit`, or
-- one code; gives the position after what it writes.
public mp def inflate (c : &mut Cursor UInt8) (b : &mut BitBuf) (blk : &mut Block) (k : &mut Codes)
    (win : &mut (Arr UInt8 98304)) (out : usize) (limit : usize)
    requires out + 258 ≤ limit ∧ limit ≤ 98304 : usize := do
  if blk.mode == modeHeader then
    header (&mut c) (&mut b) (&mut blk) (&mut k)
    return out
  if blk.mode == modeStored then
    return stored (&mut c) (&mut b) (&mut blk) (&mut win) out (limit - out)
  if blk.mode == modeCodes then
    return code (&mut c) (&mut b) (&mut blk) (&k) (&mut win) out
  return out

end Millipede.Examples.Deflate

mp unit

module

public import Millipede.Lib.Writer

/-!
# The LZ4 block format

An LZ4 block is a run of sequences, each a token byte, the bytes that extend the literal length,
the literals, a two-byte little-endian offset and the bytes that extend the match length. The
token's high four bits are the number of literals and its low four bits the match length less
four, and a nibble of 15 is extended by the following bytes, each added to it, up to the first
that is not 255. A match copies `length` bytes from `offset` bytes back in the output, which may
overlap the bytes it writes. The last sequence of a block has literals and no match.

`decodeBlock` decompresses a block of at most `n` bytes into at most `m`, where `n` and `m` are
the capacities of the arrays that hold them, through a read cursor over its input and a write cursor over its output. It is
memory-safe for every input, which its proved specification says, because each read and write is
guarded by a test of the cursor's room and each match is tested against the bytes written. It is
one loop that consumes one input byte per iteration, as a machine over the parts of a sequence,
and copies at most 255 bytes of a match per byte it reads, so its declared cost is linear in `n`.
A match is copied byte by byte from the output array beside the writer, so an overlapping match
repeats the bytes it has just written, as the format requires.

`encodeBlock` compresses a block of at most 65536 bytes greedily: at each position it looks up the
last position with the same four-byte hash in `hashes`, and takes a match there when the bytes
agree and the offset fits in two bytes. Any value in the table is safe, because a candidate is
checked before it is used. The compressor writes through a sticky writer, so it tests for room
once, at the end. It keeps the rules of the format that the reference decoder relies on: the last
five bytes are literals and no match starts in the last twelve. `matchLength`, `putLiterals`,
`putMatch` and `putExt` are its parts, each with a contract that bounds the lengths it handles.
-/

set_option experimental.vcgen true

namespace Millipede.Examples.Lz4

open Millipede

-- the capacity of the array that holds a compressed block
variable {n : Nat}
-- the capacity of the array a block decompresses into
variable {m : Nat}

/-! ## Decompression -/

-- The machine's states are the part of a sequence the next byte belongs to: 0 the token, 1 the
-- literal length's extension, 2 the literals, 3 and 4 the offset, 5 the match length's extension.
-- The block may end only after its literals, in state 3. Every index is guarded by a test on the
-- spot, so the loop needs no invariant beyond what the cursors' types give.
mp def decodeBlock (src : &(Arr UInt8 n)) (srcLen : usize) (dst : &mut (Arr UInt8 m))
    requires srcLen ≤ n ∧ n ≤ sizeMax ∧ m ≤ sizeMax : Result Unit usize := do
  let mut c := src.cursor
  c.dropBack (c.len - srcLen)
  let mut w := dst.writer
  let mut state : UInt64 := 0
  let mut lit : UInt64 := 0
  let mut nibble : UInt8 := 0
  let mut offLo : UInt8 := 0
  let mut off : usize := 0
  -- each iteration consumes one byte, so `n` iterations read every byte of the block
  for _ in 0...<n do
    if c.len == 0 then break
    let b := c.peek
    c.advance 1
    if state == 0 then
      lit := b.toUInt64 >>> 4
      nibble := b &&& 15
      if lit == 15 then state := 1
      else if lit == 0 then state := 3
      else state := 2
    else if state == 1 then
      -- more literals than bytes left is malformed, and the test keeps the sum below `2^33`
      let rest := c.len
      if lit > rest.toUInt64 then return err ()
      lit := lit + b.toUInt64
      if b != 255 then state := 2
    else if state == 2 then
      if w.len == 0 then return err ()
      w.put b
      lit := lit -% 1
      if lit == 0 then state := 3
    else if state == 3 then
      offLo := b
      state := 4
    else if state == 4 then
      off := offLo.toUsize + b.toUsize * 256
      if off == 0 || off > w.pos then return err ()
      -- the match's first `nibble + 4` bytes, byte by byte, so an overlapping match repeats itself
      for _ in 0...<min (nibble.toUInt64 + 4) 19 do
        if w.len == 0 || off > w.pos then return err ()
        w.put dst[w.pos - off]
      if nibble == 15 then state := 5 else state := 0
    else
      -- an extension byte of the match length copies that many more bytes of the match
      if off == 0 then return err ()
      for _ in 0...<min b.toUInt64 255 do
        if w.len == 0 || off > w.pos then return err ()
        w.put dst[w.pos - off]
      if b != 255 then state := 0
  if state == 3 then return ok w.pos
  return err ()

/-! ## Compression -/

-- The extension of a length of at least 15: `rest` is the length less 15, written as bytes of 255
-- and one smaller byte.
mp def putExt (w : &mut Sticky UInt8) (rest : usize) requires rest ≤ 65536 : Unit := do
  for _ in 0...<min (rest / 255) 258 do
    w.put 255
  w.put (rest % 255).toUInt8

-- The token of a sequence, with the match nibble `mTok`, then its literals.
mp def putLiterals (w : &mut Sticky UInt8) (lits : &[UInt8]) (mTok : UInt8)
    requires lits.len ≤ 65536 ∧ mTok < 16 : Unit := do
  let litLen := lits.len
  let litTok := if litLen < 15 then litLen else 15
  w.put (litTok * 16 + mTok.toUsize).toUInt8
  if litLen >= 15 then putExt (&mut w) (litLen - 15)
  for k in 0...<min litLen 65536 do
    w.put lits[k]

-- The offset and the extension of the match length of a sequence.
mp def putMatch (w : &mut Sticky UInt8) (offset : usize) (mlen : usize)
    requires offset < 65536 ∧ 4 ≤ mlen ∧ mlen ≤ 65536 : Unit := do
  w.put (offset % 256).toUInt8
  w.put (offset / 256 % 256).toUInt8
  if mlen - 4 >= 15 then putExt (&mut w) (mlen - 4 - 15)

-- The four bytes at `i` as a little-endian number, which the compressor hashes and compares.
mp def read4 (s : &[UInt8]) (i : usize) requires i + 4 ≤ s.len : UInt64 :=
  s[i].toUInt64 ||| s[i + 1].toUInt64 <<< 8 ||| s[i + 2].toUInt64 <<< 16 ||| s[i + 3].toUInt64 <<< 24

-- The length of the match between `a` and `b`, at least the four bytes already compared and at
-- most `limit`.
set_option mp.autoProve false in
mp def matchLength (src : &[UInt8]) (a : usize) (b : usize) (limit : usize)
    requires a < b ∧ b + limit ≤ src.len ∧ 4 ≤ limit ∧ limit ≤ 65536
    ensures 4 ≤ result ∧ result ≤ limit : usize := do
  let mut k : usize := 4
  for _ in 0...<65536 do
    if k >= limit then break
    if src[a + k] != src[b + k] then break
    k := k + 1
  k

mp prove matchLength by
  intro src a b limit
  vcgen [matchLength, matchLength.Pre, matchLength.Post] invariants
    · fun _ _ (s : Option Empty × Nat) => 4 ≤ s.2 ∧ s.2 ≤ limit
  all_goals grind [matchLength.Pre, matchLength.Post]

-- The literals start at `anchor` and the search is at `pos`, and the proof's invariant is only that
-- `anchor ≤ pos ≤ len`; every other bound comes from a test or a callee's contract.
set_option mp.autoProve false in
mp def encodeBlock (src : &[UInt8]) (hashes : &mut (Arr UInt64 4096)) (dst : &mut [UInt8])
    requires src.len ≤ 65536 ensures ∀ k, result = ok k → k ≤ dst.len : Result Unit usize := do
  let len := src.len
  let mut w := dst.sticky
  let mut anchor : usize := 0
  let mut pos : usize := 0
  if len >= 13 then
    for _ in 0...<65536 do
      if pos + 12 > len then break
      let v := read4 src pos
      let h := ((v *% 2654435761) >>> 20) % 4096
      let cand := hashes[h.toUsize]
      hashes[h.toUsize] := pos.toUInt64
      if cand < pos.toUInt64 && pos.toUInt64 - cand < 65536 && read4 src cand.toUsize == v then
        let start := cand.toUsize
        let mlen := matchLength src start pos (len - pos - 5)
        putLiterals (&mut w) (&src[anchor...<pos]) (if mlen - 4 < 15 then (mlen - 4).toUInt8 else 15)
        putMatch (&mut w) (pos - start) mlen
        pos := pos + mlen
        anchor := pos
      else
        pos := pos + 1
  putLiterals (&mut w) (&src[anchor...<len]) 0
  w.finish

mp prove encodeBlock by
  intro src hashes dst
  vcgen [encodeBlock, encodeBlock.Pre] invariants
    · fun _ _ (s : Option Empty × Arr UInt64 4096 × Arr UInt8 dst.len × Bool × Window 0 dst.len ×
          Nat × Nat) => s.2.2.2.2.2.1 ≤ s.2.2.2.2.2.2 ∧ s.2.2.2.2.2.2 ≤ src.len
  all_goals grind [encodeBlock.Pre, encodeBlock.Post, putLiterals.Pre, putMatch.Pre,
    matchLength.Pre, matchLength.Post, read4.Pre]

end Millipede.Examples.Lz4

mp unit

module

public import Millipede.Lib.BitCursor

/-!
# Canonical Huffman codes

DEFLATE describes each Huffman code by the length of each symbol's code alone. Codes of one
length are consecutive numbers in the order of their symbols, the codes of each length follow
those of the length below, and a code is sent from its most significant bit. `Huffman` holds a
code as `counts`, the number of codes of each length, and `symbols`, the symbols sorted by their
codes, which is all that decoding needs.

`search` decodes the bits of a number, its lowest bit first, one length at a time, as a reader
of the format would by hand: the codes of each length are a range that starts at `first`, and a
code of that length is in it or longer. `fromLengths` makes the code from the lengths and then fills
`fast`, which gives the result of `search` for each value of the next nine bits, so `decode`
reads most symbols with one lookup and searches only for codes longer than nine bits.

A result of `search` and an entry of `fast` is the symbol shifted left by four with the code's
length in the low four bits, and zero when no code of the lengths searched matches. `fromLengths`
refuses lengths that give more codes than the bits can hold, and a code with unused values is
accepted, as RFC 1951 allows for a distance code of one symbol, and its unused values decode to
nothing.
-/

set_option experimental.vcgen true

namespace Millipede.Examples.Deflate

open Millipede Millipede.Lib

/-- A canonical Huffman code of at most 288 symbols and codes of at most 15 bits. This is data. -/
public structure Huffman where
  /-- the number of codes of each length, from 0 to 15 -/
  counts : Arr UInt64 16
  /-- the symbols in the order of their codes -/
  symbols : Arr UInt64 288
  /-- the result of `search` at each value of the next nine bits -/
  fast : Arr UInt64 512
  deriving Data

-- The symbol whose code the bits of `v` start with, lowest bit first, among the codes shorter
-- than `maxLen`, with its length in the low four bits, or zero.
mp def search (h : &Huffman) (v : UInt64) (maxLen : usize) : UInt64 := do
  let mut rest := v
  let mut code : UInt64 := 0
  let mut first : UInt64 := 0
  let mut index : UInt64 := 0
  for len in 1...<min maxLen 16 do
    code := code ||| (rest &&& 1)
    rest := rest >>> 1
    let count := h.counts[len]
    if code < first +% count then
      let k := index +% (code -% first)
      if k < 288 then return h.symbols[k.toUsize] <<< 4 ||| len.toUInt64
      return 0
    index := index +% count
    first := (first +% count) <<< 1
    code := code <<< 1
  return 0

-- Makes the code whose symbol `i` has a code of `lens[start + i]` bits, for `i` below `n`, none when it is zero, and gives
-- false when the lengths ask for more codes than their bits can hold.
public mp def fromLengths (h : &mut Huffman) (lens : &(Arr UInt8 320)) (start : usize) (n : usize)
    requires start + n ≤ 320 ∧ n ≤ 288 : Bool := do
  for i in 0...<16 do
    h.counts[i] := 0
  for i in 0...<min n 288 do
    let l := lens[start + i]
    if l < 16 then h.counts[l.toUsize] := h.counts[l.toUsize] +% 1
  h.counts[0] := 0
  -- `left` is the number of codes of length `len` that the shorter codes leave free
  let mut left : UInt64 := 1
  for len in 1...<16 do
    left := left <<< 1
    if h.counts[len] > left then return false
    left := left - h.counts[len]
  -- `offs[l]` is where the symbols of length `l` start in `symbols`
  let mut offs : Arr UInt64 16 := #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  for len in 1...<15 do
    offs[len + 1] := offs[len] +% h.counts[len]
  for i in 0...<min n 288 do
    let l := lens[start + i]
    if l != 0 && l < 16 then
      let o := offs[l.toUsize]
      if o < 288 then h.symbols[o.toUsize] := i.toUInt64
      offs[l.toUsize] := o +% 1
  for j in 0...<512 do
    h.fast[j] := search (&h) j.toUInt64 10
  return true

-- Reads one symbol, or clears the flag and gives 65535 when the bits start no code.
public mp def decode (c : &mut Cursor UInt8) (b : &mut BitBuf) (h : &Huffman) : UInt64 := do
  let v := BitBuf.peek (&mut c) (&mut b) 15
  let e := h.fast[(v % 512).toUsize]
  let found := if e != 0 then e else search (&h) v 16
  let len := found % 16
  if found == 0 || len > b.count then
    b.ok := false
    return 65535
  BitBuf.skip (&mut b) len
  return found >>> 4

end Millipede.Examples.Deflate

mp unit

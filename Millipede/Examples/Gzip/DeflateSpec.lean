module

/-!
# A specification of DEFLATE

A DEFLATE stream, RFC 1951, is a run of blocks, each a header of three bits followed by stored
bytes or by Huffman codes. This module states the format as plain Lean over a list of bits, so
that the codec of `Inflate` and `Deflate` can be proved against it, and nothing here runs in a
compiled program. Each definition follows a paragraph of the RFC, which its doc names.

`bitsOf` gives the bits of a list of bytes, each byte's lowest bit first, and `readBits` reads a
number from them, its lowest bit first, as section 3.1.1 packs every data element other than a
Huffman code. `codeOf` assigns a canonical Huffman code to each symbol from the lengths alone, as
section 3.2.2's algorithm does, and `decodeSymbol` reads a code from its most significant bit
until it matches a symbol's code.

`stored` reads a stored block, `codes` the data of a block of Huffman codes, `fixed` gives the
codes of section 3.2.6, and `dynamicHeader` reads the codes of a dynamic block from its header as
section 3.2.7 describes. `inflate` reads blocks until the last and gives the bytes they decompress
to with the bits after the stream. A decoding that runs out of bits or meets a code the format
forbids gives `none`.

Each recursive reader takes fuel, a bound on its steps, so that it recurses structurally, and
`inflate` gives it as many steps as the stream has bits, which is enough because each step reads
a bit.
-/

@[expose] public section

namespace Millipede.Examples.Deflate.Spec

/-! ## Bits -/

/-- The bits of a byte, its lowest bit first, which is the order in which RFC 1951 section 3.1.1
packs data elements into bytes. -/
def byteBits (b : UInt8) : List Bool :=
  (List.range 8).map fun i => b.toNat.testBit i

/-- The bits of a list of bytes. -/
def bitsOf (bytes : List UInt8) : List Bool :=
  bytes.flatMap byteBits

/-- A value read from the front of a list of bits, and the bits after it. This is data. -/
structure Taken (α : Type) where
  /-- the value read -/
  value : α
  /-- the bits after it -/
  rest : List Bool

/-- The number held by the next `n` bits, its least significant bit first, as section 3.1.1 packs
every data element other than a Huffman code. -/
def readBits : Nat → List Bool → Option (Taken Nat)
  | 0, bits => some ⟨0, bits⟩
  | _ + 1, [] => none
  | n + 1, b :: bits => (readBits n bits).map fun t => ⟨b.toNat + 2 * t.value, t.rest⟩

/-- The next `n` bytes, each eight bits. -/
def readBytes : Nat → List Bool → Option (Taken (List UInt8))
  | 0, bits => some ⟨[], bits⟩
  | n + 1, bits => do
    let b ← readBits 8 bits
    let more ← readBytes n b.rest
    some ⟨b.value.toUInt8 :: more.value, more.rest⟩

/-- The bits from the next byte boundary. A stream is whole bytes, so the bits left to the end of
the current byte are as many as the bits left modulo eight. -/
def align (bits : List Bool) : List Bool :=
  bits.drop (bits.length % 8)

/-! ## Canonical Huffman codes

Section 3.2.2 defines a Huffman code by the length of each symbol's code alone: the codes of one
length are consecutive numbers in the order of their symbols, and the shortest code of each length
follows the codes of the length below, shifted left by one. A length of zero means that a symbol
has no code.
-/

/-- `bl_count[len]`, the number of symbols whose code has `len` bits, and zero for no length. -/
def blCount (lens : List Nat) (len : Nat) : Nat :=
  if len = 0 then 0 else lens.count len

/-- `next_code[len]`, the code of the first symbol whose code has `len` bits, which is step 2 of
section 3.2.2: the codes of each length follow those of the length below, shifted left by one. -/
def nextCode (lens : List Nat) : Nat → Nat
  | 0 => 0
  | len + 1 => (nextCode lens len + blCount lens len) * 2

/-- The code of the symbol `sym`, by step 3 of section 3.2.2: `next_code` of its length, plus the
number of earlier symbols with a code of that length. -/
def codeOf (lens : List Nat) (sym : Nat) : Nat :=
  nextCode lens (lens.getD sym 0) + (lens.take sym).count (lens.getD sym 0)

/-- The symbols whose codes have `len` bits, in the order of the symbols, which by step 3 is the
order of their codes. -/
def symbolsOf (lens : List Nat) (len : Nat) : List Nat :=
  (List.range lens.length).filter fun sym => lens.getD sym 0 == len

/-- The symbol whose code has `len` bits and is the number `code`, when there is one. The codes of
one length are consecutive from `nextCode`, so it is the symbol that many places along
`symbolsOf`, which `codeOf_symbolOf` proves. -/
def symbolOf (lens : List Nat) (len code : Nat) : Option Nat :=
  if nextCode lens len ≤ code then (symbolsOf lens len)[code - nextCode lens len]? else none

/-- The symbol whose code starts the bits, read from the code's most significant bit as section
3.1.1 packs a Huffman code, when the bits begin a code of at most `fuel` bits more than the `len`
bits already read as `code`. -/
def decodeFrom (lens : List Nat) : Nat → Nat → Nat → List Bool → Option (Taken Nat)
  | 0, _, _, _ => none
  | _ + 1, _, _, [] => none
  | fuel + 1, len, code, b :: bits =>
    match symbolOf lens (len + 1) (2 * code + b.toNat) with
    | some sym => some ⟨sym, bits⟩
    | none => decodeFrom lens fuel (len + 1) (2 * code + b.toNat) bits

/-- The symbol whose code starts the bits. A code has at most 15 bits. -/
def decodeSymbol (lens : List Nat) (bits : List Bool) : Option (Taken Nat) :=
  decodeFrom lens 15 0 0 bits

/-- Lengths of at most 15 bits that do not ask for more codes than their bits can hold: the
codes of each length take a share `2 ^ -len` of the numbers, and the shares add up to at most
one. The RFC requires a code's lengths to come from a Huffman tree, and an implementation such as
zlib accepts lengths that leave some numbers unused, which RFC 1951 allows for a distance code of
one symbol, and rejects lengths that ask for more. -/
def fits (lens : List Nat) : Bool :=
  lens.all (· ≤ 15) && ((lens.filter (· ≠ 0)).map fun len => 2 ^ (15 - len)).sum ≤ 2 ^ 15

/-! ## Lengths and distances

Section 3.2.5 codes the length of a copy with a symbol from 257 to 285 and the distance with a
symbol from 0 to 29, each followed by extra bits that select a value from the symbol's range.
-/

/-- The least length of each length symbol from 257, from the table of section 3.2.5. -/
def lengthBase : List Nat :=
  [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131,
    163, 195, 227, 258]

/-- The number of extra bits of each length symbol from 257, from the table of section 3.2.5. -/
def lengthExtra : List Nat :=
  [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0]

/-- The least distance of each distance symbol, from the table of section 3.2.5. -/
def distBase : List Nat :=
  [1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537, 2049,
    3073, 4097, 6145, 8193, 12289, 16385, 24577]

/-- The number of extra bits of each distance symbol, from the table of section 3.2.5. -/
def distExtra : List Nat :=
  [0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13]

/-- Each length symbol's range ends where the next one's starts, so the length symbols cover the
lengths from 3 to 258, the last two ranges overlapping at 258 as the table has it. -/
theorem lengthBase_tiles :
    ∀ i < 27, lengthBase.getD i 0 + 2 ^ lengthExtra.getD i 0 = lengthBase.getD (i + 1) 0 := by
  decide

/-- Each distance symbol's range ends where the next one's starts, and the last ends at 32768. -/
theorem distBase_tiles :
    (∀ i < 29, distBase.getD i 0 + 2 ^ distExtra.getD i 0 = distBase.getD (i + 1) 0) ∧
      distBase.getD 29 0 + 2 ^ distExtra.getD 29 0 = 32769 := by
  decide

/-- The value from the range that starts at `base` with `extra` extra bits. -/
def readExtra (base extra : Nat) (bits : List Bool) : Option (Taken Nat) :=
  (readBits extra bits).map fun t => ⟨base + t.value, t.rest⟩

/-! ## Block data -/

/-- `out` followed by `count` bytes copied from `dist` bytes before its end, one byte at a time,
so that a copy that overlaps the bytes it writes repeats them, as section 3.2.3 describes. -/
def copy (dist : Nat) (out : List UInt8) : Nat → List UInt8
  | 0 => out
  | count + 1 => copy dist (out ++ [out.getD (out.length - dist) 0]) count

/-- The output so far and the bits after it. This is data. -/
structure Decoded where
  /-- the bytes decompressed so far -/
  out : List UInt8
  /-- the bits after them -/
  rest : List Bool

/-- The data of a block of Huffman codes after the output `out`, with the literal and length code
of lengths `lit` and the distance code of lengths `dist`, in at most `fuel` symbols, by the loop
of section 3.2.3: a literal byte is appended, the end of the block ends it, and a length is
followed by a distance and copies. A distance reaches back at most to the start of the output. -/
def codes (lit dist : List Nat) : Nat → List Bool → List UInt8 → Option Decoded
  | 0, _, _ => none
  | fuel + 1, bits, out => do
    let sym ← decodeSymbol lit bits
    if sym.value < 256 then
      codes lit dist fuel sym.rest (out ++ [sym.value.toUInt8])
    else if sym.value = 256 then
      some ⟨out, sym.rest⟩
    else if sym.value - 257 < 29 then
      do
        let len ←
          readExtra (lengthBase.getD (sym.value - 257) 0) (lengthExtra.getD (sym.value - 257) 0)
              sym.rest
        let dsym ← decodeSymbol dist len.rest
        if dsym.value < 30 then
          do
            let d ← readExtra (distBase.getD dsym.value 0) (distExtra.getD dsym.value 0) dsym.rest
            if d.value ≤ out.length then
              codes lit dist fuel d.rest (copy d.value out len.value)
            else
              none
        else
          none
    else
      none

/-- A stored block after its three header bits, by section 3.2.4: the bits to the next byte
boundary are skipped, then `LEN` and its one's complement `NLEN` in two bytes each, then `LEN`
bytes. -/
def stored (bits : List Bool) (out : List UInt8) : Option Decoded := do
  let len ← readBits 16 (align bits)
  let nlen ← readBits 16 len.rest
  if len.value + nlen.value = 65535 then
    do
      let data ← readBytes len.value nlen.rest
      some ⟨out ++ data.value, data.rest⟩
  else
    none

/-- The code lengths of a block of fixed codes, section 3.2.6: for the literal and length
symbols, 8 bits from 0, 9 from 144, 7 from 256 and 8 from 280 to 287. -/
def fixedLit : List Nat :=
  List.replicate 144 8 ++ List.replicate 112 9 ++ List.replicate 24 7 ++ List.replicate 8 8

/-- The code lengths of the fixed distance code: five bits for each of the 32 symbols, of which 30
and 31 never occur. -/
def fixedDist : List Nat :=
  List.replicate 32 5

/-! ## Dynamic headers

A dynamic block's header, section 3.2.7, gives the numbers of codes `HLIT`, `HDIST` and `HCLEN`,
then the lengths of the code-length code, three bits each in the order of `codeLengthOrder`, then
the lengths of the literal and length code and of the distance code as one run, coded with the
code-length code.
-/

/-- The order in which a dynamic header gives the lengths of the code-length code. -/
def codeLengthOrder : List Nat :=
  [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15]

/-- The next `n` numbers of `width` bits each. -/
def readList (width : Nat) : Nat → List Bool → Option (Taken (List Nat))
  | 0, bits => some ⟨[], bits⟩
  | n + 1, bits => do
    let x ← readBits width bits
    let more ← readList width n x.rest
    some ⟨x.value :: more.value, more.rest⟩

/-- The lengths of the 19 code-length symbols when the header gives `listed` in the order of
`codeLengthOrder`; a symbol the header leaves out has length zero. -/
def codeLengthLengths (listed : List Nat) : List Nat :=
  (List.range 19).map fun sym => listed.getD (codeLengthOrder.idxOf sym) 0

/-- The `total` code lengths after `acc`, decoded with the code-length code of lengths `cl` in at
most `fuel` symbols: a symbol below 16 is a length, 16 repeats the previous length 3 to 6 times,
17 repeats a zero 3 to 10 times and 18 repeats a zero 11 to 138 times. The repeats may cross from
the literal and length code into the distance code, and may not run past `total`. -/
def readLengths (cl : List Nat) (total : Nat) :
    Nat → List Nat → List Bool → Option (Taken (List Nat))
  | 0, _, _ => none
  | fuel + 1, acc, bits =>
    if total ≤ acc.length then if acc.length = total then some ⟨acc, bits⟩ else none
    else do
      let sym ← decodeSymbol cl bits
      if sym.value < 16 then
        readLengths cl total fuel (acc ++ [sym.value]) sym.rest
      else if sym.value = 16 then
        do
          let prev ← acc.getLast?
          let r ← readExtra 3 2 sym.rest
          readLengths cl total fuel (acc ++ List.replicate r.value prev) r.rest
      else if sym.value = 17 then
        do
          let r ← readExtra 3 3 sym.rest
          readLengths cl total fuel (acc ++ List.replicate r.value 0) r.rest
      else if sym.value = 18 then
        do
          let r ← readExtra 11 7 sym.rest
          readLengths cl total fuel (acc ++ List.replicate r.value 0) r.rest
      else
        none

/-- The codes of a block: the lengths of its literal and length code and of its distance code.
This is data. -/
structure Codes where
  /-- the lengths of the literal and length code -/
  lit : List Nat
  /-- the lengths of the distance code -/
  dist : List Nat

/-- The codes a dynamic header gives, after the block's first three bits. `HLIT` and `HDIST` are
at most 286 and 30, since the symbols above never occur, and the end of the block has a code. Each
code's lengths must fit, as `fits` says. -/
def dynamicHeader (bits : List Bool) : Option (Taken Codes) := do
  let hlit ← readExtra 257 5 bits
  let hdist ← readExtra 1 5 hlit.rest
  let hclen ← readExtra 4 4 hdist.rest
  let listed ← readList 3 hclen.value hclen.rest
  let cl := codeLengthLengths listed.value
  if hlit.value ≤ 286 ∧ hdist.value ≤ 30 ∧ fits cl then
    do
      let lens ← readLengths cl (hlit.value + hdist.value) (listed.rest.length + 1) [] listed.rest
      let lit := lens.value.take hlit.value
      let dist := lens.value.drop hlit.value
      if lit.getD 256 0 ≠ 0 ∧ fits lit ∧ fits dist then
        some ⟨⟨lit, dist⟩, lens.rest⟩
      else
        none
  else
    none

/-! ## Streams -/

/-- One block after its header bit `BFINAL`, by section 3.2.3: the two bits `BTYPE` and the
block they introduce. -/
def block (bits : List Bool) (out : List UInt8) : Option Decoded := do
  let kind ← readBits 2 bits
  if kind.value = 0 then
    stored kind.rest out
  else if kind.value = 1 then
    codes fixedLit fixedDist (kind.rest.length + 1) kind.rest out
  else if kind.value = 2 then
    do
      let k ← dynamicHeader kind.rest
      codes k.value.lit k.value.dist (k.rest.length + 1) k.rest out
  else
    none

/-- Blocks after the output `out`, in at most `fuel` blocks, up to and including the one whose
`BFINAL` bit is set. -/
def blocks : Nat → List Bool → List UInt8 → Option Decoded
  | 0, _, _ => none
  | fuel + 1, bits, out => do
    let final ← readBits 1 bits
    let d ← block final.rest out
    if final.value = 1 then
      some d
    else
      blocks fuel d.rest d.out

/-- What a stream decompresses to, and the bits after its last block. -/
def inflate (bits : List Bool) : Option Decoded :=
  blocks (bits.length + 1) bits []

/-! ## Writing blocks

A compressor writes the bits that the readers above read. `numBits` writes a number lowest bit
first and `codeBits` a Huffman code from its most significant bit, as section 3.1.1 packs them, and
a copy is written as its length symbol and extra bits followed by its distance symbol and extra
bits, the symbols chosen by `slotOf` from the tables of section 3.2.5.
-/

/-- The number `v` in `n` bits, its least significant bit first. -/
def numBits (v : Nat) : Nat → List Bool
  | 0 => []
  | n + 1 => (v % 2 == 1) :: numBits (v / 2) n

/-- The Huffman code `code` of `len` bits, its most significant bit first. -/
def codeBits (code len : Nat) : List Bool :=
  (numBits code len).reverse

/-- The code of the symbol `sym` in the code of lengths `lens`. -/
def symbolBits (lens : List Nat) (sym : Nat) : List Bool :=
  codeBits (codeOf lens sym) (lens.getD sym 0)

/-- The index of the last entry of `bases` that is at most `x`, which is the symbol whose range
holds `x` when `bases` are the least values of the ranges. -/
def slotOf (bases : List Nat) (x : Nat) : Nat :=
  (bases.filter (· ≤ x)).length - 1

/-- A unit of a block's data: a literal byte, or a copy of `length` bytes from `dist` bytes back.
This is data. -/
inductive Token where
  /-- a byte appended to the output -/
  | literal (b : UInt8)
  /-- a copy of `length` bytes from `dist` bytes before the end of the output -/
  | copy (length dist : Nat)

/-- The output of `tokens` written after `out`. -/
def expand (out : List UInt8) : List Token → List UInt8
  | [] => out
  | .literal b :: rest => expand (out ++ [b]) rest
  | .copy length dist :: rest => expand (copy dist out length) rest

/-- The bits of one token in the codes of lengths `lit` and `dist`. -/
def tokenBits (lit dist : List Nat) : Token → List Bool
  | .literal b => symbolBits lit b.toNat
  | .copy length d =>
    symbolBits lit (257 + slotOf lengthBase length) ++
      numBits (length - lengthBase.getD (slotOf lengthBase length) 0)
        (lengthExtra.getD (slotOf lengthBase length) 0) ++
      symbolBits dist (slotOf distBase d) ++
      numBits (d - distBase.getD (slotOf distBase d) 0) (distExtra.getD (slotOf distBase d) 0)

/-- A block of fixed codes holding `tokens`, the last one when `final` holds: the header bits
`BFINAL` and `BTYPE` of 01, the tokens' codes, and the end of the block. -/
def fixedBlockBits (final : Bool) (tokens : List Token) : List Bool :=
  [final, true, false] ++ tokens.flatMap (tokenBits fixedLit fixedDist) ++ symbolBits fixedLit 256

/-- A stored block holding `data`, the last one when `final` holds, after `pad` bits of zeros that
reach the next byte boundary: the header bits, the padding, `LEN` and `NLEN`, and the bytes. -/
def storedBlockBits (final : Bool) (pad : Nat) (data : List UInt8) : List Bool :=
  [final, false, false] ++ List.replicate pad false ++ numBits data.length 16 ++
    numBits (65535 - data.length) 16 ++
    bitsOf data

/-- The tokens a compressor may write after the output `out`: every copy is 3 to 258 bytes long
and reaches back at most 32768 bytes and no further than the start of the output. This is
proof-only evidence. -/
def Valid (out : List UInt8) : List Token → Prop
  | [] => True
  | .literal b :: rest => Valid (out ++ [b]) rest
  | .copy length dist :: rest =>
    3 ≤ length ∧
      length ≤ 258 ∧ 1 ≤ dist ∧ dist ≤ 32768 ∧ dist ≤ out.length ∧ Valid (copy dist out length) rest

end Millipede.Examples.Deflate.Spec

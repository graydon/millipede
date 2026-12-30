module

/-!
# A specification of the LZ4 block format

An LZ4 block is a run of sequences, each of which appends some literal bytes to the output and
then copies a match, a run of bytes found earlier in the output. This module states the format as
plain Lean over lists, so that the codec of `Lz4Decode` and `Lz4Encode` can be proved against
it. Nothing here runs in a compiled program.

A sequence `Seq` holds its literals, the offset of its match and the match's length, and the last
sequence of a block has no match, which a length of zero says. `expand` gives the output of a run
of sequences, copying each match one byte at a time, so that a match that overlaps the bytes it
writes repeats them as the format requires. `parse` reads the sequences from the bytes of a
block, and `decompress` is what a block decompresses to: the expansion of its sequences, when
they parse, every match reaches back only into bytes already written, and the output fits.

`format` writes the bytes of a run of sequences as the format document lays them out, and
`WellFormed` states the document's rules for the end of a block, which a decoder need not check
but an encoder must keep. `Encodes data block` says that `block` parses to well-formed sequences
that decode to `data`, and `compressBound` is the room an encoder may need.
-/

@[expose] public section

namespace Millipede.Examples.Lz4

/-! ## The format's constants

The format document names these numbers, and the codec's code uses the names. The definitions of
`Spec` below write them as numerals, which the proofs' arithmetic reads directly.
-/

/-- The width in bits of each of a token's two nibbles. -/
abbrev nibbleBits : Nat :=
  4

/-- The largest nibble of a token, which says that extension bytes follow it; also the mask of a
token's low nibble. The document's `RUN_MASK` and `ML_MASK`. -/
abbrev nibbleMax : Nat :=
  15

/-- An extension byte of this value is followed by another. -/
abbrev extMore : Nat :=
  255

/-- The fewest bytes a match copies, which the token's low nibble counts from. The document's
`MINMATCH`. -/
abbrev minMatch : Nat :=
  4

/-- The bytes at the end of a block's output that are literals. The document's `LASTLITERALS`. -/
abbrev lastLiterals : Nat :=
  5

/-- The bytes before the end of a block's output within which no match starts. The document's
`MFLIMIT`. -/
abbrev matchLimit : Nat :=
  12

/-- The bytes of an offset: a match starts at most `offsetLimit - 1` bytes back. -/
abbrev offsetLimit : Nat :=
  65536

/-- The most bytes a block decompresses to, which is the most the encoder takes at once. -/
abbrev blockMax : Nat :=
  65536

end Millipede.Examples.Lz4

namespace Millipede.Examples.Lz4.Spec

/-- One sequence of a block. This is data. -/
structure Seq where
  /-- the bytes copied to the output as they are -/
  lits : List UInt8
  /-- how many bytes before the end of the output the match starts -/
  offset : Nat
  /-- the number of bytes the match copies, zero for the last sequence of a block -/
  length : Nat
  deriving DecidableEq, Repr

/-! ## Expansion -/

/-- `out` followed by `count` bytes copied from `offset` bytes before its end, one byte at a time,
so that a copy that overlaps the bytes it writes repeats them. -/
def copyMatch (offset : Nat) (out : List UInt8) : Nat → List UInt8
  | 0 => out
  | count + 1 => copyMatch offset (out ++ [out.getD (out.length - offset) 0]) count

/-- The output of `seqs` written after the bytes `out`. -/
def expand (out : List UInt8) : List Seq → List UInt8
  | [] => out
  | s :: rest => expand (copyMatch s.offset (out ++ s.lits) s.length) rest

/-- The output of a run of sequences. -/
def decode (seqs : List Seq) : List UInt8 :=
  expand [] seqs

/-- Whether every match of `seqs` reaches back only into bytes already written, when `before`
bytes precede the sequences: a match's offset is at least one and at most the bytes before it. -/
def reaches (before : Nat) : List Seq → Bool
  | [] => true
  | s :: rest =>
    (s.length == 0 || 0 < s.offset && s.offset ≤ before + s.lits.length) &&
      reaches (before + s.lits.length + s.length) rest

/-! ## Parsing -/

/-- A number read from the front of a list of bytes, and the bytes after it. This is data. -/
structure Taken where
  /-- the number read -/
  value : Nat
  /-- the bytes after it -/
  rest : List UInt8
  deriving DecidableEq, Repr

/-- The extension of a length that has reached `acc`: each byte is added to it, and a byte of 255
is followed by another. -/
def extend (acc : Nat) : List UInt8 → Option Taken
  | [] => none
  | b :: rest => if b = 255 then extend (acc + 255) rest else some ⟨acc + b.toNat, rest⟩

/-- The length a nibble of a token gives, at least `base`: `base` and the nibble, which when it is
15 the bytes after the token extend. -/
def lengthOf (nibble base : Nat) (bytes : List UInt8) : Option Taken :=
  if nibble = 15 then extend (base + 15) bytes else some ⟨base + nibble, bytes⟩

/-- The sequences of a block, read in at most `fuel` steps. A sequence is a token, whose high
nibble gives the number of literals and whose low nibble the match length less four, the
extension of the literal length, the literals, a two-byte little-endian offset and the extension
of the match length. The block ends right after the literals of its last sequence. -/
def parseFrom : Nat → List UInt8 → Option (List Seq)
  | 0, _ => none
  | _ + 1, [] => none
  | fuel + 1, token :: bytes =>
    (lengthOf (token.toNat / 16) 0 bytes).bind fun lit =>
      if lit.rest.length < lit.value then none
      else
        match lit.rest.drop lit.value with
        | [] => some [⟨lit.rest.take lit.value, 0, 0⟩]
        | [_] => none
        | lo :: hi :: bytes =>
          (lengthOf (token.toNat % 16) 4 bytes).bind fun len =>
            (parseFrom fuel len.rest).map
              (⟨lit.rest.take lit.value, lo.toNat + 256 * hi.toNat, len.value⟩ :: ·)

/-- The sequences of a block. Each sequence takes at least one byte, so as many steps as the block
has bytes are enough. -/
def parse (block : List UInt8) : Option (List Seq) :=
  parseFrom block.length block

/-- What a block decompresses to when the output has room for `capacity` bytes: the expansion of
its sequences, when they parse, every match reaches back into bytes already written, and the
expansion fits. -/
def decompress (block : List UInt8) (capacity : Nat) : Option (List UInt8) :=
  (parse block).bind fun seqs =>
    if reaches 0 seqs ∧ (decode seqs).length ≤ capacity then some (decode seqs) else none

/-! ## Writing a block

The format document describes a block by the bytes of its sequences, which `format` writes. A
decoder reads every block that `parse` accepts, but an encoder writes only blocks that also keep
the rules of `WellFormed` for the end of a block, which the reference decoder relies on to copy
in long strides.
-/

/-- The bytes that extend a length by `rest`: a byte of 255 for each whole 255 in `rest`, then the
remainder, which is under 255 and so ends the extension. -/
def extBytes (rest : Nat) : List UInt8 :=
  List.replicate (rest / 255) 255 ++ [(rest % 255).toUInt8]

/-- The bytes after a token that extend a length `len` held in a nibble as `min len 15`: none when
`len` is under 15, and the extension by `len - 15` otherwise. -/
def lengthExt (len : Nat) : List UInt8 :=
  if 15 ≤ len then extBytes (len - 15) else []

/-- The first half of a sequence: the token, whose high nibble counts the literals and whose low
nibble is `matchNibble`, then the extension of the literal count, then the literals. -/
def literalBytes (lits : List UInt8) (matchNibble : Nat) : List UInt8 :=
  (min lits.length 15 * 16 + matchNibble).toUInt8 :: (lengthExt lits.length ++ lits)

/-- The second half of a sequence with a match: the offset as two little-endian bytes, then the
extension of the match length less four. -/
def matchBytes (offset length : Nat) : List UInt8 :=
  (offset % 256).toUInt8 :: (offset / 256 % 256).toUInt8 :: lengthExt (length - 4)

/-- The bytes of one sequence. The last sequence has no match, so it is its literals' half with a
low nibble of zero. Any other is its literals' half with the match length less four in the low
nibble, followed by its match's half. -/
def seqBytes (s : Seq) : List UInt8 :=
  if s.length = 0 then literalBytes s.lits 0
  else literalBytes s.lits (min (s.length - 4) 15) ++ matchBytes s.offset s.length

/-- The bytes of a block made of the sequences `seqs`. -/
def format (seqs : List Seq) : List UInt8 :=
  seqs.flatMap seqBytes

/-- The rules that the format document sets on the sequences of a block and that an encoder must
keep, beyond what `parse` checks. This is proof-only evidence, and each field is one rule. -/
structure WellFormed (seqs : List Seq) : Prop where
  /-- the block ends with a sequence of literals only, whose offset and length are zero -/
  endsWithLiterals : ∃ body lits, seqs = body ++ [⟨lits, 0, 0⟩]
  /-- every sequence before the last has a match of at least four bytes at an offset from 1 to
  65535 -/
  matchesOk : ∀ s ∈ seqs.dropLast, 4 ≤ s.length ∧ 1 ≤ s.offset ∧ s.offset ≤ 65535
  /-- every match reaches back only into bytes already written -/
  reachesBack : reaches 0 seqs = true
  /-- the last five bytes of the output, or all of it when it is shorter, are literals -/
  lastFive : ∀ body last, seqs = body ++ [last] → min 5 (decode seqs).length ≤ last.lits.length
  /-- the last match starts at least 12 bytes before the end of the output -/
  lastMatch : ∀ body pen last, seqs = body ++ [pen, last] → 12 ≤ pen.length + last.lits.length
  /-- an output of under 13 bytes is a single run of literals -/
  short : (decode seqs).length < 13 → seqs.length = 1

/-- `block` is a well-formed block whose sequences decode to `data`, which is what an encoder
must write for `data`. -/
def Encodes (data block : List UInt8) : Prop :=
  ∃ seqs, parse block = some seqs ∧ WellFormed seqs ∧ decode seqs = data

/-- The room an encoder may need to write a block for `n` bytes of input, as liblz4's
`LZ4_COMPRESSBOUND` gives it. -/
def compressBound (n : Nat) : Nat :=
  n + n / 255 + 16

end Millipede.Examples.Lz4.Spec

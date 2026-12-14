module

/-!
# A specification of the LZ4 block format

An LZ4 block is a run of sequences, each of which appends some literal bytes to the output and
then copies a match, a run of bytes found earlier in the output. This module states the format as
plain Lean over lists, so that the codec of `Millipede.Examples.Lz4Block` can be proved against
it. Nothing here runs in a compiled program.

A sequence `Seq` holds its literals, the offset of its match and the match's length, and the last
sequence of a block has no match, which a length of zero says. `expand` gives the output of a run
of sequences, copying each match one byte at a time, so that a match that overlaps the bytes it
writes repeats them as the format requires. `parse` reads the sequences from the bytes of a
block, and `decompress` is what a block decompresses to: the expansion of its sequences, when
they parse, every match reaches back only into bytes already written, and the output fits.
-/

@[expose] public section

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
def decode (seqs : List Seq) : List UInt8 := expand [] seqs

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
      if lit.rest.length < lit.value then none else
      match lit.rest.drop lit.value with
      | [] => some [⟨lit.rest.take lit.value, 0, 0⟩]
      | [_] => none
      | lo :: hi :: bytes =>
        (lengthOf (token.toNat % 16) 4 bytes).bind fun len =>
          (parseFrom fuel len.rest).map
            (⟨lit.rest.take lit.value, lo.toNat + 256 * hi.toNat, len.value⟩ :: ·)

/-- The sequences of a block. Each sequence takes at least one byte, so as many steps as the block
has bytes are enough. -/
def parse (block : List UInt8) : Option (List Seq) := parseFrom block.length block

/-- What a block decompresses to when the output has room for `capacity` bytes: the expansion of
its sequences, when they parse, every match reaches back into bytes already written, and the
expansion fits. -/
def decompress (block : List UInt8) (capacity : Nat) : Option (List UInt8) :=
  (parse block).bind fun seqs =>
    if reaches 0 seqs ∧ (decode seqs).length ≤ capacity then some (decode seqs) else none

end Millipede.Examples.Lz4.Spec

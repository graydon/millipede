module

public import Millipede.Examples.Gzip.GzipTool
public import Millipede.Examples.Gzip.GzipSpec

/-!
# Tests of DEFLATE and gzip

The decoder `inflate` of `Examples/Gzip/Inflate.lean` and the reader `readMember` of
`Examples/Gzip/Gzip.lean` are safe on every input: their preconditions bound the room in the window and
say nothing of the bytes. The tables the decoder and the compressor read are computed from the
lists of RFC 1951 when their modules are elaborated, and the tests below check entries of them
against values the RFC gives, so a wrong entry in a list is caught here as well as by
`scripts/test-examples.sh`.

The specification of `Examples/Gzip/DeflateSpec.lean` and `Examples/Gzip/GzipSpec.lean` is checked against
streams that zlib and Python's `gzip` module wrote: a block of fixed codes, a stored block, a
block of dynamic codes and a gzip member, each of which it decodes to the bytes compressed, and the
member with a wrong CRC, which it rejects.
-/

namespace Millipede.Tests.Programs.Deflate
open Millipede Millipede.Lib Millipede.Examples.Deflate

-- the precondition of `inflate` is the room it writes into, and it says nothing of the input
example (c_data : Slice UInt8) (c : Window 0 c_data.toList.length) (b : BitBuf) (blk : Block)
    (k : Codes) (win : Arr UInt8 98304) (out limit : usize) :
    inflate.Pre c_data c b blk k win out limit ↔
      out + 258 ≤ limit ∧ limit ≤ 98304 ∧ out < 2 ^ 32 ∧ limit < 2 ^ 32 := by
  simp [inflate.Pre]

-- `readMember` and the gzip program's step have no precondition, and they meet every obligation
example (g : Gunzip) (src : Arr UInt8 65536) (win : Arr UInt8 98304) :
    readMember.Pre g src win := by
  simp [readMember.Pre]
#check (inflate.safe : inflate.SafeGoal)
#check (readMember.safe : readMember.SafeGoal)

-- the length code 265 covers 11 and 12 with one extra bit, and 285 is 258 alone
example : lengthCodes[8] = 11 + 1 * 65536 ∧ lengthCodes[28] = 258 := by decide
-- the distance code 29 covers 24577 to 32768 with 13 extra bits
example : distCodes[29] = 24577 + 13 * 65536 := by decide
-- the compressor's slots invert those tables at their edges
example : lengthSlots[10] = 7 ∧ lengthSlots[11] = 8 ∧ lengthSlots[257] = 27 ∧
    lengthSlots[258] = 28 := by decide
-- the distance slots past 256 are indexed by multiples of 128
set_option maxRecDepth 100000 in
example : distSlots[0] = 0 ∧ distSlots[4] = 4 ∧ distSlots[255] = 15 ∧ distSlots[511] = 29 := by
  decide
-- the fixed code of `a` is 00110000 + 97 in eight bits, sent from its last bit, and the end of a
-- block is seven zero bits
example : fixedLitCodes[97] = 0x89 + 8 * 65536 ∧ fixedLitCodes[256] = 7 * 65536 := by decide
-- a dynamic header gives the code-length code's lengths in this order
example : lengthOrder[0] = 16 ∧ lengthOrder[3] = 0 ∧ lengthOrder[18] = 15 := by decide

/-! ## The specification against zlib -/

open Millipede.Examples.Deflate.Spec in
-- "hello hello hello" and a newline, in one block of fixed codes with two copies
example : (inflate (bitsOf [203, 72, 205, 201, 201, 87, 200, 64, 144, 92, 0])).map (·.out) =
    some [104, 101, 108, 108, 111, 32, 104, 101, 108, 108, 111, 32, 104, 101, 108, 108, 111, 10] := by
  decide +kernel

open Millipede.Examples.Deflate.Spec in
-- "stored!" in a stored block
example : (inflate (bitsOf [1, 7, 0, 248, 255, 115, 116, 111, 114, 101, 100, 33])).map (·.out) =
    some [115, 116, 111, 114, 101, 100, 33] := by
  decide +kernel

open Millipede.Examples.Deflate.Spec in
-- "bacca…" of 17 bytes in a block of dynamic codes
example : (inflate (bitsOf [5, 193, 1, 1, 0, 0, 0, 64, 160, 173, 248, 255, 65, 73, 17, 166, 146,
    49])).map (·.out) = some [98, 97, 99, 99, 97, 99, 97, 98, 99, 98, 98, 98, 97, 99, 98, 99, 97] := by
  decide +kernel

/-- A gzip member of "hello hello hello" and a newline, as Python's `gzip.compress` writes it. -/
def sampleMember : List UInt8 := [31, 139, 8, 0, 0, 0, 0, 0, 2, 255, 203, 72, 205, 201, 201, 87,
  200, 64, 144, 92, 0, 59, 124, 138, 223, 18, 0, 0, 0]

open Millipede.Examples.Deflate.Spec in
example : gunzip sampleMember =
    some [104, 101, 108, 108, 111, 32, 104, 101, 108, 108, 111, 32, 104, 101, 108, 108, 111, 10] := by
  decide +kernel

open Millipede.Examples.Deflate.Spec in
-- a wrong byte of the CRC in the trailer is rejected
example : gunzip (sampleMember.set 21 60) = none := by
  decide +kernel

end Millipede.Tests.Programs.Deflate

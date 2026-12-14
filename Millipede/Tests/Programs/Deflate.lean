module

public import Millipede.Examples.GzipTool

/-!
# Tests of DEFLATE and gzip

The decoder `inflate` of `Examples/Inflate.lean` and the reader `readMember` of
`Examples/Gzip.lean` are safe on every input: their preconditions bound the room in the window and
say nothing of the bytes. The tables the decoder and the compressor read are computed from the
lists of RFC 1951 when their modules are elaborated, and the tests below check entries of them
against values the RFC gives, so a wrong entry in a list is caught here as well as by
`scripts/test-examples.sh`.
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

end Millipede.Tests.Programs.Deflate

module

public import Millipede.Target.RV32.Encode
public import Millipede.Target.RV.Decode

/-!
# The RISC-V 32 decoder

The decoder finds the form of `Form.table` whose pattern a word holds and reads its fields,
gathering a scattered immediate back into one number. A word no form matches decodes to nothing.
-/

namespace Millipede.RV32

/-- The forms of the subset with their patterns and masks. -/
public abbrev Form.table : Backend.FormTable Form :=
  RV.Form.tableOf false [.w1, .w2, .w4] loadPattern storePattern

/-- `decodeWord` decodes one word into the instruction of the form it matches, if any. -/
@[expose]
public def decodeWord : BitVec 32 → Option MachInstr :=
  RV.decodeWordWith 5 Form.table

/-- `decode` decodes the instruction at the front of `bytes`. -/
@[expose]
public def decode : List UInt8 → Option MachInstr :=
  RV.decodeWith 5 Form.table

end Millipede.RV32

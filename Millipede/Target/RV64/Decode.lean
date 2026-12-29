module

public import Millipede.Target.RV64.Encode
public import Millipede.Target.RV.Decode

/-!
# The RISC-V 64 decoder

The decoder finds the form of `Form.table` whose pattern a word holds and reads its fields,
gathering a scattered immediate back into one number. A word no form matches decodes to nothing.
-/

namespace Millipede.RV64

/-- The forms of the subset with their patterns and masks. -/
public abbrev Form.table : Backend.FormTable Form :=
  RV.Form.tableOf true [.w1, .w2, .w4, .w8] loadPattern storePattern

/-- `decodeWord` decodes one word into the instruction of the form it matches, if any. -/
@[expose]
public def decodeWord : BitVec 32 → Option MachInstr :=
  RV.decodeWordWith 6 Form.table

/-- `decode` decodes the instruction at the front of `bytes`. -/
@[expose]
public def decode : List UInt8 → Option MachInstr :=
  RV.decodeWith 6 Form.table

end Millipede.RV64

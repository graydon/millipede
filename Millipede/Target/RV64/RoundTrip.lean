module

public import Millipede.Target.RV64.Decode
public import Millipede.Target.RV.RoundTrip

/-!
# The decoder inverts the encoder (RV64)

`decode_encode` says that decoding the word of an encoded machine instruction gives it back, and
`decode_encodeBytes` says the same of its four bytes followed by any others.
-/

namespace Millipede.RV64

/-- The RV64 codec specification for the shared round-trip proofs. -/
private abbrev codecSpec : RV.CodecSpec :=
  { W := Flat.Width
    shamt6 := true
    widths := [.w1, .w2, .w4, .w8]
    loadPat := loadPattern
    storePat := storePattern }

/-- Every distinct pair of RV64 instruction forms has disjoint fixed bit patterns. -/
private theorem Form.all_apart : Form.table.forms.Pairwise Form.table.Apart := by decide

/-- A form's pattern holds no bit of its shape's fields. -/
public theorem Form.free {form : Form} {shape : Shape} (hs : form.shape = shape) :
    form.pattern &&& shape.fields = 0 := by
  subst hs
  cases form with
  | reg op => cases op <;> decide
  | imm op => cases op <;> decide
  | branch cond => cases cond <;> decide
  | load width => cases width <;> decide
  | store width => cases width <;> decide
  | slli
  | lui
  | jal
  | ret
  | ecall => decide

/-- The RV64 codec specification satisfies all disjointness and membership obligations. -/
private theorem codecSpec_valid : codecSpec.Valid :=
  { apart := Form.all_apart
    loadMem := fun w => by cases w <;> simp [codecSpec, RV.Form.allOf]
    storeMem := fun w => by cases w <;> simp [codecSpec, RV.Form.allOf]
    free := fun _ => Form.free rfl }

/-- Decoding an encoded RV64 instruction word recovers the instruction. -/
public theorem decode_encode {instr : MachInstr} {word : BitVec 32} (h : encode instr = some word) :
    decodeWord word = some instr :=
  RV.decode_encode_with codecSpec codecSpec_valid h

/-- Decoding the bytes of an encoded RV64 instruction, followed by any bytes, recovers it. -/
public theorem decode_encodeBytes {instr : MachInstr} {bytes : List UInt8}
    (h : encodeBytes instr = some bytes) (rest : List UInt8) :
    decode (bytes ++ rest) = some instr :=
  RV.decode_encodeBytes_with codecSpec codecSpec_valid h rest

end Millipede.RV64

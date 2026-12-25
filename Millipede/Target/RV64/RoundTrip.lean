module

public import Millipede.Target.RV64.Decode
public import Millipede.Target.RV.RoundTrip

/-!
# The decoder inverts the encoder (RV64)

`decode_encode` says that decoding the word of an encoded machine instruction gives it back, and
`decode_encodeBytes` says the same of its four bytes followed by any others.
-/

namespace Millipede.RV64

private theorem Form.all_apart : Form.table.forms.Pairwise Form.table.Apart := by decide

/-- A form's pattern holds no bit of its shape's fields. -/
public theorem Form.free {form : Form} {shape : Shape} (hs : form.shape = shape) :
    form.pattern &&& shape.fields = 0 := by
  subst hs; cases form <;> (try rename_i x; cases x) <;> decide

private theorem all_free (form : Form) :
    form.patternWith loadPattern storePattern &&& form.shape.fieldsWith true = 0 :=
  Form.free rfl

/-- **The decoder inverts the encoder.** Decoding an encoded instruction's word gives it back. -/
public theorem decode_encode {instr : MachInstr} {word : BitVec 32} (h : encode instr = some word) :
    decodeWord word = some instr :=
  RV.decode_encode_with (W := Flat.Width) true [.w1, .w2, .w4, .w8] loadPattern storePattern
    Form.all_apart
    (fun w => by cases w <;> simp [RV.Form.allOf])
    (fun w => by cases w <;> simp [RV.Form.allOf])
    all_free h

/-- Decoding the bytes of an encoded instruction, followed by any bytes, gives it back. -/
public theorem decode_encodeBytes {instr : MachInstr} {bytes : List UInt8}
    (h : encodeBytes instr = some bytes) (rest : List UInt8) :
    decode (bytes ++ rest) = some instr :=
  RV.decode_encodeBytes_with (W := Flat.Width) true [.w1, .w2, .w4, .w8] loadPattern storePattern
    Form.all_apart
    (fun w => by cases w <;> simp [RV.Form.allOf])
    (fun w => by cases w <;> simp [RV.Form.allOf])
    all_free h rest

end Millipede.RV64

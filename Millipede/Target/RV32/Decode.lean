module

public import Millipede.Target.RV32.Encode
public import Millipede.Target.RV64.Decode

@[expose] public section

/-!
# The RV32 decoder and the codec laws

The RV32 decoder decodes a word as RV64 does and then accepts the result only if it is the RV64
counterpart of an RV32 instruction that is valid in the base configuration. A word that RV64
decodes as `addiw`, as a shift by 32 or more, as a doubleword access or `lwu`, or, under RV32E,
as an instruction naming `x16` to `x31` therefore decodes to `none`. The laws follow from the RV64
codec laws, since `ofRV64` inverts `toRV64`.
-/

namespace Millipede.RV32

/-- Accept an RV64 instruction that is the counterpart of an RV32 instruction valid in `b`. -/
def ofRV64In (b : Base) (j : RV64.Instr) : Option Instr :=
  (Instr.ofRV64 j).bind fun i => if i.valid b then some i else none

/-- Decode a word in base configuration `b`. -/
def decodeWord (b : Base) (w : BitVec 32) : Option Instr := (RV64.decodeWord w).bind (ofRV64In b)

/-- The decoder in base configuration `b`, which returns the instruction in the first four bytes
and its length 4. -/
def decode (b : Base) (bs : List UInt8) : Option (Instr × Nat) :=
  (RV64.decode bs).bind fun (j, n) => (ofRV64In b j).map (·, n)

theorem ofRV64In_toRV64 {b : Base} {i : Instr} (h : i.valid b = true) :
    ofRV64In b i.toRV64 = some i := by
  simp [ofRV64In, Instr.ofRV64_toRV64, h]

theorem ofRV64In_some {b : Base} {j : RV64.Instr} {i : Instr} (h : ofRV64In b j = some i) :
    i.valid b = true ∧ i.toRV64 = j := by
  simp only [ofRV64In, Option.bind_eq_some_iff, Option.ite_none_right_eq_some,
    Option.some.injEq] at h
  obtain ⟨i', hj, hv, rfl⟩ := h
  exact ⟨hv, Instr.toRV64_of_ofRV64 hj⟩

/-- Decoding a word inverts encoding, for every valid instruction. -/
theorem decodeWord_encode {b : Base} {i : Instr} (h : i.valid b = true) :
    decodeWord b (encode i) = some i := by
  simp [decodeWord, encode, RV64.decodeWord_encode (Instr.valid_toRV64 h), ofRV64In_toRV64 h]

/-- A decoded word is the encoding of a valid instruction. -/
theorem decodeWord_some {b : Base} {w : BitVec 32} {i : Instr} (h : decodeWord b w = some i) :
    i.valid b = true ∧ encode i = w := by
  simp only [decodeWord, Option.bind_eq_some_iff] at h
  obtain ⟨j, hj, hi⟩ := h
  obtain ⟨hv, rfl⟩ := ofRV64In_some hi
  exact ⟨hv, (RV64.decodeWord_some hj).2⟩

/-- Decoding inverts encoding, for every valid instruction and any trailing bytes. -/
theorem decode_encode {b : Base} {i : Instr} (h : i.valid b = true) (rest : List UInt8) :
    decode b (bytes i ++ rest) = some (i, 4) := by
  simp [decode, bytes, RV64.decode_encode (Instr.valid_toRV64 h), ofRV64In_toRV64 h]

/-- Only encodings decode, so a decoded instruction is valid, four bytes long and its encoding
begins the bytes it was read from. -/
theorem decode_spec {b : Base} {bs : List UInt8} {i : Instr} {n : Nat}
    (h : decode b bs = some (i, n)) : n = 4 ∧ i.valid b = true ∧ bs = bytes i ++ bs.drop 4 := by
  simp only [decode, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨⟨j, m⟩, hd, i', hi, rfl, rfl⟩ := h
  obtain ⟨hv, rfl⟩ := ofRV64In_some hi
  obtain ⟨rfl, -, hb⟩ := RV64.decode_spec hd
  exact ⟨rfl, hv, hb⟩

/-- A decoded instruction uses four of the available bytes. -/
theorem decode_length {b : Base} {bs : List UInt8} {i : Instr} {n : Nat}
    (h : decode b bs = some (i, n)) : 0 < n ∧ n ≤ bs.length := by
  obtain ⟨rfl, -, hb⟩ := decode_spec h
  rw [hb, List.length_append, bytes_length]; omega

end Millipede.RV32

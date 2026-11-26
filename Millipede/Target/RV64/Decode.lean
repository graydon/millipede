module

public import Millipede.Target.RV64.Encode

@[expose] public section

/-!
# The RV64 decoder and the codec laws

`decode bs` reads the first four bytes of `bs` as a little-endian word and decodes it in two
stages. First `parse` dispatches on the major opcode and, where it must, on `funct3` and
`funct7`, and reads the operand fields. The parser is lenient, so it ignores bits that the
encoding fixes but that do not select the class, such as the upper bits of `funct7` in a register
operation. Then `decodeWord` re-encodes the parsed instruction and accepts it only if it is
encodable and the word is exactly its encoding.

Only encodings of the subset therefore decode, and every other word decodes to `none`, where the
machine is stuck. The laws say that decoding inverts encoding for every encodable instruction and
that a decoded instruction is four bytes long and is the encoding of an encodable instruction.
The parser reads a field of the word as a quotient and remainder by powers of two, so the laws
follow from linear arithmetic by `omega`.
-/

namespace Millipede.RV64

/-- The lenient parser, which reads an instruction of the class that the opcode bits select from
the word `w`. -/
def parse (w : Nat) : Option Instr :=
  let d : Reg := BitVec.ofNat 5 (w / 128)
  let s : Reg := BitVec.ofNat 5 (w / 32768)
  let t : Reg := BitVec.ofNat 5 (w / 1048576)
  let f3 := w / 4096 % 8
  let opc := w % 128
  if opc = 0x37 then some (.lui d (BitVec.ofNat 20 (w / 4096)))
  else if opc = 0x17 then some (.auipc d (BitVec.ofNat 20 (w / 4096)))
  else if opc = 0x13 then
    if f3 = 1 then some (.shImm .slli d s (BitVec.ofNat 6 (w / 1048576)))
    else if f3 = 5 then
      some (.shImm (if w / 1073741824 % 2 = 1 then .srai else .srli) d s (BitVec.ofNat 6 (w / 1048576)))
    else some (.opImm (ImmOp.ofBits (BitVec.ofNat 3 f3)) d s (BitVec.ofNat 12 (w / 1048576)))
  else if opc = 0x1B ∧ f3 = 0 then some (.addiw d s (BitVec.ofNat 12 (w / 1048576)))
  else if opc = 0x33 then
    if w / 33554432 % 2 = 1 then some (.mop (MulOp.ofBits (BitVec.ofNat 3 f3)) d s t)
    else some (.op (AluOp.ofBits (BitVec.ofNat 4 (w / 1073741824 % 2 * 8 + f3))) d s t)
  else if opc = 0x03 then
    some (.load (Width.ofBits (BitVec.ofNat 2 f3)) (decide (f3 / 4 = 1)) d s
      (BitVec.ofNat 12 (w / 1048576)))
  else if opc = 0x23 then
    some (.store (Width.ofBits (BitVec.ofNat 2 f3)) t s
      (BitVec.ofNat 12 (w / 33554432 * 32 + w / 128 % 32)))
  else if opc = 0x6F then
    some (.jal d (BitVec.ofNat 20 (w / 2147483648 * 524288 + w / 4096 % 256 * 2048 +
      w / 1048576 % 2 * 1024 + w / 2097152 % 1024)))
  else if opc = 0x67 ∧ f3 = 0 then some (.jalr d s (BitVec.ofNat 12 (w / 1048576)))
  else if opc = 0x63 then
    some (.branch (BrCond.ofBits (BitVec.ofNat 3 f3)) s t (BitVec.ofNat 12 (w / 2147483648 * 2048 +
      w / 128 % 2 * 1024 + w / 33554432 % 64 * 16 + w / 256 % 16)))
  else if w = 0x73 then some .ecall
  else none

/-- Decode a word, which is accepted only if it is the encoding of an encodable instruction. -/
def decodeWord (w : BitVec 32) : Option Instr :=
  (parse w.toNat).bind fun i => if i.valid && encode i == w then some i else none

/-- The little-endian word of four bytes. -/
def word4 (b0 b1 b2 b3 : UInt8) : BitVec 32 := BitVec.ofNat 32 (natOfBytes [b0, b1, b2, b3])

/-- The decoder, which returns the instruction in the first four bytes and its length 4. -/
def decode : List UInt8 → Option (Instr × Nat)
  | b0 :: b1 :: b2 :: b3 :: _ => (decodeWord (word4 b0 b1 b2 b3)).map (·, 4)
  | _ => none

/-! ## The split immediates

Each split immediate is cut into its pieces before `omega` reads them back, since `omega` does not
relate several quotients of one number by itself. -/

theorem encS_spec (imm : BitVec 12) :
    encS imm % 128 = 0 ∧ encS imm / 4096 % 8192 = 0 ∧ encS imm < 2 ^ 32 ∧
    ∀ r, r % 4096 < 128 → r < 33554432 →
      BitVec.ofNat 12 ((r + encS imm) / 33554432 * 32 + (r + encS imm) / 128 % 32) = imm := by
  have := imm.isLt
  obtain ⟨a, b, ha, hb, h⟩ : ∃ a b, a < 32 ∧ b < 128 ∧ imm.toNat = a + 32 * b :=
    ⟨imm.toNat % 32, imm.toNat / 32, by omega, by omega, by omega⟩
  have e : encS imm = a * 128 + b * 33554432 := by simp only [encS, h]; omega
  refine ⟨by rw [e]; clear h this; omega, by rw [e]; clear h this; omega, by rw [e]; clear h this; omega, fun r h1 h2 => BitVec.eq_of_toNat_eq ?_⟩
  obtain ⟨r0, r1, h0, h1, rfl⟩ : ∃ r0 r1, r0 < 128 ∧ r1 < 8192 ∧ r = r0 + 4096 * r1 :=
    ⟨r % 4096, r / 4096, by omega, by omega, by omega⟩
  rw [BitVec.toNat_ofNat, e, h]; clear h this; omega

theorem encB_spec (imm : BitVec 12) :
    encB imm % 128 = 0 ∧ encB imm / 4096 % 8192 = 0 ∧ encB imm < 2 ^ 32 ∧
    ∀ r, r % 4096 < 128 → r < 33554432 →
      BitVec.ofNat 12 ((r + encB imm) / 2147483648 * 2048 + (r + encB imm) / 128 % 2 * 1024 +
        (r + encB imm) / 33554432 % 64 * 16 + (r + encB imm) / 256 % 16) = imm := by
  have := imm.isLt
  obtain ⟨a, b, c, e, ha, hb, hc, he, h⟩ : ∃ a b c e, a < 16 ∧ b < 64 ∧ c < 2 ∧ e < 2 ∧
      imm.toNat = a + 16 * b + 1024 * c + 2048 * e :=
    ⟨imm.toNat % 16, imm.toNat / 16 % 64, imm.toNat / 1024 % 2, imm.toNat / 2048,
      by omega, by omega, by omega, by omega, by omega⟩
  have q : encB imm = c * 128 + a * 256 + b * 33554432 + e * 2147483648 := by
    simp only [encB, h]; omega
  refine ⟨by rw [q]; clear h this; omega, by rw [q]; clear h this; omega, by rw [q]; clear h this; omega, fun r h1 h2 => BitVec.eq_of_toNat_eq ?_⟩
  obtain ⟨r0, r1, h0, h1, rfl⟩ : ∃ r0 r1, r0 < 128 ∧ r1 < 8192 ∧ r = r0 + 4096 * r1 :=
    ⟨r % 4096, r / 4096, by omega, by omega, by omega⟩
  rw [BitVec.toNat_ofNat, q, h]; clear h this
  have x1 : (r0 + 4096 * r1 + (c * 128 + a * 256 + b * 33554432 + e * 2147483648)) / 2147483648 = e := by
    omega
  have x2 : (r0 + 4096 * r1 + (c * 128 + a * 256 + b * 33554432 + e * 2147483648)) / 128 % 2 = c := by
    omega
  have x3 : (r0 + 4096 * r1 + (c * 128 + a * 256 + b * 33554432 + e * 2147483648)) / 33554432 % 64 = b := by
    omega
  have x4 : (r0 + 4096 * r1 + (c * 128 + a * 256 + b * 33554432 + e * 2147483648)) / 256 % 16 = a := by
    omega
  rw [x1, x2, x3, x4]; omega

theorem encJ_spec (imm : BitVec 20) :
    encJ imm % 4096 = 0 ∧ encJ imm < 2 ^ 32 ∧
    ∀ r, r < 4096 →
      BitVec.ofNat 20 ((r + encJ imm) / 2147483648 * 524288 + (r + encJ imm) / 4096 % 256 * 2048 +
        (r + encJ imm) / 1048576 % 2 * 1024 + (r + encJ imm) / 2097152 % 1024) = imm := by
  have := imm.isLt
  obtain ⟨a, b, c, e, ha, hb, hc, he, h⟩ : ∃ a b c e, a < 1024 ∧ b < 2 ∧ c < 256 ∧ e < 2 ∧
      imm.toNat = a + 1024 * b + 2048 * c + 524288 * e :=
    ⟨imm.toNat % 1024, imm.toNat / 1024 % 2, imm.toNat / 2048 % 256, imm.toNat / 524288,
      by omega, by omega, by omega, by omega, by omega⟩
  have q : encJ imm = c * 4096 + b * 1048576 + a * 2097152 + e * 2147483648 := by
    simp only [encJ, h]; omega
  refine ⟨by rw [q]; clear h this; omega, by rw [q]; clear h this; omega, fun r h1 => BitVec.eq_of_toNat_eq ?_⟩
  rw [BitVec.toNat_ofNat, q, h]; clear h this
  have x1 : (r + (c * 4096 + b * 1048576 + a * 2097152 + e * 2147483648)) / 2147483648 = e := by omega
  have x2 : (r + (c * 4096 + b * 1048576 + a * 2097152 + e * 2147483648)) / 4096 % 256 = c := by omega
  have x3 : (r + (c * 4096 + b * 1048576 + a * 2097152 + e * 2147483648)) / 1048576 % 2 = b := by omega
  have x4 : (r + (c * 4096 + b * 1048576 + a * 2097152 + e * 2147483648)) / 2097152 % 1024 = a := by
    omega
  rw [x1, x2, x3, x4]; omega

/-! ## The codec laws -/

theorem ofNat_eq {n w : Nat} {x : BitVec n} (h : w % 2 ^ n = x.toNat) : BitVec.ofNat n w = x :=
  BitVec.eq_of_toNat_eq (by simpa using h)

/-- Step through the dispatch of `parse` and split the result into one goal per field. -/
scoped macro "rv64_dispatch_tac" : tactic => `(tactic| (
  dsimp only [parse, encN, ImmOp.bits, ShOp.bits, ShOp.arith, AluOp.bits, MulOp.bits, Width.bits,
    BrCond.bits, BitVec.reduceToNat, Bool.toNat_true, Bool.toNat_false];
  simp (disch := omega) only [ite_eq_left, ite_eq_right];
  simp only [Option.some.injEq, Instr.jal.injEq, Instr.store.injEq, Instr.branch.injEq]))

/-- Step through the dispatch of `parse`, refuting the classes the word does not belong to and
entering its own, then compare the fields by `omega`. The formats with a split immediate compare
their fields by hand. -/
scoped macro "rv64_parse_tac" : tactic => `(tactic| (
  dsimp only [parse, encN, ImmOp.bits, ShOp.bits, ShOp.arith, AluOp.bits, MulOp.bits, Width.bits,
    BrCond.bits, BitVec.reduceToNat, Bool.toNat_true, Bool.toNat_false];
  simp (disch := omega) only [ite_eq_left, ite_eq_right];
  simp only [Option.some.injEq, Instr.lui.injEq, Instr.auipc.injEq, Instr.opImm.injEq,
    Instr.shImm.injEq, Instr.addiw.injEq, Instr.op.injEq, Instr.mop.injEq, Instr.load.injEq,
    Instr.store.injEq, Instr.jal.injEq, Instr.jalr.injEq, Instr.branch.injEq];
  all_goals (try and_intros);
  all_goals first
    | exact True.intro
    | omega
    | (apply decide_eq_true; omega)
    | (apply decide_eq_false; omega)
    | (refine ofNat_eq ?_; omega)
    | (refine ImmOp.ofBits_of_eq (ofNat_eq ?_); (try simp only [ImmOp.bits, BitVec.reduceToNat]); omega)
    | (refine AluOp.ofBits_of_eq (ofNat_eq ?_); (try simp only [AluOp.bits, BitVec.reduceToNat]); omega)
    | (refine MulOp.ofBits_of_eq (ofNat_eq ?_); (try simp only [MulOp.bits, BitVec.reduceToNat]); omega)
    | (refine Width.ofBits_of_eq (ofNat_eq ?_); (try simp only [Width.bits, BitVec.reduceToNat]); omega)
    | (refine BrCond.ofBits_of_eq (ofNat_eq ?_); (try simp only [BrCond.bits, BitVec.reduceToNat]); omega)
))


theorem parse_opImm (op : ImmOp) (d a : Reg) (imm : BitVec 12) :
    parse (encN (.opImm op d a imm)) = some (.opImm op d a imm) := by cases op <;> rv64_parse_tac
theorem parse_shImm (op : ShOp) (d a : Reg) (sh : BitVec 6) :
    parse (encN (.shImm op d a sh)) = some (.shImm op d a sh) := by cases op <;> rv64_parse_tac
theorem parse_op (op : AluOp) (d a b : Reg) :
    parse (encN (.op op d a b)) = some (.op op d a b) := by cases op <;> rv64_parse_tac
theorem parse_mop (op : MulOp) (d a b : Reg) :
    parse (encN (.mop op d a b)) = some (.mop op d a b) := by cases op <;> rv64_parse_tac
theorem parse_load (wd : Width) (u : Bool) (d a : Reg) (imm : BitVec 12) :
    parse (encN (.load wd u d a imm)) = some (.load wd u d a imm) := by
  cases wd <;> cases u <;> rv64_parse_tac
theorem parse_store (wd : Width) (t a : Reg) (imm : BitVec 12) :
    parse (encN (.store wd t a imm)) = some (.store wd t a imm) := by
  have := encS_spec imm
  cases wd <;> rv64_dispatch_tac <;>
    exact ⟨Width.ofBits_of_eq (ofNat_eq (by simp only [Width.bits, BitVec.reduceToNat]; omega)),
      ofNat_eq (by omega), ofNat_eq (by omega), (encS_spec _).2.2.2 _ (by omega) (by omega)⟩
theorem parse_branch (c : BrCond) (a b : Reg) (imm : BitVec 12) :
    parse (encN (.branch c a b imm)) = some (.branch c a b imm) := by
  have := encB_spec imm
  cases c <;> rv64_dispatch_tac <;>
    exact ⟨BrCond.ofBits_of_eq (ofNat_eq (by simp only [BrCond.bits, BitVec.reduceToNat]; omega)),
      ofNat_eq (by omega), ofNat_eq (by omega), (encB_spec _).2.2.2 _ (by omega) (by omega)⟩
theorem parse_jal (d : Reg) (imm : BitVec 20) : parse (encN (.jal d imm)) = some (.jal d imm) := by
  have := encJ_spec imm
  rv64_dispatch_tac
  exact ⟨ofNat_eq (by omega), (encJ_spec _).2.2 _ (by omega)⟩
theorem parse_upper (d : Reg) (imm : BitVec 20) :
    parse (encN (.lui d imm)) = some (.lui d imm) ∧ parse (encN (.auipc d imm)) = some (.auipc d imm) :=
  ⟨by rv64_parse_tac, by rv64_parse_tac⟩
theorem parse_addiw (d a : Reg) (imm : BitVec 12) :
    parse (encN (.addiw d a imm)) = some (.addiw d a imm) := by rv64_parse_tac
theorem parse_jalr (d a : Reg) (imm : BitVec 12) :
    parse (encN (.jalr d a imm)) = some (.jalr d a imm) := by rv64_parse_tac

/-- The parser recovers every instruction from its encoding. -/
theorem parse_encode (i : Instr) : parse (encN i) = some i := by
  cases i
  case opImm => exact parse_opImm ..
  case shImm => exact parse_shImm ..
  case op => exact parse_op ..
  case mop => exact parse_mop ..
  case load => exact parse_load ..
  case store => exact parse_store ..
  case branch => exact parse_branch ..
  case jal => exact parse_jal ..
  case lui => exact (parse_upper ..).1
  case auipc => exact (parse_upper ..).2
  case addiw => exact parse_addiw ..
  case jalr => exact parse_jalr ..
  case ecall => rfl

/-- An instruction word fits in 32 bits. -/
theorem encN_lt (i : Instr) : encN i < 2 ^ 32 := by
  cases i
  case store imm => have := encS_spec imm; simp only [encN]; omega
  case branch imm => have := encB_spec imm; simp only [encN]; omega
  case jal imm => have := encJ_spec imm; simp only [encN]; omega
  case shImm op _ _ _ => cases op <;> simp only [encN, ShOp.arith, Bool.toNat_true, Bool.toNat_false] <;> omega
  case load u _ _ _ => cases u <;> simp only [encN, Bool.toNat_true, Bool.toNat_false] <;> omega
  all_goals simp only [encN]; omega

theorem encode_toNat (i : Instr) : (encode i).toNat = encN i := by
  simp [encode, Nat.mod_eq_of_lt (encN_lt i)]

/-- Decoding a word inverts encoding, for every encodable instruction. -/
theorem decodeWord_encode {i : Instr} (h : i.valid = true) : decodeWord (encode i) = some i := by
  simp [decodeWord, encode_toNat, parse_encode, h]

/-- A decoded word is the encoding of an encodable instruction. -/
theorem decodeWord_some {w : BitVec 32} {i : Instr} (h : decodeWord w = some i) :
    i.valid = true ∧ encode i = w := by
  unfold decodeWord at h
  cases hp : parse w.toNat with
  | none => simp [hp] at h
  | some i' =>
    simp only [hp, Option.bind_some] at h
    split at h
    · cases h; rename_i hv; simp only [Bool.and_eq_true, beq_iff_eq] at hv; exact hv
    · cases h

/-- The four bytes of an instruction read back as its word. -/
theorem word4_bytes (i : Instr) :
    ∃ b0 b1 b2 b3, bytes i = [b0, b1, b2, b3] ∧ word4 b0 b1 b2 b3 = encode i := by
  refine ⟨(bytes i)[0]!, (bytes i)[1]!, (bytes i)[2]!, (bytes i)[3]!, ?_, ?_⟩
  · simp [bytes, natBytes]
  · have e : [(bytes i)[0]!, (bytes i)[1]!, (bytes i)[2]!, (bytes i)[3]!] = bytes i := by
      simp [bytes, natBytes]
    rw [word4, e, bytes, natOfBytes_natBytes]
    apply BitVec.eq_of_toNat_eq
    simp [Nat.mod_eq_of_lt (encode i).isLt]

/-- Decoding inverts encoding, for every encodable instruction and any trailing bytes. -/
theorem decode_encode {i : Instr} (h : i.valid = true) (rest : List UInt8) :
    decode (bytes i ++ rest) = some (i, 4) := by
  obtain ⟨b0, b1, b2, b3, hb, hw⟩ := word4_bytes i
  rw [hb]; simp [decode, hw, decodeWord_encode h]

/-- Only encodings decode, so a decoded instruction is encodable, four bytes long and its
encoding begins the bytes it was read from. -/
theorem decode_spec {bs : List UInt8} {i : Instr} {n : Nat} (h : decode bs = some (i, n)) :
    n = 4 ∧ i.valid = true ∧ bs = bytes i ++ bs.drop 4 := by
  match bs, h with
  | b0 :: b1 :: b2 :: b3 :: rest, h =>
    simp only [decode, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨i', hd, rfl, rfl⟩ := h
    obtain ⟨hv, he⟩ := decodeWord_some hd
    refine ⟨rfl, hv, ?_⟩
    have : bytes i' = [b0, b1, b2, b3] := by
      rw [bytes, he, word4, BitVec.toNat_ofNat]
      have := natBytes_natOfBytes [b0, b1, b2, b3]
      simp only [List.length_cons, List.length_nil] at this
      rw [Nat.mod_eq_of_lt (by have := natOfBytes_lt [b0, b1, b2, b3]; simpa using this)]
      exact this
    simp [this]

/-- A decoded instruction uses four of the available bytes. -/
theorem decode_length {bs : List UInt8} {i : Instr} {n : Nat} (h : decode bs = some (i, n)) :
    0 < n ∧ n ≤ bs.length := by
  obtain ⟨rfl, -, hb⟩ := decode_spec h
  rw [hb, List.length_append, bytes_length]; omega

end Millipede.RV64

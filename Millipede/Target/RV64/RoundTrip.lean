module

public import Millipede.Target.RV64.Decode
public import Std.Tactic.BVDecide
meta import Std.Tactic.BVDecide.Reflect

/-!
# The decoder inverts the encoder

`decode_encode` says that decoding the word of an encoded machine instruction gives the
instruction back, and `decode_encodeBytes` says the same of its four bytes followed by any
others. It backs the encoder: the semantics in `Millipede.Target.RV64.Sem` runs what the decoder
reads, so the bytes the encoder writes run as the instruction it was given.

The proof has three steps. `decodeWord_of_matches` finds the form of a word: no two forms match
one word, by `Form.all_apart`, which `decide` checks on the patterns, so
`Backend.FormTable.find?_eq` finds the form. The lemmas on each shape's packing, proved by
`bv_decide`, say that a packed word matches its form and that its fields read back, the scattered
immediates of the S, B and J formats gathered whole. The lemmas on registers, immediates and
offsets then say that each field names what the encoder put there.
-/

@[expose] public section

namespace Millipede.RV64

open Millipede.Backend (immField_toNat simmField_toInt readWord_wordBytes simmField)

/-! ## Finding the form -/

/-- No two forms of the subset match one word. -/
theorem Form.all_apart : Form.table.forms.Pairwise Form.table.Apart := by decide

/-- A form's pattern holds no bit of its shape's fields. -/
theorem Form.free {form : Form} {shape : Shape} (hs : form.shape = shape) :
    form.pattern &&& shape.fields = 0 := by
  subst hs; cases form <;> (try rename_i x; cases x) <;> decide

/-- A word that holds a form's pattern in the bits its shape fixes decodes as that form reads
it. -/
theorem decodeWord_of_matches {word : BitVec 32} (form : Form) {shape : Shape}
    (hs : form.shape = shape) (holds : word &&& shape.mask = form.pattern) :
    decodeWord word = some (form.read word) := by
  subst hs
  simp [decodeWord, Form.table.find?_eq Form.all_apart
    (by cases form <;> (try rename_i x; cases x) <;> decide) holds]

/-! ## Shapes -/

theorem packR_reads (pattern : BitVec 32) (rd rs1 rs2 : BitVec 5)
    (free : pattern &&& Shape.r.fields = 0) :
    packR pattern rd rs1 rs2 &&& Shape.r.mask = pattern ∧ rdOf (packR pattern rd rs1 rs2) = rd ∧
      rs1Of (packR pattern rd rs1 rs2) = rs1 ∧ rs2Of (packR pattern rd rs1 rs2) = rs2 := by
  simp only [packR, place, Shape.mask, Shape.fields, rdOf, rs1Of, rs2Of] at *
  bv_decide

theorem packI_reads (pattern : BitVec 32) (rd rs1 : BitVec 5) (imm : BitVec 12)
    (free : pattern &&& Shape.i.fields = 0) :
    packI pattern rd rs1 imm &&& Shape.i.mask = pattern ∧ rdOf (packI pattern rd rs1 imm) = rd ∧
      rs1Of (packI pattern rd rs1 imm) = rs1 ∧ iImmOf (packI pattern rd rs1 imm) = imm := by
  simp only [packI, place, Shape.mask, Shape.fields, rdOf, rs1Of, iImmOf] at *
  bv_decide

theorem packShift_reads (pattern : BitVec 32) (rd rs1 : BitVec 5) (shamt : BitVec 6)
    (free : pattern &&& Shape.shift.fields = 0) :
    packShift pattern rd rs1 shamt &&& Shape.shift.mask = pattern ∧
      rdOf (packShift pattern rd rs1 shamt) = rd ∧ rs1Of (packShift pattern rd rs1 shamt) = rs1 ∧
      shamtOf (packShift pattern rd rs1 shamt) = shamt := by
  simp only [packShift, place, Shape.mask, Shape.fields, rdOf, rs1Of, shamtOf] at *
  bv_decide

theorem packS_reads (pattern : BitVec 32) (rs1 rs2 : BitVec 5) (imm : BitVec 12)
    (free : pattern &&& Shape.s.fields = 0) :
    packS pattern rs1 rs2 imm &&& Shape.s.mask = pattern ∧ rs1Of (packS pattern rs1 rs2 imm) = rs1 ∧
      rs2Of (packS pattern rs1 rs2 imm) = rs2 ∧ sImmOf (packS pattern rs1 rs2 imm) = imm := by
  simp only [packS, place, Shape.mask, Shape.fields, rs1Of, rs2Of, sImmOf] at *
  bv_decide

theorem packB_reads (pattern : BitVec 32) (rs1 rs2 : BitVec 5) (imm : BitVec 12)
    (free : pattern &&& Shape.b.fields = 0) :
    packB pattern rs1 rs2 imm &&& Shape.b.mask = pattern ∧ rs1Of (packB pattern rs1 rs2 imm) = rs1 ∧
      rs2Of (packB pattern rs1 rs2 imm) = rs2 ∧ bImmOf (packB pattern rs1 rs2 imm) = imm := by
  simp only [packB, place, Shape.mask, Shape.fields, rs1Of, rs2Of, bImmOf] at *
  bv_decide

theorem packU_reads (pattern : BitVec 32) (rd : BitVec 5) (imm : BitVec 20)
    (free : pattern &&& Shape.u.fields = 0) :
    packU pattern rd imm &&& Shape.u.mask = pattern ∧ rdOf (packU pattern rd imm) = rd ∧
      uImmOf (packU pattern rd imm) = imm := by
  simp only [packU, place, Shape.mask, Shape.fields, rdOf, uImmOf] at *
  bv_decide

theorem packJ_reads (pattern : BitVec 32) (rd : BitVec 5) (imm : BitVec 20)
    (free : pattern &&& Shape.j.fields = 0) :
    packJ pattern rd imm &&& Shape.j.mask = pattern ∧ rdOf (packJ pattern rd imm) = rd ∧
      jImmOf (packJ pattern rd imm) = imm := by
  simp only [packJ, place, Shape.mask, Shape.fields, rdOf, jImmOf] at *
  bv_decide

/-! ## Fields -/

/-- A register reads back from its field. -/
theorem Reg.ofBits_bits (reg : Reg) : Reg.ofBits reg.bits = reg := by cases reg <;> rfl

/-- The halfword offset of a jump or branch reads back as its byte offset. -/
theorem evenField_toInt {bits : Nat} {offset : Int} {field : BitVec (bits + 1)}
    (h : evenField bits offset = some field) : 2 * field.toInt = offset := by
  simp only [evenField] at h
  split at h
  · rw [simmField_toInt h]; omega
  · cases h

/-! ## The round trip -/

/-- Decoding the word of an encoded plain instruction gives it back. Each case finds the form
with `decodeWord_of_matches` and reads the fields back with its shape's lemma. -/
theorem decode_encodeInstr {instr : Instr} {word : BitVec 32} (h : encodeInstr instr = some word) :
    decodeWord word = some (.plain instr) := by
  cases instr <;> simp only [encodeInstr, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.pure_def, Option.some.injEq, reduceCtorEq] at h
  case reg op dst lhs rhs =>
    subst h
    obtain ⟨holds, rd, rs1, rs2⟩ := packR_reads (Form.reg op).pattern dst.bits lhs.bits rhs.bits
      (Form.free rfl)
    simp [decodeWord_of_matches (.reg op) rfl holds, Form.read, readReg, rd, rs1, rs2,
      Reg.ofBits_bits]
  case imm op dst src imm =>
    obtain ⟨i, hi, rfl⟩ := h
    obtain ⟨holds, rd, rs1, ri⟩ := packI_reads (Form.imm op).pattern dst.bits src.bits i
      (Form.free rfl)
    simp [decodeWord_of_matches (.imm op) rfl holds, Form.read, readImm, rd, rs1, ri,
      Reg.ofBits_bits,
      simmField_toInt hi]
  case slli dst src shamt =>
    obtain ⟨i, hi, rfl⟩ := h
    obtain ⟨holds, rd, rs1, ri⟩ := packShift_reads Form.slli.pattern dst.bits src.bits i
      (Form.free rfl)
    simp [decodeWord_of_matches .slli rfl holds, Form.read, rd, rs1, ri, Reg.ofBits_bits,
      immField_toNat hi]
  case lui dst imm =>
    obtain ⟨i, hi, rfl⟩ := h
    obtain ⟨holds, rd, ri⟩ := packU_reads Form.lui.pattern dst.bits i (Form.free rfl)
    simp [decodeWord_of_matches .lui rfl holds, Form.read, rd, ri, Reg.ofBits_bits,
      simmField_toInt hi]
  case load width dst base offset =>
    obtain ⟨i, hi, rfl⟩ := h
    obtain ⟨holds, rd, rs1, ri⟩ := packI_reads (Form.load width).pattern dst.bits base.bits i
      (Form.free rfl)
    simp [decodeWord_of_matches (.load width) rfl holds, Form.read, readLoad, rd, rs1, ri,
      Reg.ofBits_bits,
      simmField_toInt hi]
  case store width src base offset =>
    obtain ⟨i, hi, rfl⟩ := h
    obtain ⟨holds, rs1, rs2, ri⟩ := packS_reads (Form.store width).pattern base.bits src.bits i
      (Form.free rfl)
    simp [decodeWord_of_matches (.store width) rfl holds, Form.read, readStore, rs1, rs2, ri,
      Reg.ofBits_bits, simmField_toInt hi]
  case ret => subst h; exact decodeWord_of_matches .ret rfl (by decide)
  case ecall => subst h; exact decodeWord_of_matches .ecall rfl (by decide)

/-- **The decoder inverts the encoder.** Decoding the word of an encoded machine instruction
gives the instruction back. -/
theorem decode_encode {instr : MachInstr} {word : BitVec 32} (h : encode instr = some word) :
    decodeWord word = some instr := by
  cases instr <;> simp only [encode, Option.map_eq_some_iff] at h
  case plain instr => exact decode_encodeInstr h
  case jalRel rd offset =>
    obtain ⟨i, hi, rfl⟩ := h
    obtain ⟨holds, rrd, ri⟩ := packJ_reads Form.jal.pattern rd.bits i (Form.free rfl)
    simp [decodeWord_of_matches .jal rfl holds, Form.read, rrd, ri, Reg.ofBits_bits,
      evenField_toInt hi]
  case branchRel cond lhs rhs offset =>
    obtain ⟨i, hi, rfl⟩ := h
    obtain ⟨holds, rs1, rs2, ri⟩ := packB_reads (Form.branch cond).pattern lhs.bits rhs.bits i
      (Form.free rfl)
    simp [decodeWord_of_matches (.branch cond) rfl holds, Form.read, readBranch, rs1, rs2, ri,
      Reg.ofBits_bits, evenField_toInt hi]

/-- Decoding the bytes of an encoded machine instruction, followed by any bytes, gives the
instruction back. -/
theorem decode_encodeBytes {instr : MachInstr} {bytes : List UInt8}
    (h : encodeBytes instr = some bytes) (rest : List UInt8) :
    decode (bytes ++ rest) = some instr := by
  simp only [encodeBytes, Option.map_eq_some_iff] at h
  obtain ⟨word, encoded, rfl⟩ := h
  simp [decode, readWord_wordBytes, decode_encode encoded]

end Millipede.RV64

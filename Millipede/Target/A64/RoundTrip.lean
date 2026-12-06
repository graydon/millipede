module

public import Millipede.Target.A64.Decode
public import Std.Tactic.BVDecide
meta import Std.Tactic.BVDecide.Reflect

/-!
# The decoder inverts the encoder

`decode_encode` says that decoding the word of an encoded machine instruction gives the
instruction back, and `decode_encodeBytes` says the same of its four bytes followed by any
others. It backs the encoder: the semantics in `Millipede.Target.A64.Sem` runs what the decoder
reads, so the bytes the encoder writes run as the instruction it was given.

`decodeWord_of_matches` finds the form of a word, because no two forms match one word, which
`Form.all_apart` checks by `decide`. The lemmas on each shape's packing, proved by `bv_decide`,
say that a packed word matches its form and that its fields read back, and the lemmas on
registers, immediates and offsets say that each field names what the encoder put there.
-/

@[expose] public section

namespace Millipede.A64

open Millipede.Backend (immField_toNat readWord_wordBytes)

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
    decodeWord word = form.read word := by
  subst hs
  simp [decodeWord, Form.table.find?_eq Form.all_apart
    (by cases form <;> (try rename_i x; cases x) <;> decide) holds]

/-! ## Shapes -/

theorem packR3_reads (pattern : BitVec 32) (rd rn rm : BitVec 5)
    (free : pattern &&& Shape.r3.fields = 0) :
    packR3 pattern rd rn rm &&& Shape.r3.mask = pattern ∧ rdOf (packR3 pattern rd rn rm) = rd ∧
      rnOf (packR3 pattern rd rn rm) = rn ∧ rmOf (packR3 pattern rd rn rm) = rm := by
  simp only [packR3, at5, Shape.mask, Shape.fields, rdOf, rnOf, rmOf, field5] at *
  bv_decide

theorem packR4_reads (pattern : BitVec 32) (rd rn rm ra : BitVec 5)
    (free : pattern &&& Shape.r4.fields = 0) :
    packR4 pattern rd rn rm ra &&& Shape.r4.mask = pattern ∧
      rdOf (packR4 pattern rd rn rm ra) = rd ∧ rnOf (packR4 pattern rd rn rm ra) = rn ∧
      rmOf (packR4 pattern rd rn rm ra) = rm ∧ raOf (packR4 pattern rd rn rm ra) = ra := by
  simp only [packR4, packR3, at5, Shape.mask, Shape.fields, rdOf, rnOf, rmOf, raOf, field5] at *
  bv_decide

theorem packRdm_reads (pattern : BitVec 32) (rd rm : BitVec 5)
    (free : pattern &&& Shape.rdm.fields = 0) :
    packRdm pattern rd rm &&& Shape.rdm.mask = pattern ∧ rdOf (packRdm pattern rd rm) = rd ∧
      rmOf (packRdm pattern rd rm) = rm := by
  simp only [packRdm, at5, Shape.mask, Shape.fields, rdOf, rmOf, field5] at *
  bv_decide

theorem packRnm_reads (pattern : BitVec 32) (rn rm : BitVec 5)
    (free : pattern &&& Shape.rnm.fields = 0) :
    packRnm pattern rn rm &&& Shape.rnm.mask = pattern ∧ rnOf (packRnm pattern rn rm) = rn ∧
      rmOf (packRnm pattern rn rm) = rm := by
  simp only [packRnm, at5, Shape.mask, Shape.fields, rnOf, rmOf, field5] at *
  bv_decide

theorem packI12_reads (pattern : BitVec 32) (rd rn : BitVec 5) (imm : BitVec 12)
    (free : pattern &&& Shape.i12.fields = 0) :
    packI12 pattern rd rn imm &&& Shape.i12.mask = pattern ∧
      rdOf (packI12 pattern rd rn imm) = rd ∧ rnOf (packI12 pattern rd rn imm) = rn ∧
      imm12Of (packI12 pattern rd rn imm) = imm := by
  simp only [packI12, at5, Shape.mask, Shape.fields, rdOf, rnOf, imm12Of, field5] at *
  bv_decide

theorem packNI12_reads (pattern : BitVec 32) (rn : BitVec 5) (imm : BitVec 12)
    (free : pattern &&& Shape.ni12.fields = 0) :
    packNI12 pattern rn imm &&& Shape.ni12.mask = pattern ∧ rnOf (packNI12 pattern rn imm) = rn ∧
      imm12Of (packNI12 pattern rn imm) = imm := by
  simp only [packNI12, at5, Shape.mask, Shape.fields, rnOf, imm12Of, field5] at *
  bv_decide

theorem packWide_reads (pattern : BitVec 32) (rd : BitVec 5) (imm : BitVec 16) (hw : BitVec 2)
    (free : pattern &&& Shape.wide.fields = 0) :
    packWide pattern rd imm hw &&& Shape.wide.mask = pattern ∧
      rdOf (packWide pattern rd imm hw) = rd ∧ imm16Of (packWide pattern rd imm hw) = imm ∧
      hwOf (packWide pattern rd imm hw) = hw := by
  simp only [packWide, at5, Shape.mask, Shape.fields, rdOf, imm16Of, hwOf, field5] at *
  bv_decide

theorem packCset_reads (pattern : BitVec 32) (rd : BitVec 5) (cond : BitVec 4)
    (free : pattern &&& Shape.cset.fields = 0) :
    packCset pattern rd cond &&& Shape.cset.mask = pattern ∧ rdOf (packCset pattern rd cond) = rd ∧
      csetCondOf (packCset pattern rd cond) = cond := by
  simp only [packCset, at5, Shape.mask, Shape.fields, rdOf, csetCondOf, field5] at *
  bv_decide

theorem packB26_reads (pattern : BitVec 32) (imm : BitVec 26)
    (free : pattern &&& Shape.b26.fields = 0) :
    packB26 pattern imm &&& Shape.b26.mask = pattern ∧ imm26Of (packB26 pattern imm) = imm := by
  simp only [packB26, Shape.mask, Shape.fields, imm26Of] at *
  bv_decide

theorem packBcond_reads (pattern : BitVec 32) (cond : BitVec 4) (imm : BitVec 19)
    (free : pattern &&& Shape.bcond.fields = 0) :
    packBcond pattern cond imm &&& Shape.bcond.mask = pattern ∧
      bcondCondOf (packBcond pattern cond imm) = cond ∧ imm19Of (packBcond pattern cond imm) = imm
          := by
  simp only [packBcond, Shape.mask, Shape.fields, bcondCondOf, imm19Of] at *
  bv_decide

/-! ## Fields -/

/-- A register the encoder accepts where 31 is `xzr` reads back. -/
theorem Reg.ofGp_gp {reg : Reg} {field : BitVec 5} (h : reg.gp = some field) :
    Reg.ofGp field = some reg := by
  cases reg <;> simp only [Reg.gp, reduceCtorEq, ite_false, ite_true, Option.some.injEq] at h <;>
    (try cases h) <;> rfl

/-- A register where 31 is `sp` reads back. -/
theorem Reg.ofSp_bits (reg : Reg) : Reg.ofSp reg.bits = reg := by cases reg <;> rfl

/-- The scaled offset of a load or store reads back. -/
theorem offsetField_toNat {width : Flat.Width} {offset : Nat} {field : BitVec 12}
    (h : offsetField width offset = some field) : field.toNat * width.bytes = offset := by
  simp only [offsetField] at h
  split at h
  · rw [immField_toNat h]; exact Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero ‹_›)
  · cases h

/-- The word offset of a branch reads back as its byte offset. -/
theorem branchField_toInt {bits : Nat} {offset : Int} {field : BitVec bits}
    (h : branchField bits offset = some field) : 4 * field.toInt = offset := by
  simp only [branchField] at h
  split at h
  · obtain ⟨multiple, low, high⟩ := ‹_ ∧ _›
    cases h
    have pow : (2 : Int) ^ (bits + 1) = 2 * 2 ^ bits := by rw [Int.pow_succ]; omega
    have powNat : ((2 ^ bits : Nat) : Int) = (2 : Int) ^ bits := by simp
    rw [BitVec.toInt_ofInt,
      Int.bmod_eq_of_le_mul_two (by rw [powNat]; omega) (by rw [powNat]; omega)]
    omega
  · cases h

/-! ## The round trip -/

/-- Decoding the word of an encoded plain instruction gives it back. Each case finds the form
with `decodeWord_of_matches` and reads the fields back with its shape's lemma. -/
theorem decode_encodeInstr {instr : Instr} {word : BitVec 32} (h : encodeInstr instr = some word) :
    decodeWord word = some (.plain instr) := by
  cases instr <;> simp only [encodeInstr, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.pure_def, Option.some.injEq, reduceCtorEq] at h
  case reg op dst lhs rhs =>
    obtain ⟨d, hd, n, hn, m, hm, rfl⟩ := h
    obtain ⟨holds, rd, rn, rm⟩ := packR3_reads (Form.reg op).pattern d n m (Form.free rfl)
    simp [decodeWord_of_matches (.reg op) rfl holds, Form.read, readReg, rd, rn, rm, Reg.ofGp_gp hd,
      Reg.ofGp_gp hn, Reg.ofGp_gp hm]
  case mvn dst src =>
    obtain ⟨d, hd, m, hm, rfl⟩ := h
    obtain ⟨holds, rd, rm⟩ := packRdm_reads Form.mvn.pattern d m (Form.free rfl)
    simp [decodeWord_of_matches .mvn rfl holds, Form.read, rd, rm, Reg.ofGp_gp hd, Reg.ofGp_gp hm]
  case msub dst lhs rhs acc =>
    obtain ⟨d, hd, n, hn, m, hm, a, ha, rfl⟩ := h
    obtain ⟨holds, rd, rn, rm, ra⟩ := packR4_reads Form.msub.pattern d n m a (Form.free rfl)
    simp [decodeWord_of_matches .msub rfl holds, Form.read, rd, rn, rm, ra, Reg.ofGp_gp hd,
      Reg.ofGp_gp hn, Reg.ofGp_gp hm, Reg.ofGp_gp ha]
  case addImm dst src imm =>
    obtain ⟨i, hi, rfl⟩ := h
    obtain ⟨holds, rd, rn, ri⟩ := packI12_reads Form.addImm.pattern dst.bits src.bits i
      (Form.free rfl)
    simp [decodeWord_of_matches .addImm rfl holds, Form.read, rd, rn, ri, Reg.ofSp_bits,
      immField_toNat hi]
  case subImm dst src imm =>
    obtain ⟨i, hi, rfl⟩ := h
    obtain ⟨holds, rd, rn, ri⟩ := packI12_reads Form.subImm.pattern dst.bits src.bits i
      (Form.free rfl)
    simp [decodeWord_of_matches .subImm rfl holds, Form.read, rd, rn, ri, Reg.ofSp_bits,
      immField_toNat hi]
  case cmp lhs rhs =>
    obtain ⟨n, hn, m, hm, rfl⟩ := h
    obtain ⟨holds, rn, rm⟩ := packRnm_reads Form.cmp.pattern n m (Form.free rfl)
    simp [decodeWord_of_matches .cmp rfl holds, Form.read, rn, rm, Reg.ofGp_gp hn, Reg.ofGp_gp hm]
  case cmpImm lhs imm =>
    obtain ⟨i, hi, rfl⟩ := h
    obtain ⟨holds, rn, ri⟩ := packNI12_reads Form.cmpImm.pattern lhs.bits i (Form.free rfl)
    simp [decodeWord_of_matches .cmpImm rfl holds, Form.read, rn, ri, Reg.ofSp_bits,
      immField_toNat hi]
  case movz dst imm shift =>
    obtain ⟨d, hd, i, hi, s, hs, rfl⟩ := h
    obtain ⟨holds, rd, ri, rs⟩ := packWide_reads Form.movz.pattern d i s (Form.free rfl)
    simp [decodeWord_of_matches .movz rfl holds, Form.read, rd, ri, rs, Reg.ofGp_gp hd,
      immField_toNat hi, immField_toNat hs]
  case movk dst imm shift =>
    obtain ⟨d, hd, i, hi, s, hs, rfl⟩ := h
    obtain ⟨holds, rd, ri, rs⟩ := packWide_reads Form.movk.pattern d i s (Form.free rfl)
    simp [decodeWord_of_matches .movk rfl holds, Form.read, rd, ri, rs, Reg.ofGp_gp hd,
      immField_toNat hi, immField_toNat hs]
  case cset dst cond =>
    obtain ⟨d, hd, rfl⟩ := h
    obtain ⟨holds, rd, rc⟩ := packCset_reads Form.cset.pattern d (BitVec.ofNat 4 cond.invert.code)
      (Form.free rfl)
    simp [decodeWord_of_matches .cset rfl holds, Form.read, rd, rc, Reg.ofGp_gp hd, csetCond]
    cases cond <;> rfl
  case ldr width dst base offset =>
    obtain ⟨d, hd, i, hi, rfl⟩ := h
    obtain ⟨holds, rd, rn, ri⟩ := packI12_reads (Form.ldr width).pattern d base.bits i
      (Form.free rfl)
    simp [decodeWord_of_matches (.ldr width) rfl holds, Form.read, rd, rn, ri,
      Reg.ofGp_gp hd, Reg.ofSp_bits, offsetField_toNat hi]
  case str width src base offset =>
    obtain ⟨d, hd, i, hi, rfl⟩ := h
    obtain ⟨holds, rd, rn, ri⟩ := packI12_reads (Form.str width).pattern d base.bits i
      (Form.free rfl)
    simp [decodeWord_of_matches (.str width) rfl holds, Form.read, rd, rn, ri,
      Reg.ofGp_gp hd, Reg.ofSp_bits, offsetField_toNat hi]
  case ret => subst h; exact decodeWord_of_matches .ret rfl (by decide)
  case svc => subst h; exact decodeWord_of_matches .svc rfl (by decide)

/-- **The decoder inverts the encoder.** Decoding the word of an encoded machine instruction
gives the instruction back. -/
theorem decode_encode {instr : MachInstr} {word : BitVec 32} (h : encode instr = some word) :
    decodeWord word = some instr := by
  cases instr <;> simp only [encode, Option.map_eq_some_iff] at h
  case plain instr => exact decode_encodeInstr h
  case bRel offset =>
    obtain ⟨i, hi, rfl⟩ := h
    obtain ⟨holds, ri⟩ := packB26_reads Form.b.pattern i (Form.free rfl)
    simp [decodeWord_of_matches .b rfl holds, Form.read, ri, branchField_toInt hi]
  case blRel offset =>
    obtain ⟨i, hi, rfl⟩ := h
    obtain ⟨holds, ri⟩ := packB26_reads Form.bl.pattern i (Form.free rfl)
    simp [decodeWord_of_matches .bl rfl holds, Form.read, ri, branchField_toInt hi]
  case bcondRel cond offset =>
    obtain ⟨i, hi, rfl⟩ := h
    obtain ⟨holds, rc, ri⟩ := packBcond_reads Form.bcond.pattern (BitVec.ofNat 4 cond.code) i
      (Form.free rfl)
    simp [decodeWord_of_matches .bcond rfl holds, Form.read, rc, ri, branchField_toInt hi]
    cases cond <;> rfl

/-- Decoding the bytes of an encoded machine instruction, followed by any bytes, gives the
instruction back. -/
theorem decode_encodeBytes {instr : MachInstr} {bytes : List UInt8}
    (h : encodeBytes instr = some bytes) (rest : List UInt8) :
    decode (bytes ++ rest) = some instr := by
  simp only [encodeBytes, Option.map_eq_some_iff] at h
  obtain ⟨word, encoded, rfl⟩ := h
  simp [decode, readWord_wordBytes, decode_encode encoded]

end Millipede.A64

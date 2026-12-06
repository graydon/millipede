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

The proof has three steps. `decodeWord_of_matches` finds the form of a word: no two forms match
one word, by `Form.all_apart`, which `decide` checks on the patterns, and `bits_apart`, which
says that two forms that both match a word agree on the bits both fix. The lemmas on each
shape's packing, proved by `bv_decide`, say that a packed word matches its form and that its
fields read back. The lemmas on registers, immediates and offsets then say that each field
names what the encoder put there.
-/

@[expose] public section

namespace Millipede.A64

/-! ## Finding the form -/

/-- Two forms are apart when their patterns differ in a bit both fix, so no word matches both. -/
def Form.Apart (form other : Form) : Prop :=
  (form.pattern ^^^ other.pattern) &&& form.mask &&& other.mask ≠ 0

instance (form other : Form) : Decidable (Form.Apart form other) := by
  unfold Form.Apart; infer_instance

/-- No two forms of the subset match one word. -/
theorem Form.all_apart : Form.all.Pairwise Form.Apart := by decide

/-- Every form is in `Form.all`. -/
theorem Form.mem_all (form : Form) : form ∈ Form.all := by cases form <;> decide

/-- A pattern holds no bit of its shape's fields. -/
theorem Form.pattern_fields (form : Form) : form.pattern &&& form.shape.fields = 0 := by
  cases form <;> decide

/-- Two masked copies of one word agree on the bits both masks keep. -/
theorem bits_apart (word mask other pattern otherPattern : BitVec 32)
    (holds : word &&& mask = pattern) (otherHolds : word &&& other = otherPattern) :
    (pattern ^^^ otherPattern) &&& mask &&& other = 0 := by
  subst holds otherHolds; bv_decide

/-- In a list of forms that are pairwise apart, a form that matches a word is the first one that
does. -/
theorem find_matches {word : BitVec 32} {form : Form} (holds : word &&& form.mask = form.pattern) :
    ∀ {forms : List Form}, forms.Pairwise Form.Apart → form ∈ forms →
      forms.find? (·.matches word) = some form
  | [], _, mem => by cases mem
  | first :: rest, apart, mem => by
    rw [List.pairwise_cons] at apart
    by_cases same : first = form
    · subst same; simp [Form.matches, holds]
    · have inRest : form ∈ rest := by
        rcases List.mem_cons.mp mem with h | h
        · exact absurd h.symm same
        · exact h
      have notFirst : first.matches word = false := by
        cases h : first.matches word
        · rfl
        · simp only [Form.matches, beq_iff_eq] at h
          exact absurd (bits_apart _ _ _ _ _ h holds) (apart.1 form inRest)
      rw [List.find?_cons_of_neg (by simp [notFirst])]
      exact find_matches holds apart.2 inRest

/-- A word that matches a form decodes as that form reads it. -/
theorem decodeWord_of_matches {word : BitVec 32} {form : Form}
    (holds : word &&& form.mask = form.pattern) : decodeWord word = form.read word := by
  simp [decodeWord, find_matches holds Form.all_apart (Form.mem_all form)]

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
      bcondCondOf (packBcond pattern cond imm) = cond ∧ imm19Of (packBcond pattern cond imm) = imm := by
  simp only [packBcond, Shape.mask, Shape.fields, bcondCondOf, imm19Of] at *
  bv_decide

/-! ## Fields -/

/-- A register the encoder accepts where 31 is `xzr` reads back. -/
theorem Reg.ofGp_gp {reg : Reg} {field : BitVec 5} (h : reg.gp = some field) :
    Reg.ofGp field = some reg := by
  cases reg <;> simp only [Reg.gp, reduceCtorEq, if_false, if_true, Option.some.injEq] at h <;>
    (try cases h) <;> rfl

/-- A register where 31 is `sp` reads back. -/
theorem Reg.ofSp_bits (reg : Reg) : Reg.ofSp reg.bits = reg := by cases reg <;> rfl

/-- An unsigned immediate reads back. -/
theorem immField_toNat {bits value : Nat} {field : BitVec bits} (h : immField bits value = some field) :
    field.toNat = value := by
  simp only [immField] at h
  split at h
  · cases h; rename_i fits; simp [Nat.mod_eq_of_lt fits]
  · cases h

/-- The scaled offset of a load or store reads back. -/
theorem offsetField_toNat {width : Flat.Width} {offset : Nat} {field : BitVec 12}
    (h : offsetField width offset = some field) : field.toNat * width.bytes = offset := by
  simp only [offsetField] at h
  split at h
  · rename_i multiple
    rw [immField_toNat h]
    exact Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero multiple)
  · cases h

/-- The word offset of a branch reads back as its byte offset. -/
theorem branchField_toInt {bits : Nat} {offset : Int} {field : BitVec bits}
    (h : branchField bits offset = some field) : 4 * field.toInt = offset := by
  simp only [branchField] at h
  split at h
  · rename_i fits
    cases h
    obtain ⟨multiple, low, high⟩ := fits
    rw [BitVec.toInt_ofInt]
    have pow : (2 : Int) ^ (bits + 1) = 2 * 2 ^ bits := by rw [Int.pow_succ]; omega
    have powNat : ((2 ^ bits : Nat) : Int) = (2 : Int) ^ bits := by simp
    rw [Int.bmod_eq_of_le_mul_two (by rw [powNat]; omega) (by rw [powNat]; omega)]
    omega
  · cases h

/-- The condition of a `cset` reads back from its inverted field. -/
theorem csetCond_invert (cond : Cond) : csetCond (BitVec.ofNat 4 cond.invert.code) = some cond := by
  cases cond <;> rfl

/-- The condition of a `b.cond` reads back. -/
theorem Cond.ofCode_bits (cond : Cond) : Cond.ofCode (cond.code % 16) = some cond := by
  cases cond <;> rfl

/-! ## The round trip -/

/-- Decoding the word of an encoded plain instruction gives it back. Each case finds the form
with `decodeWord_of_matches` and reads the fields back with its shape's lemma. -/
theorem decode_encodeInstr {instr : Instr} {word : BitVec 32} (h : encodeInstr instr = some word) :
    decodeWord word = some (.plain instr) := by
  cases instr with
  | reg op dst lhs rhs =>
    simp only [encodeInstr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨d, hd, n, hn, m, hm, rfl⟩ := h
    have free : op.form.pattern &&& Shape.r3.fields = 0 := by cases op <;> decide
    obtain ⟨matches_, rd, rn, rm⟩ := packR3_reads op.form.pattern d n m free
    have shape : op.form.mask = Shape.r3.mask := by cases op <;> rfl
    rw [decodeWord_of_matches (form := op.form) (by rw [shape]; exact matches_)]
    cases op <;> simp only [RegOp.form] at rd rn rm ⊢ <;>
      simp [Form.read, readReg, rd, rn, rm, Reg.ofGp_gp hd, Reg.ofGp_gp hn, Reg.ofGp_gp hm]
  | mvn dst src =>
    simp only [encodeInstr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨d, hd, m, hm, rfl⟩ := h
    obtain ⟨matches_, rd, rm⟩ := packRdm_reads Form.mvn.pattern d m (by decide)
    rw [decodeWord_of_matches (form := .mvn) matches_]
    simp [Form.read, rd, rm, Reg.ofGp_gp hd, Reg.ofGp_gp hm]
  | msub dst lhs rhs acc =>
    simp only [encodeInstr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨d, hd, n, hn, m, hm, a, ha, rfl⟩ := h
    obtain ⟨matches_, rd, rn, rm, ra⟩ := packR4_reads Form.msub.pattern d n m a (by decide)
    rw [decodeWord_of_matches (form := .msub) matches_]
    simp [Form.read, rd, rn, rm, ra, Reg.ofGp_gp hd, Reg.ofGp_gp hn, Reg.ofGp_gp hm,
      Reg.ofGp_gp ha]
  | addImm dst src imm =>
    simp only [encodeInstr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨i, hi, rfl⟩ := h
    obtain ⟨matches_, rd, rn, ri⟩ := packI12_reads Form.addImm.pattern dst.bits src.bits i (by decide)
    rw [decodeWord_of_matches (form := .addImm) matches_]
    simp [Form.read, rd, rn, ri, Reg.ofSp_bits, immField_toNat hi]
  | subImm dst src imm =>
    simp only [encodeInstr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨i, hi, rfl⟩ := h
    obtain ⟨matches_, rd, rn, ri⟩ := packI12_reads Form.subImm.pattern dst.bits src.bits i (by decide)
    rw [decodeWord_of_matches (form := .subImm) matches_]
    simp [Form.read, rd, rn, ri, Reg.ofSp_bits, immField_toNat hi]
  | cmp lhs rhs =>
    simp only [encodeInstr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨n, hn, m, hm, rfl⟩ := h
    obtain ⟨matches_, rn, rm⟩ := packRnm_reads Form.cmp.pattern n m (by decide)
    rw [decodeWord_of_matches (form := .cmp) matches_]
    simp [Form.read, rn, rm, Reg.ofGp_gp hn, Reg.ofGp_gp hm]
  | cmpImm lhs imm =>
    simp only [encodeInstr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨i, hi, rfl⟩ := h
    obtain ⟨matches_, rn, ri⟩ := packNI12_reads Form.cmpImm.pattern lhs.bits i (by decide)
    rw [decodeWord_of_matches (form := .cmpImm) matches_]
    simp [Form.read, rn, ri, Reg.ofSp_bits, immField_toNat hi]
  | movz dst imm shift =>
    simp only [encodeInstr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨d, hd, i, hi, s, hs, rfl⟩ := h
    obtain ⟨matches_, rd, ri, rs⟩ := packWide_reads Form.movz.pattern d i s (by decide)
    rw [decodeWord_of_matches (form := .movz) matches_]
    simp [Form.read, rd, ri, rs, Reg.ofGp_gp hd, immField_toNat hi, immField_toNat hs]
  | movk dst imm shift =>
    simp only [encodeInstr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨d, hd, i, hi, s, hs, rfl⟩ := h
    obtain ⟨matches_, rd, ri, rs⟩ := packWide_reads Form.movk.pattern d i s (by decide)
    rw [decodeWord_of_matches (form := .movk) matches_]
    simp [Form.read, rd, ri, rs, Reg.ofGp_gp hd, immField_toNat hi, immField_toNat hs]
  | cset dst cond =>
    simp only [encodeInstr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨d, hd, rfl⟩ := h
    obtain ⟨matches_, rd, rc⟩ :=
      packCset_reads Form.cset.pattern d (BitVec.ofNat 4 cond.invert.code) (by decide)
    rw [decodeWord_of_matches (form := .cset) matches_]
    simp [Form.read, rd, rc, Reg.ofGp_gp hd, csetCond_invert]
  | ldr width dst base offset =>
    simp only [encodeInstr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨d, hd, i, hi, rfl⟩ := h
    have free : (ldrForm width).pattern &&& Shape.i12.fields = 0 := by cases width <;> decide
    obtain ⟨matches_, rd, rn, ri⟩ := packI12_reads (ldrForm width).pattern d base.bits i free
    have shape : (ldrForm width).mask = Shape.i12.mask := by cases width <;> rfl
    rw [decodeWord_of_matches (form := ldrForm width) (by rw [shape]; exact matches_)]
    cases width <;> simp only [ldrForm] at rd rn ri ⊢ <;>
      simp [Form.read, Form.read.readLoad, rd, rn, ri, Reg.ofGp_gp hd, Reg.ofSp_bits,
        offsetField_toNat hi]
  | str width src base offset =>
    simp only [encodeInstr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨d, hd, i, hi, rfl⟩ := h
    have free : (strForm width).pattern &&& Shape.i12.fields = 0 := by cases width <;> decide
    obtain ⟨matches_, rd, rn, ri⟩ := packI12_reads (strForm width).pattern d base.bits i free
    have shape : (strForm width).mask = Shape.i12.mask := by cases width <;> rfl
    rw [decodeWord_of_matches (form := strForm width) (by rw [shape]; exact matches_)]
    cases width <;> simp only [strForm] at rd rn ri ⊢ <;>
      simp [Form.read, Form.read.readStore, rd, rn, ri, Reg.ofGp_gp hd, Reg.ofSp_bits,
        offsetField_toNat hi]
  | label _ => cases h
  | b _ => cases h
  | bcond _ _ => cases h
  | bl _ => cases h
  | ret =>
    simp only [encodeInstr, Option.some.injEq] at h
    subst h
    rw [decodeWord_of_matches (form := .ret) (by decide)]
    rfl
  | svc =>
    simp only [encodeInstr, Option.some.injEq] at h
    subst h
    rw [decodeWord_of_matches (form := .svc) (by decide)]
    rfl

/-- **The decoder inverts the encoder.** Decoding the word of an encoded machine instruction
gives the instruction back. -/
theorem decode_encode {instr : MachInstr} {word : BitVec 32} (h : encode instr = some word) :
    decodeWord word = some instr := by
  cases instr with
  | plain instr => exact decode_encodeInstr h
  | bRel offset =>
    simp only [encode, Option.map_eq_some_iff] at h
    obtain ⟨i, hi, rfl⟩ := h
    obtain ⟨matches_, ri⟩ := packB26_reads Form.b.pattern i (by decide)
    rw [decodeWord_of_matches (form := .b) matches_]
    simp [Form.read, ri, branchField_toInt hi]
  | bcondRel cond offset =>
    simp only [encode, Option.map_eq_some_iff] at h
    obtain ⟨i, hi, rfl⟩ := h
    obtain ⟨matches_, rc, ri⟩ :=
      packBcond_reads Form.bcond.pattern (BitVec.ofNat 4 cond.code) i (by decide)
    rw [decodeWord_of_matches (form := .bcond) matches_]
    simp [Form.read, rc, ri, branchField_toInt hi, Cond.ofCode_bits]
  | blRel offset =>
    simp only [encode, Option.map_eq_some_iff] at h
    obtain ⟨i, hi, rfl⟩ := h
    obtain ⟨matches_, ri⟩ := packB26_reads Form.bl.pattern i (by decide)
    rw [decodeWord_of_matches (form := .bl) matches_]
    simp [Form.read, ri, branchField_toInt hi]

/-- The four bytes of a word read back as the word. -/
theorem readWord_wordBytes (word : BitVec 32) (rest : List UInt8) :
    readWord (wordBytes word ++ rest) = some word := by
  simp only [wordBytes, List.cons_append, List.nil_append, readWord, Option.some.injEq]
  apply BitVec.eq_of_toNat_eq
  have := word.isLt
  simp only [UInt8.toNat_ofNat', BitVec.toNat_ofNat]
  omega

/-- Decoding the bytes of an encoded machine instruction, followed by any bytes, gives the
instruction back. -/
theorem decode_encodeBytes {instr : MachInstr} {bytes : List UInt8}
    (h : encodeBytes instr = some bytes) (rest : List UInt8) :
    decode (bytes ++ rest) = some instr := by
  simp only [encodeBytes, Option.map_eq_some_iff] at h
  obtain ⟨word, encoded, rfl⟩ := h
  simp [decode, readWord_wordBytes, decode_encode encoded]

end Millipede.A64

module

public import Millipede.Target.A64.Decode

/-!
# The decoder inverts the encoder

`decode_encode` says that decoding the word of an encoded machine instruction gives it back, and
`decode_encodeBytes` says the same of its four bytes followed by any others.
`decodeWord_of_matches` finds the form of a word, because no two forms match one word
(`Form.all_apart`), and each shape's lemmas read the fields back by bit-level reasoning over
`getLsbD`.
-/

@[expose] public section

namespace Millipede.A64

open Millipede.Backend (immField_toNat scaledField_toInt readWord_wordBytes)

/-! ## Finding the form -/

/-- No two forms of the subset match one word. -/
theorem Form.all_apart : Form.table.forms.Pairwise Form.table.Apart := by decide

/-- A form's pattern holds no bit of its shape's fields. -/
theorem Form.free {form : Form} {shape : Shape} (hs : form.shape = shape) :
    form.pattern &&& shape.fields = 0 := by
  subst hs; cases form <;> (try rename_i x; cases x) <;> decide

/-- A word that holds a form's pattern in the bits its shape fixes decodes as that form reads it. -/
theorem decodeWord_of_matches {word : BitVec 32} (form : Form) {shape : Shape}
    (hs : form.shape = shape) (holds : word &&& shape.mask = form.pattern) :
    decodeWord word = form.read word := by
  subst hs
  simp [decodeWord, Form.table.find?_eq Form.all_apart
    (by cases form <;> (try rename_i x; cases x) <;> decide) holds]

/-! ## Shapes -/

/-- Masking out bits disjoint from `a` preserves `a`. -/
private theorem and_not_of_and_eq_zero {w : Nat} {a b : BitVec w} (h : a &&& b = 0) :
    a &&& ~~~b = a := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have := congrArg (·.getLsbD i) h
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and] at this ⊢
  cases ha : a.getLsbD i <;> simp_all

/-- A field placed inside `fields` is cleared by the shape mask `~~~fields`. -/
private theorem shiftLeft_setWidth_and_not_eq_zero {len : Nat} (f : BitVec len)
    {fields : BitVec 32} (pos : Nat) (h : fields.extractLsb' pos len = BitVec.allOnes len) :
    (f.setWidth 32 <<< pos) &&& ~~~fields = 0#32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
  by_cases hpos : i < pos
  · simp [hpos]
  · by_cases hlen : i - pos < len
    · have hex := congrArg (·.getLsbD (i - pos)) h
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_allOnes, hlen, decide_true,
        Bool.true_and] at hex
      rw [show pos + (i - pos) = i by omega] at hex
      simp [hex]
    · simp [BitVec.getLsbD_of_ge f (i - pos) (by omega)]

/-- A pattern disjoint from `fields` has zero in any bit slice covered by `fields`. -/
private theorem extractLsb'_of_and_eq_zero {pat fields : BitVec 32} {pos len : Nat}
    (free : pat &&& fields = 0) (h : fields.extractLsb' pos len = BitVec.allOnes len) :
    pat.extractLsb' pos len = 0#len := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hex := congrArg (·.getLsbD i) h
  have hfree := congrArg (·.getLsbD (pos + i)) free
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_allOnes, BitVec.getLsbD_and,
    BitVec.getLsbD_zero, hi, decide_true, Bool.true_and] at hex hfree ⊢
  simp_all

/-- Extracting a `len`-bit field at its own placement position recovers it. -/
private theorem extractLsb'_shiftLeft_setWidth_self {len : Nat} (f : BitVec len)
    {pos : Nat} (hle : pos + len ≤ 32) :
    (f.setWidth 32 <<< pos).extractLsb' pos len = f := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hlt : pos + i < 32 := by omega
  have hge : ¬ (pos + i < pos) := by omega
  have hsub : pos + i - pos = i := by omega
  simp [hi, hlt, hge, hsub]

/-- Extracting a bit slice disjoint from a placed field returns zero. -/
private theorem extractLsb'_shiftLeft_setWidth_disjoint {len len' : Nat} (g : BitVec len')
    {pos pos' : Nat} (hdisj : pos' + len' ≤ pos ∨ pos + len ≤ pos') :
    (g.setWidth 32 <<< pos').extractLsb' pos len = 0#len := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
  rcases hdisj with h1 | h2
  · simp [BitVec.getLsbD_of_ge g (pos + i - pos') (by omega)]
  · have : pos + i < pos' := by omega
    simp [this]

theorem packR3_reads (pattern : BitVec 32) (rd rn rm : BitVec 5)
    (free : pattern &&& Shape.r3.fields = 0) :
    packR3 pattern rd rn rm &&& Shape.r3.mask = pattern ∧ rdOf (packR3 pattern rd rn rm) = rd ∧
      rnOf (packR3 pattern rd rn rm) = rn ∧ rmOf (packR3 pattern rd rn rm) = rm := by
  simp only [packR3, at5, Shape.mask, Shape.fields, rdOf, rnOf, rmOf, field5] at *
  simp (disch := decide) only [BitVec.and_or_distrib_right, BitVec.extractLsb'_or,
    and_not_of_and_eq_zero free, shiftLeft_setWidth_and_not_eq_zero,
    extractLsb'_of_and_eq_zero free, extractLsb'_shiftLeft_setWidth_self,
    extractLsb'_shiftLeft_setWidth_disjoint, BitVec.or_zero, BitVec.zero_or, and_self]

theorem packR4_reads (pattern : BitVec 32) (rd rn rm ra : BitVec 5)
    (free : pattern &&& Shape.r4.fields = 0) :
    packR4 pattern rd rn rm ra &&& Shape.r4.mask = pattern ∧
      rdOf (packR4 pattern rd rn rm ra) = rd ∧ rnOf (packR4 pattern rd rn rm ra) = rn ∧
      rmOf (packR4 pattern rd rn rm ra) = rm ∧ raOf (packR4 pattern rd rn rm ra) = ra := by
  simp only [packR4, packR3, at5, Shape.mask, Shape.fields, rdOf, rnOf, rmOf, raOf, field5] at *
  simp (disch := decide) only [BitVec.and_or_distrib_right, BitVec.extractLsb'_or,
    and_not_of_and_eq_zero free, shiftLeft_setWidth_and_not_eq_zero,
    extractLsb'_of_and_eq_zero free, extractLsb'_shiftLeft_setWidth_self,
    extractLsb'_shiftLeft_setWidth_disjoint, BitVec.or_zero, BitVec.zero_or, and_self]

theorem packR3S_reads (pattern : BitVec 32) (rd rn rm : BitVec 5) (sh : BitVec 1)
    (free : pattern &&& Shape.r3s.fields = 0) :
    packR3S pattern rd rn rm sh &&& Shape.r3s.mask = pattern ∧
      rdOf (packR3S pattern rd rn rm sh) = rd ∧ rnOf (packR3S pattern rd rn rm sh) = rn ∧
      rmOf (packR3S pattern rd rn rm sh) = rm ∧ sOf (packR3S pattern rd rn rm sh) = sh := by
  simp only [packR3S, packR3, at5, Shape.mask, Shape.fields, rdOf, rnOf, rmOf, sOf, field5] at *
  simp (disch := decide) only [BitVec.and_or_distrib_right, BitVec.extractLsb'_or,
    and_not_of_and_eq_zero free, shiftLeft_setWidth_and_not_eq_zero,
    extractLsb'_of_and_eq_zero free, extractLsb'_shiftLeft_setWidth_self,
    extractLsb'_shiftLeft_setWidth_disjoint, BitVec.or_zero, BitVec.zero_or, and_self]

theorem packRdm_reads (pattern : BitVec 32) (rd rm : BitVec 5)
    (free : pattern &&& Shape.rdm.fields = 0) :
    packRdm pattern rd rm &&& Shape.rdm.mask = pattern ∧ rdOf (packRdm pattern rd rm) = rd ∧
      rmOf (packRdm pattern rd rm) = rm := by
  simp only [packRdm, at5, Shape.mask, Shape.fields, rdOf, rmOf, field5] at *
  simp (disch := decide) only [BitVec.and_or_distrib_right, BitVec.extractLsb'_or,
    and_not_of_and_eq_zero free, shiftLeft_setWidth_and_not_eq_zero,
    extractLsb'_of_and_eq_zero free, extractLsb'_shiftLeft_setWidth_self,
    extractLsb'_shiftLeft_setWidth_disjoint, BitVec.or_zero, BitVec.zero_or, and_self]

theorem packRnm_reads (pattern : BitVec 32) (rn rm : BitVec 5)
    (free : pattern &&& Shape.rnm.fields = 0) :
    packRnm pattern rn rm &&& Shape.rnm.mask = pattern ∧ rnOf (packRnm pattern rn rm) = rn ∧
      rmOf (packRnm pattern rn rm) = rm := by
  simp only [packRnm, at5, Shape.mask, Shape.fields, rnOf, rmOf, field5] at *
  simp (disch := decide) only [BitVec.and_or_distrib_right, BitVec.extractLsb'_or,
    and_not_of_and_eq_zero free, shiftLeft_setWidth_and_not_eq_zero,
    extractLsb'_of_and_eq_zero free, extractLsb'_shiftLeft_setWidth_self,
    extractLsb'_shiftLeft_setWidth_disjoint, BitVec.or_zero, BitVec.zero_or, and_self]

theorem packI12_reads (pattern : BitVec 32) (rd rn : BitVec 5) (imm : BitVec 12)
    (free : pattern &&& Shape.i12.fields = 0) :
    packI12 pattern rd rn imm &&& Shape.i12.mask = pattern ∧
      rdOf (packI12 pattern rd rn imm) = rd ∧ rnOf (packI12 pattern rd rn imm) = rn ∧
      imm12Of (packI12 pattern rd rn imm) = imm := by
  simp only [packI12, at5, Shape.mask, Shape.fields, rdOf, rnOf, imm12Of, field5] at *
  simp (disch := decide) only [BitVec.and_or_distrib_right, BitVec.extractLsb'_or,
    and_not_of_and_eq_zero free, shiftLeft_setWidth_and_not_eq_zero,
    extractLsb'_of_and_eq_zero free, extractLsb'_shiftLeft_setWidth_self,
    extractLsb'_shiftLeft_setWidth_disjoint, BitVec.or_zero, BitVec.zero_or, and_self]

theorem packNI12_reads (pattern : BitVec 32) (rn : BitVec 5) (imm : BitVec 12)
    (free : pattern &&& Shape.ni12.fields = 0) :
    packNI12 pattern rn imm &&& Shape.ni12.mask = pattern ∧ rnOf (packNI12 pattern rn imm) = rn ∧
      imm12Of (packNI12 pattern rn imm) = imm := by
  simp only [packNI12, at5, Shape.mask, Shape.fields, rnOf, imm12Of, field5] at *
  simp (disch := decide) only [BitVec.and_or_distrib_right, BitVec.extractLsb'_or,
    and_not_of_and_eq_zero free, shiftLeft_setWidth_and_not_eq_zero,
    extractLsb'_of_and_eq_zero free, extractLsb'_shiftLeft_setWidth_self,
    extractLsb'_shiftLeft_setWidth_disjoint, BitVec.or_zero, BitVec.zero_or, and_self]

theorem packWide_reads (pattern : BitVec 32) (rd : BitVec 5) (imm : BitVec 16) (hw : BitVec 2)
    (free : pattern &&& Shape.wide.fields = 0) :
    packWide pattern rd imm hw &&& Shape.wide.mask = pattern ∧
      rdOf (packWide pattern rd imm hw) = rd ∧ imm16Of (packWide pattern rd imm hw) = imm ∧
      hwOf (packWide pattern rd imm hw) = hw := by
  simp only [packWide, at5, Shape.mask, Shape.fields, rdOf, imm16Of, hwOf, field5] at *
  simp (disch := decide) only [BitVec.and_or_distrib_right, BitVec.extractLsb'_or,
    and_not_of_and_eq_zero free, shiftLeft_setWidth_and_not_eq_zero,
    extractLsb'_of_and_eq_zero free, extractLsb'_shiftLeft_setWidth_self,
    extractLsb'_shiftLeft_setWidth_disjoint, BitVec.or_zero, BitVec.zero_or, and_self]

theorem packCset_reads (pattern : BitVec 32) (rd : BitVec 5) (cond : BitVec 4)
    (free : pattern &&& Shape.cset.fields = 0) :
    packCset pattern rd cond &&& Shape.cset.mask = pattern ∧ rdOf (packCset pattern rd cond) = rd ∧
      csetCondOf (packCset pattern rd cond) = cond := by
  simp only [packCset, at5, Shape.mask, Shape.fields, rdOf, csetCondOf, field5] at *
  simp (disch := decide) only [BitVec.and_or_distrib_right, BitVec.extractLsb'_or,
    and_not_of_and_eq_zero free, shiftLeft_setWidth_and_not_eq_zero,
    extractLsb'_of_and_eq_zero free, extractLsb'_shiftLeft_setWidth_self,
    extractLsb'_shiftLeft_setWidth_disjoint, BitVec.or_zero, BitVec.zero_or, and_self]

theorem packB26_reads (pattern : BitVec 32) (imm : BitVec 26)
    (free : pattern &&& Shape.b26.fields = 0) :
    packB26 pattern imm &&& Shape.b26.mask = pattern ∧ imm26Of (packB26 pattern imm) = imm := by
  simp only [packB26, Shape.mask, Shape.fields, imm26Of] at *
  rw [← BitVec.shiftLeft_zero (x := imm.setWidth 32)]
  simp (disch := decide) only [BitVec.and_or_distrib_right, BitVec.extractLsb'_or,
    and_not_of_and_eq_zero free, shiftLeft_setWidth_and_not_eq_zero,
    extractLsb'_of_and_eq_zero free, extractLsb'_shiftLeft_setWidth_self,
    BitVec.or_zero, BitVec.zero_or, and_self]

theorem packBcond_reads (pattern : BitVec 32) (cond : BitVec 4) (imm : BitVec 19)
    (free : pattern &&& Shape.bcond.fields = 0) :
    packBcond pattern cond imm &&& Shape.bcond.mask = pattern ∧
      bcondCondOf (packBcond pattern cond imm) = cond ∧ imm19Of (packBcond pattern cond imm) = imm
          := by
  simp only [packBcond, Shape.mask, Shape.fields, bcondCondOf, imm19Of] at *
  rw [← BitVec.shiftLeft_zero (x := cond.setWidth 32)]
  simp (disch := decide) only [BitVec.and_or_distrib_right, BitVec.extractLsb'_or,
    and_not_of_and_eq_zero free, shiftLeft_setWidth_and_not_eq_zero,
    extractLsb'_of_and_eq_zero free, extractLsb'_shiftLeft_setWidth_self,
    extractLsb'_shiftLeft_setWidth_disjoint, BitVec.or_zero, BitVec.zero_or, and_self]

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
    simp [decodeWord_of_matches (.reg op) rfl holds, Form.read, rd, rn, rm, Reg.ofGp_gp hd,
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
  case ldrIdx width dst base index scaled =>
    obtain ⟨d, hd, m, hm, rfl⟩ := h
    obtain ⟨holds, rd, rn, rm, rs⟩ := packR3S_reads (Form.ldrIdx width).pattern d base.bits m
      (BitVec.ofBool scaled) (Form.free rfl)
    rw [decodeWord_of_matches (.ldrIdx width) rfl holds]
    simp only [Form.read, rd, rn, rm, rs]
    cases scaled <;> simp [Reg.ofGp_gp hd, Reg.ofGp_gp hm, Reg.ofSp_bits]
  case strIdx width src base index scaled =>
    obtain ⟨d, hd, m, hm, rfl⟩ := h
    obtain ⟨holds, rd, rn, rm, rs⟩ := packR3S_reads (Form.strIdx width).pattern d base.bits m
      (BitVec.ofBool scaled) (Form.free rfl)
    rw [decodeWord_of_matches (.strIdx width) rfl holds]
    simp only [Form.read, rd, rn, rm, rs]
    cases scaled <;> simp [Reg.ofGp_gp hd, Reg.ofGp_gp hm, Reg.ofSp_bits]
  case ret => subst h; exact decodeWord_of_matches .ret rfl (by decide)
  case svc => subst h; exact decodeWord_of_matches .svc rfl (by decide)

/-- **The decoder inverts the encoder.** Decoding an encoded instruction's word gives it back. -/
theorem decode_encode {instr : MachInstr} {word : BitVec 32} (h : encode instr = some word) :
    decodeWord word = some instr := by
  cases instr <;> simp only [encode, Option.map_eq_some_iff] at h
  case plain instr => exact decode_encodeInstr h
  case bRel offset =>
    obtain ⟨i, hi, rfl⟩ := h
    obtain ⟨holds, ri⟩ := packB26_reads Form.b.pattern i (Form.free rfl)
    simp [decodeWord_of_matches .b rfl holds, Form.read, ri, scaledField_toInt hi]
  case blRel offset =>
    obtain ⟨i, hi, rfl⟩ := h
    obtain ⟨holds, ri⟩ := packB26_reads Form.bl.pattern i (Form.free rfl)
    simp [decodeWord_of_matches .bl rfl holds, Form.read, ri, scaledField_toInt hi]
  case bcondRel cond offset =>
    obtain ⟨i, hi, rfl⟩ := h
    obtain ⟨holds, rc, ri⟩ := packBcond_reads Form.bcond.pattern (BitVec.ofNat 4 cond.code) i
      (Form.free rfl)
    simp [decodeWord_of_matches .bcond rfl holds, Form.read, rc, ri, scaledField_toInt hi]
    cases cond <;> rfl

/-- Decoding the bytes of an encoded instruction, followed by any bytes, gives it back. -/
theorem decode_encodeBytes {instr : MachInstr} {bytes : List UInt8}
    (h : encodeBytes instr = some bytes) (rest : List UInt8) :
    decode (bytes ++ rest) = some instr := by
  simp only [encodeBytes, Option.map_eq_some_iff] at h
  obtain ⟨word, encoded, rfl⟩ := h
  simp [decode, readWord_wordBytes, decode_encode encoded]

end Millipede.A64

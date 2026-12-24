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

namespace Millipede.A64

open Millipede.Backend (immField_toNat scaledField_toInt readWord_wordBytes)

/-! ## Finding the form -/

/-- No two forms of the subset match one word. -/
private theorem Form.all_apart : Form.table.forms.Pairwise Form.table.Apart := by decide

/-- A form's pattern holds no bit of its shape's fields. -/
public theorem Form.free {form : Form} {shape : Shape} (hs : form.shape = shape) :
    form.pattern &&& shape.fields = 0 := by
  subst hs; cases form <;> (try rename_i x; cases x) <;> decide

/-- A word that holds a form's pattern in the bits its shape fixes decodes as that form reads it. -/
private theorem decodeWord_of_matches {word : BitVec 32} (form : Form) {shape : Shape}
    (hs : form.shape = shape) (holds : word &&& shape.mask = form.pattern) :
    decodeWord word = form.read word := by
  subst hs
  simp [decodeWord,
    Form.table.find?_eq Form.all_apart
      (by cases form <;> (try rename_i x; cases x) <;> simp [Form.table, Form.all])
        holds]

/-! ## Shapes -/

private theorem and_not {w : Nat} {a b : BitVec w} (h : a &&& b = 0) : a &&& ~~~b = a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; have := congrArg (·.getLsbD i) h
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and] at this ⊢;
  cases ha : a.getLsbD i <;> simp_all

private theorem shl_not {len : Nat} (f : BitVec len) {fields : BitVec 32} {pos : Nat}
    (h : fields.extractLsb' pos len = BitVec.allOnes len) :
    (f.setWidth 32 <<< pos) &&& ~~~fields = 0#32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; have hex := congrArg (·.getLsbD (i - pos)) h
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_not, BitVec.getLsbD_zero, BitVec.getLsbD_extractLsb', BitVec.getLsbD_allOnes, hi,
    decide_true, Bool.true_and] at hex ⊢
  by_cases hpos : i < pos
  · simp [hpos]
  · by_cases hlen : i - pos < len
    · rw [show pos + (i - pos) = i by omega] at hex; simp_all
    · simp [BitVec.getLsbD_of_ge f (i - pos) (by omega)]

private theorem shl_not0 {len : Nat} (f : BitVec len) {fields : BitVec 32}
    (h : fields.extractLsb' 0 len = BitVec.allOnes len) : f.setWidth 32 &&& ~~~fields = 0#32 := by
  simpa using shl_not f (pos := 0) h

private theorem ext_pat {pat fields : BitVec 32} {pos len : Nat} (free : pat &&& fields = 0)
    (h : fields.extractLsb' pos len = BitVec.allOnes len) : pat.extractLsb' pos len = 0#len := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; have hex := congrArg (·.getLsbD i) h;
  have hfree := congrArg (·.getLsbD (pos + i)) free
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_allOnes, BitVec.getLsbD_and,
    BitVec.getLsbD_zero, hi, decide_true, Bool.true_and] at hex hfree ⊢;
  simp_all

private theorem ext_self {len : Nat} (f : BitVec len) {pos : Nat} (hle : pos + len ≤ 32) :
    (f.setWidth 32 <<< pos).extractLsb' pos len = f := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi;
  simp [hi, show pos + i < 32 by omega, show ¬pos + i < pos by omega,
    show pos + i - pos = i by omega]

private theorem ext_self0 {len : Nat} (f : BitVec len) (hle : len ≤ 32) :
    (f.setWidth 32).extractLsb' 0 len = f := by simpa using ext_self f (pos := 0) (by omega)

private theorem ext_disj {len len' : Nat} (g : BitVec len') {pos pos' : Nat}
    (hdisj : pos' + len' ≤ pos ∨ pos + len ≤ pos') :
    (g.setWidth 32 <<< pos').extractLsb' pos len = 0#len := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
  rcases hdisj with h1 | h2
  · simp [BitVec.getLsbD_of_ge g (pos + i - pos') (by omega)]
  · simp [show pos + i < pos' by omega]

private theorem ext_disj0 {len len' : Nat} (g : BitVec len') {pos : Nat} (hdisj : len' ≤ pos) :
    (g.setWidth 32).extractLsb' pos len = 0#len := by
  simpa using ext_disj (len := len) g (pos' := 0) (Or.inl (by omega))

attribute [local simp] BitVec.and_or_distrib_right BitVec.extractLsb'_or shl_not shl_not0 ext_self
  ext_self0 ext_disj ext_disj0 BitVec.or_zero BitVec.zero_or at5 Shape.mask field5

private theorem packR3_reads (pattern : BitVec 32) (rd rn rm : BitVec 5)
    (free : pattern &&& Shape.r3.fields = 0) :
    packR3 pattern rd rn rm &&& Shape.r3.mask = pattern ∧
      rdOf (packR3 pattern rd rn rm) = rd ∧
      rnOf (packR3 pattern rd rn rm) = rn ∧ rmOf (packR3 pattern rd rn rm) = rm := by
  simp (disch := decide) [-BitVec.reduceNot, packR3, rdOf, rnOf, rmOf, and_not free, ext_pat free]

private theorem packR4_reads (pattern : BitVec 32) (rd rn rm ra : BitVec 5)
    (free : pattern &&& Shape.r4.fields = 0) :
    packR4 pattern rd rn rm ra &&& Shape.r4.mask = pattern ∧
      rdOf (packR4 pattern rd rn rm ra) = rd ∧
      rnOf (packR4 pattern rd rn rm ra) = rn ∧
      rmOf (packR4 pattern rd rn rm ra) = rm ∧ raOf (packR4 pattern rd rn rm ra) = ra := by
  simp (disch := decide) [-BitVec.reduceNot, packR4, packR3, rdOf, rnOf, rmOf, raOf, and_not free,
    ext_pat free]

private theorem packR3S_reads (pattern : BitVec 32) (rd rn rm : BitVec 5) (sh : BitVec 1)
    (free : pattern &&& Shape.r3s.fields = 0) :
    packR3S pattern rd rn rm sh &&& Shape.r3s.mask = pattern ∧
      rdOf (packR3S pattern rd rn rm sh) = rd ∧
      rnOf (packR3S pattern rd rn rm sh) = rn ∧
      rmOf (packR3S pattern rd rn rm sh) = rm ∧ sOf (packR3S pattern rd rn rm sh) = sh := by
  simp (disch := decide) [-BitVec.reduceNot, packR3S, packR3, rdOf, rnOf, rmOf, sOf, and_not free,
    ext_pat free]

private theorem packRdm_reads (pattern : BitVec 32) (rd rm : BitVec 5)
    (free : pattern &&& Shape.rdm.fields = 0) :
    packRdm pattern rd rm &&& Shape.rdm.mask = pattern ∧
      rdOf (packRdm pattern rd rm) = rd ∧ rmOf (packRdm pattern rd rm) = rm := by
  simp (disch := decide) [-BitVec.reduceNot, packRdm, rdOf, rmOf, and_not free, ext_pat free]

private theorem packRnm_reads (pattern : BitVec 32) (rn rm : BitVec 5)
    (free : pattern &&& Shape.rnm.fields = 0) :
    packRnm pattern rn rm &&& Shape.rnm.mask = pattern ∧
      rnOf (packRnm pattern rn rm) = rn ∧ rmOf (packRnm pattern rn rm) = rm := by
  simp (disch := decide) [-BitVec.reduceNot, packRnm, rnOf, rmOf, and_not free, ext_pat free]

private theorem packI12_reads (pattern : BitVec 32) (rd rn : BitVec 5) (imm : BitVec 12)
    (free : pattern &&& Shape.i12.fields = 0) :
    packI12 pattern rd rn imm &&& Shape.i12.mask = pattern ∧
      rdOf (packI12 pattern rd rn imm) = rd ∧
      rnOf (packI12 pattern rd rn imm) = rn ∧ imm12Of (packI12 pattern rd rn imm) = imm := by
  simp (disch := decide) [-BitVec.reduceNot, packI12, rdOf, rnOf, imm12Of, and_not free,
    ext_pat free]

private theorem packNI12_reads (pattern : BitVec 32) (rn : BitVec 5) (imm : BitVec 12)
    (free : pattern &&& Shape.ni12.fields = 0) :
    packNI12 pattern rn imm &&& Shape.ni12.mask = pattern ∧
      rnOf (packNI12 pattern rn imm) = rn ∧ imm12Of (packNI12 pattern rn imm) = imm := by
  simp (disch := decide) [-BitVec.reduceNot, packNI12, rnOf, imm12Of, and_not free, ext_pat free]

private theorem packWide_reads (pattern : BitVec 32) (rd : BitVec 5) (imm : BitVec 16) (hw : BitVec 2)
    (free : pattern &&& Shape.wide.fields = 0) :
    packWide pattern rd imm hw &&& Shape.wide.mask = pattern ∧
      rdOf (packWide pattern rd imm hw) = rd ∧
      imm16Of (packWide pattern rd imm hw) = imm ∧ hwOf (packWide pattern rd imm hw) = hw := by
  simp (disch := decide) [-BitVec.reduceNot, packWide, rdOf, imm16Of, hwOf, and_not free,
    ext_pat free]

private theorem packCset_reads (pattern : BitVec 32) (rd : BitVec 5) (cond : BitVec 4)
    (free : pattern &&& Shape.cset.fields = 0) :
    packCset pattern rd cond &&& Shape.cset.mask = pattern ∧
      rdOf (packCset pattern rd cond) = rd ∧ csetCondOf (packCset pattern rd cond) = cond := by
  simp (disch := decide) [-BitVec.reduceNot, packCset, rdOf, csetCondOf, and_not free, ext_pat free]

private theorem packB26_reads (pattern : BitVec 32) (imm : BitVec 26)
    (free : pattern &&& Shape.b26.fields = 0) :
    packB26 pattern imm &&& Shape.b26.mask = pattern ∧ imm26Of (packB26 pattern imm) = imm := by
  simp (disch := decide) [-BitVec.reduceNot, packB26, imm26Of, and_not free, ext_pat free]

private theorem packBcond_reads (pattern : BitVec 32) (cond : BitVec 4) (imm : BitVec 19)
    (free : pattern &&& Shape.bcond.fields = 0) :
    packBcond pattern cond imm &&& Shape.bcond.mask = pattern ∧
      bcondCondOf (packBcond pattern cond imm) = cond ∧
      imm19Of (packBcond pattern cond imm) = imm := by
  simp (disch := decide) [-BitVec.reduceNot, packBcond, bcondCondOf, imm19Of, and_not free,
    ext_pat free]

/-! ## Fields -/

/-- A register the encoder accepts where 31 is `xzr` reads back. -/
private theorem Reg.ofGp_gp {reg : Reg} {field : BitVec 5} (h : reg.gp = some field) :
    Reg.ofGp field = some reg := by
  cases reg <;> simp only [Reg.gp, reduceCtorEq, ite_false, ite_true, Option.some.injEq] at h <;>
    (try cases h) <;>
    rfl

/-- A register where 31 is `sp` reads back. -/
private theorem Reg.ofSp_bits (reg : Reg) : Reg.ofSp reg.bits = reg := by cases reg <;> rfl

/-- The scaled offset of a load or store reads back. -/
private theorem offsetField_toNat {width : Flat.Width} {offset : Nat} {field : BitVec 12}
    (h : offsetField width offset = some field) : field.toNat * width.bytes = offset := by
  simp only [offsetField] at h; split at h
  · rw [immField_toNat h]; exact Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero ‹_›)
  · cases h

/-! ## The round trip -/

private theorem cset_inv (c : Cond) : csetCond (BitVec.ofNat 4 c.invert.code) = some c := by
  cases c <;> rfl

private theorem bcond_self (c : Cond) : Cond.ofCode (c.code % 16) = some c := by cases c <;> decide

private theorem s_of_bool (b : Bool) : (BitVec.ofBool b == 1#1) = b := by cases b <;> rfl

attribute [local simp] Form.read Reg.ofSp_bits cset_inv bcond_self s_of_bool

/-- Decoding the word of an encoded plain instruction gives it back. Each case finds the form
with `decodeWord_of_matches` and reads the fields back with its shape's lemma. -/
private theorem decode_encodeInstr {instr : Instr} {word : BitVec 32} (h : encodeInstr instr = some word) :
    decodeWord word = some (.plain instr) := by
  cases instr <;>
    simp only [encodeInstr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, reduceCtorEq] at h
  case reg op _ _ _ =>
    rcases h with ⟨d, hd, n, hn, m, hm, rfl⟩;
    have p := packR3_reads (Form.reg op).pattern d n m (Form.free rfl)
    simp [decodeWord_of_matches (.reg op) rfl p.1, p.2, Reg.ofGp_gp hd, Reg.ofGp_gp hn,
      Reg.ofGp_gp hm]
  case mvn _ _ =>
    rcases h with ⟨d, hd, m, hm, rfl⟩; have p := packRdm_reads Form.mvn.pattern d m (Form.free rfl)
    simp [decodeWord_of_matches .mvn rfl p.1, p.2, Reg.ofGp_gp hd, Reg.ofGp_gp hm]
  case msub _ _ _ _ =>
    rcases h with ⟨d, hd, n, hn, m, hm, a, ha, rfl⟩;
    have p := packR4_reads Form.msub.pattern d n m a (Form.free rfl)
    simp [decodeWord_of_matches .msub rfl p.1, p.2, Reg.ofGp_gp hd, Reg.ofGp_gp hn, Reg.ofGp_gp hm,
      Reg.ofGp_gp ha]
  case addImm dst src _ =>
    rcases h with ⟨i, hi, rfl⟩;
    have p := packI12_reads Form.addImm.pattern dst.bits src.bits i (Form.free rfl)
    simp [decodeWord_of_matches .addImm rfl p.1, p.2, immField_toNat hi]
  case subImm dst src _ =>
    rcases h with ⟨i, hi, rfl⟩;
    have p := packI12_reads Form.subImm.pattern dst.bits src.bits i (Form.free rfl)
    simp [decodeWord_of_matches .subImm rfl p.1, p.2, immField_toNat hi]
  case cmp _ _ =>
    rcases h with ⟨n, hn, m, hm, rfl⟩; have p := packRnm_reads Form.cmp.pattern n m (Form.free rfl)
    simp [decodeWord_of_matches .cmp rfl p.1, p.2, Reg.ofGp_gp hn, Reg.ofGp_gp hm]
  case cmpImm lhs _ =>
    rcases h with ⟨i, hi, rfl⟩;
    have p := packNI12_reads Form.cmpImm.pattern lhs.bits i (Form.free rfl)
    simp [decodeWord_of_matches .cmpImm rfl p.1, p.2, immField_toNat hi]
  case movz _ _ _ =>
    rcases h with ⟨d, hd, i, hi, s, hs, rfl⟩;
    have p := packWide_reads Form.movz.pattern d i s (Form.free rfl)
    simp [decodeWord_of_matches .movz rfl p.1, p.2, Reg.ofGp_gp hd, immField_toNat hi,
      immField_toNat hs]
  case movk _ _ _ =>
    rcases h with ⟨d, hd, i, hi, s, hs, rfl⟩;
    have p := packWide_reads Form.movk.pattern d i s (Form.free rfl)
    simp [decodeWord_of_matches .movk rfl p.1, p.2, Reg.ofGp_gp hd, immField_toNat hi,
      immField_toNat hs]
  case cset _ cond =>
    rcases h with ⟨d, hd, rfl⟩;
    have p := packCset_reads Form.cset.pattern d (BitVec.ofNat 4 cond.invert.code) (Form.free rfl)
    simp [decodeWord_of_matches .cset rfl p.1, p.2, Reg.ofGp_gp hd]
  case ldr w _ base _ =>
    rcases h with ⟨d, hd, i, hi, rfl⟩;
    have p := packI12_reads (Form.ldr w).pattern d base.bits i (Form.free rfl)
    simp [decodeWord_of_matches (.ldr w) rfl p.1, p.2, Reg.ofGp_gp hd, offsetField_toNat hi]
  case str w _ base _ =>
    rcases h with ⟨d, hd, i, hi, rfl⟩;
    have p := packI12_reads (Form.str w).pattern d base.bits i (Form.free rfl)
    simp [decodeWord_of_matches (.str w) rfl p.1, p.2, Reg.ofGp_gp hd, offsetField_toNat hi]
  case ldrIdx w _ base _ sc =>
    rcases h with ⟨d, hd, m, hm, rfl⟩;
    have p := packR3S_reads (Form.ldrIdx w).pattern d base.bits m (BitVec.ofBool sc) (Form.free rfl)
    simp [decodeWord_of_matches (.ldrIdx w) rfl p.1, p.2, Reg.ofGp_gp hd, Reg.ofGp_gp hm]
  case strIdx w _ base _ sc =>
    rcases h with ⟨d, hd, m, hm, rfl⟩;
    have p := packR3S_reads (Form.strIdx w).pattern d base.bits m (BitVec.ofBool sc) (Form.free rfl)
    simp [decodeWord_of_matches (.strIdx w) rfl p.1, p.2, Reg.ofGp_gp hd, Reg.ofGp_gp hm]
  case ret =>
    subst h; exact decodeWord_of_matches .ret rfl (by decide)
  case svc =>
    subst h; exact decodeWord_of_matches .svc rfl (by decide)

/-- **The decoder inverts the encoder.** Decoding an encoded instruction's word gives it back. -/
public theorem decode_encode {instr : MachInstr} {word : BitVec 32} (h : encode instr = some word) :
    decodeWord word = some instr := by
  cases instr <;> simp only [encode, Option.map_eq_some_iff] at h
  case plain => exact decode_encodeInstr h
  case bRel =>
    rcases h with ⟨i, hi, rfl⟩; have p := packB26_reads Form.b.pattern i (Form.free rfl);
    simp [decodeWord_of_matches .b rfl p.1, p.2, scaledField_toInt hi]
  case blRel =>
    rcases h with ⟨i, hi, rfl⟩; have p := packB26_reads Form.bl.pattern i (Form.free rfl);
    simp [decodeWord_of_matches .bl rfl p.1, p.2, scaledField_toInt hi]
  case bcondRel cond _ =>
    rcases h with ⟨i, hi, rfl⟩;
    have p := packBcond_reads Form.bcond.pattern (BitVec.ofNat 4 cond.code) i (Form.free rfl)
    simp [decodeWord_of_matches .bcond rfl p.1, p.2, scaledField_toInt hi]

/-- Decoding the bytes of an encoded instruction, followed by any bytes, gives it back. -/
public theorem decode_encodeBytes {instr : MachInstr} {bytes : List UInt8}
    (h : encodeBytes instr = some bytes) (rest : List UInt8) :
    decode (bytes ++ rest) = some instr := by
  simp only [encodeBytes, Option.map_eq_some_iff] at h; obtain ⟨w, hw, rfl⟩ := h;
  simp [decode, readWord_wordBytes, decode_encode hw]

end Millipede.A64

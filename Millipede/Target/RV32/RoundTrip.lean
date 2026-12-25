module

public import Millipede.Target.RV32.Decode

/-!
# The decoder inverts the encoder

`decode_encode` says that decoding the word of an encoded machine instruction gives it back, and
`decode_encodeBytes` says the same of its four bytes followed by any others.
`decodeWord_of_matches` finds the form of a word, because no two forms match one word by
`Form.all_apart`, and each shape's lemmas read the fields back by bit-field masking and
extraction.
-/

namespace Millipede.RV32

open Millipede.Backend (immField_toNat simmField_toInt scaledField_toInt readWord_wordBytes
  simmField)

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
    decodeWord word = some (form.read word) := by
  subst hs
  simp [decodeWord,
    Form.table.find?_eq Form.all_apart
      (by cases form <;> (try rename_i x; cases x) <;> simp [Form.table, Form.all])
        holds]

/-! ## Shapes -/

private theorem and_not {x y : BitVec 32} (h : x &&& y = 0) : x &&& ~~~y = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; have := congrArg (·.getLsbD i) h
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and] at this ⊢;
  cases hx : x.getLsbD i <;> simp_all

private theorem place_not {w : Nat} (f : BitVec w) {pos : Nat} {fields : BitVec 32}
    (hm : place (BitVec.allOnes w) pos &&& ~~~fields = 0) : place f pos &&& ~~~fields = 0#32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; have h := congrArg (·.getLsbD i) hm;
  have hlt : i - pos < 32 := by omega
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, place, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth, hi, hlt, decide_true, Bool.true_and] at h ⊢
  by_cases hw : i - pos < w
  · simp_all
  · simp [BitVec.getLsbD_of_ge f (i - pos) (by omega)]

private theorem ext_pat {pat fields : BitVec 32} (free : pat &&& fields = 0) {pos len : Nat}
    (hlen : pos + len ≤ 32) (hm : place (BitVec.allOnes len) pos &&& ~~~fields = 0) :
    pat.extractLsb' pos len = 0#len := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have h1 := congrArg (·.getLsbD (pos + i)) hm; have h2 := congrArg (·.getLsbD (pos + i)) free
  have hi32 : i < 32 := by omega
  have hlt : pos + i < 32 := by omega
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_allOnes, place, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, hi, hi32, hlt,
    decide_true, Bool.true_and, show ¬pos + i < pos by omega,
    show pos + i - pos = i by omega] at h1 h2 ⊢;
  simp_all

private theorem ext_place {w : Nat} (f : BitVec w) {pos : Nat} (hw : pos + w ≤ 32) :
    (place f pos).extractLsb' pos w = f := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi;
  simp [place, show pos + i < 32 by omega, show ¬pos + i < pos by omega, hi]

private theorem ext_disj {w : Nat} (f : BitVec w) {p1 p2 len : Nat}
    (h : p1 + w ≤ p2 ∨ p2 + len ≤ p1) : (place f p1).extractLsb' p2 len = 0#len := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi;
  simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
  by_cases h1 : p2 + i < 32
  · by_cases h2 : p2 + i < p1
    · simp [place, h2]
    · simp [place, h1, h2, BitVec.getLsbD_of_ge f (p2 + i - p1) (by omega)]
  · simp [BitVec.getLsbD_of_ge (place f p1) (p2 + i) (by omega)]

private theorem ext_merge {n s1 l1 s2 l2 : Nat} (x : BitVec n) (hs : s1 = s2 + l2) :
    x.extractLsb' s1 l1 ++ x.extractLsb' s2 l2 = x.extractLsb' s2 (l1 + l2) := by
  subst hs; apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
  split <;>
    simp [*, show ¬i < l2 → i - l2 < l1 by omega,
      show ¬i < l2 → s2 + l2 + (i - l2) = s2 + i by omega]

/-- Shape R keeps `pattern` under its mask and reads back `rd`, `rs1` and `rs2`. -/
private theorem packR_reads (pattern : BitVec 32) (rd rs1 rs2 : BitVec 5)
    (free : pattern &&& Shape.r.fields = 0) :
    packR pattern rd rs1 rs2 &&& Shape.r.mask = pattern ∧
      rdOf (packR pattern rd rs1 rs2) = rd ∧
      rs1Of (packR pattern rd rs1 rs2) = rs1 ∧ rs2Of (packR pattern rd rs1 rs2) = rs2 := by
  simp (disch :=
    first
    | omega
    | decide) only [packR,
    Shape.mask, rdOf, rs1Of, rs2Of, BitVec.and_or_distrib_right, and_not free,
    BitVec.extractLsb'_or, place_not, ext_place, ext_disj, ext_pat free, BitVec.or_zero,
    BitVec.zero_or, and_self]

/-- Shape I keeps `pattern` under its mask and reads back `rd`, `rs1` and `imm`. -/
private theorem packI_reads (pattern : BitVec 32) (rd rs1 : BitVec 5) (imm : BitVec 12)
    (free : pattern &&& Shape.i.fields = 0) :
    packI pattern rd rs1 imm &&& Shape.i.mask = pattern ∧
      rdOf (packI pattern rd rs1 imm) = rd ∧
      rs1Of (packI pattern rd rs1 imm) = rs1 ∧ iImmOf (packI pattern rd rs1 imm) = imm := by
  simp (disch :=
    first
    | omega
    | decide) only [packI,
    Shape.mask, rdOf, rs1Of, iImmOf, BitVec.and_or_distrib_right, and_not free,
    BitVec.extractLsb'_or, place_not, ext_place, ext_disj, ext_pat free, BitVec.or_zero,
    BitVec.zero_or, and_self]

/-- Shift shape keeps `pattern` under its mask and reads back `rd`, `rs1` and `shamt`. -/
private theorem packShift_reads (pattern : BitVec 32) (rd rs1 : BitVec 5) (shamt : BitVec 5)
    (free : pattern &&& Shape.shift.fields = 0) :
    packShift pattern rd rs1 shamt &&& Shape.shift.mask = pattern ∧
      rdOf (packShift pattern rd rs1 shamt) = rd ∧
      rs1Of (packShift pattern rd rs1 shamt) = rs1 ∧
      shamtOf (packShift pattern rd rs1 shamt) = shamt := by
  simp (disch :=
    first
    | omega
    | decide) only [packShift,
    Shape.mask, rdOf, rs1Of, shamtOf, BitVec.and_or_distrib_right, and_not free,
    BitVec.extractLsb'_or, place_not, ext_place, ext_disj, ext_pat free, BitVec.or_zero,
    BitVec.zero_or, and_self]

/-- Shape S keeps `pattern` under its mask and reads back `rs1`, `rs2` and `imm`. -/
private theorem packS_reads (pattern : BitVec 32) (rs1 rs2 : BitVec 5) (imm : BitVec 12)
    (free : pattern &&& Shape.s.fields = 0) :
    packS pattern rs1 rs2 imm &&& Shape.s.mask = pattern ∧
      rs1Of (packS pattern rs1 rs2 imm) = rs1 ∧
      rs2Of (packS pattern rs1 rs2 imm) = rs2 ∧ sImmOf (packS pattern rs1 rs2 imm) = imm := by
  simp (disch :=
    first
    | omega
    | decide) only [packS,
    Shape.mask, rs1Of, rs2Of, sImmOf, BitVec.and_or_distrib_right, and_not free,
    BitVec.extractLsb'_or, place_not, ext_place, ext_disj, ext_pat free, BitVec.or_zero,
    BitVec.zero_or, ext_merge, BitVec.extractLsb'_eq_self, and_self]

/-- Shape B keeps `pattern` under its mask and reads back `rs1`, `rs2` and `imm`. -/
private theorem packB_reads (pattern : BitVec 32) (rs1 rs2 : BitVec 5) (imm : BitVec 12)
    (free : pattern &&& Shape.b.fields = 0) :
    packB pattern rs1 rs2 imm &&& Shape.b.mask = pattern ∧
      rs1Of (packB pattern rs1 rs2 imm) = rs1 ∧
      rs2Of (packB pattern rs1 rs2 imm) = rs2 ∧ bImmOf (packB pattern rs1 rs2 imm) = imm := by
  simp (disch :=
    first
    | omega
    | decide) only [packB,
    Shape.mask, rs1Of, rs2Of, bImmOf, BitVec.and_or_distrib_right, and_not free,
    BitVec.extractLsb'_or, place_not, ext_place, ext_disj, ext_pat free, BitVec.or_zero,
    BitVec.zero_or, ext_merge, BitVec.extractLsb'_eq_self, and_self]

/-- Shape U keeps `pattern` under its mask and reads back `rd` and `imm`. -/
private theorem packU_reads (pattern : BitVec 32) (rd : BitVec 5) (imm : BitVec 20)
    (free : pattern &&& Shape.u.fields = 0) :
    packU pattern rd imm &&& Shape.u.mask = pattern ∧
      rdOf (packU pattern rd imm) = rd ∧ uImmOf (packU pattern rd imm) = imm := by
  simp (disch :=
    first
    | omega
    | decide) only [packU,
    Shape.mask, rdOf, uImmOf, BitVec.and_or_distrib_right, and_not free, BitVec.extractLsb'_or,
    place_not, ext_place, ext_disj, ext_pat free, BitVec.or_zero, BitVec.zero_or, and_self]

/-- Shape J keeps `pattern` under its mask and reads back `rd` and `imm`. -/
private theorem packJ_reads (pattern : BitVec 32) (rd : BitVec 5) (imm : BitVec 20)
    (free : pattern &&& Shape.j.fields = 0) :
    packJ pattern rd imm &&& Shape.j.mask = pattern ∧
      rdOf (packJ pattern rd imm) = rd ∧ jImmOf (packJ pattern rd imm) = imm := by
  simp (disch :=
    first
    | omega
    | decide) only [packJ,
    Shape.mask, rdOf, jImmOf, BitVec.and_or_distrib_right, and_not free, BitVec.extractLsb'_or,
    place_not, ext_place, ext_disj, ext_pat free, BitVec.or_zero, BitVec.zero_or, ext_merge,
    BitVec.extractLsb'_eq_self, and_self]

/-! ## Fields -/

/-- A register reads back from its field. -/
private theorem Reg.ofBits_bits (reg : Reg) : Reg.ofBits reg.bits = reg := by cases reg <;> rfl

/-! ## The round trip -/

attribute [local simp] Form.read Reg.ofBits_bits

/-- Decoding the word of an encoded plain instruction gives it back. Each case finds the form
with `decodeWord_of_matches` and reads the fields back with its shape's lemma. -/
private theorem decode_encodeInstr {instr : Instr} {word : BitVec 32} (h : encodeInstr instr = some word) :
    decodeWord word = some (.plain instr) := by
  cases instr <;>
    simp only [encodeInstr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, reduceCtorEq] at h
  case reg op dst lhs rhs =>
    subst h; have p := packR_reads (Form.reg op).pattern dst.bits lhs.bits rhs.bits (Form.free rfl)
    simp [decodeWord_of_matches (.reg op) rfl p.1, p.2]
  case imm op dst src _ =>
    rcases h with ⟨i, hi, rfl⟩;
    have p := packI_reads (Form.imm op).pattern dst.bits src.bits i (Form.free rfl)
    simp [decodeWord_of_matches (.imm op) rfl p.1, p.2, simmField_toInt hi]
  case slli dst src _ =>
    rcases h with ⟨i, hi, rfl⟩;
    have p := packShift_reads Form.slli.pattern dst.bits src.bits i (Form.free rfl)
    simp [decodeWord_of_matches .slli rfl p.1, p.2, immField_toNat hi]
  case lui dst _ =>
    rcases h with ⟨i, hi, rfl⟩; have p := packU_reads Form.lui.pattern dst.bits i (Form.free rfl)
    simp [decodeWord_of_matches .lui rfl p.1, p.2, simmField_toInt hi]
  case load width dst base _ =>
    rcases h with ⟨i, hi, rfl⟩;
    have p := packI_reads (Form.load width).pattern dst.bits base.bits i (Form.free rfl)
    simp [decodeWord_of_matches (.load width) rfl p.1, p.2, simmField_toInt hi]
  case store width src base _ =>
    rcases h with ⟨i, hi, rfl⟩;
    have p := packS_reads (Form.store width).pattern base.bits src.bits i (Form.free rfl)
    simp [decodeWord_of_matches (.store width) rfl p.1, p.2, simmField_toInt hi]
  case ret =>
    subst h; exact decodeWord_of_matches .ret rfl (by decide)
  case ecall =>
    subst h; exact decodeWord_of_matches .ecall rfl (by decide)

/-- **The decoder inverts the encoder.** Decoding an encoded instruction's word gives it back. -/
public theorem decode_encode {instr : MachInstr} {word : BitVec 32} (h : encode instr = some word) :
    decodeWord word = some instr := by
  cases instr <;> simp only [encode, Option.map_eq_some_iff] at h
  case plain => exact decode_encodeInstr h
  case jalRel rd _ =>
    rcases h with ⟨i, hi, rfl⟩; have p := packJ_reads Form.jal.pattern rd.bits i (Form.free rfl)
    simp [decodeWord_of_matches .jal rfl p.1, p.2, scaledField_toInt hi]
  case branchRel cond lhs rhs _ =>
    rcases h with ⟨i, hi, rfl⟩;
    have p := packB_reads (Form.branch cond).pattern lhs.bits rhs.bits i (Form.free rfl)
    simp [decodeWord_of_matches (.branch cond) rfl p.1, p.2, scaledField_toInt hi]

/-- Decoding the bytes of an encoded instruction, followed by any bytes, gives it back. -/
public theorem decode_encodeBytes {instr : MachInstr} {bytes : List UInt8}
    (h : encodeBytes instr = some bytes) (rest : List UInt8) :
    decode (bytes ++ rest) = some instr := by
  simp only [encodeBytes, Option.map_eq_some_iff] at h; obtain ⟨w, hw, rfl⟩ := h;
  simp [decode, readWord_wordBytes, decode_encode hw]

end Millipede.RV32

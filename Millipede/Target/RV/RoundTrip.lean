module

public import Millipede.Target.RV.Decode

/-!
# Shared round-trip lemmas for RISC-V encoding and decoding

Bit-field masking and extraction lemmas for shapes R, I, S, B, U, J and 5-bit/6-bit shifts,
plus the generic `decode_encode_with` theorem instantiated by RV32 and RV64.
-/

namespace Millipede.RV

open Millipede.Backend (immField_toNat simmField_toInt scaledField_toInt readWord_wordBytes)

/-! ## Bit-field extraction -/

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

/-! ## Shape lemmas -/

/-- Shape R keeps `pattern` under its mask and reads back `rd`, `rs1` and `rs2`. -/
public theorem packR_reads (shamt6 : Bool) (pattern : BitVec 32) (rd rs1 rs2 : BitVec 5)
    (free : pattern &&& Shape.r.fieldsWith shamt6 = 0) :
    packR pattern rd rs1 rs2 &&& Shape.r.maskWith shamt6 = pattern ∧
      rdOf (packR pattern rd rs1 rs2) = rd ∧
      rs1Of (packR pattern rd rs1 rs2) = rs1 ∧ rs2Of (packR pattern rd rs1 rs2) = rs2 := by
  cases shamt6 <;>
    (dsimp only [Shape.fieldsWith] at free
     simp (disch := first | omega | decide) only [packR, Shape.maskWith, Shape.fieldsWith,
      rdOf, rs1Of, rs2Of, BitVec.and_or_distrib_right, and_not free, BitVec.extractLsb'_or,
      place_not, ext_place, ext_disj, ext_pat free, BitVec.or_zero, BitVec.zero_or, and_self])

/-- Shape I keeps `pattern` under its mask and reads back `rd`, `rs1` and `imm`. -/
public theorem packI_reads (shamt6 : Bool) (pattern : BitVec 32) (rd rs1 : BitVec 5)
    (imm : BitVec 12) (free : pattern &&& Shape.i.fieldsWith shamt6 = 0) :
    packI pattern rd rs1 imm &&& Shape.i.maskWith shamt6 = pattern ∧
      rdOf (packI pattern rd rs1 imm) = rd ∧
      rs1Of (packI pattern rd rs1 imm) = rs1 ∧ iImmOf (packI pattern rd rs1 imm) = imm := by
  cases shamt6 <;>
    (dsimp only [Shape.fieldsWith] at free
     simp (disch := first | omega | decide) only [packI, Shape.maskWith, Shape.fieldsWith,
      rdOf, rs1Of, iImmOf, BitVec.and_or_distrib_right, and_not free, BitVec.extractLsb'_or,
      place_not, ext_place, ext_disj, ext_pat free, BitVec.or_zero, BitVec.zero_or, and_self])

/-- 6-bit shift shape keeps `pattern` under its mask and reads back `rd`, `rs1` and `shamt`. -/
public theorem packShift6_reads (pattern : BitVec 32) (rd rs1 : BitVec 5) (shamt : BitVec 6)
    (free : pattern &&& Shape.shift.fieldsWith true = 0) :
    packShift pattern rd rs1 shamt &&& Shape.shift.maskWith true = pattern ∧
      rdOf (packShift pattern rd rs1 shamt) = rd ∧
      rs1Of (packShift pattern rd rs1 shamt) = rs1 ∧
      shamtOfK 6 (packShift pattern rd rs1 shamt) = shamt := by
  simp only [Shape.fieldsWith, ite_true] at free
  simp (disch := first | omega | decide) only [packShift, Shape.maskWith, Shape.fieldsWith,
    ite_true, rdOf, rs1Of, shamtOfK, BitVec.and_or_distrib_right, and_not free,
    BitVec.extractLsb'_or, place_not, ext_place, ext_disj, ext_pat free, BitVec.or_zero,
    BitVec.zero_or, and_self]

/-- 5-bit shift shape keeps `pattern` under its mask and reads back `rd`, `rs1` and `shamt`. -/
public theorem packShift5_reads (pattern : BitVec 32) (rd rs1 : BitVec 5) (shamt : BitVec 5)
    (free : pattern &&& Shape.shift.fieldsWith false = 0) :
    packShift pattern rd rs1 shamt &&& Shape.shift.maskWith false = pattern ∧
      rdOf (packShift pattern rd rs1 shamt) = rd ∧
      rs1Of (packShift pattern rd rs1 shamt) = rs1 ∧
      shamtOfK 5 (packShift pattern rd rs1 shamt) = shamt := by
  simp only [Shape.fieldsWith, Bool.false_eq_true, ite_false] at free
  simp (disch := first | omega | decide) only [packShift, Shape.maskWith, Shape.fieldsWith,
    Bool.false_eq_true, ite_false, rdOf, rs1Of, shamtOfK, BitVec.and_or_distrib_right, and_not free,
    BitVec.extractLsb'_or, place_not, ext_place, ext_disj, ext_pat free, BitVec.or_zero,
    BitVec.zero_or, and_self]

/-- Shape S keeps `pattern` under its mask and reads back `rs1`, `rs2` and `imm`. -/
public theorem packS_reads (shamt6 : Bool) (pattern : BitVec 32) (rs1 rs2 : BitVec 5)
    (imm : BitVec 12) (free : pattern &&& Shape.s.fieldsWith shamt6 = 0) :
    packS pattern rs1 rs2 imm &&& Shape.s.maskWith shamt6 = pattern ∧
      rs1Of (packS pattern rs1 rs2 imm) = rs1 ∧
      rs2Of (packS pattern rs1 rs2 imm) = rs2 ∧ sImmOf (packS pattern rs1 rs2 imm) = imm := by
  cases shamt6 <;>
    (dsimp only [Shape.fieldsWith] at free
     simp (disch := first | omega | decide) only [packS, Shape.maskWith, Shape.fieldsWith,
      rs1Of, rs2Of, sImmOf, BitVec.and_or_distrib_right, and_not free, BitVec.extractLsb'_or,
      place_not, ext_place, ext_disj, ext_pat free, BitVec.or_zero, BitVec.zero_or, ext_merge,
      BitVec.extractLsb'_eq_self, and_self])

/-- Shape B keeps `pattern` under its mask and reads back `rs1`, `rs2` and `imm`. -/
public theorem packB_reads (shamt6 : Bool) (pattern : BitVec 32) (rs1 rs2 : BitVec 5)
    (imm : BitVec 12) (free : pattern &&& Shape.b.fieldsWith shamt6 = 0) :
    packB pattern rs1 rs2 imm &&& Shape.b.maskWith shamt6 = pattern ∧
      rs1Of (packB pattern rs1 rs2 imm) = rs1 ∧
      rs2Of (packB pattern rs1 rs2 imm) = rs2 ∧ bImmOf (packB pattern rs1 rs2 imm) = imm := by
  cases shamt6 <;>
    (dsimp only [Shape.fieldsWith] at free
     simp (disch := first | omega | decide) only [packB, Shape.maskWith, Shape.fieldsWith,
      rs1Of, rs2Of, bImmOf, BitVec.and_or_distrib_right, and_not free, BitVec.extractLsb'_or,
      place_not, ext_place, ext_disj, ext_pat free, BitVec.or_zero, BitVec.zero_or, ext_merge,
      BitVec.extractLsb'_eq_self, and_self])

/-- Shape U keeps `pattern` under its mask and reads back `rd` and `imm`. -/
public theorem packU_reads (shamt6 : Bool) (pattern : BitVec 32) (rd : BitVec 5) (imm : BitVec 20)
    (free : pattern &&& Shape.u.fieldsWith shamt6 = 0) :
    packU pattern rd imm &&& Shape.u.maskWith shamt6 = pattern ∧
      rdOf (packU pattern rd imm) = rd ∧ uImmOf (packU pattern rd imm) = imm := by
  cases shamt6 <;>
    (dsimp only [Shape.fieldsWith] at free
     simp (disch := first | omega | decide) only [packU, Shape.maskWith, Shape.fieldsWith,
      rdOf, uImmOf, BitVec.and_or_distrib_right, and_not free, BitVec.extractLsb'_or,
      place_not, ext_place, ext_disj, ext_pat free, BitVec.or_zero, BitVec.zero_or, and_self])

/-- Shape J keeps `pattern` under its mask and reads back `rd` and `imm`. -/
public theorem packJ_reads (shamt6 : Bool) (pattern : BitVec 32) (rd : BitVec 5) (imm : BitVec 20)
    (free : pattern &&& Shape.j.fieldsWith shamt6 = 0) :
    packJ pattern rd imm &&& Shape.j.maskWith shamt6 = pattern ∧
      rdOf (packJ pattern rd imm) = rd ∧ jImmOf (packJ pattern rd imm) = imm := by
  cases shamt6 <;>
    (dsimp only [Shape.fieldsWith] at free
     simp (disch := first | omega | decide) only [packJ, Shape.maskWith, Shape.fieldsWith,
      rdOf, jImmOf, BitVec.and_or_distrib_right, and_not free, BitVec.extractLsb'_or,
      place_not, ext_place, ext_disj, ext_pat free, BitVec.or_zero, BitVec.zero_or, ext_merge,
      BitVec.extractLsb'_eq_self, and_self])

/-- A register reads back from its field. -/
public theorem Reg.ofBits_bits (reg : Reg) : Reg.ofBits reg.bits = reg := by
  cases reg <;> rfl

/-! ## Generic round trip -/

private theorem decodeWordWith_of_matches {W : Type} {shamt6 : Bool} {shamtBits : Nat}
    {widths : List W} {loadPat storePat : W → BitVec 32}
    (apart : (Form.tableOf shamt6 widths loadPat storePat).forms.Pairwise
      (Form.tableOf shamt6 widths loadPat storePat).Apart)
    {word : BitVec 32} (form : Form W) (memForm : form ∈ Form.allOf widths)
    {shape : Shape} (hs : form.shape = shape)
    (holds : word &&& shape.maskWith shamt6 = form.patternWith loadPat storePat) :
    decodeWordWith shamtBits (Form.tableOf shamt6 widths loadPat storePat) word =
      some (form.readWith shamtBits word) := by
  subst hs
  simp [decodeWordWith,
    (Form.tableOf shamt6 widths loadPat storePat).find?_eq apart memForm holds]

/-- Generic round-trip theorem for RISC-V instruction encoding and decoding. -/
public theorem decode_encode_with {W : Type} (shamt6 : Bool) (widths : List W)
    (loadPat storePat : W → BitVec 32)
    (apart : (Form.tableOf shamt6 widths loadPat storePat).forms.Pairwise
      (Form.tableOf shamt6 widths loadPat storePat).Apart)
    (hloadMem : ∀ w, Form.load w ∈ Form.allOf widths)
    (hstoreMem : ∀ w, Form.store w ∈ Form.allOf widths)
    (hfree : ∀ form : Form W,
      form.patternWith loadPat storePat &&& form.shape.fieldsWith shamt6 = 0)
    {instr : MachInstr W} {word : BitVec 32}
    (h : encodeWith shamt6 loadPat storePat instr = some word) :
    decodeWordWith (if shamt6 then 6 else 5)
      (Form.tableOf shamt6 widths loadPat storePat) word = some instr := by
  have hread : ∀ f : Form W, f ∈ Form.allOf widths := by
    intro f
    cases f with
    | load w => exact hloadMem w
    | store w => exact hstoreMem w
    | reg op => cases op <;> simp [Form.allOf]
    | imm op => cases op <;> simp [Form.allOf]
    | branch c => cases c <;> simp [Form.allOf]
    | slli | lui | jal | ret | ecall => simp [Form.allOf]
  cases instr with
  | plain instr =>
    cases instr <;>
      simp only [encodeWith, encodeInstrWith, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq, reduceCtorEq] at h
    case reg op dst lhs rhs =>
      subst h
      have p := packR_reads shamt6 ((Form.reg op).patternWith loadPat storePat)
        dst.bits lhs.bits rhs.bits (hfree (.reg op))
      simp [decodeWordWith_of_matches apart (.reg op) (hread (.reg op)) rfl p.1,
        Form.readWith, Reg.ofBits_bits, p.2]
    case imm op dst src _ =>
      rcases h with ⟨i, hi, rfl⟩
      have p := packI_reads shamt6 ((Form.imm op).patternWith loadPat storePat)
        dst.bits src.bits i (hfree (.imm op))
      simp [decodeWordWith_of_matches apart (.imm op) (hread (.imm op)) rfl p.1,
        Form.readWith, Reg.ofBits_bits, p.2, simmField_toInt hi]
    case slli dst src _ =>
      cases shamt6
      · rcases h with ⟨i, hi, rfl⟩
        have p := packShift5_reads ((Form.slli (W := W)).patternWith loadPat storePat)
          dst.bits src.bits i (hfree .slli)
        have hd := decodeWordWith_of_matches (shamtBits := 5) apart .slli (hread .slli) rfl p.1
        change decodeWordWith 5 _ _ = _
        simp [hd, Form.readWith, Reg.ofBits_bits, p.2, immField_toNat hi]
      · rcases h with ⟨i, hi, rfl⟩
        have p := packShift6_reads ((Form.slli (W := W)).patternWith loadPat storePat)
          dst.bits src.bits i (hfree .slli)
        have hd := decodeWordWith_of_matches (shamtBits := 6) apart .slli (hread .slli) rfl p.1
        change decodeWordWith 6 _ _ = _
        simp [hd, Form.readWith, Reg.ofBits_bits, p.2, immField_toNat hi]
    case lui dst _ =>
      rcases h with ⟨i, hi, rfl⟩
      have p := packU_reads shamt6 ((Form.lui (W := W)).patternWith loadPat storePat)
        dst.bits i (hfree .lui)
      simp [decodeWordWith_of_matches apart .lui (hread .lui) rfl p.1,
        Form.readWith, Reg.ofBits_bits, p.2, simmField_toInt hi]
    case load width dst base _ =>
      rcases h with ⟨i, hi, rfl⟩
      have p := packI_reads shamt6 ((Form.load width).patternWith loadPat storePat)
        dst.bits base.bits i (hfree (.load width))
      simp [decodeWordWith_of_matches apart (.load width) (hread (.load width)) rfl p.1,
        Form.readWith, Reg.ofBits_bits, p.2, simmField_toInt hi]
    case store width src base _ =>
      rcases h with ⟨i, hi, rfl⟩
      have p := packS_reads shamt6 ((Form.store width).patternWith loadPat storePat)
        base.bits src.bits i (hfree (.store width))
      simp [decodeWordWith_of_matches apart (.store width) (hread (.store width)) rfl p.1,
        Form.readWith, Reg.ofBits_bits, p.2, simmField_toInt hi]
    case ret =>
      subst h
      have hf := hfree .ret
      have hmask : ((Form.ret (W := W)).patternWith loadPat storePat) &&&
          Shape.fixed.maskWith shamt6 = (Form.ret (W := W)).patternWith loadPat storePat :=
        and_not hf
      simp [decodeWordWith_of_matches apart .ret (hread .ret) rfl hmask, Form.readWith]
    case ecall =>
      subst h
      have hf := hfree .ecall
      have hmask : ((Form.ecall (W := W)).patternWith loadPat storePat) &&&
          Shape.fixed.maskWith shamt6 = (Form.ecall (W := W)).patternWith loadPat storePat :=
        and_not hf
      simp [decodeWordWith_of_matches apart .ecall (hread .ecall) rfl hmask, Form.readWith]
  | jalRel rd offset =>
    simp only [encodeWith, Option.map_eq_some_iff] at h
    rcases h with ⟨i, hi, rfl⟩
    have p := packJ_reads shamt6 ((Form.jal (W := W)).patternWith loadPat storePat)
      rd.bits i (hfree .jal)
    simp [decodeWordWith_of_matches apart .jal (hread .jal) rfl p.1,
      Form.readWith, Reg.ofBits_bits, p.2, scaledField_toInt hi]
  | branchRel cond lhs rhs offset =>
    simp only [encodeWith, Option.map_eq_some_iff] at h
    rcases h with ⟨i, hi, rfl⟩
    have p := packB_reads shamt6 ((Form.branch cond).patternWith loadPat storePat)
      lhs.bits rhs.bits i (hfree (.branch cond))
    simp [decodeWordWith_of_matches apart (.branch cond) (hread (.branch cond)) rfl p.1,
      Form.readWith, Reg.ofBits_bits, p.2, scaledField_toInt hi]

/-- Generic byte-level round-trip theorem. -/
public theorem decode_encodeBytes_with {W : Type} (shamt6 : Bool) (widths : List W)
    (loadPat storePat : W → BitVec 32)
    (apart : (Form.tableOf shamt6 widths loadPat storePat).forms.Pairwise
      (Form.tableOf shamt6 widths loadPat storePat).Apart)
    (hloadMem : ∀ w, Form.load w ∈ Form.allOf widths)
    (hstoreMem : ∀ w, Form.store w ∈ Form.allOf widths)
    (hfree : ∀ form : Form W,
      form.patternWith loadPat storePat &&& form.shape.fieldsWith shamt6 = 0)
    {instr : MachInstr W} {bytes : List UInt8}
    (h : encodeBytesWith shamt6 loadPat storePat instr = some bytes) (rest : List UInt8) :
    decodeWith (if shamt6 then 6 else 5)
      (Form.tableOf shamt6 widths loadPat storePat) (bytes ++ rest) = some instr := by
  simp only [encodeBytesWith, Option.map_eq_some_iff] at h
  obtain ⟨w, hw, rfl⟩ := h
  simp only [decodeWith, readWord_wordBytes, Option.bind_some]
  exact decode_encode_with shamt6 widths loadPat storePat apart hloadMem hstoreMem hfree hw

end Millipede.RV

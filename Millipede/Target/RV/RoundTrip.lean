module

public import Millipede.Target.RV.Decode

/-!
# Shared round-trip lemmas for RISC-V encoding and decoding

This module proves that decoding a RISC-V instruction word or byte sequence recovers the encoded
machine instruction, parameterized by `CodecSpec` for RV32 and RV64.

## Theorem map

- `packR_reads`, `packI_reads`, `packShift_reads`, `packS_reads`, `packB_reads`, `packU_reads`,
  and `packJ_reads` show that each instruction shape preserves its fixed opcode pattern and reads
  back its encoded bit-fields.
- `decode_encode_plain` and `decode_encode_with` invert `encodeWith` on every instruction form.
- `decode_encodeBytes_with` lifts `decode_encode_with` to byte sequences and feeds RV32 and RV64
  round-trip theorems.
-/

namespace Millipede.RV

open Millipede.Backend (immField_toNat simmField_toInt scaledField_toInt readWord_wordBytes)

/-! ## Bit-field extraction -/

/-- Masking `x` with the complement of a disjoint mask `y` leaves `x` unchanged. -/
private theorem and_not {x y : BitVec 32} (h : x &&& y = 0) : x &&& ~~~y = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hbit := congrArg (·.getLsbD i) h
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and] at hbit ⊢
  cases hx : x.getLsbD i <;> simp_all

/-- Any bit-field placed inside `fields` has zero overlap with the complement of `fields`. -/
private theorem place_not {w : Nat} (f : BitVec w) {pos : Nat} {fields : BitVec 32}
    (hm : place (BitVec.allOnes w) pos &&& ~~~fields = 0) : place f pos &&& ~~~fields = 0#32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h := congrArg (·.getLsbD i) hm
  have hlt : i - pos < 32 := by omega
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, place, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth, hi, hlt, decide_true, Bool.true_and] at h ⊢
  by_cases hw : i - pos < w
  · simp_all
  · simp [BitVec.getLsbD_of_ge f (i - pos) (by omega)]

/-- Extracting a bit-field that lies inside `fields` from a pattern disjoint from `fields` yields
zero. -/
private theorem ext_pat {pat fields : BitVec 32} (free : pat &&& fields = 0) {pos len : Nat}
    (hlen : pos + len ≤ 32) (hm : place (BitVec.allOnes len) pos &&& ~~~fields = 0) :
    pat.extractLsb' pos len = 0#len := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h1 := congrArg (·.getLsbD (pos + i)) hm
  have h2 := congrArg (·.getLsbD (pos + i)) free
  have hi32 : i < 32 := by omega
  have hlt : pos + i < 32 := by omega
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_allOnes, place, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, hi, hi32, hlt,
    decide_true, Bool.true_and, show ¬pos + i < pos by omega,
    show pos + i - pos = i by omega] at h1 h2 ⊢
  simp_all

/-- Extracting `w` bits at `pos` from a field placed at `pos` returns the field unchanged. -/
private theorem ext_place {w : Nat} (f : BitVec w) {pos : Nat} (hw : pos + w ≤ 32) :
    (place f pos).extractLsb' pos w = f := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [place, show pos + i < 32 by omega, show ¬pos + i < pos by omega, hi]

/-- Extracting a bit slice disjoint from a placed field yields zero. -/
private theorem ext_disj {w : Nat} (f : BitVec w) {p1 p2 len : Nat}
    (h : p1 + w ≤ p2 ∨ p2 + len ≤ p1) : (place f p1).extractLsb' p2 len = 0#len := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
  by_cases h1 : p2 + i < 32
  · by_cases h2 : p2 + i < p1
    · simp [place, h2]
    · simp [place, h1, h2, BitVec.getLsbD_of_ge f (p2 + i - p1) (by omega)]
  · simp [BitVec.getLsbD_of_ge (place f p1) (p2 + i) (by omega)]

/-- Concatenating two adjacent extracted slices equals extracting the combined slice. -/
private theorem ext_merge {n s1 l1 s2 l2 : Nat} (x : BitVec n) (hs : s1 = s2 + l2) :
    x.extractLsb' s1 l1 ++ x.extractLsb' s2 l2 = x.extractLsb' s2 (l1 + l2) := by
  subst hs
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
  split <;>
    simp [*, show ¬i < l2 → i - l2 < l1 by omega,
      show ¬i < l2 → s2 + l2 + (i - l2) = s2 + i by omega]

/-! ## Shape lemmas -/

/-- Shape R keeps `pattern` under its mask and reads back `rd`, `rs1`, and `rs2`. -/
private theorem packR_reads (shamt6 : Bool) {pattern : BitVec 32} (rd rs1 rs2 : BitVec 5)
    (free : pattern &&& Shape.r.fieldsWith shamt6 = 0) :
    packR pattern rd rs1 rs2 &&& Shape.r.maskWith shamt6 = pattern ∧
      rdOf (packR pattern rd rs1 rs2) = rd ∧
      rs1Of (packR pattern rd rs1 rs2) = rs1 ∧ rs2Of (packR pattern rd rs1 rs2) = rs2 := by
  cases shamt6 <;>
    ( dsimp only [Shape.fieldsWith] at free
      simp (disch :=
        first
        | omega
        | decide) only [packR,
        Shape.maskWith, Shape.fieldsWith, rdOf, rs1Of, rs2Of, BitVec.and_or_distrib_right,
        and_not free, BitVec.extractLsb'_or, place_not, ext_place, ext_disj, ext_pat free,
        BitVec.or_zero, BitVec.zero_or, and_self])

/-- Shape I keeps `pattern` under its mask and reads back `rd`, `rs1`, and `imm`. -/
private theorem packI_reads (shamt6 : Bool) {pattern : BitVec 32} (rd rs1 : BitVec 5)
    (imm : BitVec 12) (free : pattern &&& Shape.i.fieldsWith shamt6 = 0) :
    packI pattern rd rs1 imm &&& Shape.i.maskWith shamt6 = pattern ∧
      rdOf (packI pattern rd rs1 imm) = rd ∧
      rs1Of (packI pattern rd rs1 imm) = rs1 ∧ iImmOf (packI pattern rd rs1 imm) = imm := by
  cases shamt6 <;>
    ( dsimp only [Shape.fieldsWith] at free
      simp (disch :=
        first
        | omega
        | decide) only [packI,
        Shape.maskWith, Shape.fieldsWith, rdOf, rs1Of, iImmOf, BitVec.and_or_distrib_right,
        and_not free, BitVec.extractLsb'_or, place_not, ext_place, ext_disj, ext_pat free,
        BitVec.or_zero, BitVec.zero_or, and_self])

/-- Shift shape keeps `pattern` under its mask and reads back `rd`, `rs1`, and `shamt`. -/
private theorem packShift_reads (shamt6 : Bool) {pattern : BitVec 32} (rd rs1 : BitVec 5)
    (shamt : BitVec (if shamt6 then 6 else 5))
    (free : pattern &&& Shape.shift.fieldsWith shamt6 = 0) :
    packShift pattern rd rs1 shamt &&& Shape.shift.maskWith shamt6 = pattern ∧
      rdOf (packShift pattern rd rs1 shamt) = rd ∧
      rs1Of (packShift pattern rd rs1 shamt) = rs1 ∧
      shamtOfK (if shamt6 then 6 else 5) (packShift pattern rd rs1 shamt) = shamt := by
  cases shamt6 <;>
    ( simp only [Shape.fieldsWith, ite_true, ite_false, Bool.false_eq_true] at free
      simp (disch :=
        first
        | omega
        | decide) only [packShift,
        Shape.maskWith, Shape.fieldsWith, ite_true, ite_false, Bool.false_eq_true, rdOf, rs1Of,
        shamtOfK, BitVec.and_or_distrib_right, and_not free, BitVec.extractLsb'_or, place_not,
        ext_place, ext_disj, ext_pat free, BitVec.or_zero, BitVec.zero_or, and_self])

/-- Shape S keeps `pattern` under its mask and reads back `rs1`, `rs2`, and `imm`. -/
private theorem packS_reads (shamt6 : Bool) {pattern : BitVec 32} (rs1 rs2 : BitVec 5)
    (imm : BitVec 12) (free : pattern &&& Shape.s.fieldsWith shamt6 = 0) :
    packS pattern rs1 rs2 imm &&& Shape.s.maskWith shamt6 = pattern ∧
      rs1Of (packS pattern rs1 rs2 imm) = rs1 ∧
      rs2Of (packS pattern rs1 rs2 imm) = rs2 ∧ sImmOf (packS pattern rs1 rs2 imm) = imm := by
  cases shamt6 <;>
    ( dsimp only [Shape.fieldsWith] at free
      simp (disch :=
        first
        | omega
        | decide) only [packS,
        Shape.maskWith, Shape.fieldsWith, rs1Of, rs2Of, sImmOf, BitVec.and_or_distrib_right,
        and_not free, BitVec.extractLsb'_or, place_not, ext_place, ext_disj, ext_pat free,
        BitVec.or_zero, BitVec.zero_or, ext_merge, BitVec.extractLsb'_eq_self, and_self])

/-- Shape B keeps `pattern` under its mask and reads back `rs1`, `rs2`, and `imm`. -/
private theorem packB_reads (shamt6 : Bool) {pattern : BitVec 32} (rs1 rs2 : BitVec 5)
    (imm : BitVec 12) (free : pattern &&& Shape.b.fieldsWith shamt6 = 0) :
    packB pattern rs1 rs2 imm &&& Shape.b.maskWith shamt6 = pattern ∧
      rs1Of (packB pattern rs1 rs2 imm) = rs1 ∧
      rs2Of (packB pattern rs1 rs2 imm) = rs2 ∧ bImmOf (packB pattern rs1 rs2 imm) = imm := by
  cases shamt6 <;>
    ( dsimp only [Shape.fieldsWith] at free
      simp (disch :=
        first
        | omega
        | decide) only [packB,
        Shape.maskWith, Shape.fieldsWith, rs1Of, rs2Of, bImmOf, BitVec.and_or_distrib_right,
        and_not free, BitVec.extractLsb'_or, place_not, ext_place, ext_disj, ext_pat free,
        BitVec.or_zero, BitVec.zero_or, ext_merge, BitVec.extractLsb'_eq_self, and_self])

/-- Shape U keeps `pattern` under its mask and reads back `rd` and `imm`. -/
private theorem packU_reads (shamt6 : Bool) {pattern : BitVec 32} (rd : BitVec 5) (imm : BitVec 20)
    (free : pattern &&& Shape.u.fieldsWith shamt6 = 0) :
    packU pattern rd imm &&& Shape.u.maskWith shamt6 = pattern ∧
      rdOf (packU pattern rd imm) = rd ∧ uImmOf (packU pattern rd imm) = imm := by
  cases shamt6 <;>
    ( dsimp only [Shape.fieldsWith] at free
      simp (disch :=
        first
        | omega
        | decide) only [packU,
        Shape.maskWith, Shape.fieldsWith, rdOf, uImmOf, BitVec.and_or_distrib_right, and_not free,
        BitVec.extractLsb'_or, place_not, ext_place, ext_disj, ext_pat free, BitVec.or_zero,
        BitVec.zero_or, and_self])

/-- Shape J keeps `pattern` under its mask and reads back `rd` and `imm`. -/
private theorem packJ_reads (shamt6 : Bool) {pattern : BitVec 32} (rd : BitVec 5) (imm : BitVec 20)
    (free : pattern &&& Shape.j.fieldsWith shamt6 = 0) :
    packJ pattern rd imm &&& Shape.j.maskWith shamt6 = pattern ∧
      rdOf (packJ pattern rd imm) = rd ∧ jImmOf (packJ pattern rd imm) = imm := by
  cases shamt6 <;>
    ( dsimp only [Shape.fieldsWith] at free
      simp (disch :=
        first
        | omega
        | decide) only [packJ,
        Shape.maskWith, Shape.fieldsWith, rdOf, jImmOf, BitVec.and_or_distrib_right, and_not free,
        BitVec.extractLsb'_or, place_not, ext_place, ext_disj, ext_pat free, BitVec.or_zero,
        BitVec.zero_or, ext_merge, BitVec.extractLsb'_eq_self, and_self])

/-- A register reads back from its five-bit field. -/
public theorem Reg.ofBits_bits (reg : Reg) : Reg.ofBits reg.bits = reg := by cases reg <;> rfl

/-! ## Generic round trip -/

/-- Codec parameters for one RISC-V word width, specifying the memory-width type, shift-amount
width, supported memory widths, and fixed opcode patterns for loads and stores. This is data. -/
public structure CodecSpec where
  /-- memory-width type supported by the ISA variant -/
  W : Type
  /-- whether shift amounts use six bits instead of five -/
  shamt6 : Bool
  /-- all supported memory access widths -/
  widths : List W
  /-- fixed opcode pattern for each load width -/
  loadPat : W → BitVec 32
  /-- fixed opcode pattern for each store width -/
  storePat : W → BitVec 32

/-- The shift-amount bit width determined by `spec`. -/
@[expose]
public def CodecSpec.shamtBits (spec : CodecSpec) : Nat :=
  if spec.shamt6 then 6 else 5

/-- The decode table built from `spec`. -/
@[expose]
public def CodecSpec.table (spec : CodecSpec) : Backend.FormTable (Form spec.W) :=
  Form.tableOf spec.shamt6 spec.widths spec.loadPat spec.storePat

/-- Proof obligations ensuring that a RISC-V `CodecSpec` decodes every encoded form unambiguously.
This is proof-only evidence. -/
public structure CodecSpec.Valid (spec : CodecSpec) : Prop where
  /-- distinct forms in the decode table have disjoint masked patterns -/
  apart : spec.table.forms.Pairwise spec.table.Apart
  /-- every load width appears in the form table -/
  loadMem : ∀ w, Form.load w ∈ Form.allOf spec.widths
  /-- every store width appears in the form table -/
  storeMem : ∀ w, Form.store w ∈ Form.allOf spec.widths
  /-- every form pattern is disjoint from its shape's variable bit-fields -/
  free :
    ∀ form : Form spec.W,
      form.patternWith spec.loadPat spec.storePat &&& form.shape.fieldsWith spec.shamt6 = 0

/-- Every instruction form belongs to `Form.allOf spec.widths` when `spec` is valid. -/
private theorem CodecSpec.Valid.allMem {spec : CodecSpec} (valid : spec.Valid)
    (form : Form spec.W) : form ∈ Form.allOf spec.widths := by
  cases form with
  | load w => exact valid.loadMem w
  | store w => exact valid.storeMem w
  | reg op => cases op <;> simp [Form.allOf]
  | imm op => cases op <;> simp [Form.allOf]
  | branch c => cases c <;> simp [Form.allOf]
  | slli
  | lui
  | jal
  | ret
  | ecall => simp [Form.allOf]

/-- A word whose masked bits match `form` decodes via `form.readWith`. -/
private theorem decodeWordWith_of_matches {spec : CodecSpec} (valid : spec.Valid) {word : BitVec 32}
    (form : Form spec.W)
    (holds :
      word &&& form.shape.maskWith spec.shamt6 = form.patternWith spec.loadPat spec.storePat) :
    decodeWordWith spec.shamtBits spec.table word = some (form.readWith spec.shamtBits word) := by
  simp [decodeWordWith, CodecSpec.table,
    (Form.tableOf spec.shamt6 spec.widths spec.loadPat spec.storePat).find?_eq valid.apart
        (valid.allMem form) holds]

/-- Decoding the word encoded for a plain instruction returns that plain instruction. -/
private theorem decode_encode_plain (spec : CodecSpec) (valid : spec.Valid) {instr : Instr spec.W}
    {word : BitVec 32}
    (h : encodeInstrWith spec.shamt6 spec.loadPat spec.storePat instr = some word) :
    decodeWordWith spec.shamtBits spec.table word = some (.plain instr) := by
  cases instr <;>
    simp only [encodeInstrWith, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, reduceCtorEq] at h
  case reg op dst lhs rhs =>
    subst h
    have p := packR_reads spec.shamt6 dst.bits lhs.bits rhs.bits (valid.free (.reg op))
    simp [decodeWordWith_of_matches valid (.reg op) p.1, Form.readWith, Reg.ofBits_bits, p.2]
  case imm op dst src _ =>
    rcases h with ⟨imm, himm, rfl⟩
    have p := packI_reads spec.shamt6 dst.bits src.bits imm (valid.free (.imm op))
    simp [decodeWordWith_of_matches valid (.imm op) p.1, Form.readWith, Reg.ofBits_bits, p.2,
      simmField_toInt himm]
  case slli dst src _ =>
    rcases h with ⟨imm, himm, rfl⟩
    have p := packShift_reads spec.shamt6 dst.bits src.bits imm (valid.free .slli)
    rw [decodeWordWith_of_matches valid .slli p.1]
    simp [Form.readWith, CodecSpec.shamtBits, Reg.ofBits_bits, p.2, immField_toNat himm]
  case lui dst _ =>
    rcases h with ⟨imm, himm, rfl⟩
    have p := packU_reads spec.shamt6 dst.bits imm (valid.free .lui)
    simp [decodeWordWith_of_matches valid .lui p.1, Form.readWith, Reg.ofBits_bits, p.2,
      simmField_toInt himm]
  case load width dst base _ =>
    rcases h with ⟨imm, himm, rfl⟩
    have p := packI_reads spec.shamt6 dst.bits base.bits imm (valid.free (.load width))
    simp [decodeWordWith_of_matches valid (.load width) p.1, Form.readWith, Reg.ofBits_bits, p.2,
      simmField_toInt himm]
  case store width src base _ =>
    rcases h with ⟨imm, himm, rfl⟩
    have p := packS_reads spec.shamt6 base.bits src.bits imm (valid.free (.store width))
    simp [decodeWordWith_of_matches valid (.store width) p.1, Form.readWith, Reg.ofBits_bits, p.2,
      simmField_toInt himm]
  case ret =>
    subst h
    have hmask :
      ((Form.ret (W := spec.W)).patternWith spec.loadPat spec.storePat) &&&
          Shape.fixed.maskWith spec.shamt6 =
        (Form.ret (W := spec.W)).patternWith spec.loadPat spec.storePat :=
      and_not (valid.free .ret)
    simp [decodeWordWith_of_matches valid .ret hmask, Form.readWith]
  case ecall =>
    subst h
    have hmask :
      ((Form.ecall (W := spec.W)).patternWith spec.loadPat spec.storePat) &&&
          Shape.fixed.maskWith spec.shamt6 =
        (Form.ecall (W := spec.W)).patternWith spec.loadPat spec.storePat :=
      and_not (valid.free .ecall)
    simp [decodeWordWith_of_matches valid .ecall hmask, Form.readWith]

/-- Decoding an encoded RISC-V machine instruction word recovers the instruction. -/
public theorem decode_encode_with (spec : CodecSpec) (valid : spec.Valid) {instr : MachInstr spec.W}
    {word : BitVec 32} (h : encodeWith spec.shamt6 spec.loadPat spec.storePat instr = some word) :
    decodeWordWith spec.shamtBits spec.table word = some instr := by
  cases instr with
  | plain instr => exact decode_encode_plain spec valid h
  | jalRel rd offset =>
    simp only [encodeWith, Option.map_eq_some_iff] at h
    rcases h with ⟨imm, himm, rfl⟩
    have p := packJ_reads spec.shamt6 rd.bits imm (valid.free .jal)
    simp [decodeWordWith_of_matches valid .jal p.1, Form.readWith, Reg.ofBits_bits, p.2,
      scaledField_toInt himm]
  | branchRel cond lhs rhs
    offset =>
    simp only [encodeWith, Option.map_eq_some_iff] at h
    rcases h with ⟨imm, himm, rfl⟩
    have p := packB_reads spec.shamt6 lhs.bits rhs.bits imm (valid.free (.branch cond))
    simp [decodeWordWith_of_matches valid (.branch cond) p.1, Form.readWith, Reg.ofBits_bits, p.2,
      scaledField_toInt himm]

/-- Decoding the four encoded bytes of a RISC-V instruction followed by any trailing bytes recovers
the instruction. -/
public theorem decode_encodeBytes_with (spec : CodecSpec) (valid : spec.Valid)
    {instr : MachInstr spec.W} {bytes : List UInt8}
    (h : encodeBytesWith spec.shamt6 spec.loadPat spec.storePat instr = some bytes)
    (rest : List UInt8) : decodeWith spec.shamtBits spec.table (bytes ++ rest) = some instr := by
  simp only [encodeBytesWith, Option.map_eq_some_iff] at h
  obtain ⟨word, hword, rfl⟩ := h
  simp only [decodeWith, readWord_wordBytes, Option.bind_some]
  exact decode_encode_with spec valid hword

end Millipede.RV

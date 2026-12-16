module

public import Millipede.Target.RV64.Decode

/-!
# The decoder inverts the encoder

`decode_encode` says that decoding the word of an encoded machine instruction gives it back, and
`decode_encodeBytes` says the same of its four bytes followed by any others.
`decodeWord_of_matches` finds the form of a word, because no two forms match one word by
`Form.all_apart`, and each shape's lemmas read the fields back by bit-field masking and
extraction.
-/

@[expose] public section

namespace Millipede.RV64

open Millipede.Backend (immField_toNat simmField_toInt scaledField_toInt readWord_wordBytes simmField)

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
    decodeWord word = some (form.read word) := by
  subst hs
  simp [decodeWord, Form.table.find?_eq Form.all_apart
    (by cases form <;> (try rename_i x; cases x) <;> decide) holds]

/-! ## Shapes -/

/-- A 32-bit mask with `len` ones starting at bit `pos`. -/
private def mask32 (pos len : Nat) : BitVec 32 := place (BitVec.allOnes len) pos

/-- Bit `i` of a placed field holds only inside the field's range. -/
private theorem getLsbD_place {w : Nat} (f : BitVec w) (pos i : Nat) (hi : i < 32) :
    (place f pos).getLsbD i = (decide (pos ≤ i ∧ i < pos + w) && f.getLsbD (i - pos)) := by
  simp only [place, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, hi, decide_true,
    Bool.true_and]
  by_cases hp : i < pos <;> by_cases hw : i - pos < w
  · simp [hp, show ¬(pos ≤ i ∧ i < pos + w) by omega]
  · simp [hp, show ¬(pos ≤ i ∧ i < pos + w) by omega]
  · simp [hp, hw, show pos ≤ i ∧ i < pos + w by omega, show i - pos < 32 by omega]
  · simp [hp, show ¬(pos ≤ i ∧ i < pos + w) by omega]
    intro _; exact BitVec.getLsbD_of_ge f (i - pos) (by omega)

/-- A placed field lies inside the mask of its position and width. -/
private theorem place_and_mask32 {w : Nat} (f : BitVec w) (pos : Nat) :
    place f pos &&& mask32 pos w = place f pos := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, mask32, getLsbD_place _ _ _ hi]
  by_cases h : pos ≤ i ∧ i < pos + w
  · simp [h, show i - pos < w by omega]
  · simp [h]

/-- A placed field drops out under the complement of `fields` when its range lies in `fields`. -/
private theorem place_and_not_zero {w : Nat} (f : BitVec w) (pos : Nat) (fields : BitVec 32)
    (hm : mask32 pos w &&& ~~~fields = 0) : place f pos &&& ~~~fields = 0 := by
  rw [← place_and_mask32 f pos, BitVec.and_assoc, hm]; simp

/-- Masking out bits disjoint from `x` leaves `x` unchanged. -/
private theorem and_not_of_and_zero {w : Nat} {x y : BitVec w} (h : x &&& y = 0) :
    x &&& ~~~y = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have := congrArg (·.getLsbD i) h
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and] at this ⊢
  cases hx : x.getLsbD i <;> cases hy : y.getLsbD i <;> simp_all

/-- Extracting a slice distributes over bitwise or. -/
private theorem extractLsb'_or {n : Nat} (start len : Nat) (x y : BitVec n) :
    (x ||| y).extractLsb' start len = x.extractLsb' start len ||| y.extractLsb' start len := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.getLsbD_or, hi]

/-- Extracting a slice where `x` has no bits gives zero. -/
private theorem extractLsb'_eq_zero {x : BitVec 32} {pos len : Nat} (hlen : pos + len ≤ 32)
    (hx : x &&& mask32 pos len = 0) : x.extractLsb' pos len = 0 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have h := congrArg (·.getLsbD (pos + i)) hx
  have hlt : pos + i < 32 := by omega
  simp [BitVec.getLsbD_and, mask32, getLsbD_place _ _ _ hlt, hi,
    show pos ≤ pos + i ∧ pos + i < pos + len by omega] at h ⊢
  exact h

/-- Extracting a field slice from `pattern` gives zero when `pattern` is free on `fields`. -/
private theorem extractLsb'_pattern_zero {pattern fields : BitVec 32}
    (free : pattern &&& fields = 0) {pos len : Nat} (hlen : pos + len ≤ 32)
    (hm : mask32 pos len &&& ~~~fields = 0) : pattern.extractLsb' pos len = 0 := by
  refine extractLsb'_eq_zero hlen ?_
  rw [← and_not_of_and_zero free, BitVec.and_assoc, BitVec.and_comm (~~~fields), hm]; simp

/-- Extracting a placed field at its own position and width recovers it. -/
private theorem extractLsb'_place {w : Nat} (f : BitVec w) (pos : Nat) (hw : pos + w ≤ 32) :
    (place f pos).extractLsb' pos w = f := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hlt : pos + i < 32 := by omega
  simp [getLsbD_place _ _ _ hlt, hi, show pos ≤ pos + i ∧ pos + i < pos + w by omega]

/-- Extracting a slice disjoint from a placed field gives zero. -/
private theorem extractLsb'_place_disjoint {w : Nat} (f : BitVec w) (p1 p2 len : Nat)
    (h : p1 + w ≤ p2 ∨ p2 + len ≤ p1) : (place f p1).extractLsb' p2 len = 0 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
  by_cases hlt : p2 + i < 32
  · rw [getLsbD_place _ _ _ hlt]; simp [show ¬(p1 ≤ p2 + i ∧ p2 + i < p1 + w) by omega]
  · simpa using BitVec.getLsbD_of_ge (place f p1) (p2 + i) (by omega)

/-- Concatenating two adjacent slices merges them into one slice. -/
private theorem extractLsb'_merge {n s1 l1 s2 l2 : Nat} (x : BitVec n) (hs : s1 = s2 + l2) :
    x.extractLsb' s1 l1 ++ x.extractLsb' s2 l2 = x.extractLsb' s2 (l1 + l2) := by
  subst hs
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
  split
  · simp_all
  · simp only [show i - l2 < l1 by omega, decide_true, Bool.true_and]
    congr 1; omega

/-- Extracting all `n` bits from bit zero recovers `x`. -/
private theorem extractLsb'_zero_full {n : Nat} (x : BitVec n) : x.extractLsb' 0 n = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [hi]

private theorem bv_or_zero {w : Nat} (x : BitVec w) : x ||| 0 = x := by simp
private theorem bv_zero_or {w : Nat} (x : BitVec w) : 0 ||| x = x := by simp

/-- Shape R keeps `pattern` under its mask and reads back `rd`, `rs1` and `rs2`. -/
theorem packR_reads (pattern : BitVec 32) (rd rs1 rs2 : BitVec 5)
    (free : pattern &&& Shape.r.fields = 0) :
    packR pattern rd rs1 rs2 &&& Shape.r.mask = pattern ∧ rdOf (packR pattern rd rs1 rs2) = rd ∧
      rs1Of (packR pattern rd rs1 rs2) = rs1 ∧ rs2Of (packR pattern rd rs1 rs2) = rs2 := by
  simp only [packR, Shape.mask, rdOf, rs1Of, rs2Of, BitVec.and_or_distrib_right,
    and_not_of_and_zero free, extractLsb'_or]
  simp (discharger := first | omega | decide) only [place_and_not_zero, extractLsb'_place,
    extractLsb'_place_disjoint, extractLsb'_pattern_zero free, bv_or_zero, bv_zero_or, and_self]

/-- Shape I keeps `pattern` under its mask and reads back `rd`, `rs1` and `imm`. -/
theorem packI_reads (pattern : BitVec 32) (rd rs1 : BitVec 5) (imm : BitVec 12)
    (free : pattern &&& Shape.i.fields = 0) :
    packI pattern rd rs1 imm &&& Shape.i.mask = pattern ∧ rdOf (packI pattern rd rs1 imm) = rd ∧
      rs1Of (packI pattern rd rs1 imm) = rs1 ∧ iImmOf (packI pattern rd rs1 imm) = imm := by
  simp only [packI, Shape.mask, rdOf, rs1Of, iImmOf, BitVec.and_or_distrib_right,
    and_not_of_and_zero free, extractLsb'_or]
  simp (discharger := first | omega | decide) only [place_and_not_zero, extractLsb'_place,
    extractLsb'_place_disjoint, extractLsb'_pattern_zero free, bv_or_zero, bv_zero_or, and_self]

/-- Shift shape keeps `pattern` under its mask and reads back `rd`, `rs1` and `shamt`. -/
theorem packShift_reads (pattern : BitVec 32) (rd rs1 : BitVec 5) (shamt : BitVec 6)
    (free : pattern &&& Shape.shift.fields = 0) :
    packShift pattern rd rs1 shamt &&& Shape.shift.mask = pattern ∧
      rdOf (packShift pattern rd rs1 shamt) = rd ∧ rs1Of (packShift pattern rd rs1 shamt) = rs1 ∧
      shamtOf (packShift pattern rd rs1 shamt) = shamt := by
  simp only [packShift, Shape.mask, rdOf, rs1Of, shamtOf, BitVec.and_or_distrib_right,
    and_not_of_and_zero free, extractLsb'_or]
  simp (discharger := first | omega | decide) only [place_and_not_zero, extractLsb'_place,
    extractLsb'_place_disjoint, extractLsb'_pattern_zero free, bv_or_zero, bv_zero_or, and_self]

/-- Shape S keeps `pattern` under its mask and reads back `rs1`, `rs2` and `imm`. -/
theorem packS_reads (pattern : BitVec 32) (rs1 rs2 : BitVec 5) (imm : BitVec 12)
    (free : pattern &&& Shape.s.fields = 0) :
    packS pattern rs1 rs2 imm &&& Shape.s.mask = pattern ∧ rs1Of (packS pattern rs1 rs2 imm) = rs1 ∧
      rs2Of (packS pattern rs1 rs2 imm) = rs2 ∧ sImmOf (packS pattern rs1 rs2 imm) = imm := by
  simp only [packS, Shape.mask, rs1Of, rs2Of, sImmOf, BitVec.and_or_distrib_right,
    and_not_of_and_zero free, extractLsb'_or]
  simp (discharger := first | omega | decide) only [place_and_not_zero, extractLsb'_place,
    extractLsb'_place_disjoint, extractLsb'_pattern_zero free, bv_or_zero, bv_zero_or,
    extractLsb'_merge, extractLsb'_zero_full, and_self]

/-- Shape B keeps `pattern` under its mask and reads back `rs1`, `rs2` and `imm`. -/
theorem packB_reads (pattern : BitVec 32) (rs1 rs2 : BitVec 5) (imm : BitVec 12)
    (free : pattern &&& Shape.b.fields = 0) :
    packB pattern rs1 rs2 imm &&& Shape.b.mask = pattern ∧ rs1Of (packB pattern rs1 rs2 imm) = rs1 ∧
      rs2Of (packB pattern rs1 rs2 imm) = rs2 ∧ bImmOf (packB pattern rs1 rs2 imm) = imm := by
  simp only [packB, Shape.mask, rs1Of, rs2Of, bImmOf, BitVec.and_or_distrib_right,
    and_not_of_and_zero free, extractLsb'_or]
  simp (discharger := first | omega | decide) only [place_and_not_zero, extractLsb'_place,
    extractLsb'_place_disjoint, extractLsb'_pattern_zero free, bv_or_zero, bv_zero_or,
    extractLsb'_merge, extractLsb'_zero_full, and_self]

/-- Shape U keeps `pattern` under its mask and reads back `rd` and `imm`. -/
theorem packU_reads (pattern : BitVec 32) (rd : BitVec 5) (imm : BitVec 20)
    (free : pattern &&& Shape.u.fields = 0) :
    packU pattern rd imm &&& Shape.u.mask = pattern ∧ rdOf (packU pattern rd imm) = rd ∧
      uImmOf (packU pattern rd imm) = imm := by
  simp only [packU, Shape.mask, rdOf, uImmOf, BitVec.and_or_distrib_right,
    and_not_of_and_zero free, extractLsb'_or]
  simp (discharger := first | omega | decide) only [place_and_not_zero, extractLsb'_place,
    extractLsb'_place_disjoint, extractLsb'_pattern_zero free, bv_or_zero, bv_zero_or, and_self]

/-- Shape J keeps `pattern` under its mask and reads back `rd` and `imm`. -/
theorem packJ_reads (pattern : BitVec 32) (rd : BitVec 5) (imm : BitVec 20)
    (free : pattern &&& Shape.j.fields = 0) :
    packJ pattern rd imm &&& Shape.j.mask = pattern ∧ rdOf (packJ pattern rd imm) = rd ∧
      jImmOf (packJ pattern rd imm) = imm := by
  simp only [packJ, Shape.mask, rdOf, jImmOf, BitVec.and_or_distrib_right,
    and_not_of_and_zero free, extractLsb'_or]
  simp (discharger := first | omega | decide) only [place_and_not_zero, extractLsb'_place,
    extractLsb'_place_disjoint, extractLsb'_pattern_zero free, bv_or_zero, bv_zero_or,
    extractLsb'_merge, extractLsb'_zero_full, and_self]

/-! ## Fields -/

/-- A register reads back from its field. -/
theorem Reg.ofBits_bits (reg : Reg) : Reg.ofBits reg.bits = reg := by cases reg <;> rfl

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
    simp [decodeWord_of_matches (.reg op) rfl holds, Form.read, rd, rs1, rs2,
      Reg.ofBits_bits]
  case imm op dst src imm =>
    obtain ⟨i, hi, rfl⟩ := h
    obtain ⟨holds, rd, rs1, ri⟩ := packI_reads (Form.imm op).pattern dst.bits src.bits i
      (Form.free rfl)
    simp [decodeWord_of_matches (.imm op) rfl holds, Form.read, rd, rs1, ri,
      Reg.ofBits_bits, simmField_toInt hi]
  case slli dst src shamt =>
    obtain ⟨i, hi, rfl⟩ := h
    obtain ⟨holds, rd, rs1, ri⟩ := packShift_reads Form.slli.pattern dst.bits src.bits i
      (Form.free rfl)
    simp [decodeWord_of_matches .slli rfl holds, Form.read, rd, rs1, ri, Reg.ofBits_bits,
      immField_toNat hi]
  case lui dst imm =>
    obtain ⟨i, hi, rfl⟩ := h
    obtain ⟨holds, rd, ri⟩ := packU_reads Form.lui.pattern dst.bits i (Form.free rfl)
    simp [decodeWord_of_matches .lui rfl holds, Form.read, rd, ri, Reg.ofBits_bits, simmField_toInt hi]
  case load width dst base offset =>
    obtain ⟨i, hi, rfl⟩ := h
    obtain ⟨holds, rd, rs1, ri⟩ := packI_reads (Form.load width).pattern dst.bits base.bits i
      (Form.free rfl)
    simp [decodeWord_of_matches (.load width) rfl holds, Form.read, rd, rs1, ri,
      Reg.ofBits_bits, simmField_toInt hi]
  case store width src base offset =>
    obtain ⟨i, hi, rfl⟩ := h
    obtain ⟨holds, rs1, rs2, ri⟩ := packS_reads (Form.store width).pattern base.bits src.bits i
      (Form.free rfl)
    simp [decodeWord_of_matches (.store width) rfl holds, Form.read, rs1, rs2, ri,
      Reg.ofBits_bits, simmField_toInt hi]
  case ret => subst h; exact decodeWord_of_matches .ret rfl (by decide)
  case ecall => subst h; exact decodeWord_of_matches .ecall rfl (by decide)

/-- **The decoder inverts the encoder.** Decoding an encoded instruction's word gives it back. -/
theorem decode_encode {instr : MachInstr} {word : BitVec 32} (h : encode instr = some word) :
    decodeWord word = some instr := by
  cases instr <;> simp only [encode, Option.map_eq_some_iff] at h
  case plain instr => exact decode_encodeInstr h
  case jalRel rd offset =>
    obtain ⟨i, hi, rfl⟩ := h
    obtain ⟨holds, rrd, ri⟩ := packJ_reads Form.jal.pattern rd.bits i (Form.free rfl)
    simp [decodeWord_of_matches .jal rfl holds, Form.read, rrd, ri, Reg.ofBits_bits,
      scaledField_toInt hi]
  case branchRel cond lhs rhs offset =>
    obtain ⟨i, hi, rfl⟩ := h
    obtain ⟨holds, rs1, rs2, ri⟩ := packB_reads (Form.branch cond).pattern lhs.bits rhs.bits i
      (Form.free rfl)
    simp [decodeWord_of_matches (.branch cond) rfl holds, Form.read, rs1, rs2, ri,
      Reg.ofBits_bits, scaledField_toInt hi]

/-- Decoding the bytes of an encoded instruction, followed by any bytes, gives it back. -/
theorem decode_encodeBytes {instr : MachInstr} {bytes : List UInt8}
    (h : encodeBytes instr = some bytes) (rest : List UInt8) :
    decode (bytes ++ rest) = some instr := by
  simp only [encodeBytes, Option.map_eq_some_iff] at h
  obtain ⟨word, encoded, rfl⟩ := h
  simp [decode, readWord_wordBytes, decode_encode encoded]

end Millipede.RV64

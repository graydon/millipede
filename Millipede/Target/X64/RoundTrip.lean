module

public import Millipede.Target.X64.Decode

/-!
# The decoder inverts the encoder

`decode_encode` proves that decoding the bytes of an encoded machine instruction, followed by any
trailing bytes, recovers the instruction and its byte length. The proof reads each instruction's
bytes in decoder order using `readLE_leBytes` and `readSigned_leSigned` for immediates,
`readModRM_reg` and `readModRM_mem` for the ModRM byte and memory operands, and
`readPrefixes_bytes` for instruction prefixes.
-/

namespace Millipede.X64

/-- Every register's high encoding bit is at most 1. -/
private theorem Reg.hi_le (reg : Reg) : reg.hi ≤ 1 := by cases reg <;> decide

/-- Every register's low 3-bit encoding field is below 8. -/
private theorem Reg.lo_lt (reg : Reg) : reg.lo < 8 := by cases reg <;> decide

/-- Reassembling a register's high bit and low 3-bit field recovers the register. -/
@[simp]
private theorem Reg.ofNum_hi_lo (reg : Reg) : Reg.ofNum (8 * reg.hi + reg.lo) = reg := by
  cases reg <;> rfl

/-- Every register's numeric index equals `8 * reg.hi + reg.lo`. -/
private theorem Reg.num_eq (reg : Reg) : reg.num = 8 * reg.hi + reg.lo := by cases reg <;> rfl

/-- Converting a natural number below 256 to `UInt8` and back preserves its value. -/
private theorem toNat_ofNat_of_lt {n : Nat} (h : n < 256) : (UInt8.ofNat n).toNat = n :=
  UInt8.toNat_ofNat_of_lt' h

/-- Reading back the little-endian bytes of a number gives the number modulo the field width. -/
private theorem readLE_leBytes (count value : Nat) (rest : List UInt8) :
    readLE count (leBytes count value ++ rest) = some { value := value % 256 ^ count, rest } := by
  induction count generalizing value with
  | zero => simp [readLE, leBytes, Nat.mod_one]
  | succ count ih =>
    simp [leBytes, readLE, ih, UInt8.toNat_ofNat', Nat.pow_succ, Nat.mul_comm _ 256, Nat.mod_mul]

/-- Reading back the two's complement bytes of an integer that fits one or four bytes gives it. -/
private theorem readSigned_leSigned {count : Nat} (value : Int) (rest : List UInt8)
    (hc : count = 1 ∨ count = 4) (fits : fitsSigned (8 * count) value) :
    readSigned count (leSigned count value ++ rest) = some { value, rest } := by
  rcases hc with rfl | rfl <;> simp_all [fitsSigned, readSigned, leSigned, readLE_leBytes] <;>
    split <;>
    omega

/-- A ModRM byte's fields read back when the mode fits two bits and reg and rm fit three each. -/
private theorem modrm_fields {mode reg rm : Nat} (modeLt : mode < 4) (regLt : reg < 8)
    (rmLt : rm < 8) :
    (modrm mode reg rm).toNat / 64 = mode ∧
      (modrm mode reg rm).toNat / 8 % 8 = reg ∧ (modrm mode reg rm).toNat % 8 = rm := by
  rw [modrm, toNat_ofNat_of_lt (by omega)]
  omega

/-- A ModRM byte in register-direct mode reads back as its fields and register. -/
private theorem readModRM_reg {rex : Rex} {reg : Nat} {rm : Reg} {rest : List UInt8}
    (hreg : reg < 8) (hb : rex.b = rm.hi) :
    readModRM rex (modrm 3 reg rm.lo :: rest) =
      some { value := { reg := 8 * rex.r + reg, ext := reg, operand := .reg rm }, rest } := by
  obtain ⟨hmode, hfield, hrm⟩ := modrm_fields (mode := 3) (by omega) hreg rm.lo_lt
  simp [readModRM, hmode, hfield, hrm, hb]

/-- A memory operand as the encoder writes it after the opcode: the low bits of the reg field,
the operand, the ModRM mode and the displacement bytes. This is data, the pieces of the bytes. -/
private structure MemOperandBytes where
  /-- the low three bits of the ModRM reg field -/
  reg : Nat
  /-- the memory operand -/
  mem : Mem
  /-- the ModRM mode: 0 for no displacement, 1 for one byte, 2 for four -/
  mode : Nat
  /-- the displacement's bytes -/
  dispBytes : List UInt8

/-- The pieces of `operand` are a consistent encoding under the REX bits `rex`, with `rest`
after the displacement: the fields fit, the index can be encoded, REX.B and REX.X hold the high
bits of the base and the index, mode 0 has no displacement and a base other than `rbp` and
`r13`, and otherwise the displacement reads back. This is proof-only evidence. -/
private structure MemOperandBytes.Encodes (rex : Rex) (operand : MemOperandBytes)
    (rest : List UInt8) : Prop where
  /-- the mode is a memory mode -/
  modeLt : operand.mode < 3
  /-- the reg field fits three bits -/
  regLt : operand.reg < 8
  /-- the index is not `rsp` and its scale fits two bits -/
  indexOk : operand.mem.indexOk = true
  /-- REX.B is the high bit of the base -/
  rexB : rex.b = operand.mem.base.hi
  /-- REX.X is the high bit of the index -/
  rexX : rex.x = operand.mem.indexHi
  /-- mode 0 has no displacement bytes, a zero displacement and a base the mode allows -/
  noDisp :
    operand.mode = 0 → operand.mem.base.lo ≠ 5 ∧ operand.mem.disp = 0 ∧ operand.dispBytes = []
  /-- in modes 1 and 2 the displacement reads back from its bytes -/
  disp :
    operand.mode ≠ 0 →
      readSigned (if operand.mode = 1 then 1 else 4) (operand.dispBytes ++ rest) =
        some { value := operand.mem.disp, rest }

/-- Preconditions for decoding the rm field and SIB byte of a memory operand under REX bits
`rex` and ModRM mode `mode`. This is proof-only evidence. -/
private structure SibOk (rex : Rex) (mem : Mem) (mode : Nat) : Prop where
  /-- the index register and scale are valid for SIB encoding -/
  indexOk : mem.indexOk = true
  /-- REX.B holds the high bit of the base register -/
  rexB : rex.b = mem.base.hi
  /-- REX.X holds the high bit of the index register -/
  rexX : rex.x = mem.indexHi
  /-- mode 0 does not use a base register with low bits equal to 5 -/
  modeZero : mode = 0 → mem.base.lo ≠ 5

/-- The rm field and SIB byte of a memory operand read back as its base and index. -/
private theorem readSib_mem {rex : Rex} {mem : Mem} {mode : Nat} {rest : List UInt8}
    (ok : SibOk rex mem mode) :
    readSib rex mode mem.rm (mem.sib ++ rest) = some (mem.base, mem.index, rest) := by
  have indexOk := ok.indexOk
  have hb := ok.rexB
  have hx := ok.rexX
  have hmode := ok.modeZero
  obtain ⟨base, disp, - | ⟨i, sc⟩⟩ := mem
  · have hlo := base.lo_lt
    have hm : ¬(mode = 0 ∧ base.lo = 5) := fun h => hmode h.1 h.2
    simp only [Mem.indexHi] at hx
    by_cases h4 : base.lo = 4
    · have hbase : Reg.ofNum (8 * base.hi + 4) = base := by
        rw [← h4]
        exact base.ofNum_hi_lo
      simp [Mem.rm, Mem.sib, sibBytes, readSib, h4, hb, hx, hbase]
    · simp [Mem.rm, Mem.sib, sibBytes, readSib, h4, hm, hb]
  · have hlo := base.lo_lt
    have hm : ¬(mode = 0 ∧ base.lo = 5) := fun h => hmode h.1 h.2
    simp only [Mem.indexOk, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at indexOk
    simp only [Mem.indexHi] at hx
    have hiLo := i.lo_lt
    have hval := toNat_ofNat_of_lt (by omega : 64 * sc + 8 * i.lo + base.lo < 256)
    have hnot : ¬(i.lo = 4 ∧ i.hi = 0) := by
      rintro ⟨h4, h0⟩
      apply indexOk.1
      rw [← i.ofNum_hi_lo, h4, h0]
      rfl
    simp only [Mem.rm, Option.isSome_some, ↓reduceIte, Mem.sib, List.cons_append, List.nil_append,
      readSib, hval]
    simp [hm, hnot, hb, hx, show (64 * sc + 8 * i.lo + base.lo) % 8 = base.lo by omega,
      show (64 * sc + 8 * i.lo + base.lo) / 8 % 8 = i.lo by omega,
      show (64 * sc + 8 * i.lo + base.lo) / 64 = sc by omega]

/-- A ModRM byte with a memory operand, its SIB byte and its displacement read back as the
operand, when its pieces are a consistent encoding. -/
private theorem readModRM_modeMem (rex : Rex) (operand : MemOperandBytes) (rest : List UInt8)
    (encodes : operand.Encodes rex rest) :
    readModRM rex
        (modrm operand.mode operand.reg operand.mem.rm ::
          (operand.mem.sib ++ operand.dispBytes ++ rest)) =
      some
        {
          value :=
            { reg := 8 * rex.r + operand.reg, ext := operand.reg, operand := .mem operand.mem },
          rest } := by
  have hmode : operand.mode < 3 := encodes.modeLt
  have hreg : operand.reg < 8 := encodes.regLt
  have hrmLt : operand.mem.rm < 8 := by
    unfold Mem.rm
    split <;> simp [operand.mem.base.lo_lt]
  obtain ⟨hm, hf, hr⟩ := modrm_fields (mode := operand.mode) (by omega) hreg hrmLt
  have hsib :=
    readSib_mem (rex := rex) (mem := operand.mem) (mode := operand.mode) (rest :=
      operand.dispBytes ++ rest)
      { indexOk := encodes.indexOk
        rexB := encodes.rexB
        rexX := encodes.rexX
        modeZero := fun h => (encodes.noDisp h).1 }
  rw [List.append_assoc]
  by_cases h0 : operand.mode = 0
  · obtain ⟨-, hd0, hbytes⟩ :
      operand.mem.base.lo ≠ 5 ∧ operand.mem.disp = 0 ∧ operand.dispBytes = [] := encodes.noDisp h0
    simp only [h0, hbytes, List.nil_append] at hsib hm hf hr ⊢
    simp only [readModRM, hm, hf, hr, hsib]
    simp [← hd0]
  · have hdisp :
      readSigned (if operand.mode = 1 then 1 else 4) (operand.dispBytes ++ rest) =
        some { value := operand.mem.disp, rest } :=
      encodes.disp h0
    simp only [readModRM, hm, hf, hr, hsib, show operand.mode ≠ 3 by omega, h0, ↓reduceIte,
      Option.bind_some, hdisp, Option.map_some]

/-- Preconditions ensuring that a REX prefix and 3-bit reg field match a memory operand. This is
proof-only evidence. -/
private structure MemModRMOk (rex : Rex) (reg : Nat) (mem : Mem) : Prop where
  /-- the low reg field fits three bits -/
  regLt : reg < 8
  /-- REX.B holds the high bit of the base register -/
  rexB : rex.b = mem.base.hi
  /-- REX.X holds the high bit of the index register -/
  rexX : rex.x = mem.indexHi

/-- `MemModRMOk` as its three facts so `simp` discharges it as a side condition. -/
@[local simp]
private theorem memModRMOk_iff (rex : Rex) (reg : Nat) (mem : Mem) :
    MemModRMOk rex reg mem ↔ reg < 8 ∧ rex.b = mem.base.hi ∧ rex.x = mem.indexHi :=
  ⟨fun h => ⟨h.regLt, h.rexB, h.rexX⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

/-- The bytes of a memory operand read back as the operand. -/
private theorem readModRM_mem {rex : Rex} {reg : Nat} {mem : Mem} {tail rest : List UInt8}
    (ok : MemModRMOk rex reg mem) (enc : memBytes reg mem = some tail) :
    readModRM rex (tail ++ rest) =
      some { value := { reg := 8 * rex.r + reg, ext := reg, operand := .mem mem }, rest } := by
  unfold memBytes at enc
  repeat' split at enc
  all_goals cases enc
  all_goals
    simp only [Bool.not_eq_true', Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at *
  · simpa using
      readModRM_modeMem rex ⟨reg, mem, 0, []⟩ rest
        ⟨by simp, ok.regLt, by simp [*], ok.rexB, ok.rexX, fun _ => ⟨‹_ ∧ _›.2, ‹_ ∧ _›.1, rfl⟩, by
          simp⟩
  · simpa using
      readModRM_modeMem rex ⟨reg, mem, 1, leSigned 1 mem.disp⟩ rest
        ⟨by simp, ok.regLt, by simp [*], ok.rexB, ok.rexX, by simp, fun _ =>
          readSigned_leSigned _ _ (.inl rfl) ‹_›⟩
  · simpa using
      readModRM_modeMem rex ⟨reg, mem, 2, leSigned 4 mem.disp⟩ rest
        ⟨by simp, ok.regLt, by simp [*], ok.rexB, ok.rexX, by simp, fun _ =>
          readSigned_leSigned _ _ (.inr rfl) ‹_›⟩

/-- The REX bits a prefix encodes, as the decoder reads them. -/
private def Prefix.rex (pre : Prefix) : Rex :=
  { present := pre.force || pre.w + pre.r + pre.x + pre.b != 0, w := pre.w, r := pre.r, x := pre.x,
    b := pre.b }

/-- The decoder decodes the opcode byte `op` after the prefix `pre` as an opcode: the prefix's REX
bits are single bits, `op` is neither a REX prefix nor `0x66`, so the reading of prefixes stops
at it, and the bytes do not start with the `0x31` of `div`. This is proof-only evidence. -/
private structure Prefix.DecodesAt (pre : Prefix) (op : UInt8) : Prop where
  /-- REX.W is one bit -/
  wBit : pre.w ≤ 1
  /-- REX.R is one bit -/
  rBit : pre.r ≤ 1
  /-- REX.X is one bit -/
  xBit : pre.x ≤ 1
  /-- REX.B is one bit -/
  bBit : pre.b ≤ 1
  /-- the opcode byte is not a REX prefix -/
  notRex : op.toNat / 16 ≠ 4
  /-- the opcode byte is not the operand-size prefix -/
  not66 : op.toNat ≠ 0x66
  /-- the first byte is not the `0x31` of `div`: REX.W comes first or the opcode differs -/
  notDiv : op.toNat ≠ 0x31 ∨ pre.w = 1

/-- `Prefix.DecodesAt` as its facts, so that `simp` proves it as a side condition. -/
@[simp]
private theorem Prefix.decodesAt_iff (pre : Prefix) (op : UInt8) :
    pre.DecodesAt op ↔
      pre.w ≤ 1 ∧
        pre.r ≤ 1 ∧
        pre.x ≤ 1 ∧
        pre.b ≤ 1 ∧ op.toNat / 16 ≠ 4 ∧ op.toNat ≠ 0x66 ∧ (op.toNat ≠ 0x31 ∨ pre.w = 1) := by
  constructor
  · intro h
    exact ⟨h.wBit, h.rBit, h.xBit, h.bBit, h.notRex, h.not66, h.notDiv⟩
  · intro h
    constructor <;> simp_all

/-- The prefixes of an instruction read back when reading stops at the opcode's first byte. -/
private theorem readPrefixes_bytes (pre : Prefix) (op : UInt8) (tail : List UInt8)
    (stops : pre.DecodesAt op) :
    readPrefixes (pre.bytes ++ op :: tail) =
      { value := { opsize := pre.opsize, rex := pre.rex }, rest := op :: tail } := by
  have hw := stops.wBit
  have hr := stops.rBit
  have hx := stops.xBit
  have hb := stops.bBit
  have hrex := stops.notRex
  have h66 := stops.not66
  have hf :
    (0x40 + 8 * pre.w + 4 * pre.r + 2 * pre.x + pre.b) % 256 =
        0x40 + 8 * pre.w + 4 * pre.r + 2 * pre.x + pre.b ∧
      (0x40 + 8 * pre.w + 4 * pre.r + 2 * pre.x + pre.b) / 16 = 4 ∧
      (0x40 + 8 * pre.w + 4 * pre.r + 2 * pre.x + pre.b) / 8 % 2 = pre.w ∧
      (0x40 + 8 * pre.w + 4 * pre.r + 2 * pre.x + pre.b) / 4 % 2 = pre.r ∧
      (0x40 + 8 * pre.w + 4 * pre.r + 2 * pre.x + pre.b) / 2 % 2 = pre.x ∧
      (0x40 + 8 * pre.w + 4 * pre.r + 2 * pre.x + pre.b) % 2 = pre.b ∧
      0x40 + 8 * pre.w + 4 * pre.r + 2 * pre.x + pre.b ≠ 0x66 := by
    omega
  by_cases hpresent : (pre.force || pre.w + pre.r + pre.x + pre.b != 0) = true
  · cases hsize : pre.opsize <;>
      simp [Prefix.bytes, Prefix.rex, hsize, hpresent, readPrefixes, readRex, hf]
  · simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Decidable.not_not, Bool.not_eq_true,
      Nat.add_eq_zero_iff] at hpresent
    cases hsize : pre.opsize <;>
      simp [Prefix.bytes, Prefix.rex, hsize, readPrefixes, readRex, hrex, h66, hpresent]

/-- An instruction whose bytes start with prefixes and then an opcode decodes as its opcode with
those prefixes when the decoder decodes that byte as an opcode. -/
private theorem decodeParsed_prefix (pre : Prefix) (op : UInt8) (tail : List UInt8)
    (decodes : pre.DecodesAt op) :
    decodeParsed (pre.bytes ++ op :: tail) =
      decodeOpcode { opsize := pre.opsize, rex := pre.rex } (op :: tail) := by
  have hprefixes := readPrefixes_bytes pre op tail decodes
  have hw := decodes.wBit
  have hr := decodes.rBit
  have hx := decodes.xBit
  have hb := decodes.bBit
  have h31 := decodes.notDiv
  have hfirst (first second : UInt8) (rest : List UInt8)
    (heq : pre.bytes ++ op :: tail = first :: second :: rest) : first.toNat ≠ 0x31 := by
    unfold Prefix.bytes at heq
    have hbyte :=
      toNat_ofNat_of_lt (by omega : 0x40 + 8 * pre.w + 4 * pre.r + 2 * pre.x + pre.b < 256)
    split at heq <;> split at heq <;>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
    any_goals
      rw [← heq.1]
      decide
    · rw [← heq.1, hbyte]
      omega
    · simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Decidable.not_not, Bool.not_eq_true,
        Nat.add_eq_zero_iff] at *
      rw [← heq.1]
      rcases h31 with h | h <;> simp_all
  unfold decodeParsed
  split
  · simp [hfirst _ _ _ ‹_›, hprefixes]
  · simp [hprefixes]

/-- Every ALU opcode extension fits in three bits. -/
private theorem AluOp.ext_lt (op : AluOp) : op.ext < 8 := by cases op <;> decide

/-- Every shift opcode extension fits in three bits. -/
private theorem ShiftOp.ext_lt (op : ShiftOp) : op.ext < 8 := by cases op <;> decide

attribute [local simp] Reg.hi_le Reg.lo_lt AluOp.ext_lt ShiftOp.ext_lt

/-- The bytes of a memory operand never name `[rip + disp32]`. -/
private theorem memBytes_not_rip {reg : Nat} {mem : Mem} {tail rest : List UInt8} (hreg : reg < 8)
    (enc : memBytes reg mem = some tail) : isRipModRM (tail ++ rest) = false := by
  have hrm : mem.rm = 4 ∨ mem.rm = mem.base.lo := by
    unfold Mem.rm
    split <;> simp
  have hrmLt : mem.rm < 8 := by
    have := mem.base.lo_lt
    omega
  obtain ⟨-, -, r0⟩ := modrm_fields (mode := 0) (by omega) hreg hrmLt
  obtain ⟨m1, -, -⟩ := modrm_fields (mode := 1) (by omega) hreg hrmLt
  obtain ⟨m2, -, -⟩ := modrm_fields (mode := 2) (by omega) hreg hrmLt
  unfold memBytes at enc
  repeat' split at enc
  all_goals cases enc
  · simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at *
    simp only [List.cons_append, isRipModRM, r0, Bool.and_eq_false_imp, decide_eq_true_eq,
      decide_eq_false_iff_not]
    omega
  all_goals simp [isRipModRM, m1, m2]

/-- The high bit of an index is one bit. -/
private theorem Mem.indexHi_le (mem : Mem) : mem.indexHi ≤ 1 := by
  unfold Mem.indexHi
  split <;> simp [Reg.hi_le]

attribute [local simp] Mem.indexHi_le

/-- The bytes of an instruction with a memory operand consist of prefixes, opcode, and operand. -/
private theorem memForm_some {pre : Prefix} {opcode : List UInt8} {reg : Reg} {mem : Mem}
    {bytes : List UInt8} (enc : memForm pre opcode reg mem = some bytes) :
    ∃ tail,
      memBytes reg.lo mem = some tail ∧
        bytes =
          Prefix.bytes
              { pre with
                r := reg.hi, x := mem.indexHi, b := mem.base.hi } ++
            (opcode ++ tail) := by
  unfold memForm at enc
  cases htail : memBytes reg.lo mem <;> simp_all

attribute [local simp] plainAt

/-- Arithmetic decomposition of an opcode byte carrying a register's low 3 bits. This is proof-only
evidence. -/
private structure OpcodeRegFields (base : Nat) (reg : Reg) : Prop where
  /-- the byte's unsigned value equals `base + reg.lo` -/
  toNatEq : (UInt8.ofNat (base + reg.lo)).toNat = base + reg.lo
  /-- `base + reg.lo` fits in one byte -/
  mod256 : (base + reg.lo) % 256 = base + reg.lo
  /-- dividing by 8 recovers `base / 8` -/
  div8 : (base + reg.lo) / 8 = base / 8
  /-- taking modulo 8 recovers `reg.lo` -/
  mod8 : (base + reg.lo) % 8 = reg.lo
  /-- dividing by 16 recovers `base / 16` -/
  div16 : (base + reg.lo) / 16 = base / 16

/-- The fields of an opcode byte that holds a register's low bits. -/
private theorem opcodeReg_fields (base : Nat) (reg : Reg) (h8 : base % 8 = 0)
    (h256 : base + 8 ≤ 256) : OpcodeRegFields base reg := by
  have := reg.lo_lt
  have hval := toNat_ofNat_of_lt (by omega : base + reg.lo < 256)
  exact ⟨hval, by omega, by omega, by omega, by omega⟩

/-- Arithmetic decomposition of an opcode byte carrying a condition code's low 4 bits. This is
proof-only evidence. -/
private structure CondByteFields (base : Nat) (cond : Cond) : Prop where
  /-- the condition code fits in one byte -/
  codeMod256 : cond.code % 256 = cond.code
  /-- `base + cond.code` fits in one byte -/
  sumMod256 : (base + cond.code) % 256 = base + cond.code
  /-- dividing by 16 recovers `base / 16` -/
  div16 : (base + cond.code) / 16 = base / 16
  /-- taking modulo 16 recovers `cond.code` -/
  mod16 : (base + cond.code) % 16 = cond.code
  /-- the condition code is below 16 -/
  codeLt : cond.code < 16
  /-- decoding `cond.code` recovers `cond` -/
  ofCode : Cond.ofCode cond.code = some cond

/-- Any 16-aligned opcode base plus a condition code satisfies `CondByteFields`. -/
private theorem cond_byte (base : Nat) (hb : base % 16 = 0) (h256 : base + 16 ≤ 256) (c : Cond) :
    CondByteFields base c := by
  have hcode : c.code < 16 ∧ Cond.ofCode c.code = some c := by cases c <;> decide
  exact
    ⟨Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), by omega, by omega, hcode.1, hcode.2⟩

/-- Decoding an ALU opcode extension recovers the ALU operation. -/
private theorem alu_ext (op : AluOp) : AluOp.ofExt op.ext = some op := by cases op <;> rfl

/-- Decoding a shift opcode extension recovers the shift operation. -/
private theorem shift_ext (op : ShiftOp) : ShiftOp.ofExt op.ext = some op := by cases op <;> rfl

attribute [local simp] regForm decodeRegForm Prefix.rex AluOp.opcodeRM AluOp.ofOpcodeRM

/-- Decoding an encoded `movRI` instruction recovers `movRI` and the trailing bytes. -/
private theorem decodeParsed_movRI (dst : Reg) (imm : Nat) {bytes rest : List UInt8}
    (enc : encodeInstr (.movRI dst imm) = some bytes) :
    decodeParsed (bytes ++ rest) = some { value := .plain (.movRI dst imm), rest } := by
  simp only [encodeInstr, encodeMovImm] at enc
  have opf := opcodeReg_fields 0xB8 dst (by decide) (by decide)
  have hval := opf.toNatEq
  have hval' := opf.mod256
  have hdiv := opf.div8
  have hmod := opf.mod8
  have h16 := opf.div16
  repeat' split at enc
  all_goals cases enc
  rotate_left
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at *
    simp [decodeParsed_prefix, decodeOpcode, readModRM_reg, readSigned, readLE_leBytes]
    split <;> omega
  all_goals
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [decodeParsed_prefix _ _ _
        (by
          simp
          omega)]
  all_goals simp_all [decodeOpcode, readLE_leBytes, Nat.mod_eq_of_lt]

/-- Decoding an encoded `aluRI` instruction recovers `aluRI` and the trailing bytes. -/
private theorem decodeParsed_aluRI (op : AluOp) (dst : Reg) (imm : Int) {bytes rest : List UInt8}
    (enc : encodeInstr (.aluRI op dst imm) = some bytes) :
    decodeParsed (bytes ++ rest) = some { value := .plain (.aluRI op dst imm), rest } := by
  simp only [encodeInstr, encodeAluImm] at enc
  repeat' split at enc
  all_goals cases enc
  rotate_left
  · subst_vars
    cases op <;>
      simp_all [decodeParsed, readPrefixes, readRex, decodeOpcode, AluOp.ext, AluOp.ofExt,
        readSigned_leSigned]
  all_goals
    simp_all [decodeParsed_prefix, decodeOpcode, readModRM_reg, alu_ext, readSigned_leSigned]

/-- Decoding an encoded `setcc` instruction recovers `setcc` and the trailing bytes. -/
private theorem decodeParsed_setcc (cond : Cond) (dst : Reg) {bytes rest : List UInt8}
    (enc : encodeInstr (.setcc cond dst) = some bytes) :
    decodeParsed (bytes ++ rest) = some { value := .plain (.setcc cond dst), rest } := by
  cases enc
  have cf := cond_byte 0x90 (by decide) (by decide) cond
  have hlt := cf.codeLt
  simp [decodeParsed_prefix, decodeOpcode, readModRM_reg, decodeSetccTail, readPrefixes_bytes,
    Reg.num_eq, cf.codeMod256, cf.sumMod256, cf.div16, cf.mod16, cf.ofCode,
    show 0x90 + cond.code ≠ 5 ∧ (0x90 + cond.code) / 16 ≠ 8 by omega]
  intro hneeds hnot
  simp [hneeds] at hnot

/-- Decoding an encoded `push` instruction recovers `push` and trailing bytes. -/
private theorem decodeParsed_push (src : Reg) {bytes rest : List UInt8}
    (enc : encodeInstr (.push src) = some bytes) :
    decodeParsed (bytes ++ rest) = some { value := .plain (.push src), rest } := by
  cases enc
  have opf := opcodeReg_fields 0x50 src (by decide) (by decide)
  have h1 := opf.toNatEq
  have h2 := opf.mod256
  have h3 := opf.div8
  have h4 := opf.mod8
  have h5 := opf.div16
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [decodeParsed_prefix _ _ _
      (by
        simp
        omega)]
  simp [decodeOpcode, h2, h3, h4]

/-- Decoding an encoded `pop` instruction recovers `pop` and trailing bytes. -/
private theorem decodeParsed_pop (src : Reg) {bytes rest : List UInt8}
    (enc : encodeInstr (.pop src) = some bytes) :
    decodeParsed (bytes ++ rest) = some { value := .plain (.pop src), rest } := by
  cases enc
  have opf := opcodeReg_fields 0x58 src (by decide) (by decide)
  have h1 := opf.toNatEq
  have h2 := opf.mod256
  have h3 := opf.div8
  have h4 := opf.mod8
  have h5 := opf.div16
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [decodeParsed_prefix _ _ _
      (by
        simp
        omega)]
  simp [decodeOpcode, h2, h3, h4]

/-- Decoding an encoded plain instruction recovers the instruction and the trailing bytes. -/
private theorem decodeParsed_encodeInstr (instr : Instr) (bytes rest : List UInt8)
    (enc : encodeInstr instr = some bytes) :
    decodeParsed (bytes ++ rest) = some { value := .plain instr, rest } := by
  cases instr
  case load64 | load32 | load16 | load8 | lea | store64 | store32 | store16 |
    store8 =>
    obtain ⟨tail, htail, rfl⟩ := memForm_some enc
    simp [decodeParsed_prefix, decodeOpcode, readModRM_mem (enc := htail), decodeMemForm,
      memBytes_not_rip (enc := htail)]
    try
      intro hneeds hnot
      simp [hneeds] at hnot
  case movRR | movRR32 | aluRR op _ _ | imulRR | testRR | notR | mulR | shiftCL |
    rotl32CL =>
    cases enc
    try cases op
    all_goals simp [decodeParsed_prefix, decodeOpcode, readModRM_reg, shift_ext]
  case push src => exact decodeParsed_push src enc
  case pop src => exact decodeParsed_pop src enc
  case ret | syscall =>
    cases enc
    cases rest <;> simp [decodeParsed, readPrefixes, readRex, decodeOpcode]
  case label | jmp | jcc | call | leaSym => cases enc
  case movRI dst imm => exact decodeParsed_movRI dst imm enc
  case aluRI op dst imm => exact decodeParsed_aluRI op dst imm enc
  case shiftI op dst amount =>
    simp only [encodeInstr] at enc
    repeat' split at enc
    all_goals cases enc
    all_goals
      simp_all [decodeParsed_prefix, decodeOpcode, readModRM_reg, shift_ext, readLE,
        Nat.mod_eq_of_lt (show amount < 256 by omega)]
  case rotl32I dst amount =>
    simp only [encodeInstr] at enc
    repeat' split at enc
    all_goals cases enc
    · simp_all [decodeParsed_prefix, decodeOpcode, readModRM_reg]
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at *
      simp_all [decodeParsed_prefix, decodeOpcode, readModRM_reg, readLE,
        Nat.mod_eq_of_lt (show amount < 256 by omega)]
  case div =>
    cases enc
    simp [decodeParsed, decodeDivTail, readPrefixes_bytes, readModRM_reg]
  case idiv src =>
    cases enc
    rw [show
        ([0x48, 0x99] ++ regForm { w := 1 } [0xF7] 7 src) ++ rest =
          Prefix.bytes { w := 1 } ++ 0x99 :: (regForm { w := 1 } [0xF7] 7 src ++ rest)
        from rfl,
      decodeParsed_prefix _ _ _ (by simp)]
    simp [decodeOpcode, decodeDivTail, readPrefixes_bytes, readModRM_reg]
  case setcc cond dst => exact decodeParsed_setcc cond dst enc

/-- An instruction without prefixes decodes as its opcode, unless it starts with `div`'s `0x31`. -/
private theorem decodeParsed_noPrefix (op : UInt8) (tail : List UInt8)
    (decodes : Prefix.DecodesAt {} op) :
    decodeParsed (op :: tail) =
      decodeOpcode { opsize := false, rex := { present := false, w := 0, r := 0, x := 0, b := 0 } }
        (op :: tail) :=
  decodeParsed_prefix {} op tail decodes

/-- Decoding an encoded instruction's bytes, followed by any bytes, gives it and the bytes after. -/
private theorem decodeParsed_encode (instr : MachInstr) (bytes rest : List UInt8)
    (enc : encode instr = some bytes) :
    decodeParsed (bytes ++ rest) = some { value := instr, rest } := by
  cases instr with
  | plain instr => exact decodeParsed_encodeInstr instr bytes rest enc
  | jmpRel
  | callRel =>
    simp only [encode] at enc
    repeat' split at enc
    all_goals cases enc
    all_goals simp_all [shortJumpFits, decodeParsed_noPrefix, decodeOpcode, readSigned_leSigned]
  | jccRel c offset =>
    simp only [encode] at enc
    repeat' split at enc
    all_goals cases enc
    · have cf := cond_byte 0x70 (by decide) (by decide) c
      have hlt := cf.codeLt
      simp [decodeParsed_noPrefix, decodeOpcode, readSigned_leSigned _ _ (.inl rfl) ‹_›,
        cf.codeMod256, cf.sumMod256, cf.div16, cf.mod16, cf.ofCode,
        show
            (0x70 + c.code) / 8 ≠ 10 ∧
              (0x70 + c.code) / 8 ≠ 11 ∧
              (0x70 + c.code) / 8 ≠ 23 ∧ 0x70 + c.code ≠ 0x66 ∧ 0x70 + c.code ≠ 0x31
            by omega]
    · have cf := cond_byte 0x80 (by decide) (by decide) c
      have hlt := cf.codeLt
      simp [decodeParsed_noPrefix, decodeOpcode, readSigned_leSigned _ _ (.inr rfl) ‹_›,
        cf.codeMod256, cf.sumMod256, cf.div16, cf.mod16, cf.ofCode, show 0x80 + c.code ≠ 5 by omega]
  | leaRel dst
    offset =>
    obtain ⟨hm, hf, hr⟩ := modrm_fields (mode := 0) (rm := 5) (by omega) dst.lo_lt (by omega)
    simp only [encode] at enc
    split at enc <;> cases enc
    simp [leaRelPrefix, decodeParsed_prefix, decodeOpcode, isRipModRM, readSigned_leSigned, *]

/-- Decoding an encoded instruction's bytes, followed by any bytes, gives it and its length. -/
public theorem decode_encode (instr : MachInstr) (bytes rest : List UInt8)
    (enc : encode instr = some bytes) :
    decode (bytes ++ rest) = some { instr, length := bytes.length } := by
  simp [decode, decodeParsed_encode instr bytes rest enc]

end Millipede.X64

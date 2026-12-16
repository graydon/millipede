module

public import Millipede.Target.X64.Decode

/-!
# The decoder inverts the encoder

`decode_encode` says that decoding the bytes of an encoded machine instruction, followed by any
bytes, gives the instruction back with the length of its bytes, so the bytes the encoder writes
run in `Millipede.Target.X64.Sem` as the instruction it was given. The proof reads each
instruction's bytes as the decoder does, with `readLE_leBytes` and `readSigned_leSigned` for
immediates, `readModRM_reg` and `readModRM_mem` for the ModRM byte and what follows it, and
`readPrefixes_bytes` for the prefixes.
-/

@[expose] public section

namespace Millipede.X64

theorem Reg.hi_le (reg : Reg) : reg.hi ≤ 1 := by cases reg <;> decide

theorem Reg.lo_lt (reg : Reg) : reg.lo < 8 := by cases reg <;> decide

@[simp] theorem Reg.ofNum_hi_lo (reg : Reg) : Reg.ofNum (8 * reg.hi + reg.lo) = reg := by
  cases reg <;> rfl

theorem Reg.num_eq (reg : Reg) : reg.num = 8 * reg.hi + reg.lo := by
  cases reg <;> rfl

theorem toNat_ofNat_of_lt {n : Nat} (h : n < 256) : (UInt8.ofNat n).toNat = n :=
  UInt8.toNat_ofNat_of_lt' h

/-- Reading back the little-endian bytes of a number gives the number modulo the field. -/
theorem readLE_leBytes (count value : Nat) (rest : List UInt8) :
    readLE count (leBytes count value ++ rest) =
      some { value := value % 256 ^ count, rest } := by
  induction count generalizing value with
  | zero => simp [readLE, leBytes, Nat.mod_one]
  | succ count ih =>
    simp only [leBytes, List.cons_append, readLE, ih, Option.map_some, Parsed.mk.injEq,
      Option.some.injEq, and_true]
    rw [UInt8.toNat_ofNat', show 256 ^ (count + 1) = 256 * 256 ^ count by
      rw [Nat.pow_succ, Nat.mul_comm], Nat.mod_mul]

/-- Reading back the two's complement bytes of an integer that fits one or four bytes gives it. -/
theorem readSigned_leSigned {count : Nat} (value : Int) (rest : List UInt8)
    (hc : count = 1 ∨ count = 4) (fits : fitsSigned (8 * count) value) :
    readSigned count (leSigned count value ++ rest) = some { value, rest } := by
  rcases hc with rfl | rfl <;> simp only [fitsSigned, Bool.and_eq_true,
    decide_eq_true_eq] at fits <;>
    simp only [readSigned, leSigned, readLE_leBytes, Option.map_some, Option.some.injEq,
      Parsed.mk.injEq, and_true] <;> split <;> omega

/-- A ModRM byte's fields read back, when the mode fits two bits and reg and rm three each. -/
theorem modrm_fields {mode reg rm : Nat} (modeLt : mode < 4) (regLt : reg < 8) (rmLt : rm < 8) :
    (modrm mode reg rm).toNat / 64 = mode ∧ (modrm mode reg rm).toNat / 8 % 8 = reg ∧
      (modrm mode reg rm).toNat % 8 = rm := by
  rw [modrm, toNat_ofNat_of_lt (by omega)]
  omega

/-- A ModRM byte in register-direct mode reads back as its fields and register. -/
theorem readModRM_reg (rex : Rex) (reg : Nat) (rm : Reg) (rest : List UInt8) (hreg : reg < 8)
    (hb : rex.b = rm.hi) :
    readModRM rex (modrm 3 reg rm.lo :: rest) =
      some { value := { reg := 8 * rex.r + reg, ext := reg, operand := .reg rm }, rest } := by
  obtain ⟨hmode, hfield, hrm⟩ := modrm_fields (mode := 3) (by omega) hreg rm.lo_lt
  simp [readModRM, hmode, hfield, hrm, hb]

/-- A memory operand as the encoder writes it after the opcode: the low bits of the reg field,
the operand, the ModRM mode and the displacement bytes. This is data, the pieces of the bytes. -/
structure MemOperandBytes where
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
structure MemOperandBytes.Encodes (rex : Rex) (operand : MemOperandBytes) (rest : List UInt8) :
    Prop where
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
  noDisp : operand.mode = 0 →
    operand.mem.base.lo ≠ 5 ∧ operand.mem.disp = 0 ∧ operand.dispBytes = []
  /-- in modes 1 and 2 the displacement reads back from its bytes -/
  disp : operand.mode ≠ 0 →
    readSigned (if operand.mode = 1 then 1 else 4) (operand.dispBytes ++ rest) =
      some { value := operand.mem.disp, rest }

/-- The rm field and SIB byte of a memory operand read back as its base and index. -/
theorem readSib_mem (rex : Rex) (mem : Mem) (mode : Nat) (rest : List UInt8)
    (indexOk : mem.indexOk = true) (hb : rex.b = mem.base.hi) (hx : rex.x = mem.indexHi)
    (hmode : mode = 0 → mem.base.lo ≠ 5) :
    readSib rex mode mem.rm (mem.sib ++ rest) = some (mem.base, mem.index, rest) := by
  obtain ⟨base, disp, index⟩ := mem
  have hlo := base.lo_lt
  cases index with
  | none =>
    simp only [Mem.indexHi] at hx
    simp only [Mem.rm, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Mem.sib, sibBytes]
    by_cases h4 : base.lo = 4
    · have hbase : Reg.ofNum (8 * base.hi + 4) = base := h4 ▸ base.ofNum_hi_lo
      simp [readSib, h4, hb, hx, hbase]
    · simp only [h4, ↓reduceIte, List.nil_append, readSib]
      have : ¬(mode = 0 ∧ base.lo = 5) := fun h => hmode h.1 h.2
      simp [this, hb]
  | some pair =>
    obtain ⟨i, sc⟩ := pair
    simp only [Mem.indexOk, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at indexOk
    simp only [Mem.indexHi] at hx
    have hilo := i.lo_lt
    have hval : (UInt8.ofNat (64 * sc + 8 * i.lo + base.lo)).toNat = 64 * sc + 8 * i.lo + base.lo :=
      toNat_ofNat_of_lt (by omega)
    have hnot : ¬(i.lo = 4 ∧ i.hi = 0) := by
      rintro ⟨h4, h0⟩; apply indexOk.1
      have := i.ofNum_hi_lo; rw [h4, h0] at this; exact this.symm
    have hm : ¬(mode = 0 ∧ base.lo = 5) := fun h => hmode h.1 h.2
    simp only [Mem.rm, Option.isSome_some, ↓reduceIte, Mem.sib, List.cons_append,
      List.nil_append, readSib, hval]
    have e1 : (64 * sc + 8 * i.lo + base.lo) % 8 = base.lo := by omega
    have e2 : (64 * sc + 8 * i.lo + base.lo) / 8 % 8 = i.lo := by omega
    have e3 : (64 * sc + 8 * i.lo + base.lo) / 64 = sc := by omega
    simp [e1, e2, e3, hm, hnot, hb, hx]

/-- A ModRM byte with a memory operand, its SIB byte and its displacement read back as the
operand, when its pieces are a consistent encoding. -/
theorem readModRM_modeMem (rex : Rex) (operand : MemOperandBytes) (rest : List UInt8)
    (encodes : operand.Encodes rex rest) :
    readModRM rex (modrm operand.mode operand.reg operand.mem.rm ::
        (operand.mem.sib ++ operand.dispBytes ++ rest)) =
      some { value := { reg := 8 * rex.r + operand.reg, ext := operand.reg,
                        operand := .mem operand.mem }, rest } := by
  -- the pieces as plain names, which `simp` and `omega` see through
  obtain ⟨reg, mem, mode, dispBytes⟩ := operand
  obtain ⟨hmode, hreg, hok, hb, hx, hzero, hdisp⟩ := encodes
  dsimp only at hmode hreg hok hb hx hzero hdisp ⊢
  have hrmLt : mem.rm < 8 := by
    unfold Mem.rm; split
    · omega
    · exact mem.base.lo_lt
  obtain ⟨hm, hf, hr⟩ := modrm_fields (mode := mode) (by omega) hreg hrmLt
  have hsib := readSib_mem rex mem mode (dispBytes ++ rest) hok hb hx (fun h => (hzero h).1)
  rw [List.append_assoc]
  by_cases h0 : mode = 0
  · obtain ⟨-, hdisp0, hbytes⟩ := hzero h0
    subst h0
    simp only [hbytes, List.nil_append] at hsib
    simp only [readModRM, hm, hf, hr, hbytes, List.nil_append, hsib]
    simp [← hdisp0]
  · simp only [readModRM, hm, hf, hr, hsib, show mode ≠ 3 by omega, h0, ↓reduceIte,
      Option.bind_some, hdisp h0, Option.map_some]

/-- The bytes of a memory operand read back as the operand. -/
theorem readModRM_mem (rex : Rex) (reg : Nat) (mem : Mem) (tail rest : List UInt8)
    (hreg : reg < 8) (hb : rex.b = mem.base.hi) (hx : rex.x = mem.indexHi)
    (enc : memBytes reg mem = some tail) :
    readModRM rex (tail ++ rest) =
      some { value := { reg := 8 * rex.r + reg, ext := reg, operand := .mem mem }, rest } := by
  unfold memBytes at enc
  -- one case for each displacement form
  repeat' split at enc
  all_goals cases enc
  all_goals simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq,
    bne_iff_ne, ne_eq] at *
  · simpa using readModRM_modeMem rex ⟨reg, mem, 0, []⟩ rest
      ⟨show _ < 3 by simp, hreg, by assumption, hb, hx,
        fun _ => ⟨‹_ ∧ _›.2, ‹_ ∧ _›.1, rfl⟩, by simp⟩
  · simpa using readModRM_modeMem rex ⟨reg, mem, 1, leSigned 1 mem.disp⟩ rest
      ⟨show _ < 3 by simp, hreg, by assumption, hb, hx, by simp,
        fun _ => readSigned_leSigned _ _ (.inl rfl) ‹_›⟩
  · simpa using readModRM_modeMem rex ⟨reg, mem, 2, leSigned 4 mem.disp⟩ rest
      ⟨show _ < 3 by simp, hreg, by assumption, hb, hx, by simp,
        fun _ => readSigned_leSigned _ _ (.inr rfl) ‹_›⟩

/-- The REX bits a prefix encodes, as the decoder reads them. -/
def Prefix.rex (pre : Prefix) : Rex :=
  { present := pre.force || pre.w + pre.r + pre.x + pre.b != 0, w := pre.w, r := pre.r, x := pre.x,
    b := pre.b }

/-- The decoder decodes the opcode byte `op` after the prefix `pre` as an opcode: the prefix's REX
bits are single bits, `op` is neither a REX prefix nor `0x66`, so the reading of prefixes stops
at it, and the bytes do not start with the `0x31` of `div`. This is proof-only evidence. -/
structure Prefix.DecodesAt (pre : Prefix) (op : UInt8) : Prop where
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
@[simp] theorem Prefix.decodesAt_iff (pre : Prefix) (op : UInt8) :
    pre.DecodesAt op ↔ pre.w ≤ 1 ∧ pre.r ≤ 1 ∧ pre.x ≤ 1 ∧ pre.b ≤ 1 ∧ op.toNat / 16 ≠ 4 ∧
      op.toNat ≠ 0x66 ∧ (op.toNat ≠ 0x31 ∨ pre.w = 1) :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1,
    h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩⟩

/-- The prefixes of an instruction read back, when the reading stops at the opcode's first byte. -/
theorem readPrefixes_bytes (pre : Prefix) (op : UInt8) (tail : List UInt8)
    (stops : pre.DecodesAt op) :
    readPrefixes (pre.bytes ++ op :: tail) =
      { value := { opsize := pre.opsize, rex := pre.rex }, rest := op :: tail } := by
  obtain ⟨hw, hr, hx, hb, hrex, h66, -⟩ := stops
  have hbyte : (0x40 + 8 * pre.w + 4 * pre.r + 2 * pre.x + pre.b) % 256 =
      0x40 + 8 * pre.w + 4 * pre.r + 2 * pre.x + pre.b := by omega
  have hfields : (0x40 + 8 * pre.w + 4 * pre.r + 2 * pre.x + pre.b) / 16 = 4 ∧
      (0x40 + 8 * pre.w + 4 * pre.r + 2 * pre.x + pre.b) / 8 % 2 = pre.w ∧
      (0x40 + 8 * pre.w + 4 * pre.r + 2 * pre.x + pre.b) / 4 % 2 = pre.r ∧
      (0x40 + 8 * pre.w + 4 * pre.r + 2 * pre.x + pre.b) / 2 % 2 = pre.x ∧
      (0x40 + 8 * pre.w + 4 * pre.r + 2 * pre.x + pre.b) % 2 = pre.b ∧
      0x40 + 8 * pre.w + 4 * pre.r + 2 * pre.x + pre.b ≠ 0x66 := by omega
  -- whether `0x66` is there, then whether a REX prefix is there
  by_cases hpresent : (pre.force || pre.w + pre.r + pre.x + pre.b != 0) = true
  · cases hsize : pre.opsize <;>
      simp [Prefix.bytes, Prefix.rex, hsize, hpresent, readPrefixes, readRex, hbyte, hfields]
  · have hzero : pre.force = false ∧ pre.w = 0 ∧ pre.r = 0 ∧ pre.x = 0 ∧ pre.b = 0 := by
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Decidable.not_not,
        Bool.not_eq_true] at hpresent
      exact ⟨hpresent.1, by omega, by omega, by omega, by omega⟩
    cases hsize : pre.opsize <;>
      simp [Prefix.bytes, Prefix.rex, hsize, readPrefixes, readRex, hrex, h66, hzero]

/-- An instruction whose bytes start with prefixes and then an opcode decodes as its opcode with
those prefixes, when the decoder decodes that byte as an opcode. -/
theorem decodeParsed_prefix (pre : Prefix) (op : UInt8) (tail : List UInt8)
    (decodes : pre.DecodesAt op) :
    decodeParsed (pre.bytes ++ op :: tail) =
      decodeOpcode { opsize := pre.opsize, rex := pre.rex } (op :: tail) := by
  have hprefixes := readPrefixes_bytes pre op tail decodes
  obtain ⟨hw, hr, hx, hb, -, -, h31⟩ := decodes
  -- the first byte is `0x66`, a REX prefix or the opcode, so it is not the `0x31` of `div`
  have hfirst : ∀ first second rest, pre.bytes ++ op :: tail = first :: second :: rest →
      first.toNat ≠ 0x31 := by
    intro first second rest heq
    unfold Prefix.bytes at heq
    have : (UInt8.ofNat (0x40 + 8 * pre.w + 4 * pre.r + 2 * pre.x + pre.b)).toNat =
        0x40 + 8 * pre.w + 4 * pre.r + 2 * pre.x + pre.b := toNat_ofNat_of_lt (by omega)
    split at heq <;> split at heq <;> simp at heq <;> grind
  unfold decodeParsed
  split
  · rename_i first second rest heq
    simp [hfirst first second rest heq, hprefixes]
  · simp [hprefixes]

theorem AluOp.ext_lt (op : AluOp) : op.ext < 8 := by cases op <;> decide

theorem ShiftOp.ext_lt (op : ShiftOp) : op.ext < 8 := by cases op <;> decide

attribute [local simp] Reg.hi_le Reg.lo_lt AluOp.ext_lt ShiftOp.ext_lt

/-- The bytes of a memory operand never name `[rip + disp32]`. -/
theorem memBytes_not_rip (reg : Nat) (mem : Mem) (tail rest : List UInt8) (hreg : reg < 8)
    (enc : memBytes reg mem = some tail) : isRipModRM (tail ++ rest) = false := by
  have hrm : mem.rm = 4 ∨ mem.rm = mem.base.lo := by unfold Mem.rm; split <;> simp
  have hrmLt : mem.rm < 8 := by have := mem.base.lo_lt; omega
  obtain ⟨m0, -, r0⟩ := modrm_fields (mode := 0) (by omega) hreg hrmLt
  obtain ⟨m1, -, -⟩ := modrm_fields (mode := 1) (by omega) hreg hrmLt
  obtain ⟨m2, -, -⟩ := modrm_fields (mode := 2) (by omega) hreg hrmLt
  -- mode 0 only for a base other than `rbp` and `r13`, and modes 1 and 2 otherwise
  unfold memBytes at enc
  repeat' split at enc
  all_goals cases enc
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at h
    simp only [List.cons_append, isRipModRM, r0, Bool.and_eq_false_imp, decide_eq_true_eq,
      decide_eq_false_iff_not]
    omega
  all_goals simp [isRipModRM, m1, m2]

/-- The high bit of an index is one bit. -/
theorem Mem.indexHi_le (mem : Mem) : mem.indexHi ≤ 1 := by
  unfold Mem.indexHi; split
  · omega
  · exact Reg.hi_le _

attribute [local simp] Mem.indexHi_le

/-- The bytes of an instruction with a memory operand: prefixes, opcode, then the operand. -/
theorem memForm_some {pre : Prefix} {opcode : List UInt8} {reg : Reg} {mem : Mem}
    {bytes : List UInt8} (enc : memForm pre opcode reg mem = some bytes) :
    ∃ tail, memBytes reg.lo mem = some tail ∧
      bytes = Prefix.bytes { pre with r := reg.hi, x := mem.indexHi, b := mem.base.hi } ++
        (opcode ++ tail) := by
  unfold memForm at enc
  cases htail : memBytes reg.lo mem <;> simp [htail] at enc
  exact ⟨_, rfl, enc.symm⟩

attribute [local simp] plainAt

/-- The fields of an opcode byte that holds a register's low bits. -/
theorem opcodeReg_fields (base : Nat) (reg : Reg) (h8 : base % 8 = 0) (h256 : base + 8 ≤ 256) :
    (UInt8.ofNat (base + reg.lo)).toNat = base + reg.lo ∧ (base + reg.lo) % 256 = base + reg.lo ∧
      (base + reg.lo) / 8 = base / 8 ∧ (base + reg.lo) % 8 = reg.lo ∧
      (base + reg.lo) / 16 = base / 16 := by
  have := reg.lo_lt
  rw [toNat_ofNat_of_lt (by omega)]
  omega

theorem decodeParsed_encodeInstr (instr : Instr) (bytes rest : List UInt8)
    (enc : encodeInstr instr = some bytes) :
    decodeParsed (bytes ++ rest) = some { value := .plain instr, rest } := by
  cases instr
  case load64 dst src | load32 dst src | load16 dst src | load8 dst src | lea dst src
      | store64 dst src | store32 dst src | store16 dst src | store8 dst src =>
    obtain ⟨tail, htail, rfl⟩ := memForm_some enc
    simp [decodeParsed_prefix, decodeOpcode, readModRM_mem (enc := htail), decodeMemForm,
      Prefix.rex, memBytes_not_rip (enc := htail)]
    -- `store8` of `spl` to `dil` forces a REX prefix, which the decoder asks for
    try (intro hneeds hnot; simp [hneeds] at hnot)
  case movRR dst src | movRR32 dst src | aluRR op dst src | imulRR dst src | testRR dst src | notR dst
      | mulR dst | shiftCL op dst | rotl32CL dst =>
    cases enc
    try cases op
    all_goals simp [regForm, decodeParsed_prefix, decodeOpcode, readModRM_reg, decodeRegForm,
      Prefix.rex, AluOp.opcodeRM, AluOp.ofOpcodeRM, ShiftOp.ext, ShiftOp.ofExt]
  case push src | pop src =>
    cases enc
    have := opcodeReg_fields 0x50 src (by decide) (by decide)
    have := opcodeReg_fields 0x58 src (by decide) (by decide)
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [decodeParsed_prefix _ _ _ ⟨by simp, by simp, by simp, by simp, by omega, by omega, .inl (by omega)⟩]
    simp [decodeOpcode, Prefix.rex, *]
  case ret | syscall =>
    cases enc
    cases rest <;> simp [decodeParsed, readPrefixes, readRex, decodeOpcode]
  case label | jmp | jcc | call | leaSym => cases enc
  case movRI dst imm =>
    simp only [encodeInstr, encodeMovImm] at enc
    obtain ⟨hval, hval', hdiv, hmod, h16⟩ := opcodeReg_fields 0xB8 dst (by decide) (by decide)
    -- the 32-bit move, the sign-extended move, then `movabs`
    repeat' split at enc
    all_goals cases enc
    rotate_left
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at *
      simp [regForm, decodeParsed_prefix, decodeOpcode, readModRM_reg, decodeRegForm, Prefix.rex,
        readSigned, readLE_leBytes]
      split <;> omega
    all_goals simp only [List.append_assoc, List.cons_append, List.nil_append]
    all_goals rw [decodeParsed_prefix _ _ _ ⟨by simp, by simp, by simp, by simp, by omega, by omega,
      .inl (by omega)⟩]
    all_goals simp_all [decodeOpcode, Prefix.rex, readLE_leBytes, Nat.mod_eq_of_lt]
  case aluRI op dst imm =>
    simp only [encodeInstr, encodeAluImm] at enc
    have hext : AluOp.ofExt op.ext = some op := by cases op <;> rfl
    -- an 8-bit immediate, the short form for `rax`, then a 32-bit immediate
    repeat' split at enc
    all_goals cases enc
    rotate_left
    · subst_vars
      cases op <;> simp_all [decodeParsed, readPrefixes, readRex, decodeOpcode, AluOp.ext,
        AluOp.ofExt, readSigned_leSigned]
    all_goals simp_all [regForm, decodeParsed_prefix, decodeOpcode, readModRM_reg, decodeRegForm,
      Prefix.rex, readSigned_leSigned]
  case shiftI op dst amount =>
    simp only [encodeInstr] at enc
    have hext : ShiftOp.ofExt op.ext = some op := by cases op <;> rfl
    repeat' split at enc
    all_goals cases enc
    all_goals simp_all [regForm, decodeParsed_prefix, decodeOpcode, readModRM_reg, decodeRegForm,
      Prefix.rex, readLE, Nat.mod_eq_of_lt (show amount < 256 by omega)]
  case rotl32I dst amount =>
    simp only [encodeInstr] at enc
    split at enc
    · cases enc
      simp_all [regForm, decodeParsed_prefix, decodeOpcode, readModRM_reg, decodeRegForm,
        Prefix.rex]
    · split at enc
      · cases enc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at *
        have hlt : amount < 256 := by omega
        simp_all [regForm, decodeParsed_prefix, decodeOpcode, readModRM_reg, decodeRegForm,
          Prefix.rex, readLE, Nat.mod_eq_of_lt hlt]
      · cases enc
  case div src =>
    cases enc
    simp [decodeParsed, regForm, decodeDivTail, readPrefixes_bytes, readModRM_reg, Prefix.rex]
  case idiv src =>
    -- `cqo` reads as REX.W and the opcode `0x99`, which the decoder takes for the start of `idiv`
    cases enc
    rw [show ([0x48, 0x99] ++ regForm { w := 1 } [0xF7] 7 src) ++ rest =
      Prefix.bytes { w := 1 } ++ 0x99 :: (regForm { w := 1 } [0xF7] 7 src ++ rest) from rfl,
      decodeParsed_prefix _ _ _ (by simp)]
    simp [decodeOpcode, Prefix.rex, regForm, decodeDivTail, readPrefixes_bytes, readModRM_reg]
  case setcc c dst =>
    cases enc
    cases c <;>
      simp [regForm, decodeParsed_prefix, decodeOpcode, readModRM_reg, Prefix.rex, Cond.code,
        Cond.ofCode, decodeSetccTail, readPrefixes_bytes, Reg.num_eq] <;>
      -- the byte registers `spl` to `dil` force a REX prefix, which the decoder asks for
      intro hneeds hnot <;> simp [hneeds] at hnot

/-- An instruction without prefixes decodes as its opcode, unless it starts with `div`'s `0x31`. -/
theorem decodeParsed_noPrefix (op : UInt8) (tail : List UInt8)
    (decodes : Prefix.DecodesAt {} op) :
    decodeParsed (op :: tail) =
      decodeOpcode { opsize := false, rex := { present := false, w := 0, r := 0, x := 0, b := 0 } }
        (op :: tail) :=
  decodeParsed_prefix {} op tail decodes

/-- Decoding an encoded instruction's bytes, followed by any bytes, gives it and the bytes after. -/
theorem decodeParsed_encode (instr : MachInstr) (bytes rest : List UInt8)
    (enc : encode instr = some bytes) :
    decodeParsed (bytes ++ rest) = some { value := instr, rest } := by
  cases instr with
  | plain instr => exact decodeParsed_encodeInstr instr bytes rest enc
  | jmpRel offset | callRel offset =>
    simp only [encode] at enc
    repeat' split at enc
    all_goals cases enc
    all_goals simp_all [shortJumpFits, decodeParsed_noPrefix, decodeOpcode, readSigned_leSigned]
  | jccRel c offset =>
    simp only [encode] at enc
    repeat' split at enc
    all_goals cases enc
    all_goals cases c <;> simp_all [shortJumpFits, decodeParsed_noPrefix, decodeOpcode, Cond.code,
      Cond.ofCode, readSigned_leSigned]
  | leaRel dst offset =>
    obtain ⟨hm, hf, hr⟩ := modrm_fields (mode := 0) (rm := 5) (by omega) dst.lo_lt (by omega)
    simp only [encode] at enc
    split at enc <;> cases enc
    simp [leaRelPrefix, decodeParsed_prefix, decodeOpcode, isRipModRM, Prefix.rex,
      readSigned_leSigned, *]

/-- Decoding an encoded instruction's bytes, followed by any bytes, gives it and its length. -/
theorem decode_encode (instr : MachInstr) (bytes rest : List UInt8)
    (enc : encode instr = some bytes) :
    decode (bytes ++ rest) = some { instr, length := bytes.length } := by
  simp [decode, decodeParsed_encode instr bytes rest enc]

end Millipede.X64

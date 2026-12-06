module

public import Millipede.Target.X64.Decode

/-!
# The decoder inverts the encoder

`decode_encode` says that decoding the bytes of an encoded machine instruction, followed by any
bytes, gives the instruction back with the length of its bytes. It backs the encoder: the
semantics in `Millipede.Target.X64.Sem` runs what the decoder reads, so the bytes the encoder
writes run as the instruction it was given.

The proof reads each instruction's bytes as the decoder does. `readLE_leBytes` and
`readSigned_leSigned` read back immediates and displacements, `readModRM_reg` and
`readModRM_mem` read back the ModRM byte with what follows it, and `readPrefixes_bytes` reads
back the prefixes. Each instruction's case then follows by `simp` with these lemmas.
-/

@[expose] public section

namespace Millipede.X64

theorem Reg.hi_le (reg : Reg) : reg.hi ≤ 1 := by cases reg <;> decide

theorem Reg.lo_lt (reg : Reg) : reg.lo < 8 := by cases reg <;> decide

@[simp] theorem Reg.ofNum_hi_lo (reg : Reg) : Reg.ofNum (8 * reg.hi + reg.lo) = reg := by
  cases reg <;> rfl

@[simp] theorem Reg.ofNum_num (reg : Reg) : Reg.ofNum reg.num = reg := by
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

/-- Reading back the two's complement bytes of an integer that fits one byte gives it. -/
theorem readSigned_leSigned_one (value : Int) (rest : List UInt8) (fits : fitsSigned 8 value) :
    readSigned 1 (leSigned 1 value ++ rest) = some { value, rest } := by
  simp only [fitsSigned, Bool.and_eq_true, decide_eq_true_eq] at fits
  simp only [readSigned, leSigned, readLE_leBytes, Option.map_some, Option.some.injEq,
    Parsed.mk.injEq, and_true]
  split <;> omega

/-- Reading back the two's complement bytes of an integer that fits four bytes gives it. -/
theorem readSigned_leSigned_four (value : Int) (rest : List UInt8) (fits : fitsSigned 32 value) :
    readSigned 4 (leSigned 4 value ++ rest) = some { value, rest } := by
  simp only [fitsSigned, Bool.and_eq_true, decide_eq_true_eq] at fits
  simp only [readSigned, leSigned, readLE_leBytes, Option.map_some, Option.some.injEq,
    Parsed.mk.injEq, and_true]
  split <;> omega

/-- The three fields of a ModRM byte fit their bits: two for the mode and three each for the reg
and rm fields. This is proof-only evidence. -/
structure ModRMFieldsFit (mode reg rm : Nat) : Prop where
  /-- the mode fits two bits -/
  modeLt : mode < 4
  /-- the reg field fits three bits -/
  regLt : reg < 8
  /-- the rm field fits three bits -/
  rmLt : rm < 8

/-- The fields of a ModRM byte read back. -/
theorem modrm_fields (mode reg rm : Nat) (fit : ModRMFieldsFit mode reg rm) :
    (modrm mode reg rm).toNat / 64 = mode ∧ (modrm mode reg rm).toNat / 8 % 8 = reg ∧
      (modrm mode reg rm).toNat % 8 = rm := by
  have := fit.modeLt; have := fit.regLt; have := fit.rmLt
  rw [modrm, toNat_ofNat_of_lt (by omega)]
  omega

/-- A ModRM byte in register-direct mode reads back as its fields and register. -/
theorem readModRM_reg (rex : Rex) (reg : Nat) (rm : Reg) (rest : List UInt8) (hreg : reg < 8)
    (hb : rex.b = rm.hi) :
    readModRM rex (modrm 3 reg rm.lo :: rest) =
      some { value := { reg := 8 * rex.r + reg, ext := reg, operand := .reg rm }, rest } := by
  obtain ⟨hmode, hfield, hrm⟩ := modrm_fields 3 reg rm.lo ⟨by omega, hreg, rm.lo_lt⟩
  simp [readModRM, hmode, hfield, hrm, hb]

/-- A memory operand as the encoder writes it after the opcode: the low bits of the reg field,
the operand, the ModRM mode and the displacement bytes. This is data, the pieces of the bytes. -/
structure MemOperandBytes where
  /-- the low three bits of the ModRM reg field -/
  reg : Nat
  /-- the memory operand `[base + disp]` -/
  mem : Mem
  /-- the ModRM mode: 0 for no displacement, 1 for one byte, 2 for four -/
  mode : Nat
  /-- the displacement's bytes -/
  dispBytes : List UInt8

/-- The pieces of `operand` are a consistent encoding under the REX bits `rex`, with `rest`
after the displacement: the fields fit, REX.B holds the base's high bit, mode 0 has no
displacement and a base other than `rbp` and `r13`, and otherwise the displacement reads back.
This is proof-only evidence. -/
structure MemOperandBytes.Encodes (rex : Rex) (operand : MemOperandBytes) (rest : List UInt8) :
    Prop where
  /-- the mode is a memory mode -/
  modeLt : operand.mode < 3
  /-- the reg field fits three bits -/
  regLt : operand.reg < 8
  /-- REX.B is the high bit of the base -/
  rexB : rex.b = operand.mem.base.hi
  /-- mode 0 has no displacement bytes, a zero displacement and a base the mode allows -/
  noDisp : operand.mode = 0 →
    operand.mem.base.lo ≠ 5 ∧ operand.mem.disp = 0 ∧ operand.dispBytes = []
  /-- in modes 1 and 2 the displacement reads back from its bytes -/
  disp : operand.mode ≠ 0 →
    readSigned (if operand.mode = 1 then 1 else 4) (operand.dispBytes ++ rest) =
      some { value := operand.mem.disp, rest }

/-- A ModRM byte with a memory operand, its SIB byte and its displacement read back as the
operand, when its pieces are a consistent encoding. -/
theorem readModRM_modeMem (rex : Rex) (operand : MemOperandBytes) (rest : List UInt8)
    (encodes : operand.Encodes rex rest) :
    readModRM rex (modrm operand.mode operand.reg operand.mem.base.lo ::
        (sibBytes operand.mem.base ++ operand.dispBytes ++ rest)) =
      some { value := { reg := 8 * rex.r + operand.reg, ext := operand.reg,
                        operand := .mem operand.mem }, rest } := by
  -- the pieces as plain names, which `simp` and `omega` see through
  obtain ⟨reg, mem, mode, dispBytes⟩ := operand
  obtain ⟨hmode, hreg, hb, hzero, hdisp⟩ := encodes
  dsimp only at hmode hreg hb hzero hdisp ⊢
  have hlo := mem.base.lo_lt
  obtain ⟨hm, hf, hr⟩ := modrm_fields mode reg mem.base.lo ⟨by omega, hreg, hlo⟩
  -- the SIB byte is there exactly when the base is `rsp` or `r12`
  by_cases h4 : mem.base.lo = 4
  · have hbase : Reg.ofNum (8 * mem.base.hi + 4) = mem.base := h4 ▸ mem.base.ofNum_hi_lo
    rw [sibBytes, ite_eq_left h4]
    by_cases h0 : mode = 0
    · obtain ⟨-, hdisp0, hbytes⟩ := hzero h0
      subst h0
      simp [readModRM, hm, hf, hr.trans h4, hb, hbase, hbytes, ← hdisp0]
    · simp [readModRM, hm, hf, hr.trans h4, hb, hbase, h0, hdisp h0, show mode ≠ 3 by omega]
  · rw [sibBytes, ite_eq_right h4]
    by_cases h0 : mode = 0
    · obtain ⟨h5, hdisp0, hbytes⟩ := hzero h0
      subst h0
      simp [readModRM, hm, hf, hr, hb, h4, h5, hbytes, ← hdisp0]
    · simp [readModRM, hm, hf, hr, hb, h0, h4, hdisp h0, show mode ≠ 3 by omega]

/-- The bytes of a memory operand read back as the operand. -/
theorem readModRM_mem (rex : Rex) (reg : Nat) (mem : Mem) (tail rest : List UInt8)
    (hreg : reg < 8) (hb : rex.b = mem.base.hi) (enc : memBytes reg mem = some tail) :
    readModRM rex (tail ++ rest) =
      some { value := { reg := 8 * rex.r + reg, ext := reg, operand := .mem mem }, rest } := by
  unfold memBytes at enc
  -- one case for each displacement form
  split at enc
  · rename_i hzero
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hzero
    cases enc
    simpa using readModRM_modeMem rex ⟨reg, mem, 0, []⟩ rest
      ⟨show _ < 3 by simp, hreg, hb, fun _ => ⟨hzero.2, hzero.1, rfl⟩, by simp⟩
  split at enc
  · rename_i fits
    cases enc
    simpa using readModRM_modeMem rex ⟨reg, mem, 1, leSigned 1 mem.disp⟩ rest
      ⟨show _ < 3 by simp, hreg, hb, by simp, fun _ => readSigned_leSigned_one _ _ fits⟩
  split at enc
  · rename_i fits
    cases enc
    simpa using readModRM_modeMem rex ⟨reg, mem, 2, leSigned 4 mem.disp⟩ rest
      ⟨show _ < 3 by simp, hreg, hb, by simp, fun _ => readSigned_leSigned_four _ _ fits⟩
  · cases enc

/-- The REX bits a prefix encodes, as the decoder reads them. -/
def Prefix.rex (pre : Prefix) : Rex :=
  { present := pre.force || pre.w + pre.r + pre.b != 0, w := pre.w, r := pre.r, x := 0, b := pre.b }

/-- The decoder's reading of prefixes stops at the opcode byte `op` after the prefix `pre`: the
prefix's REX bits are single bits, and `op` is neither a REX prefix nor `0x66`. This is
proof-only evidence. -/
structure Prefix.StopsAt (pre : Prefix) (op : UInt8) : Prop where
  /-- REX.W is one bit -/
  wBit : pre.w ≤ 1
  /-- REX.R is one bit -/
  rBit : pre.r ≤ 1
  /-- REX.B is one bit -/
  bBit : pre.b ≤ 1
  /-- the opcode byte is not a REX prefix -/
  notRex : op.toNat / 16 ≠ 4
  /-- the opcode byte is not the operand-size prefix -/
  not66 : op.toNat ≠ 0x66

/-- The decoder decodes the opcode byte `op` after the prefix `pre` as an opcode: the reading of
prefixes stops at it, and the bytes do not start with the `0x31` of `div`. This is proof-only
evidence. -/
structure Prefix.DecodesAt (pre : Prefix) (op : UInt8) : Prop extends pre.StopsAt op where
  /-- the first byte is not the `0x31` of `div`, because a REX.W prefix comes first or the opcode
  is another -/
  notDiv : op.toNat ≠ 0x31 ∨ pre.w = 1

/-- `Prefix.StopsAt` as its facts, so that `simp` proves it as a side condition. -/
@[simp] theorem Prefix.stopsAt_iff (pre : Prefix) (op : UInt8) :
    pre.StopsAt op ↔ pre.w ≤ 1 ∧ pre.r ≤ 1 ∧ pre.b ≤ 1 ∧ op.toNat / 16 ≠ 4 ∧ op.toNat ≠ 0x66 :=
  ⟨fun h => ⟨h.wBit, h.rBit, h.bBit, h.notRex, h.not66⟩,
    fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩⟩

/-- `Prefix.DecodesAt` as its facts, so that `simp` proves it as a side condition. -/
@[simp] theorem Prefix.decodesAt_iff (pre : Prefix) (op : UInt8) :
    pre.DecodesAt op ↔ pre.StopsAt op ∧ (op.toNat ≠ 0x31 ∨ pre.w = 1) :=
  ⟨fun h => ⟨h.toStopsAt, h.notDiv⟩, fun h => ⟨h.1, h.2⟩⟩

/-- The prefixes of an instruction read back, when the reading stops at the opcode's first
byte. -/
theorem readPrefixes_bytes (pre : Prefix) (op : UInt8) (tail : List UInt8)
    (stops : pre.StopsAt op) :
    readPrefixes (pre.bytes ++ op :: tail) =
      { value := { opsize := pre.opsize, rex := pre.rex }, rest := op :: tail } := by
  obtain ⟨hw, hr, hb, hrex, h66⟩ := stops
  have hbyte : (0x40 + 8 * pre.w + 4 * pre.r + pre.b) % 256 =
      0x40 + 8 * pre.w + 4 * pre.r + pre.b := by omega
  have hfields : (0x40 + 8 * pre.w + 4 * pre.r + pre.b) / 16 = 4 ∧
      (0x40 + 8 * pre.w + 4 * pre.r + pre.b) / 8 % 2 = pre.w ∧
      (0x40 + 8 * pre.w + 4 * pre.r + pre.b) / 4 % 2 = pre.r ∧
      (0x40 + 8 * pre.w + 4 * pre.r + pre.b) / 2 % 2 = 0 ∧
      (0x40 + 8 * pre.w + 4 * pre.r + pre.b) % 2 = pre.b ∧
      0x40 + 8 * pre.w + 4 * pre.r + pre.b ≠ 0x66 := by omega
  -- whether `0x66` is there, then whether a REX prefix is there
  by_cases hpresent : (pre.force || pre.w + pre.r + pre.b != 0) = true
  · cases hsize : pre.opsize <;>
      simp [Prefix.bytes, Prefix.rex, hsize, hpresent, readPrefixes, readRex, hbyte, hfields]
  · have hzero : pre.force = false ∧ pre.w = 0 ∧ pre.r = 0 ∧ pre.b = 0 := by
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Decidable.not_not,
        Bool.not_eq_true] at hpresent
      exact ⟨hpresent.1, by omega, by omega, by omega⟩
    cases hsize : pre.opsize <;>
      simp [Prefix.bytes, Prefix.rex, hsize, readPrefixes, readRex, hrex, h66, hzero]

/-- An instruction whose bytes start with prefixes and then an opcode decodes as its opcode with
those prefixes, when the decoder decodes that byte as an opcode. -/
theorem decodeParsed_prefix (pre : Prefix) (op : UInt8) (tail : List UInt8)
    (decodes : pre.DecodesAt op) :
    decodeParsed (pre.bytes ++ op :: tail) =
      decodeOpcode { opsize := pre.opsize, rex := pre.rex } (op :: tail) := by
  have hw : pre.w ≤ 1 := decodes.wBit
  have hr : pre.r ≤ 1 := decodes.rBit
  have hb : pre.b ≤ 1 := decodes.bBit
  have h31 : op.toNat ≠ 0x31 ∨ pre.w = 1 := decodes.notDiv
  have hprefixes := readPrefixes_bytes pre op tail decodes.toStopsAt
  -- the first byte is `0x66`, a REX prefix or the opcode, so it is not the `0x31` of `div`
  have hfirst : ∀ first second rest, pre.bytes ++ op :: tail = first :: second :: rest →
      first.toNat ≠ 0x31 := by
    intro first second rest heq
    unfold Prefix.bytes at heq
    have : (UInt8.ofNat (0x40 + 8 * pre.w + 4 * pre.r + pre.b)).toNat =
        0x40 + 8 * pre.w + 4 * pre.r + pre.b := toNat_ofNat_of_lt (by omega)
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
  have hlo := mem.base.lo_lt
  unfold memBytes at enc
  -- mode 0 only for a base other than `rbp` and `r13`, and modes 1 and 2 otherwise
  split at enc
  · rename_i hzero
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hzero
    obtain ⟨hm, -, hr⟩ := modrm_fields 0 reg mem.base.lo ⟨by omega, hreg, hlo⟩
    cases enc
    simp [isRipModRM, hm, hr, hzero.2]
  split at enc
  · obtain ⟨hm, -, -⟩ := modrm_fields 1 reg mem.base.lo ⟨by omega, hreg, hlo⟩
    cases enc
    simp [isRipModRM, hm]
  split at enc
  · obtain ⟨hm, -, -⟩ := modrm_fields 2 reg mem.base.lo ⟨by omega, hreg, hlo⟩
    cases enc
    simp [isRipModRM, hm]
  · cases enc

/-- The bytes of an instruction with a memory operand: prefixes, opcode, then the operand. -/
theorem memForm_some {pre : Prefix} {opcode : List UInt8} {reg : Reg} {mem : Mem}
    {bytes : List UInt8} (enc : memForm pre opcode reg mem = some bytes) :
    ∃ tail, memBytes reg.lo mem = some tail ∧
      bytes = Prefix.bytes { pre with r := reg.hi, b := mem.base.hi } ++ (opcode ++ tail) := by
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
  case movRR dst src =>
    cases enc
    simp [regForm, decodeParsed_prefix, decodeOpcode, readModRM_reg, decodeRegForm, Prefix.rex]
  case load64 dst src | load32 dst src | load16 dst src | load8 dst src | lea dst src =>
    obtain ⟨tail, htail, rfl⟩ := memForm_some enc
    simp [decodeParsed_prefix, decodeOpcode, readModRM_mem (enc := htail), decodeMemForm,
      Prefix.rex, memBytes_not_rip (enc := htail)]
  case store64 dst src | store32 dst src | store16 dst src | store8 dst src =>
    obtain ⟨tail, htail, rfl⟩ := memForm_some enc
    simp [decodeParsed_prefix, decodeOpcode, readModRM_mem (enc := htail), decodeMemForm,
      Prefix.rex]
    -- `store8` of `spl` to `dil` forces a REX prefix, which the decoder asks for
    try (intro hneeds hnot; simp [hneeds] at hnot)
  case aluRR op dst src =>
    cases enc
    cases op <;>
      simp [regForm, decodeParsed_prefix, decodeOpcode, readModRM_reg, decodeRegForm, Prefix.rex,
        AluOp.opcodeRM, AluOp.ofOpcodeRM]
  case imulRR dst src | testRR dst src | notR dst | shiftCL op dst =>
    cases enc
    try cases op
    all_goals simp [regForm, decodeParsed_prefix, decodeOpcode, readModRM_reg, decodeRegForm,
      Prefix.rex, ShiftOp.ext, ShiftOp.ofExt]
  case push src =>
    cases enc
    obtain ⟨hval, hval', hdiv, hmod, h16⟩ := opcodeReg_fields 0x50 src (by decide) (by decide)
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [decodeParsed_prefix _ _ _ ⟨⟨by simp, by simp, by simp, by omega, by omega⟩,
      .inl (by omega)⟩]
    simp [decodeOpcode, Prefix.rex, hval', hdiv, hmod]
  case pop src =>
    cases enc
    obtain ⟨hval, hval', hdiv, hmod, h16⟩ := opcodeReg_fields 0x58 src (by decide) (by decide)
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [decodeParsed_prefix _ _ _ ⟨⟨by simp, by simp, by simp, by omega, by omega⟩,
      .inl (by omega)⟩]
    simp [decodeOpcode, Prefix.rex, hval', hdiv, hmod]
  case ret | syscall =>
    cases enc
    cases rest <;> simp [decodeParsed, readPrefixes, readRex, decodeOpcode]
  case label | jmp | jcc | call | leaSym => cases enc
  case movRI dst imm =>
    simp only [encodeInstr, encodeMovImm] at enc
    obtain ⟨hval, hval', hdiv, hmod, h16⟩ := opcodeReg_fields 0xB8 dst (by decide) (by decide)
    -- the 32-bit move, the sign-extended move, then `movabs`
    split at enc
    · rename_i hsmall
      cases enc
      simp only [List.append_assoc, List.cons_append, List.nil_append]
      rw [decodeParsed_prefix _ _ _ ⟨⟨by simp, by simp, by simp, by omega, by omega⟩,
        .inl (by omega)⟩]
      simp [decodeOpcode, Prefix.rex, hval', hdiv, hmod, readLE_leBytes, Nat.mod_eq_of_lt hsmall]
    split at enc
    · rename_i hsmall hsigned
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hsigned
      cases enc
      simp [regForm, decodeParsed_prefix, decodeOpcode, readModRM_reg, decodeRegForm, Prefix.rex,
        readSigned, readLE_leBytes]
      split <;> omega
    split at enc
    · rename_i hsmall hsigned hfits
      cases enc
      simp only [List.append_assoc, List.cons_append, List.nil_append]
      rw [decodeParsed_prefix _ _ _ ⟨⟨by simp, by simp, by simp, by omega, by omega⟩,
        .inl (by omega)⟩]
      simp [decodeOpcode, Prefix.rex, hval', hdiv, hmod, readLE_leBytes,
        Nat.mod_eq_of_lt (show imm < 256 ^ 8 from hfits)]
    · cases enc
  case aluRI op dst imm =>
    simp only [encodeInstr, encodeAluImm] at enc
    have hext : AluOp.ofExt op.ext = some op := by cases op <;> rfl
    -- an 8-bit immediate, the short form for `rax`, then a 32-bit immediate
    split at enc
    · rename_i fits
      cases enc
      simp [regForm, decodeParsed_prefix, decodeOpcode, readModRM_reg, decodeRegForm, Prefix.rex,
        hext, readSigned_leSigned_one _ _ fits]
    split at enc
    · rename_i _ fits
      split at enc
      · rename_i hrax
        cases enc
        subst hrax
        cases op <;>
          simp [decodeParsed, readPrefixes, readRex, decodeOpcode, AluOp.ext, AluOp.ofExt,
            readSigned_leSigned_four _ _ fits]
      · cases enc
        simp [regForm, decodeParsed_prefix, decodeOpcode, readModRM_reg, decodeRegForm,
          Prefix.rex, hext, readSigned_leSigned_four _ _ fits]
    · cases enc
  case shiftI op dst amount =>
    simp only [encodeInstr] at enc
    have hext : ShiftOp.ofExt op.ext = some op := by cases op <;> rfl
    split at enc
    · rename_i hone
      cases enc
      subst hone
      simp [regForm, decodeParsed_prefix, decodeOpcode, readModRM_reg, decodeRegForm, Prefix.rex,
        hext]
    split at enc
    · rename_i hone hsmall
      cases enc
      simp [regForm, decodeParsed_prefix, decodeOpcode, readModRM_reg, decodeRegForm, Prefix.rex,
        hext, readLE, Nat.mod_eq_of_lt (show amount < 256 by omega)]
    · cases enc
  case div src =>
    cases enc
    simp [decodeParsed, regForm, decodeDivTail, readPrefixes_bytes, readModRM_reg, Prefix.rex]
  case setcc c dst =>
    cases enc
    cases c <;>
      simp [regForm, decodeParsed_prefix, decodeOpcode, readModRM_reg, Prefix.rex, Cond.code,
        Cond.ofCode, decodeSetccTail, readPrefixes_bytes, Reg.num_eq] <;>
      -- the byte registers `spl` to `dil` force a REX prefix, which the decoder asks for
      intro hneeds hnot <;> simp [hneeds] at hnot

/-- An instruction without prefixes decodes as its opcode, when it does not start with the `0x31`
of `div`. -/
theorem decodeParsed_noPrefix (op : UInt8) (tail : List UInt8)
    (decodes : Prefix.DecodesAt {} op) :
    decodeParsed (op :: tail) =
      decodeOpcode { opsize := false, rex := { present := false, w := 0, r := 0, x := 0, b := 0 } }
        (op :: tail) :=
  decodeParsed_prefix {} op tail decodes

/-- Decoding the bytes of an encoded machine instruction, followed by any bytes, gives the
instruction and the bytes after it. -/
theorem decodeParsed_encode (instr : MachInstr) (bytes rest : List UInt8)
    (enc : encode instr = some bytes) :
    decodeParsed (bytes ++ rest) = some { value := instr, rest } := by
  cases instr with
  | plain instr => exact decodeParsed_encodeInstr instr bytes rest enc
  | jmpRel offset =>
    simp only [encode] at enc
    split at enc
    · rename_i fits
      cases enc
      simp [decodeParsed_noPrefix, decodeOpcode, readSigned_leSigned_one _ _ fits]
    split at enc
    · rename_i fits
      cases enc
      simp [decodeParsed_noPrefix, decodeOpcode, readSigned_leSigned_four _ _ fits]
    · cases enc
  | jccRel c offset =>
    simp only [encode] at enc
    split at enc
    · rename_i fits
      cases enc
      cases c <;>
        simp [decodeParsed_noPrefix, decodeOpcode, Cond.code, Cond.ofCode,
          readSigned_leSigned_one _ _ fits]
    split at enc
    · rename_i fits
      cases enc
      cases c <;>
        simp [decodeParsed_noPrefix, decodeOpcode, Cond.code, Cond.ofCode,
          readSigned_leSigned_four _ _ fits]
    · cases enc
  | callRel offset =>
    simp only [encode] at enc
    split at enc
    · rename_i fits
      cases enc
      simp [decodeParsed_noPrefix, decodeOpcode, readSigned_leSigned_four _ _ fits]
    · cases enc
  | leaRel dst offset =>
    simp only [encode] at enc
    split at enc
    · rename_i fits
      cases enc
      obtain ⟨hm, hf, hr⟩ := modrm_fields 0 dst.lo 5 ⟨by omega, dst.lo_lt, by omega⟩
      simp [leaRelPrefix, decodeParsed_prefix, decodeOpcode, isRipModRM, Prefix.rex, hm, hf, hr,
        readSigned_leSigned_four _ _ fits]
    · cases enc

/-- Decoding the bytes of an encoded machine instruction, followed by any bytes, gives the
instruction and the number of its bytes. -/
theorem decode_encode (instr : MachInstr) (bytes rest : List UInt8)
    (enc : encode instr = some bytes) :
    decode (bytes ++ rest) = some { instr, length := bytes.length } := by
  simp [decode, decodeParsed_encode instr bytes rest enc]

end Millipede.X64

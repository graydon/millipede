module

public import Millipede.Target.X86.Exec

@[expose] public section

/-!
# The laws of the i386 ISA model

This module proves that the i386 encoder and decoder agree and that execution respects memory
permissions and changes only what an instruction names. `decode_encode` says that decoding the
encoding of any instruction, followed by any bytes, gives back the instruction and its length.
`decode_spec` says the decoder accepts only canonical encodings, and every encoding is 1 to 15
bytes long.

`exec_respects` says memory changes only by stores to writable memory and the trace only grows,
provided the system-call handler does the same. The frame law of `Isa.Laws` is stated over the
register locations `Loc`, which are the eight general registers, `eip` and the flags, read as
the word `Flags.bits` of the x64 model.
-/

namespace Millipede.X86

open X64 (modrm le32 get32 get32_le32 modrm_mod modrm_reg modrm_rm Flags Cond)

/-! ## The codec -/

theorem Reg.ofBits_and (b : UInt8) : Reg.ofBits (b &&& 7) = Reg.ofBits b := by
  simp [Reg.ofBits, UInt8.and_assoc]

theorem Reg.ofBits_modrm (md reg : UInt8) (r : Reg) (h1 : md < 4) (h2 : reg < 8) :
    Reg.ofBits (modrm md reg r.lo) = r := by
  rw [← Reg.ofBits_and, modrm_rm md reg r.lo h1 h2 r.lo_lt, Reg.ofBits_lo]

/-- A register operand is read back, for any 3-bit `reg` field. -/
theorem parseModRM_reg (reg : UInt8) (r : Reg) (rest : List UInt8) (h : reg < 8) :
    parseModRM (encModRM reg (.reg r) ++ rest) = some (reg, .reg r, rest) := by
  have := r.lo_lt
  simp [encModRM, parseModRM, modrm_mod, modrm_reg, h, this, Reg.ofBits_modrm]

/-- A memory operand, with its SIB byte and displacement, is read back, for any 3-bit `reg`
field. -/
theorem parseModRM_mem (reg : UInt8) (m : Mem) (rest : List UInt8) (h : reg < 8) :
    parseModRM (encModRM reg (.mem m) ++ rest) = some (reg, .mem m, rest) := by
  rcases m with ⟨b, d⟩ | ⟨b, ⟨i, hi⟩, sc, d⟩ | d
  · have := b.lo_lt
    by_cases h4 : b = .esp
    · subst h4
      have e1 : Reg.ofBits ((0x24 : UInt8) >>> 3) = .esp := by decide
      have e2 : Reg.ofBits (0x24 : UInt8) = .esp := by decide
      simp [encModRM, parseModRM, sibMem, modrm_mod, modrm_reg, modrm_rm, h, e1, e2, Reg.lo]
    · have h4' : b.lo ≠ 4 := by cases b <;> simp_all [Reg.lo]
      simp [encModRM, parseModRM, modrm_mod, modrm_reg, modrm_rm, h, this, h4, h4', Reg.ofBits_modrm]
  · have := b.lo_lt
    have := i.lo_lt
    have := sc.bits_lt
    have hs : ∀ x : UInt8, x < 4 → ∀ y z : UInt8, y < 8 → z < 8 →
        Reg.ofBits (modrm x y z >>> 3) = Reg.ofBits y ∧ Reg.ofBits (modrm x y z) = Reg.ofBits z ∧
        Scale.ofBits (modrm x y z >>> 6) = Scale.ofBits x := by
      intro x hx y z hy hz
      have h1 := modrm_reg x y z hx hy hz
      have h2 := modrm_rm x y z hx hy hz
      have h3 := modrm_mod x y z hx hy hz
      refine ⟨?_, ?_, ?_⟩
      · rw [show Reg.ofBits (modrm x y z >>> 3) = Reg.ofBits ((modrm x y z >>> 3) &&& 7) by
          simp [Reg.ofBits, UInt8.and_assoc], h1]
      · rw [show Reg.ofBits (modrm x y z) = Reg.ofBits (modrm x y z &&& 7) by
          simp [Reg.ofBits, UInt8.and_assoc], h2]
      · rw [h3]
    obtain ⟨s1, s2, s3⟩ := hs sc.bits ‹_› i.lo b.lo ‹_› ‹_›
    simp [encModRM, parseModRM, sibMem, modrm_mod, modrm_reg, modrm_rm, *]
  · simp [encModRM, parseModRM, modrm_mod, modrm_reg, h]

attribute [local simp] parseModRM_reg parseModRM_mem Reg.lo_lt Alu.digit_lt Shift.digit_lt

/-- The lenient parser recovers every instruction from its encoding, whatever follows it. -/
theorem parse_encode (i : Instr) (rest : List UInt8) : parse (encode i ++ rest) = some i := by
  cases i
  case setcc c d => cases c <;> cases d <;> rfl
  case movRI d _ | push d | pop d => cases d <;> simp [encode, parse] <;> rfl
  case jcc c _ => cases c <;> simp +decide [X64.Cond.code, encode, parse, parse0F] <;> rfl
  case jcc8 c _ => cases c <;> simp +decide [X64.Cond.code, encode, parse] <;> rfl
  case aluRR op _ _ =>
    cases op <;> simp +decide [encode, parse, parseModRMReg, Alu.rr, Alu.digit, Alu.ofDigit]
  case aluRM op _ _ =>
    cases op <;> simp +decide [encode, parse, parseModRMMem, Alu.rm, Alu.digit, Alu.ofDigit]
  all_goals simp +decide [encode, parse, parse0F, parseModRMMem, parseModRMReg]

/-- Decoding inverts encoding, for every instruction and any trailing bytes. -/
theorem decode_encode (i : Instr) (rest : List UInt8) :
    decode (encode i ++ rest) = some (i, (encode i).length) := by
  simp [decode, parse_encode]

/-- Only canonical encodings decode, so the decoded bytes are exactly the encoding of the
decoded instruction. -/
theorem decode_spec {bs : List UInt8} {i : Instr} {n : Nat} (h : decode bs = some (i, n)) :
    n = (encode i).length ∧ bs = encode i ++ bs.drop n := by
  unfold decode at h
  split at h
  · split at h
    · rename_i ht
      cases h
      refine ⟨rfl, ?_⟩
      conv => lhs; rw [← List.take_append_drop (encode i).length bs]
      rw [ht]
    · cases h
  · cases h

/-- A ModRM encoding, with its SIB byte and displacement, is 1 to 6 bytes long. -/
theorem encModRM_length (reg : UInt8) (rm : RM) :
    1 ≤ (encModRM reg rm).length ∧ (encModRM reg rm).length ≤ 6 := by
  rcases rm with r | (⟨b, d⟩ | ⟨b, i, sc, d⟩ | d) <;> simp [encModRM, le32]
  split <;> simp

/-- Every encoding is 1 to 15 bytes long. -/
theorem encode_length (i : Instr) : 0 < (encode i).length ∧ (encode i).length ≤ 15 := by
  have := encModRM_length
  cases i <;> simp [encode, le32] <;> grind

/-- A decoded instruction uses at least one and at most the available bytes. -/
theorem decode_length {bs : List UInt8} {i : Instr} {n : Nat} (h : decode bs = some (i, n)) :
    0 < n ∧ n ≤ bs.length := by
  obtain ⟨hn, hb⟩ := decode_spec h
  refine ⟨hn ▸ (encode_length i).1, ?_⟩
  rw [hb, List.length_append]; omega

/-! ## Execution -/

/-- Unfolds one successful `exec` into equations about the new state. -/
local macro "exec_cases" h:ident : tactic => `(tactic| (
  simp only [exec, State.withRegs, State.jump, Option.bind_eq_some_iff,
    Option.map_eq_some_iff, Option.some.injEq] at $h:ident
  repeat' split at $h:ident
  all_goals first
    | (obtain ⟨_, _, e⟩ := $h:ident; subst e)
    | subst $h:ident
    | cases $h:ident))

/-- Execution respects memory permissions and only extends the trace, given a system-call
handler that does the same. -/
theorem exec_respects (trap : State → Option State) (i : Instr) (n : Nat) (s s' : State)
    (ht : ∀ t t', trap t = some t' → t.Respects t') (h : exec trap i n s = some s') :
    s.Respects s' := by
  cases i <;> simp only [exec, State.withRegs, State.jump, Option.bind_eq_some_iff,
    Option.map_eq_some_iff, Option.some.injEq] at h
  all_goals (repeat' split at h)
  all_goals first
    | (obtain ⟨_, hm, rfl⟩ := h; exact ⟨Memory.writeWord_frame hm, List.prefix_refl _⟩)
    | (obtain ⟨_, hm, rfl⟩ := h; exact (ht _ _ hm : s.Respects _))
    | (obtain ⟨_, _, rfl⟩ := h; exact ⟨Memory.Frame.refl _, List.prefix_refl _⟩)
    | (subst h; exact ⟨Memory.Frame.refl _, List.prefix_refl _⟩)
    | (cases h <;> exact ⟨Memory.Frame.refl _, List.prefix_refl _⟩)

/-- The general registers an instruction may write, apart from the effect of `int 0x80`, which
the ABI defines. -/
def Instr.writes : Instr → List Reg
  | .movRR d _ | .movRI d _ | .load d _ | .load8 d _ | .load16 d _ | .lea d _ | .imul d _
  | .imulI d _ _ | .shiftI _ d _ | .shiftCL _ d | .movzx d _ => [d]
  | .setcc _ d => [d.byteBase]
  | .aluRR op d _ | .aluRI op d _ | .aluRM op d _ => if op.writes then [d] else []
  | .mul _ | .div _ => [.eax, .edx]
  | .call _ | .ret | .push _ => [.esp]
  | .pop r => [.esp, r]
  | .store .. | .store8 .. | .store16 .. | .jcc .. | .jcc8 .. | .jmp _ | .jmp8 _ | .int80 => []

/-- Whether the instruction stores to memory. -/
def Instr.stores : Instr → Bool
  | .store .. | .store8 .. | .store16 .. | .call _ | .push _ => true
  | _ => false

/-- Whether the instruction may change the flags. -/
def Instr.setsFlags : Instr → Bool
  | .aluRR .. | .aluRI .. | .aluRM .. | .imul .. | .imulI .. | .mul _ | .shiftI .. | .shiftCL .. =>
    true
  | _ => false

/-- Whether the instruction is the system-call instruction `int 0x80`. -/
def Instr.isTrap : Instr → Bool
  | .int80 => true
  | _ => false

/-- An instruction other than `int 0x80` changes no general register outside `i.writes`. -/
theorem exec_gpr {trap : State → Option State} {i : Instr} {n : Nat} {s s' : State}
    (hi : i.isTrap = false) (h : exec trap i n s = some s') :
    ∀ r, r ∉ i.writes → s'.regs.gpr r = s.regs.gpr r := by
  intro r hr
  cases i <;> simp only [Instr.isTrap, Bool.true_eq_false] at hi <;> exec_cases h <;>
    simp_all [Instr.writes, Regs.set, Regs.setByte]

/-- An instruction other than `int 0x80` does not touch the world. -/
theorem exec_world {trap : State → Option State} {i : Instr} {n : Nat} {s s' : State}
    (hi : i.isTrap = false) (h : exec trap i n s = some s') : s'.world = s.world := by
  cases i <;> simp only [Instr.isTrap, Bool.true_eq_false] at hi <;> exec_cases h <;> simp_all

/-- Among the instructions other than `int 0x80`, only the stores, `call` and `push` change
memory. -/
theorem exec_mem {trap : State → Option State} {i : Instr} {n : Nat} {s s' : State}
    (hi : i.isTrap = false) (hs : i.stores = false) (h : exec trap i n s = some s') :
    s'.mem = s.mem := by
  cases i <;> simp only [Instr.isTrap, Instr.stores, Bool.true_eq_false] at hi hs <;>
    exec_cases h <;> simp_all

/-- Only the ALU operations, the multiplications and the shifts change the flags. -/
theorem exec_flags {trap : State → Option State} {i : Instr} {n : Nat} {s s' : State}
    (hi : i.isTrap = false) (hs : i.setsFlags = false) (h : exec trap i n s = some s') :
    s'.regs.flags = s.regs.flags := by
  cases i <;> simp only [Instr.isTrap, Instr.setsFlags, Bool.true_eq_false] at hi hs <;>
    exec_cases h <;> simp_all [Regs.setByte]

/-! ## The frame law of `Isa.Laws` -/

/-- The locations of the i386 register file. -/
inductive Loc where
  | gpr (r : Reg)
  | eip
  | flags
deriving DecidableEq, Repr

/-- Reads a location, a register zero-extended and the flags as `Flags.bits`. -/
def Loc.get (r : Regs) : Loc → UInt64
  | .gpr x => (r.gpr x).toUInt64
  | .eip => r.eip.toUInt64
  | .flags => r.flags.bits

theorem toUInt64_inj {a b : UInt32} (h : a.toUInt64 = b.toUInt64) : a = b := by
  have := congrArg UInt64.toNat h
  simp only [UInt32.toNat_toUInt64] at this
  exact UInt32.toNat_inj.mp this

/-- Two register files that agree at every location are equal. -/
theorem regs_ext {r r' : Regs} (h : ∀ l, Loc.get r l = Loc.get r' l) : r = r' := by
  obtain ⟨g, p, f⟩ := r
  obtain ⟨g', p', f'⟩ := r'
  have hg : g = g' := funext fun x => toUInt64_inj (h (.gpr x))
  have hp : p = p' := toUInt64_inj (h .eip)
  have hf : f = f' := X64.Flags.bits_inj (h .flags)
  subst hg hp hf; rfl

/-- The locations an instruction may write, which are `eip`, its `writes`, and the flags if it
sets them. -/
def Instr.regWrites (i : Instr) : List Loc :=
  .eip :: (i.writes.map Loc.gpr ++ if i.setsFlags then [Loc.flags] else [])

/-- The memory ranges an instruction may store to, given the registers before it. -/
def Instr.memWrites (i : Instr) (_n : Nat) (r : Regs) : List (UInt64 × Nat) :=
  match i with
  | .store m _ => [(addr (m.addr r), 4)]
  | .store8 m _ => [(addr (m.addr r), 1)]
  | .store16 m _ => [(addr (m.addr r), 2)]
  | .call _ | .push _ => [(addr (r.gpr .esp - 4), 4)]
  | _ => []

/-- An instruction other than the trap changes no location outside `Instr.regWrites`. -/
theorem exec_regs {trap : State → Option State} {i : Instr} {n : Nat} {s s' : State}
    (hi : i.isTrap = false) (h : exec trap i n s = some s') :
    ∀ l, l ∉ i.regWrites → Loc.get s'.regs l = Loc.get s.regs l := by
  intro l hl
  cases l with
  | gpr r =>
    simp only [Loc.get]
    rw [exec_gpr hi h r fun hr => hl (by simp [Instr.regWrites, hr])]
  | eip => exact absurd (by simp [Instr.regWrites]) hl
  | flags =>
    cases hf : i.setsFlags
    · show s'.regs.flags.bits = s.regs.flags.bits
      rw [exec_flags hi hf h]
    · exact absurd (by simp [Instr.regWrites, hf]) hl

/-- An instruction other than the trap changes only the bytes in `memWrites`. -/
theorem exec_bytes {trap : State → Option State} {i : Instr} {n : Nat} {s s' : State}
    (hi : i.isTrap = false) (h : exec trap i n s = some s') (a : UInt64)
    (ha : ∀ w ∈ i.memWrites n s.regs, ¬ Memory.InRange w.1 w.2 a) :
    s'.mem.bytes a = s.mem.bytes a := by
  cases hst : i.stores
  · rw [exec_mem hi hst h]
  · cases i <;> simp only [Instr.stores, Bool.false_eq_true] at hst <;>
      simp only [Instr.memWrites, List.mem_singleton, forall_eq] at ha <;>
      simp only [exec, Option.map_eq_some_iff] at h <;>
      obtain ⟨_, hm, rfl⟩ := h <;>
      exact Memory.writeWord_outside hm ha

/-- The system call's memory and world are the handler's. -/
theorem exec_trap {trap : State → Option State} {i : Instr} {n : Nat} {s s' : State}
    (hi : i.isTrap = true) (h : exec trap i n s = some s') :
    ∃ t, trap s = some t ∧ s'.mem = t.mem ∧ s'.world = t.world := by
  cases i <;> simp only [Instr.isTrap, Bool.false_eq_true] at hi
  simp only [exec, Option.map_eq_some_iff] at h
  obtain ⟨t, ht, rfl⟩ := h
  exact ⟨t, ht, rfl, rfl⟩

end Millipede.X86

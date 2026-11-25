module

public import Millipede.Target.RV64.Isa
public import Millipede.Compile.AssembleWord

@[expose] public section

/-!
# RV64 as a fixed-width ISA for the assembler

`W` describes the RV64 model to the assembler of fixed-width ISAs. The word of an encodable
instruction is `encN`, and a word decodes by `decodeWord`. A conditional branch carries the fixup
`rvB12`, `jal` carries `rvJ20`, `auipc` carries `rvHi20`, and an `addi` or `jalr` carries `rvLo12`,
so a symbol's address is `auipc d, hi; addi d, d, lo` and a far call is `auipc ra, hi;
jalr ra, lo(ra)`.

Inserting a field value into the word of a fixable instruction gives the word of the same
instruction with that immediate, which `W_laws` uses to prove that the result decodes. The
assembler `asm` and its laws `asm_laws` then follow from the shared assembler of word ISAs.
-/

namespace Millipede.RV64

/-- The instruction word of an encodable instruction. -/
def word (i : Instr) : Option Nat := if i.valid then some (encN i) else none

/-- The instruction of a 32-bit word. -/
def ofWord (w : Nat) : Option Instr := if w < 2 ^ 32 then decodeWord (BitVec.ofNat 32 w) else none

/-- The instructions that carry each fixup. -/
def fixable : Fixup → Instr → Bool
  | .rvB12, .branch .. => true
  | .rvJ20, .jal .. => true
  | .rvHi20, .auipc .. => true
  | .rvLo12, .opImm .addi .. => true
  | .rvLo12, .jalr .. => true
  | _, _ => false

/-- The RV64 model as a fixed-width ISA. -/
def W : Asm.WordIsa := ⟨isa, word, ofWord, fixable⟩

/-- The symbolic layer of RV64. -/
abbrev arch : Asm.Arch := Asm.wordArch W

/-- The RV64 assembler. -/
abbrev asm : Asm.Assembler arch := Asm.wordAsm W

theorem ofWord_encN {i : Instr} (h : i.valid = true) : ofWord (encN i) = some i := by
  have := encN_lt i
  simp only [ofWord, this, ite_true]
  rw [show BitVec.ofNat 32 (encN i) = encode i from rfl]
  exact decodeWord_encode h

theorem decodeWord_some {w : BitVec 32} {i : Instr} (h : decodeWord w = some i) :
    i.valid = true ∧ encode i = w := by
  unfold decodeWord at h
  cases hp : parse w.toNat with
  | none => simp [hp] at h
  | some i' =>
    simp only [hp, Option.bind_some] at h
    split at h
    · cases h; rename_i hv; simp only [Bool.and_eq_true, beq_iff_eq] at hv; exact hv
    · cases h

theorem rvB_encB (v : Nat) : Millipede.rvB v = encB (BitVec.ofNat 12 v) := by
  simp only [Millipede.rvB, encB, BitVec.toNat_ofNat]; omega

theorem rvJ_encJ (v : Nat) : Millipede.rvJ v = encJ (BitVec.ofNat 20 v) := by
  simp only [Millipede.rvJ, encJ, BitVec.toNat_ofNat]; omega

/-- Inserting a field value into the word of a fixable instruction gives the word of an
encodable instruction. -/
theorem insert_word {k : Fixup} {i : Instr} (hf : fixable k i = true) (v : Nat) :
    ∃ i', i'.valid = true ∧ k.insert (encN i) v = encN i' := by
  cases k <;> cases i <;> simp only [fixable, Bool.false_eq_true] at hf
  case rvB12.branch c s t imm =>
    refine ⟨.branch c s t (BitVec.ofNat 12 v), rfl, ?_⟩
    have := encB_spec imm
    have := c.bits.isLt; have := s.isLt; have := t.isLt
    simp only [Fixup.insert, encN, rvB_encB]; omega
  case rvJ20.jal d imm =>
    refine ⟨.jal d (BitVec.ofNat 20 v), rfl, ?_⟩
    have := encJ_spec imm; have := d.isLt
    simp only [Fixup.insert, encN, rvJ_encJ]; omega
  case rvHi20.auipc d imm =>
    refine ⟨.auipc d (BitVec.ofNat 20 v), rfl, ?_⟩
    have := d.isLt; have := imm.isLt
    simp only [Fixup.insert, encN, BitVec.toNat_ofNat]; omega
  case rvLo12.opImm op d s imm =>
    cases op <;> simp only [fixable, Bool.false_eq_true] at hf
    refine ⟨.opImm .addi d s (BitVec.ofNat 12 v), rfl, ?_⟩
    have := d.isLt; have := s.isLt; have := imm.isLt
    simp only [Fixup.insert, encN, BitVec.toNat_ofNat, ImmOp.bits]; omega
  case rvLo12.jalr d s imm =>
    refine ⟨.jalr d s (BitVec.ofNat 12 v), rfl, ?_⟩
    have := d.isLt; have := s.isLt; have := imm.isLt
    simp only [Fixup.insert, encN, BitVec.toNat_ofNat]; omega

/-- The laws of `W`. -/
theorem W_laws : W.Laws where
  isa := laws
  encode_word i := by
    show (if i.valid then some (bytes i) else none) = (word i).map (natBytes 4)
    unfold word bytes; split
    · exact congrArg (fun n => some (natBytes 4 n)) (encode_toNat _)
    · rfl
  word_lt i w h := by
    simp only [W, word] at h; split at h <;> cases h; exact encN_lt i
  word_ofWord w i h := by
    simp only [W, ofWord] at h
    split at h
    · rename_i hw
      obtain ⟨hv, he⟩ := decodeWord_some h
      show word _ = _
      simp only [word, hv, ite_true, Option.some.injEq]
      have := congrArg BitVec.toNat he
      have h2 : (BitVec.ofNat 32 w).toNat = w := by simp [Nat.mod_eq_of_lt hw]
      exact (encode_toNat (i : Instr)).symm.trans (this.trans h2)
    · cases h
  ofWord_fix k i w v hf hw := by
    simp only [W, word] at hw hf
    split at hw <;> cases hw
    obtain ⟨i', hv, he⟩ := insert_word hf v
    show (ofWord _).isSome = true
    rw [he, ofWord_encN hv]; rfl

/-- The RV64 assembler satisfies the assembler laws. -/
theorem asm_laws : asm.Laws := Asm.wordAsm_laws W_laws

end Millipede.RV64

module

public import Std.Tactic.Do

/-!
# Fixed-width instruction encodings

The pieces of an encoder and decoder that instruction sets of 32-bit little-endian words share.
An instruction set lists its forms in a `FormTable`, each form a pattern of fixed bits under a
mask, with its fields in the bits the mask leaves out. `FormTable.find?_eq` says that when no two
forms of the table can match one word, which `decide` checks on the patterns, the form found for
a word that holds a form's pattern is that form.
-/

@[expose] public section

namespace Millipede.Backend

/-! ## Words and bytes -/

/-- The four little-endian bytes of a word. -/
def wordBytes (word : BitVec 32) : List UInt8 :=
  [UInt8.ofNat word.toNat, UInt8.ofNat (word.toNat / 2 ^ 8), UInt8.ofNat (word.toNat / 2 ^ 16),
   UInt8.ofNat (word.toNat / 2 ^ 24)]

/-- The word of the first four bytes, little-endian. -/
def readWord : List UInt8 → Option (BitVec 32)
  | b0 :: b1 :: b2 :: b3 :: _ =>
    some (BitVec.ofNat 32 (b0.toNat + 2 ^ 8 * b1.toNat + 2 ^ 16 * b2.toNat + 2 ^ 24 * b3.toNat))
  | _ => none

/-- The four bytes of a word read back as the word. -/
theorem readWord_wordBytes (word : BitVec 32) (rest : List UInt8) :
    readWord (wordBytes word ++ rest) = some word := by
  simp only [wordBytes, List.cons_append, List.nil_append, readWord, Option.some.injEq]
  apply BitVec.eq_of_toNat_eq
  have := word.isLt
  simp only [UInt8.toNat_ofNat', BitVec.toNat_ofNat]
  omega

/-! ## Immediates -/

/-- An unsigned immediate that fits `bits` bits, as a field. -/
def immField (bits value : Nat) : Option (BitVec bits) :=
  if value < 2 ^ bits then some (BitVec.ofNat bits value) else none

/-- An unsigned immediate reads back. -/
theorem immField_toNat {bits value : Nat} {field : BitVec bits}
    (h : immField bits value = some field) : field.toNat = value := by
  simp only [immField] at h
  split at h
  · cases h; rename_i fits; simp [Nat.mod_eq_of_lt fits]
  · cases h

/-- A signed immediate that fits `bits + 1` bits in two's complement, as a field. -/
def simmField (bits : Nat) (value : Int) : Option (BitVec (bits + 1)) :=
  if -(2 ^ bits : Int) ≤ value ∧ value < 2 ^ bits then some (BitVec.ofInt (bits + 1) value)
  else none

/-- A signed immediate reads back. -/
theorem simmField_toInt {bits : Nat} {value : Int} {field : BitVec (bits + 1)}
    (h : simmField bits value = some field) : field.toInt = value := by
  simp only [simmField] at h
  split at h
  · rename_i fits
    cases h
    rw [BitVec.toInt_ofInt]
    have pow : (2 : Int) ^ (bits + 1) = 2 * 2 ^ bits := by rw [Int.pow_succ]; omega
    have powNat : ((2 ^ (bits + 1) : Nat) : Int) = (2 : Int) ^ (bits + 1) := by simp
    rw [Int.bmod_eq_of_le_mul_two (by rw [powNat]; omega) (by rw [powNat]; omega)]
  · cases h

/-- A branch offset that is a multiple of `scale`, counted in units of `scale` as a signed field
of `bits + 1` bits, when it is in reach. -/
def scaledField (scale : Int) (bits : Nat) (offset : Int) : Option (BitVec (bits + 1)) :=
  if offset % scale = 0 then simmField bits (offset / scale) else none

/-- A scaled offset reads back. -/
theorem scaledField_toInt {scale : Int} {bits : Nat} {offset : Int} {field : BitVec (bits + 1)}
    (h : scaledField scale bits offset = some field) : scale * field.toInt = offset := by
  simp only [scaledField] at h
  split at h
  · rw [simmField_toInt h]; exact Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero ‹_›)
  · cases h

/-! ## Form tables -/

/-- The forms of an instruction set of 32-bit words: each form's pattern, the bits it fixes, and
the list of every form in the order a decoder tries them. This is data, one value per
instruction set. -/
structure FormTable (Form : Type) where
  /-- every form -/
  forms : List Form
  /-- the bits each form fixes, as its word holds them -/
  pattern : Form → BitVec 32
  /-- the bits each form fixes, every bit outside its fields -/
  mask : Form → BitVec 32

namespace FormTable

variable {Form : Type}

/-- Whether a word holds a form's pattern in the bits the form fixes. -/
def «matches» (table : FormTable Form) (form : Form) (word : BitVec 32) : Bool :=
  word &&& table.mask form == table.pattern form

/-- The first form of the table whose pattern a word holds. -/
def find? (table : FormTable Form) (word : BitVec 32) : Option Form :=
  table.forms.find? (table.matches · word)

/-- Two forms are apart when their patterns differ in a bit both fix, so no word matches both. -/
def Apart (table : FormTable Form) (form other : Form) : Prop :=
  (table.pattern form ^^^ table.pattern other) &&& table.mask form &&& table.mask other ≠ 0

instance (table : FormTable Form) (form other : Form) : Decidable (table.Apart form other) := by
  unfold Apart; infer_instance

/-- Two masked copies of one word agree on the bits both masks keep. -/
theorem bits_apart (word mask other : BitVec 32) :
    ((word &&& mask) ^^^ (word &&& other)) &&& mask &&& other = 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor]
  cases word.getLsbD i <;> cases mask.getLsbD i <;> cases other.getLsbD i <;> simp

/-- In a list of forms that are pairwise apart, a form whose pattern a word holds is the first one
that matches. -/
theorem find?_of_holds (table : FormTable Form) {word : BitVec 32} {form : Form}
    (holds : word &&& table.mask form = table.pattern form) :
    ∀ {forms : List Form}, forms.Pairwise table.Apart → form ∈ forms →
      forms.find? (table.matches · word) = some form
  | [], _, mem => by cases mem
  | first :: rest, apart, mem => by
    rw [List.pairwise_cons] at apart
    by_cases same : first = form
    · subst same; simp [FormTable.matches, holds]
    · have inRest : form ∈ rest := (List.mem_cons.mp mem).resolve_left (Ne.symm same)
      have notFirst : table.matches first word = false := by
        cases h : table.matches first word
        · rfl
        · simp only [FormTable.matches, beq_iff_eq] at h
          have zero := bits_apart word (table.mask first) (table.mask form)
          rw [h, holds] at zero
          exact absurd zero (apart.1 form inRest)
      rw [List.find?_cons_of_neg (by simp [notFirst])]
      exact find?_of_holds table holds apart.2 inRest

/-- **The form of a word.** When the forms of a table are pairwise apart, a word that holds the
pattern of one of them is found as that form. -/
theorem find?_eq (table : FormTable Form) (apart : table.forms.Pairwise table.Apart)
    {word : BitVec 32} {form : Form} (mem : form ∈ table.forms)
    (holds : word &&& table.mask form = table.pattern form) : table.find? word = some form :=
  find?_of_holds table holds apart mem

end FormTable

end Millipede.Backend

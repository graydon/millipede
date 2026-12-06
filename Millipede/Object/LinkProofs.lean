module

public import Millipede.Object.Link

/-!
# Proofs about the linker

These are the proofs of the relocation arithmetic of the linker. `relocField_holds` says the
field written for a relocation holds what its kind asks for: a relative field reads back, as a
signed 32-bit number, the target's address plus the addend less the field's own address, and an
absolute field reads back the target's address plus the addend. `patchAll_getElem?` says that
after the fixes of a section are applied, which write pairwise disjoint ranges, every byte of a
fix's range holds the fix's byte, and `patchAll_outside` that every other byte is the section's
own. `linkedSection_field` joins them: in the bytes of a linked section, the field of each
relocation holds what its kind asks for.
-/

@[expose] public section

namespace Millipede.Linker

open Millipede.Obj Millipede.Elf

/-- The number held little-endian in a list of bytes. -/
def leValue : List UInt8 → Nat
  | [] => 0
  | byte :: rest => byte.toNat + 256 * leValue rest

/-- A 32-bit field read as a signed number. -/
def signed32 (value : Nat) : Int :=
  if value < 2 ^ 31 then value else (value : Int) - 2 ^ 32

theorem natBytes_succ (value count : Nat) :
    Memory.natBytes value (count + 1) =
      UInt8.ofNat value :: Memory.natBytes (value / 256) count := by
  simp only [Memory.natBytes, List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  · simp
  · apply List.map_congr_left
    intro i _
    simp [Nat.pow_succ', Nat.div_div_eq_div_mul]

/-- The little-endian bytes of the low `count` bytes of a number read back as the number modulo
`256 ^ count`. -/
theorem leValue_le (count value : Nat) : leValue (le count value) = value % 256 ^ count := by
  induction count generalizing value with
  | zero => simp [le, Memory.natBytes, leValue, Nat.mod_one]
  | succ count ih =>
    simp only [le] at ih ⊢
    have split : value % 256 ^ (count + 1) = value % 256 + 256 * (value / 256 % 256 ^ count) := by
      rw [Nat.pow_succ', Nat.mod_mul]
    rw [natBytes_succ, leValue, ih, UInt8.toNat_ofNat', split]

theorem length_le (count value : Nat) : (le count value).length = count := by
  simp [le, Memory.natBytes]

/-- What a relocation's field holds once it is patched: a relative field holds, as a signed
32-bit number, the target's address plus the addend less the field's address `place`, and an
absolute field holds the target's address plus the addend. -/
def FieldHolds (kind : RelocKind) (target place : Nat) (addend : Int) (field : List UInt8) :
    Prop :=
  match kind with
  | .pc32 => field.length = 4 ∧ signed32 (leValue field) = target + addend - place
  | .abs64 => field.length = 8 ∧ (leValue field : Int) = target + addend

/-- The field `relocField` writes for a relocation holds what its kind asks for. The proof reads
the little-endian bytes back with `leValue_le` and checks the range by `omega`. -/
theorem relocField_holds {kind : RelocKind} {positionIndependent : Bool} {target place : Nat}
    {addend : Int} {field : List UInt8}
    (written : relocField kind positionIndependent target place addend = .ok field) :
    FieldHolds kind target place addend field := by
  cases kind with
  | pc32 =>
    simp only [relocField] at written
    split at written
    · cases written
      refine ⟨length_le 4 _, ?_⟩
      rw [leValue_le, signed32]
      split <;> omega
    · cases written
  | abs64 =>
    simp only [relocField] at written
    split at written
    · cases written
    · split at written
      · cases written
        refine ⟨length_le 8 _, ?_⟩
        rw [leValue_le]
        omega
      · cases written

/-! ## Patching -/

/-- A patch inside the bytes keeps their length. -/
theorem patch_length {bytes field : List UInt8} {offset : Nat}
    (fits : offset + field.length ≤ bytes.length) :
    (patch bytes offset field).length = bytes.length := by
  simp [patch]
  omega

/-- After a patch inside the bytes, a byte in the patched range is the field's and any other is
the old byte. -/
theorem patch_getElem? {bytes field : List UInt8} {offset : Nat}
    (fits : offset + field.length ≤ bytes.length) (index : Nat) :
    (patch bytes offset field)[index]? =
      if offset ≤ index ∧ index < offset + field.length then field[index - offset]?
      else bytes[index]? := by
  simp only [patch, List.getElem?_append, List.length_append, List.length_take,
    List.getElem?_take, List.getElem?_drop]
  repeat' split
  all_goals grind

/-- Whether a fix writes the byte at `index`. -/
def Fix.covers (fix : Fix) (index : Nat) : Prop :=
  fix.offset ≤ index ∧ index < fix.offset + fix.field.length

/-- Fixes that lie inside bytes of length `length` keep it. -/
theorem patchAll_length {fixes : List Fix} {bytes : List UInt8}
    (fits : ∀ fix ∈ fixes, fix.offset + fix.field.length ≤ bytes.length) :
    (patchAll bytes fixes).length = bytes.length := by
  induction fixes generalizing bytes with
  | nil => rfl
  | cons fix rest ih =>
    have kept : (patch bytes fix.offset fix.field).length = bytes.length :=
      patch_length (fits fix (by simp))
    simp only [patchAll]
    rw [ih (fun other mem => kept ▸ fits other (by simp [mem])), kept]

/-- A byte no fix writes keeps its value. -/
theorem patchAll_outside {fixes : List Fix} {bytes : List UInt8} {index : Nat}
    (fits : ∀ fix ∈ fixes, fix.offset + fix.field.length ≤ bytes.length)
    (outside : ∀ fix ∈ fixes, ¬ fix.covers index) :
    (patchAll bytes fixes)[index]? = bytes[index]? := by
  induction fixes generalizing bytes with
  | nil => rfl
  | cons fix rest ih =>
    have kept : (patch bytes fix.offset fix.field).length = bytes.length :=
      patch_length (fits fix (by simp))
    simp only [patchAll]
    rw [ih (fun other mem => kept ▸ fits other (by simp [mem]))
      (fun other mem => outside other (by simp [mem])), patch_getElem? (fits fix (by simp))]
    have notHere := outside fix (by simp)
    simp only [Fix.covers] at notHere
    simp [notHere]

/-- After fixes that lie inside the bytes and write pairwise disjoint ranges, each byte of a
fix's range holds the fix's byte. The proof follows the fixes in order: a fix writes its range,
and the later fixes, being disjoint from it, leave the range alone by `patchAll_outside`. -/
theorem patchAll_getElem? {fixes : List Fix} {bytes : List UInt8}
    (fits : ∀ fix ∈ fixes, fix.offset + fix.field.length ≤ bytes.length)
    (disjoint : pairwiseDisjoint fixes = true) {fix : Fix} (mem : fix ∈ fixes) {index : Nat}
    (inField : index < fix.field.length) :
    (patchAll bytes fixes)[fix.offset + index]? = fix.field[index]? := by
  induction fixes generalizing bytes with
  | nil => cases mem
  | cons first rest ih =>
    have kept : (patch bytes first.offset first.field).length = bytes.length :=
      patch_length (fits first (by simp))
    have restFits : ∀ other ∈ rest,
        other.offset + other.field.length ≤ (patch bytes first.offset first.field).length :=
      fun other mem => kept ▸ fits other (by simp [mem])
    simp only [pairwiseDisjoint, Bool.and_eq_true, List.all_eq_true] at disjoint
    simp only [patchAll]
    cases List.mem_cons.mp mem with
    | inl isFirst =>
      subst isFirst
      -- the later fixes are disjoint from the first, so they keep its range
      rw [patchAll_outside restFits, patch_getElem? (fits fix (by simp))]
      · simp [inField]
      · intro other otherMem covers
        have apart := disjoint.1 other otherMem
        simp only [Fix.disjoint, Bool.or_eq_true, decide_eq_true_eq] at apart
        simp only [Fix.covers] at covers
        omega
    | inr inRest => exact ih restFits disjoint.2 inRest

/-- Every element of a list that `mapM` maps without error has an image among the results. -/
theorem mapM_ok_mem {α β ε : Type} {f : α → Except ε β} :
    ∀ {items : List α} {results : List β}, items.mapM f = .ok results →
      ∀ item ∈ items, ∃ result ∈ results, f item = .ok result
  | [], _, _, item, mem => by cases mem
  | first :: rest, results, mapped, item, mem => by
    simp only [List.mapM_cons] at mapped
    cases firstResult : f first with
    | error message => simp [firstResult, bind, Except.bind] at mapped
    | ok value =>
      cases restResult : rest.mapM f with
      | error message =>
        simp [firstResult, restResult, bind, Except.bind] at mapped
      | ok values =>
        simp [firstResult, restResult, bind, Except.bind, pure, Except.pure] at mapped
        subst mapped
        cases List.mem_cons.mp mem with
        | inl isFirst => exact ⟨value, by simp, isFirst ▸ firstResult⟩
        | inr inRest =>
          obtain ⟨result, resultMem, resultOk⟩ := mapM_ok_mem restResult item inRest
          exact ⟨result, by simp [resultMem], resultOk⟩

/-- Every result of a list that `mapM` maps without error is the image of an element. -/
theorem mapM_ok_result {α β ε : Type} {f : α → Except ε β} :
    ∀ {items : List α} {results : List β}, items.mapM f = .ok results →
      ∀ result ∈ results, ∃ item ∈ items, f item = .ok result
  | [], results, mapped, result, mem => by
    simp [pure, Except.pure] at mapped; subst mapped; cases mem
  | first :: rest, results, mapped, result, mem => by
    simp only [List.mapM_cons] at mapped
    cases firstResult : f first with
    | error message => simp [firstResult, bind, Except.bind] at mapped
    | ok value =>
      cases restResult : rest.mapM f with
      | error message => simp [firstResult, restResult, bind, Except.bind] at mapped
      | ok values =>
        simp [firstResult, restResult, bind, Except.bind, pure, Except.pure] at mapped
        subst mapped
        cases List.mem_cons.mp mem with
        | inl isFirst => exact ⟨first, by simp, isFirst ▸ firstResult⟩
        | inr inRest =>
          obtain ⟨item, itemMem, itemOk⟩ := mapM_ok_result restResult result inRest
          exact ⟨item, by simp [itemMem], itemOk⟩

/-- The fix of a relocation is at the relocation's offset and holds the field `relocField`
writes. -/
theorem relocFix_ok {opts : LinkOptions} {symbolAddrs : List Nat} {placed : Placed}
    {reloc : Reloc} {fix : Fix} (fixed : relocFix opts symbolAddrs placed reloc = .ok fix) :
    fix.offset = reloc.offset ∧
      relocField reloc.kind opts.positionIndependent (symbolAddrs.getD reloc.symbol 0)
        (placed.addr + reloc.offset) reloc.addend = .ok fix.field := by
  simp only [relocFix, bind, Except.bind] at fixed
  split at fixed
  · cases fixed
  · simp only [pure, Except.pure, Except.ok.injEq] at fixed
    subst fixed
    simp_all

/-- The width of the field `relocField` writes. -/
theorem relocField_length {kind : RelocKind} {positionIndependent : Bool} {target place : Nat}
    {addend : Int} {field : List UInt8}
    (written : relocField kind positionIndependent target place addend = .ok field) :
    field.length = fieldWidth kind := by
  have holds := relocField_holds written
  cases kind <;> simp only [FieldHolds] at holds <;> simp [fieldWidth, holds.1]

/-- Every relocation of a placed section patches a field inside the section, which
`checkObject` checks. This is proof-only evidence. -/
def SectionFits (obj : Object) (placed : Placed) : Prop :=
  ∀ reloc ∈ obj.relocs, reloc.sectionIdx = placed.ref.index →
    reloc.offset + fieldWidth reloc.kind ≤ placed.ref.sec.bytes.length

/-- Every fix of a placed section lies inside the section. -/
theorem sectionFixes_fit {opts : LinkOptions} {obj : Object} {symbolAddrs : List Nat}
    {placed : Placed} {fixes : List Fix} (fits : SectionFits obj placed)
    (fixesOk : sectionFixes opts obj symbolAddrs placed = .ok fixes) :
    ∀ fix ∈ fixes, fix.offset + fix.field.length ≤ placed.ref.sec.bytes.length := by
  intro fix fixMem
  obtain ⟨source, sourceMem, sourceOk⟩ := mapM_ok_result fixesOk fix fixMem
  have ⟨atOffset, written⟩ := relocFix_ok sourceOk
  simp only [List.mem_filter, decide_eq_true_eq] at sourceMem
  rw [atOffset, relocField_length written]
  exact fits source sourceMem.1 sourceMem.2

/-- The bytes the linker gives for a placed section are as long as the section. -/
theorem linkedSection_length {opts : LinkOptions} {objects : List Object}
    {resolution : Resolution} {placed : Placed} {bytes : List UInt8}
    (linked : linkedSection opts objects resolution placed = .ok bytes)
    (fits : SectionFits (objects.getD placed.ref.object default) placed) :
    bytes.length = placed.ref.sec.bytes.length := by
  simp only [linkedSection, bind, Except.bind] at linked
  split at linked
  · cases linked
  · rename_i fixes fixesOk
    split at linked
    · cases linked
    · simp only [pure, Except.pure, Except.ok.injEq] at linked
      subst linked
      exact patchAll_length (sectionFixes_fit fits fixesOk)

/-- In the bytes the linker gives for a placed section, the field of each relocation of the
section holds what the relocation's kind asks for, given the address the resolution gives its
symbol and the field's own address. The proof finds the relocation's fix with `mapM_ok_mem`,
reads its field with `relocField_holds`, and finds the field in the patched bytes with
`patchAll_getElem?`. -/
theorem linkedSection_field {opts : LinkOptions} {objects : List Object}
    {resolution : Resolution} {placed : Placed} {bytes : List UInt8}
    (linked : linkedSection opts objects resolution placed = .ok bytes)
    (fits : SectionFits (objects.getD placed.ref.object default) placed) {reloc : Reloc}
    (mem : reloc ∈ (objects.getD placed.ref.object default).relocs)
    (inSection : reloc.sectionIdx = placed.ref.index) :
    FieldHolds reloc.kind ((resolution.addrs.getD placed.ref.object []).getD reloc.symbol 0)
      (placed.addr + reloc.offset) reloc.addend
      ((bytes.drop reloc.offset).take (fieldWidth reloc.kind)) := by
  simp only [linkedSection, bind, Except.bind] at linked
  split at linked
  · cases linked
  · rename_i fixes fixesOk
    split at linked
    · cases linked
    · rename_i disjoint
      simp only [pure, Except.pure, Except.ok.injEq] at linked
      subst linked
      have disjoint : pairwiseDisjoint fixes = true := by simpa using disjoint
      have allFit := sectionFixes_fit fits fixesOk
      -- the relocation's own fix holds its field
      have relocMem : reloc ∈ (objects.getD placed.ref.object default).relocs.filter
          (fun other => other.sectionIdx = placed.ref.index) := by
        simp only [List.mem_filter]
        exact ⟨mem, by simp [inSection]⟩
      obtain ⟨fix, fixMem, fixOk⟩ := mapM_ok_mem fixesOk reloc relocMem
      have ⟨atOffset, written⟩ := relocFix_ok fixOk
      have slice : (((patchAll placed.ref.sec.bytes fixes).drop reloc.offset).take
          (fieldWidth reloc.kind)) = fix.field := by
        apply List.ext_getElem?
        intro index
        rw [List.getElem?_take, List.getElem?_drop, ← relocField_length written]
        split
        · rw [← atOffset]
          exact patchAll_getElem? allFit disjoint fixMem (by assumption)
        · rw [List.getElem?_eq_none]
          omega
      rw [slice]
      exact relocField_holds written

end Millipede.Linker

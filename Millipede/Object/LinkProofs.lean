module

public import Millipede.Object.Link
public import Millipede.Core.LayoutProofs

/-!
# Proofs about the linker

These are the proofs that the linker places each symbol's definition where the relocations
point. The headline is `link_relocation`: in the image `link` gives, the field of every
relocation lies in a segment of the image and holds what the relocation's kind asks for, computed
from the address of the definition of its symbol.

Two chains of lemmas feed it. The first is the relocation arithmetic. `relocField_holds` says
the field written for a relocation holds what its kind asks for: a relative field reads back, as
a signed 32-bit number, the target's address plus the addend less the field's own address, and
an absolute field reads back the target's address plus the addend. `patchAll_getElem?` says that
after the fixes of a section are applied, which write pairwise disjoint ranges, every byte of a
fix's range holds the fix's byte. `linkedSection_field` joins them for one section,
`runSegment_field` carries the field to the segment that holds the section, using
`runBytes_slice`, and `link_field` to the image.

The second chain is symbol resolution. `symbolAddress_ok` says the address given to one symbol
is its definition's, and `resolve_addresses` that this holds for every symbol of every object,
because the exports each object sees come from earlier objects.
-/

@[expose] public section

namespace Millipede.Linker

open Millipede.Obj Millipede.Elf

/-- The number held little-endian in a list of bytes, which is Core's `bytesToNat`. -/
abbrev leValue : List UInt8 → Nat := Core.Layout.bytesToNat

/-- A 32-bit field read as a signed number. -/
def signed32 (value : Nat) : Int :=
  if value < 2 ^ 31 then value else (value : Int) - 2 ^ 32

/-- The signed number a 26-bit two's complement field holds. -/
def signed26 (value : Nat) : Int :=
  if value < 2 ^ 25 then value else (value : Int) - 2 ^ 26

/-- The offset the J-type immediate of a RISC-V `jal` word holds, read from the upper 20 bits as
`jalImmBits` places it and sign-extended from 21 bits. -/
def jalOffset (word : Nat) : Int :=
  let imm : Nat := word / 2 ^ 31 % 2 * 2 ^ 20 + word / 2 ^ 21 % 2 ^ 10 * 2 +
    word / 2 ^ 20 % 2 * 2 ^ 11 + word / 2 ^ 12 % 2 ^ 8 * 2 ^ 12
  if imm < 2 ^ 20 then imm else (imm : Int) - 2 ^ 21

/-- The little-endian bytes of the low `count` bytes of a number read back as the number modulo
`256 ^ count`. -/
theorem leValue_le (count value : Nat) : leValue (le count value) = value % 256 ^ count :=
  Core.Layout.bytesToNat_natBytes value count

theorem length_le (count value : Nat) : (le count value).length = count := by
  simp [le, Memory.natBytes]

/-- The word `relocField` writes for a `jal` relocation holds `jal ra` in its low 12 bits and the
offset in its immediate. The proof splits the offset into the four groups of bits `jalImmBits`
moves, each of which `omega` reads back on its own. -/
theorem jal_word_reads {value : Int} (even : value % 2 = 0) (low : -2 ^ 20 ≤ value)
    (high : value < 2 ^ 20) :
    (0x0EF + jalImmBits (value % 2 ^ 21).toNat) % 256 ^ 4 % 2 ^ 12 = 0x0EF ∧
      jalOffset ((0x0EF + jalImmBits (value % 2 ^ 21).toNat) % 256 ^ 4) = value := by
  -- the offset held in 21 bits, and its four groups of bits
  generalize hImm : (value % 2 ^ 21).toNat = imm
  have immValue : value = if imm < 2 ^ 20 then (imm : Int) else (imm : Int) - 2 ^ 21 := by
    split <;> omega
  have immEven : imm % 2 = 0 := by omega
  have immLt : imm < 2 ^ 21 := by omega
  generalize hTop : imm / 2 ^ 20 % 2 = top
  generalize hMid : imm / 2 ^ 12 % 2 ^ 8 = mid
  generalize hEleven : imm / 2 ^ 11 % 2 = eleven
  generalize hLow : imm / 2 % 2 ^ 10 = lowBits
  have split : imm = top * 2 ^ 20 + mid * 2 ^ 12 + eleven * 2 ^ 11 + lowBits * 2 := by omega
  have topLt : top < 2 := by omega
  have midLt : mid < 2 ^ 8 := by omega
  have elevenLt : eleven < 2 := by omega
  have lowLt : lowBits < 2 ^ 10 := by omega
  -- the word, below 2^32, and its fields
  simp only [jalImmBits, hTop, hMid, hEleven, hLow]
  generalize hWord : 0x0EF + (top * 2 ^ 31 + lowBits * 2 ^ 21 + eleven * 2 ^ 20 + mid * 2 ^ 12) =
    word
  clear hTop hMid hEleven hLow hImm
  have wordMod : word % 256 ^ 4 = word := by omega
  rw [wordMod]
  have f31 : word / 2 ^ 31 % 2 = top := by clear immValue split; omega
  have f21 : word / 2 ^ 21 % 2 ^ 10 = lowBits := by clear immValue split; omega
  have f20 : word / 2 ^ 20 % 2 = eleven := by clear immValue split; omega
  have f12 : word / 2 ^ 12 % 2 ^ 8 = mid := by clear immValue split; omega
  refine ⟨by clear immValue split; omega, ?_⟩
  simp only [jalOffset, f31, f21, f20, f12]
  rw [immValue, split]
  split <;> split <;> omega

/-- What a relocation's field holds once it is patched, for `request`: a relative field holds, as
a signed 32-bit number, the target's address plus the addend less the field's address, and an
absolute field holds the target's address plus the addend. -/
def FieldHolds (request : FieldRequest) (field : List UInt8) : Prop :=
  match request.kind with
  | .pc32 => field.length = 4 ∧
      signed32 (leValue field) = request.target + request.addend - request.place
  | .abs64 => field.length = 8 ∧ (leValue field : Int) = request.target + request.addend
  | .call26 => field.length = 4 ∧ leValue field / 2 ^ 26 = call26Opcode / 2 ^ 26 ∧
      4 * signed26 (leValue field % 2 ^ 26) = request.target + request.addend - request.place
  | .jal => field.length = 4 ∧ leValue field % 2 ^ 12 = jalRaOpcode ∧
      jalOffset (leValue field) = request.target + request.addend - request.place

/-- The field `relocField` writes for a request holds what the request's kind asks for. The proof
reads the little-endian bytes back with `leValue_le` and checks the range by `omega`. -/
theorem relocField_holds {request : FieldRequest} {positionIndependent : Bool}
    {field : List UInt8} (written : relocField request positionIndependent = .ok field) :
    FieldHolds request field := by
  obtain ⟨kind, target, place, addend⟩ := request
  cases kind with
  | pc32 =>
    simp only [relocField] at written
    simp only [FieldHolds]
    split at written
    · cases written
      refine ⟨length_le 4 _, ?_⟩
      rw [leValue_le, signed32]
      split <;> omega
    · cases written
  | abs64 =>
    simp only [relocField] at written
    simp only [FieldHolds]
    split at written
    · cases written
    · split at written
      · cases written
        refine ⟨length_le 8 _, ?_⟩
        rw [leValue_le]
        omega
      · cases written
  | call26 =>
    simp only [relocField] at written
    simp only [FieldHolds]
    split at written
    · cases written
      refine ⟨length_le 4 _, ?_⟩
      rw [leValue_le, signed26, call26Opcode]
      constructor
      · omega
      · split <;> omega
    · cases written
  | jal =>
    simp only [relocField] at written
    simp only [FieldHolds]
    split at written
    · cases written
      refine ⟨length_le 4 _, ?_⟩
      rw [leValue_le, jalRaOpcode]
      rename_i fits
      exact jal_word_reads fits.1 fits.2.1 fits.2.2
    · cases written

/-! ## Patching -/

/-- A patch inside the bytes keeps their length. -/
theorem patch_length {bytes : List UInt8} {fix : Fix}
    (fits : fix.offset + fix.field.length ≤ bytes.length) :
    (patch bytes fix.offset fix.field).length = bytes.length := by
  simp [patch]
  omega

/-- After a patch inside the bytes, a byte in the patched range is the field's and any other is
the old byte. -/
theorem patch_getElem? {bytes : List UInt8} {fix : Fix}
    (fits : fix.offset + fix.field.length ≤ bytes.length) (index : Nat) :
    (patch bytes fix.offset fix.field)[index]? =
      if fix.offset ≤ index ∧ index < fix.offset + fix.field.length then
        fix.field[index - fix.offset]?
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
theorem patchAll_outside {fixes : List Fix} {bytes : List UInt8}
    (fits : ∀ fix ∈ fixes, fix.offset + fix.field.length ≤ bytes.length) :
    ∀ index, (∀ fix ∈ fixes, ¬ fix.covers index) →
      (patchAll bytes fixes)[index]? = bytes[index]? := by
  intro index outside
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
    (disjoint : pairwiseDisjoint fixes = true) :
    ∀ fix ∈ fixes, ∀ index < fix.field.length,
      (patchAll bytes fixes)[fix.offset + index]? = fix.field[index]? := by
  intro fix mem index inField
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
theorem relocFix_ok {job : SectionPatch} {reloc : Reloc} {fix : Fix}
    (fixed : relocFix job reloc = .ok fix) :
    fix.offset = reloc.offset ∧
      relocField (job.request reloc) job.opts.positionIndependent = .ok fix.field := by
  simp only [relocFix, bind, Except.bind] at fixed
  split at fixed
  · cases fixed
  · simp only [pure, Except.pure, Except.ok.injEq] at fixed
    subst fixed
    simp_all

/-- The width of the field `relocField` writes. -/
theorem relocField_length {request : FieldRequest} {positionIndependent : Bool}
    {field : List UInt8} (written : relocField request positionIndependent = .ok field) :
    field.length = fieldWidth request.kind := by
  have holds := relocField_holds written
  unfold FieldHolds at holds
  split at holds <;> simp_all [fieldWidth]

/-- Every relocation of a placed section patches a field inside the section, which
`checkObject` checks. This is proof-only evidence. -/
def SectionFits (obj : Object) (placed : Placed) : Prop :=
  ∀ reloc ∈ obj.relocs, reloc.sectionIdx = placed.ref.index →
    reloc.offset + fieldWidth reloc.kind ≤ placed.ref.sec.bytes.length

/-- Every fix of a placed section lies inside the section. -/
theorem sectionFixes_fit {job : SectionPatch} {fixes : List Fix}
    (fits : SectionFits job.obj job.placed) (fixesOk : sectionFixes job = .ok fixes) :
    ∀ fix ∈ fixes, fix.offset + fix.field.length ≤ job.placed.ref.sec.bytes.length := by
  intro fix fixMem
  obtain ⟨source, sourceMem, sourceOk⟩ := mapM_ok_result fixesOk fix fixMem
  have ⟨atOffset, written⟩ := relocFix_ok sourceOk
  simp only [List.mem_filter, decide_eq_true_eq] at sourceMem
  rw [atOffset, relocField_length written]
  exact fits source sourceMem.1 sourceMem.2

/-- The linker gave the placed section `placed` the bytes `bytes`, and every relocation of the
section lies inside it. This is proof-only evidence. -/
structure SectionLinked (ctx : PatchContext) (placed : Placed) (bytes : List UInt8) : Prop where
  /-- `linkedSection` gave the bytes -/
  linked : linkedSection ctx placed = .ok bytes
  /-- every relocation of the section lies inside it -/
  fits : SectionFits (ctx.objects.getD placed.ref.object default) placed

/-- One relocation of a placed section: the section and a relocation of its object that patches
it. This is a mix: `placed` and `reloc` are data, `mem` and `inSection` proofs. -/
structure RelocSite (objects : List Object) where
  /-- the placed section -/
  placed : Placed
  /-- the relocation -/
  reloc : Reloc
  /-- the relocation is one of the section's object -/
  mem : reloc ∈ (objects.getD placed.ref.object default).relocs
  /-- the relocation patches the section -/
  inSection : reloc.sectionIdx = placed.ref.index

/-- The bytes the linker gives for a placed section are as long as the section. -/
theorem linkedSection_length {ctx : PatchContext} {placed : Placed} {bytes : List UInt8}
    (linked : SectionLinked ctx placed bytes) : bytes.length = placed.ref.sec.bytes.length := by
  have done := linked.linked
  simp only [linkedSection, bind, Except.bind] at done
  split at done
  · cases done
  · rename_i fixes fixesOk
    split at done
    · cases done
    · simp only [pure, Except.pure, Except.ok.injEq] at done
      subst done
      exact patchAll_length (sectionFixes_fit linked.fits fixesOk)

/-- In the bytes the linker gives for a placed section, the field of each relocation of the
section holds what the relocation's kind asks for, given the address the resolution gives its
symbol and the field's own address. The proof finds the relocation's fix with `mapM_ok_mem`,
reads its field with `relocField_holds`, and finds the field in the patched bytes with
`patchAll_getElem?`. -/
theorem linkedSection_field {ctx : PatchContext} {bytes : List UInt8} (site : RelocSite ctx.objects)
    (linked : SectionLinked ctx site.placed bytes) :
    FieldHolds ((ctx.sectionPatch site.placed).request site.reloc)
      ((bytes.drop site.reloc.offset).take (fieldWidth site.reloc.kind)) := by
  have done := linked.linked
  simp only [linkedSection, bind, Except.bind] at done
  split at done
  · cases done
  · rename_i fixes fixesOk
    split at done
    · cases done
    · rename_i disjoint
      simp only [pure, Except.pure, Except.ok.injEq] at done
      subst done
      have disjoint : pairwiseDisjoint fixes = true := by simpa using disjoint
      have allFit := sectionFixes_fit linked.fits fixesOk
      -- the relocation's own fix holds its field
      have relocMem : site.reloc ∈ (ctx.objects.getD site.placed.ref.object default).relocs.filter
          (fun other => other.sectionIdx = site.placed.ref.index) := by
        simp only [List.mem_filter]
        exact ⟨site.mem, by simp [site.inSection]⟩
      obtain ⟨fix, fixMem, fixOk⟩ := mapM_ok_mem fixesOk site.reloc relocMem
      have ⟨atOffset, written⟩ := relocFix_ok fixOk
      have fieldLength : fix.field.length = fieldWidth site.reloc.kind := relocField_length written
      have slice : (((patchAll site.placed.ref.sec.bytes fixes).drop site.reloc.offset).take
          (fieldWidth site.reloc.kind)) = fix.field := by
        apply List.ext_getElem?
        intro index
        rw [List.getElem?_take, List.getElem?_drop, ← fieldLength]
        split
        · rw [← atOffset]
          exact patchAll_getElem? allFit disjoint fix fixMem index (by assumption)
        · rw [List.getElem?_eq_none]
          omega
      rw [slice]
      exact relocField_holds written

/-! ## Segments -/

/-- Sections with their bytes in increasing order of address from `pos`, each starting at or
after the end of the one before. This is proof-only evidence. -/
def Ascending : Nat → List (Placed × List UInt8) → Prop
  | _, [] => True
  | pos, entry :: rest => pos ≤ entry.1.addr ∧ Ascending (entry.1.addr + entry.2.length) rest

/-- Every section of a run in increasing order from `pos` starts at or after `pos`. -/
theorem ascending_le {pos : Nat} {entries : List (Placed × List UInt8)}
    (ascending : Ascending pos entries) : ∀ entry ∈ entries, pos ≤ entry.1.addr := by
  intro entry mem
  induction entries generalizing pos with
  | nil => cases mem
  | cons first rest ih =>
    simp only [Ascending] at ascending
    cases List.mem_cons.mp mem with
    | inl isFirst => exact isFirst ▸ ascending.1
    | inr inRest => have := ih ascending.2 inRest; omega

/-- In the bytes of a run of sections in increasing order, each section's bytes start at its
address less the run's start. -/
theorem runBytes_slice {pos : Nat} {entries : List (Placed × List UInt8)}
    (ascending : Ascending pos entries) :
    ∀ entry ∈ entries,
      ((runBytes pos entries).drop (entry.1.addr - pos)).take entry.2.length = entry.2 := by
  intro entry mem
  induction entries generalizing pos with
  | nil => cases mem
  | cons first rest ih =>
    simp only [Ascending] at ascending
    simp only [runBytes]
    have padding : (zeros (first.1.addr - pos)).length = first.1.addr - pos := by simp [zeros]
    cases List.mem_cons.mp mem with
    | inl isFirst =>
      subst isFirst
      rw [List.append_assoc, List.drop_left' padding, List.take_left]
    | inr inRest =>
      -- a later section starts after the end of the first
      have later : first.1.addr + first.2.length ≤ entry.1.addr :=
        ascending_le ascending.2 entry inRest
      have split : entry.1.addr - pos = (zeros (first.1.addr - pos) ++ first.2).length +
          (entry.1.addr - (first.1.addr + first.2.length)) := by
        simp [zeros]
        omega
      rw [split, List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
        Nat.add_sub_cancel_left]
      exact ih ascending.2 inRest

theorem le_alignUp (pos align : Nat) : pos ≤ alignUp pos align := by
  unfold alignUp
  split
  · exact Nat.le_refl pos
  · have divided := Nat.div_add_mod (pos + align - 1) align
    have below := Nat.mod_lt (pos + align - 1) (show align > 0 by omega)
    rw [Nat.mul_comm] at divided
    omega

/-- Sections placed by `placeRun`, each with bytes as long as the section, are in increasing
order of address. -/
theorem placeRun_ascending {pos : Nat} {entries : List (Placed × List UInt8)}
    (placedFirst : ∃ refs, entries.map Prod.fst = placeRun pos refs)
    (lengths : ∀ entry ∈ entries, entry.2.length = entry.1.ref.sec.bytes.length) :
    Ascending pos entries := by
  obtain ⟨refs, placedFirst⟩ := placedFirst
  induction refs generalizing pos entries with
  | nil =>
    cases entries with
    | nil => trivial
    | cons _ _ => simp [placeRun] at placedFirst
  | cons ref rest ih =>
    cases entries with
    | nil => simp [placeRun] at placedFirst
    | cons first others =>
      simp only [placeRun, List.map_cons, List.cons.injEq] at placedFirst
      refine ⟨?_, ?_⟩
      · rw [placedFirst.1]
        exact le_alignUp pos ref.sec.align
      · rw [lengths first (by simp), placedFirst.1]
        exact ih (fun entry mem => lengths entry (by simp [mem])) placedFirst.2

/-- Mapping a list without error by a function that pairs each element with its image under `g`
gives the elements in order, each with its image. -/
theorem mapM_pair_ok {α β ε : Type} {g : α → Except ε β} {f : α → Except ε (α × β)}
    (pairs : ∀ item result, f item = .ok result → result.1 = item ∧ g item = .ok result.2) :
    ∀ {items : List α} {results : List (α × β)}, items.mapM f = .ok results →
      results.map Prod.fst = items ∧ ∀ entry ∈ results, g entry.1 = .ok entry.2
  | [], results, mapped => by
    simp [pure, Except.pure] at mapped; subst mapped; simp
  | first :: rest, results, mapped => by
    simp only [List.mapM_cons] at mapped
    cases firstResult : f first with
    | error message => simp [firstResult, bind, Except.bind] at mapped
    | ok value =>
      cases restResult : rest.mapM f with
      | error message => simp [firstResult, restResult, bind, Except.bind] at mapped
      | ok values =>
        simp [firstResult, restResult, bind, Except.bind, pure, Except.pure] at mapped
        subst mapped
        have ⟨restFirst, restOk⟩ := mapM_pair_ok pairs restResult
        have ⟨isFirst, firstOk⟩ := pairs first value firstResult
        refine ⟨by simp [restFirst, isFirst], ?_⟩
        intro entry mem
        cases List.mem_cons.mp mem with
        | inl isValue => subst isValue; exact isFirst ▸ firstOk
        | inr inRest => exact restOk entry inRest

/-- A run of sections as `layoutRuns` gives it: placed by `placeRun` from the run's start, every
relocation of each section lying inside the section. This is proof-only evidence. -/
structure RunPlaced (objects : List Object) (run : KindRun) : Prop where
  /-- the run's sections are placed one after another from its start -/
  placed : ∃ refs, run.placed = placeRun run.start refs
  /-- every relocation of each section lies inside the section -/
  fits : ∀ placed ∈ run.placed, SectionFits (objects.getD placed.ref.object default) placed

/-- Segment `segment` holds the field of a relocation as `request` asks for it, at the field's
address less the segment's address, and starts no later than the field's section at
`sectionAddr`. This is proof-only. -/
def SegmentHolds (segment : Segment) (sectionAddr : Nat) (request : FieldRequest) : Prop :=
  segment.vaddr ≤ sectionAddr ∧
    FieldHolds request ((segment.bytes.drop (request.place - segment.vaddr)).take
      (fieldWidth request.kind))

/-- A run of sections with bytes in the file and the segment the linker gave it. This is a mix:
`run` and `segment` are data, the other fields proofs. -/
structure LinkedRun (ctx : PatchContext) where
  /-- the run of sections -/
  run : KindRun
  /-- the segment of the run -/
  segment : Segment
  /-- `runSegment` gave the segment -/
  linked : runSegment ctx run = .ok (some segment)
  /-- the run's sections have bytes in the file -/
  inFile : run.kind ≠ .bss
  /-- the run is placed as `layoutRuns` places it -/
  runPlaced : RunPlaced ctx.objects run

/-- In the segment the linker gives for a run of sections with bytes in the file, the field of
each relocation of each section holds what the relocation's kind asks for, at the field's
address less the segment's address. The proof finds the section's bytes in the segment with
`runBytes_slice` and the field in them with `linkedSection_field`. -/
theorem runSegment_field {ctx : PatchContext} (linkedRun : LinkedRun ctx)
    (site : RelocSite ctx.objects) (placedMem : site.placed ∈ linkedRun.run.placed) :
    SegmentHolds linkedRun.segment site.placed.addr
      ((ctx.sectionPatch site.placed).request site.reloc) := by
  -- the proof works on the fields themselves
  obtain ⟨run, segment, segmentOk, inFile, runPlaced⟩ := linkedRun
  obtain ⟨placed, reloc, relocMem, inSection⟩ := site
  simp only at placedMem ⊢
  unfold SegmentHolds
  have notEmpty : run.placed.isEmpty = false := by
    cases emptiness : run.placed with
    | nil => rw [emptiness] at placedMem; cases placedMem
    | cons _ _ => rfl
  simp only [runSegment, notEmpty, inFile, Bool.false_eq_true, ite_false, bind, Except.bind]
    at segmentOk
  split at segmentOk
  · cases segmentOk
  · rename_i contents contentsOk
    simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq] at segmentOk
    subst segmentOk
    have ⟨inOrder, eachOk⟩ := mapM_pair_ok (g := linkedSection ctx)
      (by
        intro item result itemOk
        cases linked : linkedSection ctx item with
        | error message => simp [linked] at itemOk
        | ok bytes =>
          simp only [linked, pure, Except.pure, Except.ok.injEq] at itemOk
          subst itemOk
          exact ⟨rfl, rfl⟩) contentsOk
    -- the placed section has its bytes among the contents
    obtain ⟨entry, entryMem, isPlaced⟩ : ∃ entry ∈ contents, entry.1 = placed := by
      rw [← inOrder] at placedMem
      simpa using placedMem
    subst isPlaced
    have lengths : ∀ other ∈ contents, other.2.length = other.1.ref.sec.bytes.length :=
      fun other mem => linkedSection_length
        ⟨eachOk other mem, runPlaced.fits other.1 (inOrder ▸ List.mem_map_of_mem mem)⟩
    obtain ⟨refs, placedRefs⟩ := runPlaced.placed
    have ascending : Ascending run.start contents :=
      placeRun_ascending ⟨refs, inOrder.trans placedRefs⟩ lengths
    have atStart : run.start ≤ entry.1.addr := ascending_le ascending entry entryMem
    refine ⟨atStart, ?_⟩
    have slice := runBytes_slice ascending entry entryMem
    have field := linkedSection_field ⟨entry.1, reloc, relocMem, inSection⟩
      ⟨eachOk entry entryMem, runPlaced.fits entry.1 (inOrder ▸ List.mem_map_of_mem entryMem)⟩
    have fits := runPlaced.fits entry.1 (inOrder ▸ List.mem_map_of_mem entryMem) reloc relocMem
      inSection
    rw [← lengths entry entryMem] at fits
    -- the field lies inside the section's bytes, which the segment holds at their offset
    have within :
        ((runBytes run.start contents).drop (entry.1.addr + reloc.offset - run.start)).take
          (fieldWidth reloc.kind) = (entry.2.drop reloc.offset).take (fieldWidth reloc.kind) := by
      rw [← slice, show entry.1.addr + reloc.offset - run.start =
        (entry.1.addr - run.start) + reloc.offset by omega, ← List.drop_drop, List.drop_take,
        List.take_take]
      congr 1
      omega
    simpa [within, PatchContext.sectionPatch, SectionPatch.request, fieldRequest] using field

/-! ## The linked image -/

/-- An object that passes `checkObject` has no relocation with a problem. -/
theorem checkObject_relocs {objName : String} {obj : Object}
    (checked : checkObject objName obj = .ok ()) :
    ∀ reloc ∈ obj.relocs, relocProblem obj reloc = none := by
  intro reloc mem
  unfold checkObject at checked
  split at checked
  · rename_i problems
    have noRelocProblems := (List.append_eq_nil_iff.mp problems).2
    exact List.filterMap_eq_nil_iff.mp noRelocProblems reloc mem
  · cases checked

/-- Objects that pass `checkObjects` have no relocation with a problem. -/
theorem checkObjects_relocs :
    ∀ {position : Nat} {objects : List Object}, checkObjects position objects = .ok () →
      ∀ obj ∈ objects, ∀ reloc ∈ obj.relocs, relocProblem obj reloc = none
  | _, [], _, obj, mem => by cases mem
  | position, first :: rest, checked, obj, mem => by
    simp only [checkObjects, bind, Except.bind] at checked
    split at checked
    · cases checked
    · rename_i firstOk
      cases List.mem_cons.mp mem with
      | inl isFirst => exact isFirst ▸ checkObject_relocs firstOk
      | inr inRest => exact checkObjects_relocs checked obj inRest

/-- A relocation without a problem patches a field inside a section with bytes in the file. -/
theorem relocProblem_none {obj : Object} {reloc : Reloc}
    (noProblem : relocProblem obj reloc = none) :
    reloc.symbol < obj.symbols.length ∧
    ∃ sec, obj.sections[reloc.sectionIdx]? = some sec ∧ sec.kind ≠ .bss ∧
      reloc.offset + fieldWidth reloc.kind ≤ sec.bytes.length := by
  unfold relocProblem at noProblem
  split at noProblem
  · cases noProblem
  · refine ⟨by omega, ?_⟩
    split at noProblem
    · cases noProblem
    · rename_i sec found
      split at noProblem
      · cases noProblem
      · split at noProblem
        · cases noProblem
        · exact ⟨sec, found, by assumption, by omega⟩

/-- A section of `sectionRefs` is the section of its object at its index. -/
theorem mem_sectionRefs {objects : List Object} {ref : SectionRef}
    (mem : ref ∈ sectionRefs objects) :
    ∃ obj, objects[ref.object]? = some obj ∧ obj.sections[ref.index]? = some ref.sec := by
  simp only [sectionRefs, List.mem_flatMap, List.mem_map] at mem
  obtain ⟨⟨obj, object⟩, objMem, ⟨sec, index⟩, secMem, isRef⟩ := mem
  subst isRef
  exact ⟨obj, List.mk_mem_zipIdx_iff_getElem?.mp objMem,
    List.mk_mem_zipIdx_iff_getElem?.mp secMem⟩

/-- A section `placeRun` places is one of the sections it was given. -/
theorem mem_placeRun {pos : Nat} {refs : List SectionRef} {placed : Placed}
    (mem : placed ∈ placeRun pos refs) : placed.ref ∈ refs := by
  induction refs generalizing pos with
  | nil => cases mem
  | cons ref rest ih =>
    simp only [placeRun, List.mem_cons] at mem
    cases mem with
    | inl isFirst => simp [isFirst]
    | inr inRest => exact List.mem_cons_of_mem _ (ih inRest)

/-- Each run `layoutRuns` gives places the sections of its kind from its start. -/
theorem layoutRuns_placed {refs : List SectionRef} {pos : Nat} {kinds : List SectionKind} :
    ∀ run ∈ layoutRuns refs pos kinds,
      run.placed = placeRun run.start (refs.filter fun ref => ref.sec.kind = run.kind) := by
  intro run mem
  induction kinds generalizing pos with
  | nil => cases mem
  | cons kind rest ih =>
    simp only [layoutRuns, List.mem_cons] at mem
    cases mem with
    | inl isFirst => subst isFirst; rfl
    | inr inRest => exact ih inRest

/-- Each run of the layout of objects that pass `checkObjects` is placed as `RunPlaced` says, and
its sections are of its kind. -/
theorem layoutRuns_runPlaced {objects : List Object} {pos : Nat} {kinds : List SectionKind}
    (checked : checkObjects 0 objects = .ok ()) :
    ∀ run ∈ layoutRuns (sectionRefs objects) pos kinds,
      RunPlaced objects run ∧ ∀ placed ∈ run.placed, placed.ref.sec.kind = run.kind := by
  intro run mem
  have placedEq := layoutRuns_placed run mem
  -- every placed section is a section of its object, of the run's kind
  have source : ∀ placed ∈ run.placed, placed.ref ∈ sectionRefs objects ∧
      placed.ref.sec.kind = run.kind := by
    intro placed placedMem
    rw [placedEq] at placedMem
    have := mem_placeRun placedMem
    simp only [List.mem_filter, decide_eq_true_eq] at this
    exact this
  refine ⟨⟨⟨_, placedEq⟩, ?_⟩, fun placed placedMem => (source placed placedMem).2⟩
  intro placed placedMem reloc relocMem inSection
  obtain ⟨obj, objFound, secFound⟩ := mem_sectionRefs (source placed placedMem).1
  have objIs : objects.getD placed.ref.object default = obj := by simp [objFound]
  rw [objIs] at relocMem
  have objMem : obj ∈ objects := List.mem_of_getElem? objFound
  obtain ⟨_, sec, found, _, fits⟩ :=
    relocProblem_none (checkObjects_relocs checked obj objMem reloc relocMem)
  rw [inSection, secFound] at found
  cases found
  exact fits

/-- A run with sections and bytes in the file gives a segment. -/
theorem runSegment_some {ctx : PatchContext} {run : KindRun} (nonEmpty : run.placed ≠ []) :
    ∀ result, runSegment ctx run = .ok result → ∃ segment, result = some segment := by
  intro result segmentOk
  have notEmpty : run.placed.isEmpty = false := by
    cases emptiness : run.placed with
    | nil => exact absurd emptiness nonEmpty
    | cons _ _ => rfl
  simp only [runSegment, notEmpty, Bool.false_eq_true, ite_false, bind, Except.bind] at segmentOk
  split at segmentOk
  · simp only [pure, Except.pure, Except.ok.injEq] at segmentOk
    exact ⟨_, segmentOk.symm⟩
  · split at segmentOk
    · cases segmentOk
    · simp only [pure, Except.pure, Except.ok.injEq] at segmentOk
      exact ⟨_, segmentOk.symm⟩

/-- One successful link: the objects, the options, and the image `link` gave. This is a mix:
the first three fields are data, `ok` a proof. -/
structure Linked where
  /-- the linked objects, in order -/
  objects : List Object
  /-- what the linker was asked to produce -/
  opts : LinkOptions
  /-- the image the linker gave -/
  image : Image
  /-- `link` gave the image -/
  ok : link objects opts = .ok image

/-- In the image `link` gives, the field of every relocation of every placed section holds what
the relocation's kind asks for: a segment of the image holds the field at its address, and the
field is computed from the address the resolution gives the relocation's symbol. The proof
follows `link`: `checkObjects` gives that every field lies inside its section, the layout places
the run with `layoutRuns_runPlaced`, and `runSegment_field` finds the field in the run's
segment. -/
theorem link_field (linked : Linked) (site : RelocSite linked.objects)
    (placedIn : ∃ run ∈ imageLayout linked.objects linked.opts, site.placed ∈ run.placed) :
    ∃ resolution, resolve (imageLayout linked.objects linked.opts) linked.opts.externs 0 []
        linked.objects = .ok resolution ∧
      ∃ segment ∈ linked.image.segments, SegmentHolds segment site.placed.addr
        ((PatchContext.sectionPatch { opts := linked.opts, objects := linked.objects, resolution }
          site.placed).request site.reloc) := by
  -- the proof works on the fields themselves
  obtain ⟨objects, opts, image, linkedOk⟩ := linked
  obtain ⟨placed, reloc, relocMem, inSection⟩ := site
  obtain ⟨run, runMem, placedMem⟩ := placedIn
  simp only at relocMem inSection runMem placedMem ⊢
  simp only [link, bind, Except.bind] at linkedOk
  split at linkedOk
  · cases linkedOk
  · rename_i checked
    split at linkedOk
    · cases linkedOk
    · rename_i resolution resolved
      split at linkedOk
      · cases linkedOk
      · rename_i segments segmentsOk
        split at linkedOk
        · cases linkedOk
        · split at linkedOk
          · cases linkedOk
          simp only [pure, Except.pure, Except.ok.injEq] at linkedOk
          subst linkedOk
          refine ⟨resolution, resolved, ?_⟩
          have ⟨runPlaced, kinds⟩ := layoutRuns_runPlaced checked run runMem
          obtain ⟨result, resultMem, resultOk⟩ := mapM_ok_mem segmentsOk run runMem
          obtain ⟨segment, isSome⟩ :=
            runSegment_some (List.ne_nil_of_mem placedMem) result resultOk
          subst isSome
          -- the run has bytes in the file, since its section has a relocation
          have inFile : run.kind ≠ .bss := by
            obtain ⟨obj, objFound, secFound⟩ :=
              mem_sectionRefs (mem_placeRun ((layoutRuns_placed run runMem) ▸ placedMem) |>
                fun mem => (List.mem_filter.mp mem).1)
            have objIs : objects.getD placed.ref.object default = obj := by simp [objFound]
            rw [objIs] at relocMem
            obtain ⟨_, sec, found, notBss, _⟩ := relocProblem_none
              (checkObjects_relocs checked obj (List.mem_of_getElem? objFound) reloc relocMem)
            rw [inSection, secFound] at found
            cases found
            exact kinds placed placedMem ▸ notBss
          exact ⟨segment, List.mem_filterMap.mpr ⟨_, resultMem, rfl⟩,
            runSegment_field ⟨run, segment, resultOk, inFile, runPlaced⟩
              ⟨placed, reloc, relocMem, inSection⟩ placedMem⟩

/-! ## Symbol resolution -/

/-- The linked objects and the runs their sections are placed in. This is data. -/
structure Placement where
  /-- the linked objects, in order -/
  objects : List Object
  /-- the layout of their sections -/
  runs : List KindRun

/-- The object at position `object` defines a global symbol `name` at `addr`: the symbol's
section is placed at `base` and the symbol lies `addr - base` bytes into it. -/
def Defines (placement : Placement) (object : Nat) (name : String) (addr : Nat) : Prop :=
  ∃ obj, placement.objects[object]? = some obj ∧
    ∃ sym ∈ obj.symbols, sym.global = true ∧ sym.name = name ∧ ∃ place, sym.def? = some place ∧
      ∃ base, sectionAddress placement.runs object place.1 = some base ∧ addr = base + place.2

/-- The address `addr` of symbol `sym` of the object at position `object` is its definition's:
its own section's address plus its offset when the object defines it, and otherwise the address
at which an earlier object defines a global symbol of its name. -/
def AddressOf (placement : Placement) (object : Nat) (sym : Symbol) (addr : Nat) : Prop :=
  match sym.def? with
  | some place =>
    ∃ base, sectionAddress placement.runs object place.1 = some base ∧ addr = base + place.2
  | none => ∃ earlier < object, Defines placement earlier sym.name addr

/-- The exports a scope sees each come from an object before the scope's object, at the address
where it defines them. This is proof-only evidence. -/
def ExportsBefore (objects : List Object) (scope : SymbolScope) : Prop :=
  ∀ ex ∈ scope.exports, ∃ earlier < scope.object, Defines ⟨objects, scope.runs⟩ earlier ex.name ex.addr

/-- The address `symbolAddress` gives a symbol is its definition's, when the exports it searches
come from earlier objects. -/
theorem symbolAddress_ok {objects : List Object} {scope : SymbolScope}
    (before : ExportsBefore objects scope) :
    ∀ sym addr, symbolAddress scope sym = .ok addr →
      AddressOf ⟨objects, scope.runs⟩ scope.object sym addr := by
  intro sym addr found
  unfold symbolAddress at found
  unfold AddressOf
  split at found
  · rename_i place placeIs
    rw [placeIs]
    split at found
    · rename_i base baseIs
      simp only [pure, Except.pure, Except.ok.injEq] at found
      exact ⟨base, baseIs, found.symm⟩
    · cases found
  · rename_i noDef
    rw [noDef]
    split at found
    · rename_i ex exFound
      simp only [pure, Except.pure, Except.ok.injEq] at found
      subst found
      have sameName : ex.name = sym.name := by simpa using List.find?_some exFound
      obtain ⟨earlier, isEarlier, defines⟩ := before ex (List.mem_of_find?_eq_some exFound)
      exact ⟨earlier, isEarlier, sameName ▸ defines⟩
    · split at found <;> cases found

/-- The `k`-th result of a list that `mapM` maps without error is the image of the `k`-th
element. -/
theorem mapM_ok_getElem? {α β ε : Type} {f : α → Except ε β} :
    ∀ {items : List α} {results : List β}, items.mapM f = .ok results →
      ∀ {index : Nat} {item : α}, items[index]? = some item →
        ∃ result, results[index]? = some result ∧ f item = .ok result
  | [], _, _, _, _, found => by cases found
  | first :: rest, results, mapped, index, item, found => by
    simp only [List.mapM_cons] at mapped
    cases firstResult : f first with
    | error message => simp [firstResult, bind, Except.bind] at mapped
    | ok value =>
      cases restResult : rest.mapM f with
      | error message => simp [firstResult, restResult, bind, Except.bind] at mapped
      | ok values =>
        simp [firstResult, restResult, bind, Except.bind, pure, Except.pure] at mapped
        subst mapped
        cases index with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at found
          subst found
          exact ⟨value, rfl, firstResult⟩
        | succ index =>
          simp only [List.getElem?_cons_succ] at found ⊢
          exact mapM_ok_getElem? restResult found

/-- An export of an object is a global symbol it defines, with the address its symbols' addresses
give it. -/
theorem mem_exportsOf {obj : Object} {addrs : List Nat} {ex : Export}
    (mem : ex ∈ exportsOf obj addrs) :
    ∃ (index : Nat) (sym : Symbol), obj.symbols[index]? = some sym ∧ sym.global = true ∧
      sym.def?.isSome ∧
      ex.name = sym.name ∧ addrs[index]? = some ex.addr := by
  simp only [exportsOf, List.mem_map, List.mem_filter, Bool.and_eq_true] at mem
  obtain ⟨⟨sym, addr⟩, ⟨pairMem, isGlobal, isDefined⟩, isEx⟩ := mem
  subst isEx
  obtain ⟨index, found⟩ := List.mem_iff_getElem?.mp pairMem
  rw [List.getElem?_zip_eq_some] at found
  exact ⟨index, sym, found.1, isGlobal, isDefined, rfl, found.2⟩

/-- Resolving the objects from position `object`, given exports of the objects before it, gives
every symbol of every object its definition's address. The proof follows the objects in order:
each object's symbols are resolved by `symbolAddress_ok`, and its exports are added to those the
later objects see. -/
theorem resolve_addresses {runs : List KindRun} {externs : List String} {objects : List Object} :
    ∀ {rest : List Object} {object : Nat} {exports : List Export} {resolution : Resolution},
      objects.drop object = rest → ExportsBefore objects { runs, externs, object, exports } →
      resolve runs externs object exports rest = .ok resolution →
      ∀ {position : Nat} {obj : Object}, rest[position]? = some obj →
        ∀ {index : Nat} {sym : Symbol}, obj.symbols[index]? = some sym →
          AddressOf ⟨objects, runs⟩ (object + position) sym
            ((resolution.addrs.getD position []).getD index 0)
  | [], _, _, _, _, _, _, _, _, found, _, _, _ => by cases found
  | first :: rest, object, exports, resolution, suffix, before, resolved, position, obj, found,
      index, sym, symFound => by
    simp only [resolve, bind, Except.bind] at resolved
    split at resolved
    · cases resolved
    · rename_i addrs addrsOk
      split at resolved
      · cases resolved
      · split at resolved
        · cases resolved
        · rename_i later laterOk
          simp only [pure, Except.pure, Except.ok.injEq] at resolved
          subst resolved
          have firstAt : objects[object]? = some first := by
            rw [← Nat.add_zero object, ← List.getElem?_drop, suffix]; rfl
          -- the exports of `first` are definitions at position `object`
          have mine :
              ExportsBefore objects
                { runs, externs, object := object + 1,
                  exports := exports ++ exportsOf first addrs } := by
            intro ex exMem
            cases List.mem_append.mp exMem with
            | inl old =>
              obtain ⟨earlier, isEarlier, defines⟩ := before ex old
              exact ⟨earlier, show earlier < object + 1 by simp only at isEarlier; omega, defines⟩
            | inr new =>
              obtain ⟨k, exSym, exFound, isGlobal, isDefined, sameName, addrFound⟩ :=
                mem_exportsOf new
              obtain ⟨result, resultFound, resultOk⟩ := mapM_ok_getElem? addrsOk exFound
              rw [addrFound, Option.some.injEq] at resultFound
              subst resultFound
              have address := symbolAddress_ok before _ _ resultOk
              unfold AddressOf at address
              obtain ⟨place, placeIs⟩ := Option.isSome_iff_exists.mp isDefined
              rw [placeIs] at address
              obtain ⟨base, baseIs, addrIs⟩ := address
              exact ⟨object, show object < object + 1 by omega, first, firstAt, exSym, List.mem_of_getElem? exFound,
                isGlobal, sameName.symm, place, placeIs, base, baseIs, addrIs⟩
          cases position with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at found
            subst found
            obtain ⟨result, resultFound, resultOk⟩ := mapM_ok_getElem? addrsOk symFound
            have picked : ((addrs :: later.addrs).getD 0 []).getD index 0 = result := by
              simp [resultFound]
            rw [picked, Nat.add_zero]
            exact symbolAddress_ok before _ _ resultOk
          | succ position =>
            simp only [List.getElem?_cons_succ] at found
            have restSuffix : objects.drop (object + 1) = rest := by
              rw [← List.drop_drop, suffix, List.drop_one, List.tail_cons]
            simp only [List.getD_cons_succ]
            rw [show object + (position + 1) = object + 1 + position by omega]
            exact resolve_addresses restSuffix mine laterOk found symFound

/-- The linker places each symbol's definition where the relocations point. In the image `link`
gives, the field of every relocation of every placed section lies in a segment of the image and
holds what the relocation's kind asks for, computed from the address of the definition of the
relocation's symbol, as `AddressOf` gives it. This joins `link_field` and `resolve_addresses`. -/
theorem link_relocation (linked : Linked) (site : RelocSite linked.objects)
    (placedIn : ∃ run ∈ imageLayout linked.objects linked.opts, site.placed ∈ run.placed) :
    ∃ sym, (linked.objects.getD site.placed.ref.object default).symbols[site.reloc.symbol]? =
        some sym ∧
      ∃ target, AddressOf ⟨linked.objects, imageLayout linked.objects linked.opts⟩
          site.placed.ref.object sym target ∧
        ∃ segment ∈ linked.image.segments, SegmentHolds segment site.placed.addr
          (fieldRequest site.reloc target (site.placed.addr + site.reloc.offset)) := by
  obtain ⟨resolution, resolved, segment, segmentMem, holds⟩ := link_field linked site placedIn
  -- the proof works on the fields themselves
  obtain ⟨objects, opts, image, linkedOk⟩ := linked
  obtain ⟨placed, reloc, relocMem, inSection⟩ := site
  obtain ⟨run, runMem, placedMem⟩ := placedIn
  simp only at relocMem inSection runMem placedMem resolved segmentMem holds ⊢
  have checked : checkObjects 0 objects = .ok () := by
    simp only [link, bind, Except.bind] at linkedOk
    split at linkedOk
    · cases linkedOk
    · assumption
  obtain ⟨obj, objFound, _⟩ := mem_sectionRefs (mem_placeRun ((layoutRuns_placed run runMem) ▸
    placedMem) |> fun mem => (List.mem_filter.mp mem).1)
  have objIs : objects.getD placed.ref.object default = obj := by simp [objFound]
  rw [objIs] at relocMem ⊢
  obtain ⟨inRange, _⟩ :=
    relocProblem_none (checkObjects_relocs checked obj (List.mem_of_getElem? objFound) reloc
      relocMem)
  have symFound : obj.symbols[reloc.symbol]? = some obj.symbols[reloc.symbol] :=
    List.getElem?_eq_getElem inRange
  have address := resolve_addresses (objects := objects) (List.drop_zero)
    (fun _ mem => by cases mem) resolved objFound symFound
  rw [Nat.zero_add] at address
  exact ⟨_, symFound, _, address, segment, segmentMem, holds⟩

end Millipede.Linker

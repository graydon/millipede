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
relocation holds what its kind asks for. `runSegment_field` carries this to the segment that
holds the section, using `runBytes_slice`, which finds each section's bytes in its segment, and
`link_field`, the headline of the file, carries it to the image `link` gives: every relocation of
every placed section has its field, in a segment of the image, computed from the address the
resolution gives its symbol.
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

/-! ## Segments -/

/-- Sections with their bytes in increasing order of address from `pos`, each starting at or
after the end of the one before. This is proof-only evidence. -/
def Ascending : Nat → List (Placed × List UInt8) → Prop
  | _, [] => True
  | pos, entry :: rest => pos ≤ entry.1.addr ∧ Ascending (entry.1.addr + entry.2.length) rest

/-- Every section of a run in increasing order from `pos` starts at or after `pos`. -/
theorem ascending_le {pos : Nat} {entries : List (Placed × List UInt8)}
    (ascending : Ascending pos entries) {entry : Placed × List UInt8} (mem : entry ∈ entries) :
    pos ≤ entry.1.addr := by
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
    (ascending : Ascending pos entries) {entry : Placed × List UInt8} (mem : entry ∈ entries) :
    ((runBytes pos entries).drop (entry.1.addr - pos)).take entry.2.length = entry.2 := by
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
        ascending_le ascending.2 inRest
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
theorem placeRun_ascending {pos : Nat} {refs : List SectionRef}
    {entries : List (Placed × List UInt8)} (placedFirst : entries.map Prod.fst = placeRun pos refs)
    (lengths : ∀ entry ∈ entries, entry.2.length = entry.1.ref.sec.bytes.length) :
    Ascending pos entries := by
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
        exact ih placedFirst.2 (fun entry mem => lengths entry (by simp [mem]))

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

/-- In the segment the linker gives for a run of sections with bytes in the file, the field of
each relocation of each section holds what the relocation's kind asks for, at the field's
address less the segment's address. The proof finds the section's bytes in the segment with
`runBytes_slice` and the field in them with `linkedSection_field`. -/
theorem runSegment_field {opts : LinkOptions} {objects : List Object}
    {resolution : Resolution} {run : KindRun} {segment : Segment}
    (segmentOk : runSegment opts objects resolution run = .ok (some segment))
    (inFile : run.kind ≠ .bss) (runPlaced : RunPlaced objects run) {placed : Placed}
    (placedMem : placed ∈ run.placed) {reloc : Reloc}
    (relocMem : reloc ∈ (objects.getD placed.ref.object default).relocs)
    (inSection : reloc.sectionIdx = placed.ref.index) :
    segment.vaddr ≤ placed.addr ∧
    FieldHolds reloc.kind ((resolution.addrs.getD placed.ref.object []).getD reloc.symbol 0)
      (placed.addr + reloc.offset) reloc.addend
      ((segment.bytes.drop (placed.addr + reloc.offset - segment.vaddr)).take
        (fieldWidth reloc.kind)) := by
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
    have ⟨inOrder, eachOk⟩ := mapM_pair_ok (g := linkedSection opts objects resolution)
      (by
        intro item result itemOk
        cases linked : linkedSection opts objects resolution item with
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
      fun other mem => linkedSection_length (eachOk other mem)
        (runPlaced.fits other.1 (inOrder ▸ List.mem_map_of_mem mem))
    obtain ⟨refs, placedRefs⟩ := runPlaced.placed
    have ascending : Ascending run.start contents :=
      placeRun_ascending (inOrder.trans placedRefs) lengths
    have atStart : run.start ≤ entry.1.addr := ascending_le ascending entryMem
    refine ⟨atStart, ?_⟩
    have slice := runBytes_slice ascending entryMem
    have field := linkedSection_field (eachOk entry entryMem)
      (runPlaced.fits entry.1 (inOrder ▸ List.mem_map_of_mem entryMem)) relocMem inSection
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
    simpa [within] using field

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
    ∃ sec, obj.sections[reloc.sectionIdx]? = some sec ∧ sec.kind ≠ .bss ∧
      reloc.offset + fieldWidth reloc.kind ≤ sec.bytes.length := by
  unfold relocProblem at noProblem
  split at noProblem
  · cases noProblem
  · split at noProblem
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
theorem layoutRuns_placed {refs : List SectionRef} {pos : Nat} {kinds : List SectionKind}
    {run : KindRun} (mem : run ∈ layoutRuns refs pos kinds) :
    run.placed = placeRun run.start (refs.filter fun ref => ref.sec.kind = run.kind) := by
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
    {run : KindRun} (checked : checkObjects 0 objects = .ok ())
    (mem : run ∈ layoutRuns (sectionRefs objects) pos kinds) :
    RunPlaced objects run ∧ ∀ placed ∈ run.placed, placed.ref.sec.kind = run.kind := by
  have placedEq := layoutRuns_placed mem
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
  obtain ⟨sec, found, _, fits⟩ :=
    relocProblem_none (checkObjects_relocs checked obj objMem reloc relocMem)
  rw [inSection, secFound] at found
  cases found
  exact fits

/-- A run with sections and bytes in the file gives a segment. -/
theorem runSegment_some {opts : LinkOptions} {objects : List Object} {resolution : Resolution}
    {run : KindRun} {result : Option Segment}
    (segmentOk : runSegment opts objects resolution run = .ok result)
    (nonEmpty : run.placed ≠ []) : ∃ segment, result = some segment := by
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

/-- In the image `link` gives, the field of every relocation of every placed section holds what
the relocation's kind asks for: a segment of the image holds the field at its address, and the
field is computed from the address the resolution gives the relocation's symbol. The proof
follows `link`: `checkObjects` gives that every field lies inside its section, the layout places
the run with `layoutRuns_runPlaced`, and `runSegment_field` finds the field in the run's
segment. -/
theorem link_field {objects : List Object} {opts : LinkOptions} {image : Image}
    (linked : link objects opts = .ok image) {run : KindRun}
    (runMem : run ∈ layoutRuns (sectionRefs objects) opts.base kindOrder) {placed : Placed}
    (placedMem : placed ∈ run.placed) {reloc : Reloc}
    (relocMem : reloc ∈ (objects.getD placed.ref.object default).relocs)
    (inSection : reloc.sectionIdx = placed.ref.index) :
    ∃ resolution, resolve (layoutRuns (sectionRefs objects) opts.base kindOrder) opts.externs 0
        [] objects = .ok resolution ∧
      ∃ segment ∈ image.segments, segment.vaddr ≤ placed.addr ∧
        FieldHolds reloc.kind ((resolution.addrs.getD placed.ref.object []).getD reloc.symbol 0)
          (placed.addr + reloc.offset) reloc.addend
          ((segment.bytes.drop (placed.addr + reloc.offset - segment.vaddr)).take
            (fieldWidth reloc.kind)) := by
  simp only [link, bind, Except.bind] at linked
  split at linked
  · cases linked
  · rename_i checked
    split at linked
    · cases linked
    · rename_i resolution resolved
      split at linked
      · cases linked
      · rename_i segments segmentsOk
        split at linked
        · cases linked
        · simp only [pure, Except.pure, Except.ok.injEq] at linked
          subst linked
          refine ⟨resolution, resolved, ?_⟩
          have ⟨runPlaced, kinds⟩ := layoutRuns_runPlaced checked runMem
          obtain ⟨result, resultMem, resultOk⟩ := mapM_ok_mem segmentsOk run runMem
          obtain ⟨segment, isSome⟩ :=
            runSegment_some resultOk (List.ne_nil_of_mem placedMem)
          subst isSome
          -- the run has bytes in the file, since its section has a relocation
          have inFile : run.kind ≠ .bss := by
            obtain ⟨obj, objFound, secFound⟩ :=
              mem_sectionRefs (mem_placeRun ((layoutRuns_placed runMem) ▸ placedMem) |>
                fun mem => (List.mem_filter.mp mem).1)
            have objIs : objects.getD placed.ref.object default = obj := by simp [objFound]
            rw [objIs] at relocMem
            obtain ⟨sec, found, notBss, _⟩ := relocProblem_none
              (checkObjects_relocs checked obj (List.mem_of_getElem? objFound) reloc relocMem)
            rw [inSection, secFound] at found
            cases found
            exact kinds placed placedMem ▸ notBss
          exact ⟨segment, List.mem_filterMap.mpr ⟨_, resultMem, rfl⟩,
            runSegment_field resultOk inFile runPlaced placedMem relocMem inSection⟩

end Millipede.Linker

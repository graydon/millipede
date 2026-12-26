module

public import Millipede.Object.ElfLoadProofs
import Millipede.Object.LinkProofs

/-!
# Proofs about the reader

The headline is `readRelocatable_relocatableBytes`: reading the ELF relocatable file the writer
gives for a well-formed object gives the object in the form the writer stores it, `normalize`.

The proof follows the reader through the file for both ELF32 and ELF64.
`sectionHeaders64_relocatableBytes` and `sectionHeaders32_relocatableBytes` read back the section
header table, whose fields fit by `fileHeaders64_fit` and `fileHeaders32_fit`; the loaded sections
are the object's own, by `loaded_relocatableBytes64` and `loaded_relocatableBytes32`, and each
reads back by `section_read64` and `section_read32`; `symbols_read64`/`symbols_read32` and
`relocs_read64`/`relocs_read32` read the entries of the tables that `find_symtab64`/`find_symtab32`
and `filter_rela64`/`filter_rela32` find.
-/

namespace Millipede.Elf

open Millipede.Obj Millipede.Bytes Millipede.Loader

/-! ## Where the writer puts the sections -/

/-- Placing sections keeps them in order. -/
public theorem placeSections_entries (pos : Nat) (entries : List SectionEntry) :
    (placeSections pos entries).map PlacedSection.entry = entries := by
  induction entries generalizing pos <;> simp_all [placeSections]

/-- The contents of placed sections end where the last section ends. -/
public theorem placedBodies_length (pos : Nat) (entries : List SectionEntry) :
    pos + (placedBodies pos (placeSections pos entries)).length =
      placedEnd pos (placeSections pos entries) := by
  induction entries generalizing pos with
  | nil => simp [placeSections, placedBodies, placedEnd]
  | cons entry rest ih =>
    have := le_alignUp pos entry.align; have := ih (alignUp pos entry.align + entry.body.length)
    simp [placeSections, placedBodies, placedEnd, zeros] at this ⊢; omega

/-- The contents of each placed section lie in the sections' part of the file at its offset. -/
public theorem placedBodies_split {pos : Nat} {entries : List SectionEntry} {placed : PlacedSection}
    (mem : placed ∈ placeSections pos entries) :
    ∃ before tail : List UInt8,
      placedBodies pos (placeSections pos entries) = before ++ placed.entry.body ++ tail ∧
        pos + before.length = placed.offset := by
  induction entries generalizing pos with
  | nil => simp [placeSections] at mem
  | cons entry rest ih =>
    have above := le_alignUp pos entry.align
    simp only [placeSections, List.mem_cons] at mem
    rcases mem with rfl | mem
    · exact
        ⟨zeros (alignUp pos entry.align - pos), _, by
          simp only [placeSections, placedBodies]; rfl, by
          simp [zeros]; omega⟩
    · obtain ⟨before, tail, split, length⟩ := ih mem
      exact
        ⟨zeros (alignUp pos entry.align - pos) ++ entry.body ++ before, tail, by
          simp only [placeSections, placedBodies, split, List.append_assoc], by
          simp [zeros]; omega⟩

/-- The contents of each placed section lie in an object's ELF64 file at the section's offset. -/
public theorem relocatableBytes64_section {obj : Object} {placed : PlacedSection}
    (mem : placed ∈ placedFile64 obj) :
    ∃ before tail : List UInt8,
      relocatableBytes64 obj = before ++ placed.entry.body ++ tail ∧
        before.length = placed.offset := by
  obtain ⟨before, tail, split, length⟩ := placedBodies_split mem
  exact
    ⟨(relocatableHeader64 obj).bytes64 ++ before, _, by
      rw [relocatableBytes64, placedFile64, split]; simp only [List.append_assoc]; rfl, by
      simp [FileHeader.bytes64_length]; omega⟩

/-- An object's ELF64 section header table starts at the offset its file header names. -/
public theorem relocatableBytes64_drop_headers (obj : Object) :
    (relocatableBytes64 obj).drop (headersOffset64 obj) = headerTable64 obj := by
  have ends := placedBodies_length fileHeaderSize64 (fileSections64 obj)
  have aligned := le_alignUp (placedEnd fileHeaderSize64 (placedFile64 obj)) 8
  rw [relocatableBytes64, ← List.append_assoc, ← List.append_assoc]
  exact
    List.drop_left'
      (by
        simp [FileHeader.bytes64_length, zeros, headersOffset64, placedFile64] at ends aligned ⊢
        omega)

/-! ## Section headers -/

-- The proofs index the sections of a file with `getD`, which needs a default section.
deriving instance Inhabited for SectionEntry, PlacedSection

/-- The section header of a placed section named at `nameOffset`, as the reader reads it. -/
@[expose] public def PlacedSection.header (nameOffset : Nat) (placed : PlacedSection) : SectionHeader :=
  { name := nameOffset, type := placed.entry.type, flags := placed.entry.flags,
    offset := placed.offset, size := placed.entry.size, link := placed.entry.link,
    info := placed.entry.info, align := max placed.entry.align 1 }

/-- Every field of an ELF64 section header fits in 64 bits. This is proof-only evidence. -/
@[expose] public def SectionHeader.Fits64 (header : SectionHeader) : Prop :=
  header.name < 2 ^ 32 ∧
    header.type < 2 ^ 32 ∧
    header.flags < 2 ^ 64 ∧
    header.offset < 2 ^ 64 ∧
    header.size < 2 ^ 64 ∧ header.link < 2 ^ 32 ∧ header.info < 2 ^ 32 ∧ header.align < 2 ^ 64

/-- The ELF64 section header of a placed section reads back, when its fields fit. -/
public theorem readSectionHeader64_bytes (nameOffset : Nat) (placed : PlacedSection)
    (rest : List UInt8) (fits : (placed.header nameOffset).Fits64) :
    readSectionHeader64 (sectionHeaderBytes64 nameOffset placed ++ rest) 0 =
      placed.header nameOffset := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := fits
  simp only [PlacedSection.header, Nat.reducePow] at h0 h1 h2 h3 h4 h5 h6 h7 ⊢
  simp [readSectionHeader64, readLe_eq, sectionHeaderBytes64, drop_le_append, take_le_append,
    leValue_le, h0, h1, h2, h3, h4, h5, h6, h7]

/-- The null ELF64 section header reads back as all zeros. -/
public theorem readSectionHeader64_null (rest : List UInt8) :
    readSectionHeader64 (zeros sectionHeaderSize64 ++ rest) 0 = default := by
  simp only [readSectionHeader64, readLe_eq, zeros, sectionHeaderSize64, Nat.zero_add,
    List.drop_append_of_le_length, List.length_replicate, List.drop_replicate, Nat.reduceSub,
    Nat.reduceLeDiff, List.take_append_of_le_length, List.take_replicate, Nat.min_eq_left]
  rfl

/-- An ELF64 section header reads the same from the bytes after its offset. -/
public theorem readSectionHeader64_drop (file : List UInt8) (offset : Nat) :
    readSectionHeader64 file offset = readSectionHeader64 (file.drop offset) 0 := by
  simp [readSectionHeader64, readLe_eq, List.drop_drop]

/-- An ELF64 section header takes `sectionHeaderSize64` bytes. -/
public theorem sectionHeaderBytes64_length (nameOffset : Nat) (placed : PlacedSection) :
    (sectionHeaderBytes64 nameOffset placed).length = sectionHeaderSize64 := by
  simp [sectionHeaderBytes64, length_le, sectionHeaderSize64]

/-- An ELF64 file's section headers read back as the null one and each placed section's, if they
fit. -/
theorem sectionHeaders64_relocatableBytes {obj : Object}
    (fits :
      ∀ k (inRange : k < (placedFile64 obj).length),
        ((placedFile64 obj)[k].header ((sectionNames64 obj).offset k)).Fits64) :
    (List.range ((placedFile64 obj).length + 1)).map
        (fun i =>
          readSectionHeader64 (relocatableBytes64 obj)
            (headersOffset64 obj + i * sectionHeaderSize64)) =
      default ::
        (List.range (placedFile64 obj).length).map
          (fun k => ((placedFile64 obj).getD k default).header ((sectionNames64 obj).offset k)) := by
  rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.cons.injEq]
  refine
    ⟨by
      rw [readSectionHeader64_drop, Nat.zero_mul, Nat.add_zero, relocatableBytes64_drop_headers,
        headerTable64, readSectionHeader64_null],
      List.ext_getElem (by simp) fun k inRange _ => ?_⟩
  simp only [List.length_map, List.length_range] at inRange
  simp only [List.getElem_map, List.getElem_range, Function.comp]
  rw [readSectionHeader64_drop, Nat.succ_mul, Nat.add_comm (k * _), ← Nat.add_assoc, ← List.drop_drop,
    ← List.drop_drop, relocatableBytes64_drop_headers, headerTable64, List.drop_left' (by simp [zeros]),
    ← List.append_nil (List.flatten _),
    drop_flatten_records
      (fun entry : Nat × PlacedSection =>
        sectionHeaderBytes64 ((sectionNames64 obj).offset entry.1) entry.2)
      (fun _ => sectionHeaderBytes64_length _ _) _ [] (by simpa using inRange),
    List.getElem_zip, List.getElem_range, readSectionHeader64_bytes _ _ _ (fits k inRange)]
  simp [List.getD_eq_getElem?_getD, inRange]

/-! ## Indices -/

/-- The indices below `n` that satisfy a predicate true exactly from `m` to `m + r` are those. -/
public theorem filter_range_interval {p : Nat → Bool} {m r n : Nat} (within : m + r ≤ n)
    (exactly : ∀ k < n, p k = decide (m ≤ k ∧ k < m + r)) :
    (List.range n).filter p = (List.range r).map (m + ·) := by
  rw [show n = m + (r + (n - m - r)) by omega, List.range_add, List.range_add]
  simp only [List.filter_append, List.map_append, List.map_map]
  rw [List.filter_eq_nil_iff.mpr, List.filter_eq_self.mpr, List.filter_eq_nil_iff.mpr]
  · simp
  all_goals intro k mem; simp only [List.mem_map, List.mem_range, Function.comp] at mem
  all_goals
    first
    | (rw [exactly _ (by omega)]; simp; omega)
    | (obtain ⟨j, below, rfl⟩ := mem; rw [exactly _ (by omega)]; simp; try omega)

/-- The first index below `n` satisfying `p` is `j` when `j` does and no smaller index does. -/
public theorem find?_range {p : Nat → Bool} {j n : Nat} (inRange : j < n) (found : p j)
    (first : ∀ k < j, p k = false) : (List.range n).find? p = some j := by
  rw [show n = j + (1 + (n - j - 1)) by omega, List.range_add, List.range_add]
  simp only [List.find?_append, List.find?_map]
  rw [List.find?_eq_none.mpr (fun k mem => by simp [first k (List.mem_range.mp mem)])]
  simp [Function.comp, found]

/-- The section of each relocation section is one of the object's sections. -/
public theorem withRelocs_getD_lt {obj : Object} {j : Nat} (below : j < (withRelocs obj).length) :
    ((withRelocs obj).getD j default).1 < obj.sections.length := by
  obtain ⟨zipped, -⟩ := List.mem_filter.mp (List.getElem_mem below)
  obtain ⟨i, inRange, found⟩ := List.mem_iff_getElem.mp zipped
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem below, Option.getD_some, ← found]
  simp at inRange ⊢; omega

/-- The relocation sections of an object number at most its sections. -/
public theorem withRelocs_length_le (obj : Object) : (withRelocs obj).length ≤ obj.sections.length := by
  simpa [withRelocs] using
    List.length_filter_le
      (fun entry : Nat × Section => obj.relocs.any fun reloc => reloc.sectionIdx = entry.1)
      ((List.range obj.sections.length).zip obj.sections)

/-- An object's ELF64 file holds its sections, its relocation sections and four more. -/
theorem placedFile64_length (obj : Object) :
    (placedFile64 obj).length = obj.sections.length + (withRelocs obj).length + 4 := by
  rw [placedFile64, ← List.length_map (f := PlacedSection.entry), placeSections_entries,
    fileSections64]
  simp [tailSections64]; omega

/-- The `k`-th section of an object's ELF64 file: its own, a relocation section, or one of four
more. -/
theorem fileSections64_getD (obj : Object) (k : Nat) :
    (fileSections64 obj).getD k default =
      if k < obj.sections.length then objectSection (obj.sections.getD k default)
      else
        if k < obj.sections.length + (withRelocs obj).length then
          relaEntry64 obj ((withRelocs obj).getD (k - obj.sections.length) default)
        else
          (tailSections64 obj).getD (k - obj.sections.length - (withRelocs obj).length) default := by
  rw [fileSections64]; simp only [List.getD_eq_getElem?_getD]
  split <;> rename_i h
  · rw [List.getElem?_append_left (by simp [h])]; simp [h]
  · rw [List.getElem?_append_right
        (by
          simp; omega)]
    split
    · rw [List.getElem?_append_left
          (by
            simp; omega)]
      simp [show k - obj.sections.length < (withRelocs obj).length by omega]
    · rw [List.getElem?_append_right
          (by
            simp; omega)];
      simp [Nat.sub_sub]

/-- The sections of an ELF64 file after its relocation sections are the four the writer adds. -/
theorem fileSections64_getD_tail (obj : Object) (t : Nat) :
    (fileSections64 obj).getD (obj.sections.length + (withRelocs obj).length + t) default =
      (tailSections64 obj).getD t default := by
  rw [fileSections64_getD]
  split
  · omega
  split
  · omega
  congr 1; omega

/-- The `k`-th placed section of an object's ELF64 file holds the `k`-th section. -/
theorem placedFile64_entry {obj : Object} {k : Nat} (inRange : k < (placedFile64 obj).length) :
    (placedFile64 obj)[k].entry = (fileSections64 obj).getD k default := by
  have := congrArg (·[k]?) (placeSections_entries fileHeaderSize64 (fileSections64 obj))
  simp only [placedFile64] at inRange ⊢
  rw [List.getElem?_map, List.getElem?_eq_getElem inRange] at this
  rw [List.getD_eq_getElem?_getD, ← this]; rfl

/-- An object's ELF64 file places each of its sections. -/
theorem fileSections64_length (obj : Object) :
    (fileSections64 obj).length = (placedFile64 obj).length := by
  simpa [placedFile64] using
    (congrArg List.length (placeSections_entries fileHeaderSize64 (fileSections64 obj))).symm

/-- The ELF64 section headers of an object's file after the null header. -/
@[expose] public def fileHeaders64 (obj : Object) : List SectionHeader :=
  (List.range (placedFile64 obj).length).map fun k =>
    ((placedFile64 obj).getD k default).header ((sectionNames64 obj).offset k)

/-- The `k`-th section header of an object's ELF64 file holds the `k`-th section's fields, the
offset of its name and the offset of its contents. -/
theorem fileHeader64_eq {obj : Object} {k : Nat} (inRange : k < (placedFile64 obj).length) :
    (fileHeaders64 obj).getD k default =
      let sec : SectionEntry := (fileSections64 obj).getD k default
      { name := (sectionNames64 obj).offset k, type := sec.type, flags := sec.flags,
        offset := (placedFile64 obj)[k].offset, size := sec.size, link := sec.link, info := sec.info,
        align := max sec.align 1 } := by
  rw [← placedFile64_entry inRange]
  simp [fileHeaders64, List.getD_eq_getElem?_getD, inRange, PlacedSection.header]

/-! ## Symbols -/

/-- The symbol table holds every symbol of an object once. -/
public theorem symbolOrder_length (obj : Object) : (symbolOrder obj).length = obj.symbols.length := by
  have split :=
    List.length_eq_countP_add_countP (fun entry : Nat × Symbol => elfGlobal entry.2) (l :=
      (List.range obj.symbols.length).zip obj.symbols)
  simp [List.countP_eq_length_filter] at split
  simp [symbolOrder]
  omega

/-- Every symbol of an object has a place in the symbol table. -/
public theorem mem_symbolOrder {obj : Object} {index : Nat} (below : index < obj.symbols.length) :
    index ∈ symbolOrder obj := by
  have pair : (index, obj.symbols[index]) ∈ (List.range obj.symbols.length).zip obj.symbols := by
    rw [List.mem_iff_getElem]; exact ⟨index, by simpa using below, by simp⟩
  simp only [symbolOrder, List.mem_append, List.mem_map, List.mem_filter]
  cases global : elfGlobal obj.symbols[index]
  · exact .inl ⟨_, ⟨pair, by simp [global]⟩, rfl⟩
  · exact .inr ⟨_, ⟨pair, by simp [global]⟩, rfl⟩

/-- The symbol table holds only the object's symbols. -/
public theorem symbolOrder_lt {obj : Object} {index : Nat} (mem : index ∈ symbolOrder obj) :
    index < obj.symbols.length := by
  simp only [symbolOrder, List.mem_append, List.mem_map, List.mem_filter] at mem
  rcases mem with ⟨entry, ⟨zipped, -⟩, rfl⟩ | ⟨entry, ⟨zipped, -⟩, rfl⟩ <;>
    simpa using (List.of_mem_zip zipped).1

/-- An ELF64 symbol takes `symEntrySize64` bytes in the symbol table. -/
public theorem symbolBytes64_length (obj : Object) (nameOffset : Nat) (sym : Symbol) :
    (symbolBytes64 obj nameOffset sym).length = symEntrySize64 := by
  simp [symbolBytes64, length_le, symEntrySize64]

/-- The ELF64 symbol table holds the null symbol and one entry per symbol. -/
public theorem symbolTable64_length (obj : Object) :
    (symbolTable64 obj).length = (obj.symbols.length + 1) * symEntrySize64 := by
  simp [symbolTable64, zeros, orderedSymbols, symbolOrder_length,
    length_flatten_records
        (fun entry : Nat × Symbol => symbolBytes64 obj ((symbolNames obj).offset entry.1) entry.2)
        (fun entry => symbolBytes64_length _ _ _),
    Nat.succ_mul, Nat.add_comm]

/-! ## The fields fit -/

/-- The section names' table holds the name of each section of an object's ELF64 file. -/
theorem sectionNames64_holds (obj : Object) :
    (sectionNames64 obj).Holds ((fileSections64 obj).map SectionEntry.name) := by
  have :=
    StringTable.build_holds
      ((obj.sections.map objectSection ++ (withRelocs obj).map (relaEntry64 obj)).map
          SectionEntry.name ++
        [".note.GNU-stack", ".symtab", ".strtab", ".shstrtab"])
  simpa [fileSections64, tailSections64, sectionNames64] using this

/-- The contents of each section of an object's ELF64 file lie in the file. -/
theorem fileSections64_body_le {obj : Object} {k : Nat} (inRange : k < (placedFile64 obj).length) :
    (placedFile64 obj)[k].offset + ((fileSections64 obj).getD k default).body.length ≤
      (relocatableBytes64 obj).length := by
  obtain ⟨before, tail, split, length⟩ := relocatableBytes64_section (List.getElem_mem inRange)
  rw [← placedFile64_entry inRange, split]; simp; omega

/-- The contents of each of the four sections after the relocation sections lie in the ELF64
file. -/
theorem tail64_body_le (obj : Object) {t : Nat} (small : t < 4) :
    ((tailSections64 obj).getD t default).body.length ≤ (relocatableBytes64 obj).length := by
  have :=
    fileSections64_body_le (obj := obj) (k := obj.sections.length + (withRelocs obj).length + t)
      (by
        rw [placedFile64_length]; omega)
  rw [fileSections64_getD_tail] at this; omega

/-- A well-formed 64-bit object has fewer than `2^32` symbols, as its symbol table lies in the
file. -/
theorem symbols64_lt {obj : Object} (h64 : obj.machine.width = .w64)
    (wellFormed : WellFormed obj) : obj.symbols.length < 2 ^ 32 := by
  have := tail64_body_le obj (t := 1) (by decide)
  simp [tailSections64, symbolTable64_length, symEntrySize64] at this
  have hFile := wellFormed.file
  simp only [relocatableBytes, h64] at hFile
  omega

/-- Every field of every section header of a well-formed 64-bit object's file fits in its
field. -/
theorem fileHeaders64_fit {obj : Object} (h64 : obj.machine.width = .w64)
    (wellFormed : WellFormed obj) {k : Nat} (inRange : k < (placedFile64 obj).length) :
    ((placedFile64 obj)[k].header ((sectionNames64 obj).offset k)).Fits64 := by
  have file := wellFormed.file
  simp only [relocatableBytes, h64] at file
  have count := wellFormed.count
  have symbols := symbols64_lt h64 wellFormed
  have relocs := withRelocs_length_le obj; have total := placedFile64_length obj
  have inFile := fileSections64_body_le inRange
  have namesInFile := tail64_body_le obj (t := 3) (by decide)
  simp only [tailSections64, List.getD_cons_succ, List.getD_cons_zero] at namesInFile
  have nameIn :=
    StringTable.offset_lt (sectionNames64_holds obj) k
      (by simpa [fileSections64_length] using inRange)
  simp only [SectionHeader.Fits64, PlacedSection.header, placedFile64_entry inRange]
  refine ⟨by omega, ?_⟩
  rw [fileSections64_getD] at inFile ⊢
  split
  · rename_i own
    obtain ⟨-, align, size, -⟩ := wellFormed.sections _ (List.getElem_mem own)
    simp only [wordBound, h64] at align
    simp only [own, ↓reduceIte, objectSection, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem own, Option.getD_some] at inFile ⊢
    have ⟨hN, hP, hF⟩ :=
      (fun x : SectionKind => by cases x <;> decide :
          ∀ x, shtNobits < 2 ^ 32 ∧ shtProgbits < 2 ^ 32 ∧ sectionFlags x < 2 ^ 64)
        obj.sections[k].kind
    split <;> dsimp only <;>
      exact
        ⟨by
          first
          | exact hN
          | exact hP,
          hF, by omega, by omega, by decide, by decide, by omega⟩
  · rename_i notOwn; split
    · rename_i isRela
      simp only [notOwn, isRela, ↓reduceIte, relaEntry64, shtRela] at inFile ⊢
      have := withRelocs_getD_lt (obj := obj) (j := k - obj.sections.length) (by omega)
      exact ⟨by decide, by decide, by omega, by omega, by omega, by omega, by decide⟩
    · rename_i notRela
      simp only [notOwn, notRela, ↓reduceIte] at inFile
      have locals := List.length_filter_le (fun sym => !elfGlobal sym) obj.symbols
      have small : k - obj.sections.length - (withRelocs obj).length < 4 := by omega
      generalize k - obj.sections.length - (withRelocs obj).length = t at small inFile ⊢
      rcases t with _ | _ | _ | _ | t <;>
        simp only [tailSections64, List.getD_cons_zero, List.getD_cons_succ, shtProgbits, shtSymtab,
          shtStrtab, localCount, symbolTable64_length, symEntrySize64] at inFile ⊢ <;>
        first
        | omega
        | exact ⟨by decide, by decide, by omega, by omega, by omega, by omega, by omega⟩

/-! ## The sections read back -/

/-- The bytes of an object's ELF64 file from a section's offset start with the section's
contents. -/
public theorem drop_section64 {obj : Object} {k : Nat} (inRange : k < (placedFile64 obj).length) :
    ∃ rest,
      (relocatableBytes64 obj).drop ((fileHeaders64 obj).getD k default).offset =
        ((fileSections64 obj).getD k default).body ++ rest := by
  obtain ⟨before, tail, split, length⟩ := relocatableBytes64_section (List.getElem_mem inRange)
  simp only [fileHeader64_eq inRange]
  exact
    ⟨tail, by
      rw [← placedFile64_entry inRange, split, ← length, List.append_assoc, List.drop_left]⟩

/-- The reader takes an ELF64 file section's contents, when its size is its contents' length. -/
theorem contents_fileHeaders64 {obj : Object} {k : Nat} (inRange : k < (placedFile64 obj).length)
    (sized :
      ((fileSections64 obj).getD k default).size =
        ((fileSections64 obj).getD k default).body.length) :
    contents (relocatableBytes64 obj) ((fileHeaders64 obj).getD k default) =
      ((fileSections64 obj).getD k default).body := by
  obtain ⟨rest, dropped⟩ := drop_section64 inRange
  rw [contents, dropped, fileHeader64_eq inRange]; simp only [sized, List.take_left]

/-- The contents the ELF64 reader takes for each of the four sections after the relocation
sections. -/
theorem contents_tail64 (obj : Object) {t : Nat} (small : t < 4) :
    contents (relocatableBytes64 obj)
        ((fileHeaders64 obj).getD (obj.sections.length + (withRelocs obj).length + t) default) =
      ((tailSections64 obj).getD t default).body := by
  rw [contents_fileHeaders64
      (by
        rw [placedFile64_length]; omega)
      (by
        rw [fileSections64_getD_tail]
        rcases t with _ | _ | _ | _ | _ <;>
          first
          | omega
          | simp [tailSections64]),
    fileSections64_getD_tail]

/-- Only the object's own sections are loaded in an ELF64 file. -/
theorem isLoaded_fileHeaders64 {obj : Object} {k : Nat} (inRange : k < (placedFile64 obj).length) :
    isLoaded ((fileHeaders64 obj).getD k default) = decide (k < obj.sections.length) := by
  have := placedFile64_length obj
  simp only [fileHeader64_eq inRange, isLoaded, fileSections64_getD]
  split
  · rename_i own
    have h1 :=
      ((fun x : SectionKind => by cases x <;> decide : ∀ x, sectionFlags x / 2 % 2 = 1)
        (obj.sections.getD k default).kind)
    simp only [objectSection, own, decide_true, List.getD_eq_getElem?_getD] at h1 ⊢
    split <;> simp [h1]
  · rename_i notOwn
    simp only [notOwn, decide_false]; split
    · simp [relaEntry64, shtRela, shtProgbits, shtNobits]
    · have small : k - obj.sections.length - (withRelocs obj).length < 4 := by omega
      generalize k - obj.sections.length - (withRelocs obj).length = t at small ⊢
      rcases t with _ | _ | _ | _ | t <;>
        simp only [tailSections64, List.getD_cons_zero, List.getD_cons_succ, shtProgbits,
          shtNobits] <;>
        first
        | rfl
        | omega
        | decide

/-- The sections the ELF64 reader loads are the object's own, one after the null section each. -/
theorem loaded_relocatableBytes64 (obj : Object) :
    (List.range ((placedFile64 obj).length + 1)).filter
        (fun i => isLoaded ((default :: fileHeaders64 obj).getD i default)) =
      (List.range obj.sections.length).map (· + 1) := by
  have total := placedFile64_length obj
  rw [List.range_succ_eq_map, List.filter_cons, List.filter_map]
  simp only [List.getD_cons_zero, show isLoaded default = false by decide, Bool.false_eq_true,
    ite_false, List.getD_cons_succ, Function.comp_def]
  rw [filter_range_interval (m := 0) (r := obj.sections.length) (by omega)
      (fun k inRange => by
        rw [isLoaded_fileHeaders64 inRange]; simp)]
  simp [Nat.add_comm]

/-- An object's section keeps its name in the file. -/
theorem objectSection_name (sec : Section) : (objectSection sec).name = sec.name := by
  unfold objectSection; split <;> rfl

/-- Each section of an ELF64 object reads back with its name, kind, bytes and alignment at least
1. -/
public theorem section_read64 {obj : Object} (wellFormed : WellFormed obj) {k : Nat}
    (own : k < obj.sections.length) :
    let header : SectionHeader := (fileHeaders64 obj).getD k default
    (do
        let name ← readName (sectionNames64 obj).bytes header.name
        pure
            { name := name, kind := sectionKind header, align := header.align,
              bytes :=
                if header.type = shtNobits then zeros header.size
                else contents (relocatableBytes64 obj) header } :
        Except String Section) =
      .ok { obj.sections[k] with align := max obj.sections[k].align 1 } := by
  have inRange : k < (placedFile64 obj).length := by
    have := placedFile64_length obj; omega
  obtain ⟨noZero, -, -, zeroed⟩ := wellFormed.sections _ (List.getElem_mem own)
  have sec : (fileSections64 obj).getD k default = objectSection obj.sections[k] := by
    rw [fileSections64_getD]; simp [List.getD_eq_getElem?_getD, own]
  -- the name is the `k`-th of the section names' table
  obtain ⟨tail, named⟩ :=
    (sectionNames64_holds obj).2 k (by simpa [fileSections64_length] using inRange)
  rw [List.getElem_map, List.getElem_eq_getD default, sec, objectSection_name] at named
  -- the kind, alignment and bytes come from the section
  cases kind : obj.sections[k].kind
  case
    bss =>
    have zEq : zeros obj.sections[k].bytes.length = obj.sections[k].bytes :=
      (List.eq_replicate_iff.mpr ⟨rfl, zeroed kind⟩).symm
    simp only [fileHeader64_eq inRange, sec]
    simp [readName_of_drop ⟨tail, named⟩ noZero, sectionKind, objectSection, kind, sectionFlags,
      shtNobits, zEq, pure, Except.pure, bind, Except.bind]
  all_goals
    simp only [contents_fileHeaders64 inRange
          (by
            rw [sec]; simp [objectSection, kind])]
    simp only [fileHeader64_eq inRange, sec]
    simp [readName_of_drop ⟨tail, named⟩ noZero, sectionKind, objectSection, kind, sectionFlags,
      shtNobits, shtProgbits, pure, Except.pure, bind, Except.bind]

/-! ## Symbols and relocations read back -/

/-- In the indices from one, `k + 1` is at position `k`. -/
theorem idxOf_succ_range {k m : Nat} (below : k < m) :
    ((List.range m).map (· + 1)).idxOf (k + 1) = k := by
  have nodup : ((List.range m).map (· + 1)).Nodup :=
    List.Pairwise.map _ (fun _ _ different => by omega) List.nodup_range
  have := nodup.idxOf_getElem k (by simpa using below)
  simpa using this

/-- The reader finds a section by the index after the null section. -/
public theorem objectIndex_succ {k m : Nat} (below : k < m) :
    objectIndex ((List.range m).map (· + 1)) (k + 1) = .ok k := by
  simp [objectIndex, idxOf_succ_range below, below, pure, Except.pure]

/-- An ELF64 symbol reads the same from the bytes after its offset. -/
public theorem readSymbol64_drop (file names : List UInt8) (loaded : List Nat) (offset : Nat) :
    readSymbol64 file names loaded offset = readSymbol64 (file.drop offset) names loaded 0 := by
  simp [readSymbol64, readLe_eq, List.drop_drop]

/-- One symbol's entry as the writer writes it, with its name's offset. This is data. -/
public structure SymbolEntry where
  /-- the object the symbol belongs to -/
  obj : Object
  /-- the symbol -/
  sym : Symbol
  /-- the bytes of the names' table -/
  names : List UInt8
  /-- the offset of the symbol's name in the table -/
  nameOffset : Nat

/-- An ELF64 symbol's entry fits its fields and its name is where it says. This is proof-only
evidence. -/
public structure SymbolEntry.Fits64 (entry : SymbolEntry) : Prop where
  /-- the name's offset fits in 32 bits -/
  nameFits : entry.nameOffset < 2 ^ 32
  /-- the name, with its ending zero, is at its offset of the table -/
  named : ∃ tail, entry.names.drop entry.nameOffset = cString entry.sym.name ++ tail
  /-- the symbol's section exists, its offset and size fit in 64 bits and its name has no zero
  byte, as `WellFormed.symbols` says -/
  symbolFits :
    (∀ place,
        entry.sym.def? = some place → place.1 < entry.obj.sections.length ∧ place.2 < 2 ^ 64) ∧
      entry.sym.size < 2 ^ 64 ∧ 0 ∉ entry.sym.name.toUTF8.toList
  /-- the object has fewer than `2^15` sections -/
  count : entry.obj.sections.length < 2 ^ 15

/-- The entry the ELF64 writer gives a symbol reads back as the symbol with its ELF binding,
whatever bytes follow it, when its name is at its offset of the names' table and its numbers fit. -/
public theorem readSymbol64_bytes (entry : SymbolEntry) (entryFits : entry.Fits64) :
    ∀ rest,
      readSymbol64 (symbolBytes64 entry.obj entry.nameOffset entry.sym ++ rest) entry.names
          ((List.range entry.obj.sections.length).map (· + 1)) 0 =
        .ok (some { entry.sym with global := elfGlobal entry.sym }) := by
  intro rest
  obtain ⟨obj, sym, names, nameOffset⟩ := entry
  obtain ⟨nameFits, named, ⟨placed, size, noZero⟩, count⟩ := entryFits
  simp only [Nat.reducePow] at nameFits size count placed ⊢
  cases defined : sym.def? <;>
    simp [readSymbol64, readLe_eq, symbolBytes64, drop_le_append, take_le_append, leValue_le, le_one,
      Core.Layout.bytesToNat, defined, symbolInfo, elfGlobal, Nat.mod_eq_of_lt nameFits,
      Nat.mod_eq_of_lt size, readName_of_drop named noZero, pure, Except.pure, bind, Except.bind]
  rename_i place; obtain ⟨inObject, offset⟩ := placed place defined
  have index' : place.1 + 1 < 65536 := by omega
  have notCommon : ¬place.1 + 1 ≥ 0xff00 := by omega
  simp [Nat.mod_eq_of_lt offset, Nat.mod_eq_of_lt index', notCommon, objectIndex_succ inObject]
  cases isTextSection obj place.1 <;> cases sym.global <;> simp

/-- An ELF64 relocation reads the same from the bytes after its offset. -/
public theorem readReloc64_drop (machine : Machine) (file : List UInt8) (kept : List Nat)
    (sectionIdx offset : Nat) :
    readReloc64 machine file kept sectionIdx offset =
      readReloc64 machine (file.drop offset) kept sectionIdx 0 := by
  simp [readReloc64, readLe_eq, List.drop_drop]

/-- An ELF64 relocation takes `relaEntrySize64` bytes. -/
public theorem relocBytes64_length (obj : Object) (reloc : Reloc) :
    (relocBytes64 obj reloc).length = relaEntrySize64 := by
  simp [relocBytes64, leInt64, length_le, relaEntrySize64]

/-- An ELF64 relocation's entry, read for section `sectionIdx`, fits: its numbers fit their fields
and the section is the relocation's own. This is proof-only evidence. -/
public structure RelocEntryFits64 (obj : Object) (reloc : Reloc) (sectionIdx : Nat) : Prop where
  /-- the relocation's section and symbol exist, and its offset and addend fit in 64 bits, as
  `WellFormed.relocs` says -/
  relocFits :
    reloc.sectionIdx < obj.sections.length ∧
      reloc.symbol < obj.symbols.length ∧
      reloc.offset < 2 ^ 64 ∧ -2 ^ 63 ≤ reloc.addend ∧ reloc.addend < 2 ^ 63
  /-- the object has fewer than `2^32` symbols -/
  symbols : obj.symbols.length < 2 ^ 32
  /-- the entry is read for the relocation's own section -/
  same : reloc.sectionIdx = sectionIdx
  /-- the relocation is of a kind the object's machine has -/
  kind : obj.machine.hasReloc reloc.kind

/-- The relocation type of a kind the machine has reads back as the kind and fits in 32 bits. -/
theorem relocKindOf_relocType {obj : Object} {reloc : Reloc}
    (has : obj.machine.hasReloc reloc.kind) :
    relocKindOf obj.machine (relocType obj reloc) = some reloc.kind ∧
      relocType obj reloc < 2 ^ 32 := by
  unfold relocType
  cases machine : obj.machine <;> cases kind : reloc.kind <;>
    simp only [machine, kind, Machine.hasReloc, Bool.false_eq_true] at has ⊢ <;>
    (try split) <;>
    (try split) <;>
    decide

/-- The entry the ELF64 writer gives a relocation of a well-formed object reads back as the
relocation with its symbol renumbered in the order of the symbol table, whatever bytes follow it. -/
public theorem readReloc64_bytes {obj : Object} {reloc : Reloc} {sectionIdx : Nat}
    (entryFits : RelocEntryFits64 obj reloc sectionIdx) :
    ∀ rest,
      readReloc64 obj.machine (relocBytes64 obj reloc ++ rest)
          ((List.range obj.symbols.length).map (· + 1)) sectionIdx 0 =
        .ok { reloc with symbol := (symbolOrder obj).idxOf reloc.symbol } := by
  intro rest
  obtain ⟨⟨-, named, offset, low, high⟩, symbols, rfl, hasKind⟩ := entryFits
  have position := symbolOrder_length obj ▸ List.idxOf_lt_length_of_mem (mem_symbolOrder named)
  have type := (relocKindOf_relocType hasKind).2
  have info : elfSymbolIndex obj reloc.symbol * 2 ^ 32 + relocType obj reloc < 2 ^ 64 := by
    simp only [elfSymbolIndex]; omega
  simp only [Nat.reducePow] at offset info
  have fields :
    readLe (relocBytes64 obj reloc ++ rest) 0 8 = reloc.offset ∧
      readLe (relocBytes64 obj reloc ++ rest) 8 8 =
        elfSymbolIndex obj reloc.symbol * 2 ^ 32 + relocType obj reloc ∧
      readLe (relocBytes64 obj reloc ++ rest) 16 8 = (reloc.addend % 2 ^ 64).toNat := by
    simp [readLe_eq, relocBytes64, leInt64, drop_le_append, take_le_append, leValue_le, offset,
      info, (by omega : reloc.addend % 18446744073709551616 < 18446744073709551616)]
  have addB :
    (if (reloc.addend % 2 ^ 64).toNat < 2 ^ 63 then ((reloc.addend % 2 ^ 64).toNat : Int)
      else ((reloc.addend % 2 ^ 64).toNat : Int) - 2 ^ 64) =
      reloc.addend := by
    split <;> omega
  simp only [readReloc64, Nat.zero_add, fields,
    show
        (elfSymbolIndex obj reloc.symbol * 2 ^ 32 + relocType obj reloc) / 2 ^ 32 =
          (symbolOrder obj).idxOf reloc.symbol + 1
        by
        simp only [elfSymbolIndex]; omega,
    show
        (elfSymbolIndex obj reloc.symbol * 2 ^ 32 + relocType obj reloc) % 2 ^ 32 =
          relocType obj reloc
        by omega,
    (relocKindOf_relocType hasKind).1, idxOf_succ_range position, addB,
    show
        ((List.range obj.symbols.length).map (· + 1)).contains
            ((symbolOrder obj).idxOf reloc.symbol + 1) =
          true
        by
        simp; omega,
    Bool.not_true, Bool.false_eq_true, ite_false];
  rfl

/-! ## The symbol table and relocation sections are found -/

/-- The symbol table is the first section of its type, after the relocation sections. -/
theorem find_symtab64 (obj : Object) :
    (default :: fileHeaders64 obj).find? (fun header => header.type = shtSymtab) =
      some
        ((fileHeaders64 obj).getD (obj.sections.length + (withRelocs obj).length + 1) default) := by
  have total := placedFile64_length obj
  rw [List.find?_cons]
  conv =>
    lhs; rw [← map_range_getD (fileHeaders64 obj)]
  rw [show (fileHeaders64 obj).length = (placedFile64 obj).length by simp [fileHeaders64],
    List.find?_map,
    find?_range (j := obj.sections.length + (withRelocs obj).length + 1) (by omega)]
  · simp [show decide ((default : SectionHeader).type = shtSymtab) = false by decide]
  · simp only [Function.comp,
      fileHeader64_eq
          (by omega : obj.sections.length + (withRelocs obj).length + 1 < (placedFile64 obj).length),
      fileSections64_getD_tail, tailSections64];
    simp
  · intro k before
    simp only [Function.comp, fileHeader64_eq (by omega : k < (placedFile64 obj).length),
      fileSections64_getD]
    split
    · simp only [objectSection]; split <;> simp [shtNobits, shtProgbits, shtSymtab]
    · split
      · simp [relaEntry64, shtRela, shtSymtab]
      · simp [show k - obj.sections.length - (withRelocs obj).length = 0 by omega, tailSections64,
          shtProgbits, shtSymtab]

/-- The relocation sections are those of their type whose section is loaded. -/
theorem filter_rela64 (obj : Object) :
    (default :: fileHeaders64 obj).filter
        (fun header =>
          decide (header.type = shtRela) &&
            ((List.range obj.sections.length).map (· + 1)).contains header.info) =
      (List.range (withRelocs obj).length).map fun j =>
        (fileHeaders64 obj).getD (obj.sections.length + j) default := by
  have total := placedFile64_length obj
  rw [List.filter_cons]
  conv =>
    lhs; rw [← map_range_getD (fileHeaders64 obj)]
  rw [show (fileHeaders64 obj).length = (placedFile64 obj).length by simp [fileHeaders64],
    List.filter_map,
    filter_range_interval (m := obj.sections.length) (r := (withRelocs obj).length) (by omega)]
  · simp [show decide ((default : SectionHeader).type = shtRela) = false by decide,
      Function.comp_def]
  · intro k inRange
    simp only [Function.comp, fileHeader64_eq inRange, fileSections64_getD]
    split
    · simp only [objectSection]; split <;> simp [shtNobits, shtProgbits, shtRela] <;> omega
    · split
      · have := withRelocs_getD_lt (obj := obj) (j := k - obj.sections.length) (by omega)
        simp only [List.getD_eq_getElem?_getD] at this; simp [relaEntry64, this]; omega
      · have small : k - obj.sections.length - (withRelocs obj).length < 4 := by omega
        generalize k - obj.sections.length - (withRelocs obj).length = t at small ⊢
        rcases t with _ | _ | _ | _ | t <;>
          simp [tailSections64, shtProgbits, shtSymtab, shtStrtab, shtRela] <;>
          omega

/-- The ELF64 symbol table reads back as each symbol in order, from one, with its ELF binding. -/
public theorem symbols_read64 {obj : Object} (h64 : obj.machine.width = .w64)
    (wellFormed : WellFormed obj) :
    let symtab : SectionHeader :=
      (fileHeaders64 obj).getD (obj.sections.length + (withRelocs obj).length + 1) default
    List.filterMapM
        (fun i => do
          let sym ←
            readSymbol64 (relocatableBytes64 obj)
                (contents (relocatableBytes64 obj)
                  ((default :: fileHeaders64 obj).getD symtab.link default))
                ((List.range obj.sections.length).map (· + 1))
                (symtab.offset + i * symEntrySize64)
          pure (sym.map ((i, ·))))
        ((List.range (symtab.size / symEntrySize64)).drop 1) =
      .ok
        (((List.range obj.symbols.length).map (· + 1)).map fun i =>
          (i,
            { (orderedSymbols obj).getD (i - 1) default with
              global := elfGlobal ((orderedSymbols obj).getD (i - 1) default) })) := by
  intro symtab
  have total := placedFile64_length obj; have count := wellFormed.count
  have hFile := wellFormed.file
  simp only [relocatableBytes, h64] at hFile
  have sectionsLt : obj.sections.length < 2 ^ 15 := by omega
  have inRange : obj.sections.length + (withRelocs obj).length + 1 < (placedFile64 obj).length := by
    omega
  have header := fileHeader64_eq inRange
  rw [fileSections64_getD_tail] at header
  simp only [tailSections64, List.getD_cons_succ, List.getD_cons_zero] at header
  have names :
    contents (relocatableBytes64 obj) ((default :: fileHeaders64 obj).getD symtab.link default) =
      (symbolNames obj).bytes := by
    simpa only [symtab, header, List.getD_cons_succ, tailSections64, List.getD_cons_zero] using
      contents_tail64 obj (t := 2) (by decide)
  obtain ⟨rest, table⟩ := drop_section64 inRange
  rw [fileSections64_getD_tail] at table
  simp only [tailSections64, List.getD_cons_succ, List.getD_cons_zero] at table
  rw [names,
    show
        (List.range (symtab.size / symEntrySize64)).drop 1 =
          (List.range obj.symbols.length).map (· + 1)
      by
      simp only [symtab, header, symbolTable64_length, symEntrySize64,
        Nat.mul_div_cancel _ (by decide : 0 < 24), List.range_succ_eq_map, List.drop_one,
        List.tail_cons]]
  apply filterMapM_ok_of_mem
  simp only [List.mem_map, List.mem_range]; rintro _ ⟨j, below, rfl⟩
  have ordered : j < (orderedSymbols obj).length := by
    simpa [orderedSymbols, symbolOrder_length] using below
  rw [readSymbol64_drop, Nat.succ_mul, Nat.add_comm (j * _), ← Nat.add_assoc, ← List.drop_drop, ←
    List.drop_drop, table, symbolTable64, List.append_assoc,
    List.drop_left' (by simp [zeros, symEntrySize64]),
    drop_flatten_records
      (fun entry : Nat × Symbol => symbolBytes64 obj ((symbolNames obj).offset entry.1) entry.2)
      (fun _ => symbolBytes64_length _ _ _) _ _ (by simpa using ordered)]
  simp only [List.getElem_zip, List.getElem_range]
  have holds := StringTable.build_holds ((orderedSymbols obj).map Symbol.name)
  obtain ⟨tail, named⟩ := holds.2 j (by simpa using ordered)
  have hSym := wellFormed.symbols (orderedSymbols obj)[j]
    (by
      have := symbolOrder_lt (List.getElem_mem (by simpa [orderedSymbols] using ordered))
      simp [orderedSymbols, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this])
  simp only [wordBound, h64] at hSym
  rw [readSymbol64_bytes
      ⟨obj, (orderedSymbols obj)[j], (symbolNames obj).bytes, (symbolNames obj).offset j⟩
      ⟨Nat.lt_trans
          (Nat.lt_of_lt_of_le (StringTable.offset_lt holds j (by simpa using ordered))
            (by simpa [symbolNames, tailSections64] using tail64_body_le obj (t := 2) (by decide)))
          hFile,
        ⟨tail, by simpa [symbolNames] using named⟩,
        hSym,
        sectionsLt⟩]
  simp [List.getD_eq_getElem?_getD, ordered, pure, Except.pure, bind, Except.bind]

/-- The relocations of an object that patch section `sectionIdx`, as the reader gives them back,
with their symbols renumbered in the order of the symbol table. -/
@[expose] public def relocsOf (obj : Object) (sectionIdx : Nat) : List Reloc :=
  (obj.relocs.filter fun reloc => reloc.sectionIdx = sectionIdx).map fun reloc =>
    { reloc with symbol := (symbolOrder obj).idxOf reloc.symbol }

/-- Each ELF64 relocation section reads back as the relocations of its section. -/
public theorem relocs_read64 {obj : Object} (h64 : obj.machine.width = .w64)
    (wellFormed : WellFormed obj) :
    List.mapM
        (fun rela => do
          let sectionIdx ← objectIndex ((List.range obj.sections.length).map (· + 1)) rela.info
          (List.range (rela.size / relaEntrySize64)).mapM fun i =>
              readReloc64 obj.machine (relocatableBytes64 obj)
                ((List.range obj.symbols.length).map (· + 1)) sectionIdx
                (rela.offset + i * relaEntrySize64))
        ((List.range (withRelocs obj).length).map fun j =>
          (fileHeaders64 obj).getD (obj.sections.length + j) default) =
      .ok
        ((List.range (withRelocs obj).length).map fun j =>
          relocsOf obj ((withRelocs obj).getD j default).1) := by
  have total := placedFile64_length obj
  rw [List.mapM_map]; apply mapM_ok_of_mem
  simp only [List.mem_range, Function.comp]; intro j below
  have inRange : obj.sections.length + j < (placedFile64 obj).length := by omega
  have entry :
    (fileSections64 obj).getD (obj.sections.length + j) default =
      relaEntry64 obj ((withRelocs obj).getD j default) := by
    rw [fileSections64_getD];
    simp [show ¬obj.sections.length + j < obj.sections.length by omega,
      show obj.sections.length + j < obj.sections.length + (withRelocs obj).length by omega]
  have header := fileHeader64_eq inRange; obtain ⟨rest, table⟩ := drop_section64 inRange
  rw [entry] at header table; simp only [relaEntry64] at header table; simp only [header] at table ⊢
  rw [objectIndex_succ (withRelocs_getD_lt below),
    length_flatten_records _ (relocBytes64_length obj),
    Nat.mul_div_cancel _ (by decide : 0 < relaEntrySize64)]
  simp only [bind, Except.bind]
  let secRelocs :=
    obj.relocs.filter fun reloc => reloc.sectionIdx = ((withRelocs obj).getD j default).1
  rw [mapM_ok_of_mem (g := fun i =>
      { secRelocs.getD i default with
        symbol := (symbolOrder obj).idxOf (secRelocs.getD i default).symbol })]
  · simp only [Except.ok.injEq, relocsOf, secRelocs]
    (conv =>
        rhs; rw [← map_range_getD (List.filter _ obj.relocs)]);
    simp only [List.map_map]; rfl
  · simp only [List.mem_range]; intro i inside
    rw [readReloc64_drop, ← List.drop_drop, table,
      drop_flatten_records _ (relocBytes64_length obj) _ _ (by simpa using inside)]
    have chosen :=
      List.mem_filter.mp (List.getElem_mem (l := secRelocs) (by simpa [secRelocs] using inside))
    have hRel := wellFormed.relocs _ chosen.1
    simp only [wordBound, addendBound, h64] at hRel
    rw [readReloc64_bytes
        ⟨hRel, symbols64_lt h64 wellFormed, by simpa using chosen.2,
          wellFormed.relocKinds _ chosen.1⟩]
    simp only [List.getD_eq_getElem?_getD] at inside;
    simp [secRelocs, List.getD_eq_getElem?_getD, inside]

/-- Grouping the relocations by the sections that have them gives every relocation. -/
public theorem relocsOf_withRelocs (obj : Object) :
    ((List.range (withRelocs obj).length).map fun j =>
          relocsOf obj ((withRelocs obj).getD j default).1).flatten =
      (List.range obj.sections.length).flatMap (relocsOf obj) := by
  have indices :
    (withRelocs obj).map Prod.fst =
      (List.range obj.sections.length).filter
        (fun idx => obj.relocs.any fun reloc => reloc.sectionIdx = idx) := by
    rw [withRelocs]
    conv =>
      rhs;
      rw [← List.map_fst_zip (l₁ := List.range obj.sections.length) (l₂ := obj.sections) (by simp)]
    rw [List.filter_map]; rfl
  have dropped :
    ∀ (indices : List Nat),
      (indices.filter (fun idx => obj.relocs.any fun reloc => reloc.sectionIdx = idx)).flatMap
          (relocsOf obj) =
        indices.flatMap (relocsOf obj) := by
    intro indices;
    induction indices with
    | nil => rfl
    | cons idx rest ih =>
      by_cases some : obj.relocs.any fun reloc => reloc.sectionIdx = idx <;>
        simp_all [relocsOf, List.filter_eq_nil_iff]
  have regroup :
    (List.range (withRelocs obj).length).map
        (fun j => relocsOf obj ((withRelocs obj).getD j default).1) =
      ((withRelocs obj).map Prod.fst).map (relocsOf obj) := by
    conv =>
      rhs; rw [← map_range_getD (withRelocs obj)]
    simp only [List.map_map]; rfl
  rw [regroup, indices, ← List.flatMap_def, dropped]

/-- Reading the ELF64 relocatable file the writer gives for a well-formed 64-bit object gives
the object in the form the writer stores it. -/
public theorem readRelocatable64_relocatableBytes {obj : Object} (h64 : obj.machine.width = .w64)
    (wellFormed : WellFormed obj) :
    readRelocatable64 (relocatableBytes64 obj) = .ok (normalize obj) := by
  have total := placedFile64_length obj; have relocs := withRelocs_length_le obj;
  have count := wellFormed.count
  have hFile := wellFormed.file
  simp only [relocatableBytes, h64] at hFile
  have tableIn : headersOffset64 obj < (relocatableBytes64 obj).length := by
    have h := congrArg List.length (relocatableBytes64_drop_headers obj)
    simp only [headerTable64, List.length_append, zeros, List.length_replicate,
      sectionHeaderSize64, List.length_drop] at h;
    omega
  have names :
    contents (relocatableBytes64 obj)
        ((default :: fileHeaders64 obj).getD (placedFile64 obj).length default) =
      (sectionNames64 obj).bytes := by
    rw [total, List.getD_cons_succ, contents_tail64 obj (t := 3) (by decide)]; rfl
  have headers :
    (List.range ((placedFile64 obj).length + 1)).map
        (fun i =>
          readSectionHeader64 (relocatableBytes64 obj)
            (headersOffset64 obj + i * sectionHeaderSize64)) =
      default :: fileHeaders64 obj :=
    sectionHeaders64_relocatableBytes (fun k inRange => fileHeaders64_fit h64 wellFormed inRange)
  simp only [readRelocatable64,
    show (relocatableBytes64 obj).take 8 = ident64.take 8 by
        rw [relocatableBytes64, FileHeader.read_magic64],
    show readLe (relocatableBytes64 obj) 16 2 = 1 by
        rw [relocatableBytes64, FileHeader.read_fileType64 _ _ (by simp [relocatableHeader64])]; rfl,
    show Machine.ofNumber .w64 (readLe (relocatableBytes64 obj) 18 2) = some obj.machine by
        rw [relocatableBytes64, FileHeader.read_machine64, ← h64]; exact Machine.ofNumber_number,
    show readLe (relocatableBytes64 obj) 40 8 = headersOffset64 obj by
        rw [relocatableBytes64,
          FileHeader.read_shoff64 _ _
            (by
              simp only [relocatableHeader64]; omega)];
        rfl,
    show readLe (relocatableBytes64 obj) 60 2 = (placedFile64 obj).length + 1 by
        rw [relocatableBytes64,
          FileHeader.read_shnum64 _ _
            (by
              simp only [relocatableHeader64]; omega)];
        rfl,
    show readLe (relocatableBytes64 obj) 62 2 = (placedFile64 obj).length by
        rw [relocatableBytes64,
          FileHeader.read_shstrndx64 _ _
            (by
              simp only [relocatableHeader64]; omega)];
        rfl,
    headers, names, loaded_relocatableBytes64, ne_eq, not_true_eq_false, ite_false]
  rw [mapM_ok_of_mem (g := fun i =>
      { obj.sections.getD (i - 1) default with
        align := max (obj.sections.getD (i - 1) default).align 1 })
      (by
        simp only [List.mem_map, List.mem_range]; rintro _ ⟨k, own, rfl⟩
        simp only [Nat.add_sub_cancel, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem own,
          Option.getD_some]
        exact section_read64 wellFormed own)]
  simp only [find_symtab64, filter_rela64]; rw [symbols_read64 h64 wellFormed]
  have relocsRead := relocs_read64 h64 wellFormed; simp only [bind, Except.bind] at relocsRead
  simp only [bind, Except.bind, List.map_map, Function.comp_def, relocsRead, relocsOf_withRelocs,
    pure, Except.pure, Except.ok.injEq, normalize, Nat.add_sub_cancel, Object.mk.injEq]
  refine ⟨?_, ?_, rfl, trivial⟩
  · (conv =>
        rhs; rw [← map_range_getD obj.sections]);
    simp only [List.map_map]; rfl
  · have ordered : (orderedSymbols obj).length = obj.symbols.length := by
      simp [orderedSymbols, symbolOrder_length]
    calc
      _ = (orderedSymbols obj).map (fun sym => { sym with global := elfGlobal sym }) := by
        (conv =>
            rhs; rw [← map_range_getD (orderedSymbols obj)]);
        rw [ordered]; simp only [List.map_map]; rfl
      _ = _ := by
        simp only [orderedSymbols, List.map_map]; rfl

/-! ## ELF32 round-trip proofs -/

/-- The contents of each placed section lie in an object's ELF32 file at the section's
offset. -/
public theorem relocatableBytes32_section {obj : Object} {placed : PlacedSection}
    (mem : placed ∈ placedFile32 obj) :
    ∃ before tail : List UInt8,
      relocatableBytes32 obj = before ++ placed.entry.body ++ tail ∧
        before.length = placed.offset := by
  obtain ⟨before, tail, split, length⟩ := placedBodies_split mem
  exact
    ⟨(relocatableHeader32 obj).bytes32 ++ before, _, by
      rw [relocatableBytes32, placedFile32, split]; simp only [List.append_assoc]; rfl, by
      simp [FileHeader.bytes32_length]; omega⟩

/-- An object's ELF32 section header table starts at the offset its file header names. -/
public theorem relocatableBytes32_drop_headers (obj : Object) :
    (relocatableBytes32 obj).drop (headersOffset32 obj) = headerTable32 obj := by
  have ends := placedBodies_length fileHeaderSize32 (fileSections32 obj)
  have aligned := le_alignUp (placedEnd fileHeaderSize32 (placedFile32 obj)) 4
  rw [relocatableBytes32, ← List.append_assoc, ← List.append_assoc]
  exact
    List.drop_left'
      (by
        simp [FileHeader.bytes32_length, zeros, headersOffset32, placedFile32] at ends aligned ⊢
        omega)

/-- Every field of an ELF32 section header fits in 32 bits. This is proof-only evidence. -/
@[expose] public def SectionHeader.Fits32 (header : SectionHeader) : Prop :=
  header.name < 2 ^ 32 ∧
    header.type < 2 ^ 32 ∧
    header.flags < 2 ^ 32 ∧
    header.offset < 2 ^ 32 ∧
    header.size < 2 ^ 32 ∧ header.link < 2 ^ 32 ∧ header.info < 2 ^ 32 ∧ header.align < 2 ^ 32

/-- The ELF32 section header of a placed section reads back, when its fields fit in 32 bits. -/
public theorem readSectionHeader32_bytes (nameOffset : Nat) (placed : PlacedSection)
    (rest : List UInt8) (fits : (placed.header nameOffset).Fits32) :
    readSectionHeader32 (sectionHeaderBytes32 nameOffset placed ++ rest) 0 =
      placed.header nameOffset := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := fits
  simp only [PlacedSection.header, Nat.reducePow] at h0 h1 h2 h3 h4 h5 h6 h7 ⊢
  simp [readSectionHeader32, readLe_eq, sectionHeaderBytes32, drop_le_append, take_le_append,
    leValue_le, h0, h1, h2, h3, h4, h5, h6, h7]

/-- The null ELF32 section header reads back as all zeros. -/
public theorem readSectionHeader32_null (rest : List UInt8) :
    readSectionHeader32 (zeros sectionHeaderSize32 ++ rest) 0 = default := by
  simp only [readSectionHeader32, readLe_eq, zeros, sectionHeaderSize32, Nat.zero_add,
    List.drop_append_of_le_length, List.length_replicate, List.drop_replicate, Nat.reduceSub,
    Nat.reduceLeDiff, List.take_append_of_le_length, List.take_replicate, Nat.min_eq_left]
  rfl

/-- An ELF32 section header reads the same from the bytes after its offset. -/
public theorem readSectionHeader32_drop (file : List UInt8) (offset : Nat) :
    readSectionHeader32 file offset = readSectionHeader32 (file.drop offset) 0 := by
  simp [readSectionHeader32, readLe_eq, List.drop_drop]

/-- An ELF32 section header takes `sectionHeaderSize32` bytes. -/
public theorem sectionHeaderBytes32_length (nameOffset : Nat) (placed : PlacedSection) :
    (sectionHeaderBytes32 nameOffset placed).length = sectionHeaderSize32 := by
  simp [sectionHeaderBytes32, length_le, sectionHeaderSize32]

/-- An ELF32 file's section headers read back as the null one and each placed section's, if they
fit. -/
theorem sectionHeaders32_relocatableBytes {obj : Object}
    (fits :
      ∀ k (inRange : k < (placedFile32 obj).length),
        ((placedFile32 obj)[k].header ((sectionNames32 obj).offset k)).Fits32) :
    (List.range ((placedFile32 obj).length + 1)).map
        (fun i =>
          readSectionHeader32 (relocatableBytes32 obj)
            (headersOffset32 obj + i * sectionHeaderSize32)) =
      default ::
        (List.range (placedFile32 obj).length).map
          (fun k => ((placedFile32 obj).getD k default).header ((sectionNames32 obj).offset k)) := by
  rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.cons.injEq]
  refine
    ⟨by
      rw [readSectionHeader32_drop, Nat.zero_mul, Nat.add_zero, relocatableBytes32_drop_headers,
        headerTable32, readSectionHeader32_null],
      List.ext_getElem (by simp) fun k inRange _ => ?_⟩
  simp only [List.length_map, List.length_range] at inRange
  simp only [List.getElem_map, List.getElem_range, Function.comp]
  rw [readSectionHeader32_drop, Nat.succ_mul, Nat.add_comm (k * _), ← Nat.add_assoc,
    ← List.drop_drop, ← List.drop_drop, relocatableBytes32_drop_headers, headerTable32,
    List.drop_left' (by simp [zeros]), ← List.append_nil (List.map _ _).flatten,
    drop_flatten_records
      (fun entry : Nat × PlacedSection =>
        sectionHeaderBytes32 ((sectionNames32 obj).offset entry.1) entry.2)
      (fun _ => sectionHeaderBytes32_length _ _) _ _ (by simpa using inRange)]
  simp only [List.getElem_zip, List.getElem_range, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem inRange, Option.getD_some]
  exact readSectionHeader32_bytes _ _ _ (fits k inRange)

theorem placedFile32_length (obj : Object) :
    (placedFile32 obj).length = obj.sections.length + (withRelocs obj).length + 4 := by
  rw [placedFile32, ← List.length_map (f := PlacedSection.entry), placeSections_entries,
    fileSections32]
  simp [tailSections32]; omega

theorem fileSections32_getD (obj : Object) (k : Nat) :
    (fileSections32 obj).getD k default =
      if k < obj.sections.length then objectSection (obj.sections.getD k default)
      else if k < obj.sections.length + (withRelocs obj).length then
        relaEntry32 obj ((withRelocs obj).getD (k - obj.sections.length) default)
      else
        (tailSections32 obj).getD (k - obj.sections.length - (withRelocs obj).length) default := by
  rw [fileSections32]; simp only [List.getD_eq_getElem?_getD]
  split <;> rename_i h
  · rw [List.getElem?_append_left (by simp [h])]; simp [h]
  · rw [List.getElem?_append_right (by simp; omega)]
    split
    · rw [List.getElem?_append_left (by simp; omega)]
      simp [show k - obj.sections.length < (withRelocs obj).length by omega]
    · rw [List.getElem?_append_right (by simp; omega)]
      simp [Nat.sub_sub]

theorem fileSections32_getD_tail (obj : Object) (t : Nat) :
    (fileSections32 obj).getD (obj.sections.length + (withRelocs obj).length + t) default =
      (tailSections32 obj).getD t default := by
  rw [fileSections32_getD]
  split
  · omega
  split
  · omega
  congr 1; omega

theorem placedFile32_entry {obj : Object} {k : Nat} (inRange : k < (placedFile32 obj).length) :
    (placedFile32 obj)[k].entry = (fileSections32 obj).getD k default := by
  have := congrArg (·[k]?) (placeSections_entries fileHeaderSize32 (fileSections32 obj))
  simp only [placedFile32] at inRange ⊢
  rw [List.getElem?_map, List.getElem?_eq_getElem inRange] at this
  rw [List.getD_eq_getElem?_getD, ← this]; rfl

theorem fileSections32_length (obj : Object) :
    (fileSections32 obj).length = (placedFile32 obj).length := by
  simpa [placedFile32] using
    (congrArg List.length (placeSections_entries fileHeaderSize32 (fileSections32 obj))).symm

@[expose] public def fileHeaders32 (obj : Object) : List SectionHeader :=
  (List.range (placedFile32 obj).length).map fun k =>
    ((placedFile32 obj).getD k default).header ((sectionNames32 obj).offset k)

theorem fileHeader32_eq {obj : Object} {k : Nat} (inRange : k < (placedFile32 obj).length) :
    (fileHeaders32 obj).getD k default =
      let sec : SectionEntry := (fileSections32 obj).getD k default
      { name := (sectionNames32 obj).offset k, type := sec.type, flags := sec.flags,
        offset := (placedFile32 obj)[k].offset, size := sec.size, link := sec.link, info := sec.info,
        align := max sec.align 1 } := by
  rw [← placedFile32_entry inRange]
  simp [fileHeaders32, List.getD_eq_getElem?_getD, inRange, PlacedSection.header]

public theorem symbolBytes32_length (obj : Object) (nameOffset : Nat) (sym : Symbol) :
    (symbolBytes32 obj nameOffset sym).length = symEntrySize32 := by
  simp [symbolBytes32, length_le, symEntrySize32]

public theorem symbolTable32_length (obj : Object) :
    (symbolTable32 obj).length = (obj.symbols.length + 1) * symEntrySize32 := by
  simp [symbolTable32, zeros, symEntrySize32,
    length_flatten_records _
      (fun entry : Nat × Symbol => symbolBytes32_length obj ((symbolNames obj).offset entry.1) entry.2),
    orderedSymbols, symbolOrder_length]
  omega

theorem sectionNames32_holds (obj : Object) :
    StringTable.Holds (sectionNames32 obj) ((fileSections32 obj).map SectionEntry.name) := by
  have :=
    StringTable.build_holds
      ((obj.sections.map objectSection ++ (withRelocs obj).map (relaEntry32 obj)).map
          SectionEntry.name ++
        [".note.GNU-stack", ".symtab", ".strtab", ".shstrtab"])
  simpa [fileSections32, tailSections32, sectionNames32] using this

theorem fileSections32_body_le {obj : Object} {k : Nat} (inRange : k < (placedFile32 obj).length) :
    (placedFile32 obj)[k].offset + ((fileSections32 obj).getD k default).body.length ≤
      (relocatableBytes32 obj).length := by
  obtain ⟨before, tail, split, length⟩ := relocatableBytes32_section (List.getElem_mem inRange)
  rw [← placedFile32_entry inRange, split]; simp; omega

theorem tail32_body_le (obj : Object) {t : Nat} (small : t < 4) :
    ((tailSections32 obj).getD t default).body.length ≤ (relocatableBytes32 obj).length := by
  have :=
    fileSections32_body_le (obj := obj) (k := obj.sections.length + (withRelocs obj).length + t)
      (by
        rw [placedFile32_length]; omega)
  rw [fileSections32_getD_tail] at this; omega

theorem symbols32_lt {obj : Object} (h32 : obj.machine.width = .w32)
    (wellFormed : WellFormed obj) : obj.symbols.length < 2 ^ 24 :=
  wellFormed.symCount h32

theorem fileHeaders32_fit {obj : Object} (h32 : obj.machine.width = .w32)
    (wellFormed : WellFormed obj) {k : Nat} (inRange : k < (placedFile32 obj).length) :
    ((placedFile32 obj)[k].header ((sectionNames32 obj).offset k)).Fits32 := by
  have file := wellFormed.file
  simp only [relocatableBytes, h32] at file
  have count := wellFormed.count
  have symbols := symbols32_lt h32 wellFormed
  have relocs := withRelocs_length_le obj; have total := placedFile32_length obj
  have inFile := fileSections32_body_le inRange
  have namesInFile := tail32_body_le obj (t := 3) (by decide)
  simp only [tailSections32, List.getD_cons_succ, List.getD_cons_zero] at namesInFile
  have nameIn :=
    StringTable.offset_lt (sectionNames32_holds obj) k
      (by simpa [fileSections32_length] using inRange)
  simp only [SectionHeader.Fits32, PlacedSection.header, placedFile32_entry inRange]
  refine ⟨by omega, ?_⟩
  rw [fileSections32_getD] at inFile ⊢
  split
  · rename_i own
    obtain ⟨-, align, size, -⟩ := wellFormed.sections _ (List.getElem_mem own)
    simp only [wordBound, h32] at align
    simp only [own, ↓reduceIte, objectSection, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem own, Option.getD_some] at inFile ⊢
    have ⟨hN, hP, hF⟩ :=
      (fun x : SectionKind => by cases x <;> decide :
          ∀ x, shtNobits < 2 ^ 32 ∧ shtProgbits < 2 ^ 32 ∧ sectionFlags x < 2 ^ 32)
        obj.sections[k].kind
    split <;> dsimp only <;>
      exact
        ⟨by
          first
          | exact hN
          | exact hP,
          hF, by omega, by omega, by decide, by decide, by omega⟩
  · rename_i notOwn; split
    · rename_i isRela
      simp only [notOwn, isRela, ↓reduceIte, relaEntry32, shtRela] at inFile ⊢
      have := withRelocs_getD_lt (obj := obj) (j := k - obj.sections.length) (by omega)
      exact ⟨by decide, by decide, by omega, by omega, by omega, by omega, by decide⟩
    · rename_i notRela
      simp only [notOwn, notRela, ↓reduceIte] at inFile
      have locals := List.length_filter_le (fun sym => !elfGlobal sym) obj.symbols
      have small : k - obj.sections.length - (withRelocs obj).length < 4 := by omega
      generalize k - obj.sections.length - (withRelocs obj).length = t at small inFile ⊢
      rcases t with _ | _ | _ | _ | t <;>
        simp only [tailSections32, List.getD_cons_zero, List.getD_cons_succ, shtProgbits, shtSymtab,
          shtStrtab, localCount, symbolTable32_length, symEntrySize32] at inFile ⊢ <;>
        first
        | omega
        | exact ⟨by decide, by decide, by omega, by omega, by omega, by omega, by omega⟩

public theorem drop_section32 {obj : Object} {k : Nat} (inRange : k < (placedFile32 obj).length) :
    ∃ rest,
      (relocatableBytes32 obj).drop ((fileHeaders32 obj).getD k default).offset =
        ((fileSections32 obj).getD k default).body ++ rest := by
  obtain ⟨before, tail, split, length⟩ := relocatableBytes32_section (List.getElem_mem inRange)
  simp only [fileHeader32_eq inRange]
  have hEntry := placedFile32_entry inRange
  simp only [List.getD_eq_getElem?_getD] at hEntry ⊢
  exact ⟨tail, by rw [← hEntry, split, ← length, List.append_assoc, List.drop_left]⟩

theorem contents_fileHeaders32 {obj : Object} {k : Nat} (inRange : k < (placedFile32 obj).length)
    (sized :
      ((fileSections32 obj).getD k default).size =
        ((fileSections32 obj).getD k default).body.length) :
    contents (relocatableBytes32 obj) ((fileHeaders32 obj).getD k default) =
      ((fileSections32 obj).getD k default).body := by
  obtain ⟨rest, dropped⟩ := drop_section32 inRange
  rw [contents, dropped, fileHeader32_eq inRange]; simp only [sized, List.take_left]

theorem contents_tail32 (obj : Object) {t : Nat} (small : t < 4) :
    contents (relocatableBytes32 obj)
        ((fileHeaders32 obj).getD (obj.sections.length + (withRelocs obj).length + t) default) =
      ((tailSections32 obj).getD t default).body := by
  rw [contents_fileHeaders32
      (by
        rw [placedFile32_length]; omega)
      (by
        rw [fileSections32_getD_tail]
        rcases t with _ | _ | _ | _ | _ <;>
          first
          | omega
          | simp [tailSections32]),
    fileSections32_getD_tail]

theorem isLoaded_fileHeaders32 {obj : Object} {k : Nat} (inRange : k < (placedFile32 obj).length) :
    isLoaded ((fileHeaders32 obj).getD k default) = decide (k < obj.sections.length) := by
  have := placedFile32_length obj
  simp only [fileHeader32_eq inRange, isLoaded, fileSections32_getD]
  split
  · rename_i own
    have h1 :=
      (fun kind : SectionKind => by cases kind <;> decide :
          ∀ kind, sectionFlags kind / 2 % 2 = 1)
        (obj.sections.getD k default).kind
    have h2 :=
      (fun kind : SectionKind => by cases kind <;> decide :
          ∀ kind,
            (if kind = .bss then shtNobits else shtProgbits) = shtProgbits ∨
              (if kind = .bss then shtNobits else shtProgbits) = shtNobits)
        (obj.sections.getD k default).kind
    cases h : obj.sections[k].kind <;>
      simp [objectSection, sectionFlags, shtNobits, shtProgbits, own, h]
  · rename_i notOwn; split
    · simp [relaEntry32, shtRela, shtProgbits, shtNobits, notOwn]
    · have small : k - obj.sections.length - (withRelocs obj).length < 4 := by omega
      generalize k - obj.sections.length - (withRelocs obj).length = t at small
      rcases t with _ | _ | _ | _ | t <;>
        first
        | omega
        | simp [tailSections32, shtProgbits, shtSymtab, shtStrtab, shtNobits, notOwn]

theorem loaded_relocatableBytes32 (obj : Object) :
    ((List.range ((placedFile32 obj).length + 1)).filter fun i =>
        isLoaded ((default :: fileHeaders32 obj).getD i default)) =
      (List.range obj.sections.length).map (· + 1) := by
  have total := placedFile32_length obj
  simp only [List.range_succ_eq_map, List.filter_cons, List.getD_cons_zero,
    show isLoaded (default : SectionHeader) = false by decide, Bool.false_eq_true, ↓reduceIte,
    List.filter_map]
  rw [filter_range_interval (m := 0) (r := obj.sections.length) (by omega)
      (fun k inRange => by
        simp only [Function.comp_apply, Nat.succ_eq_add_one, List.getD_cons_succ]
        rw [isLoaded_fileHeaders32 (by omega)]
        simp)]
  simp

public theorem section_read32 {obj : Object} (wellFormed : WellFormed obj) {k : Nat}
    (own : k < obj.sections.length) :
    let header : SectionHeader := (fileHeaders32 obj).getD k default
    (do
        let name ← readName (sectionNames32 obj).bytes header.name
        pure
            { name := name, kind := sectionKind header, align := header.align,
              bytes :=
                if header.type = shtNobits then zeros header.size
                else contents (relocatableBytes32 obj) header } :
        Except String Section) =
      .ok { obj.sections[k] with align := max obj.sections[k].align 1 } := by
  have inRange : k < (placedFile32 obj).length := by
    have := placedFile32_length obj; omega
  obtain ⟨noZero, -, -, zeroed⟩ := wellFormed.sections _ (List.getElem_mem own)
  have sec : (fileSections32 obj).getD k default = objectSection obj.sections[k] := by
    rw [fileSections32_getD]; simp [List.getD_eq_getElem?_getD, own]
  obtain ⟨tail, named⟩ :=
    (sectionNames32_holds obj).2 k (by simpa [fileSections32_length] using inRange)
  rw [List.getElem_map, List.getElem_eq_getD default, sec, objectSection_name] at named
  cases kind : obj.sections[k].kind
  case bss =>
    have zEq : zeros obj.sections[k].bytes.length = obj.sections[k].bytes :=
      (List.eq_replicate_iff.mpr ⟨rfl, zeroed kind⟩).symm
    simp only [fileHeader32_eq inRange, sec]
    simp [readName_of_drop ⟨tail, named⟩ noZero, sectionKind, objectSection, kind, sectionFlags,
      shtNobits, zEq, pure, Except.pure, bind, Except.bind]
  all_goals
    simp only [contents_fileHeaders32 inRange
          (by
            rw [sec]; simp [objectSection, kind])]
    simp only [fileHeader32_eq inRange, sec]
    simp [readName_of_drop ⟨tail, named⟩ noZero, sectionKind, objectSection, kind, sectionFlags,
      shtNobits, shtProgbits, pure, Except.pure, bind, Except.bind]

public theorem readSymbol32_drop (file names : List UInt8) (loaded : List Nat) (offset : Nat) :
    readSymbol32 file names loaded offset = readSymbol32 (file.drop offset) names loaded 0 := by
  simp [readSymbol32, readLe_eq, List.drop_drop]

public structure SymbolEntry.Fits32 (entry : SymbolEntry) : Prop where
  nameFits : entry.nameOffset < 2 ^ 32
  named : ∃ tail, entry.names.drop entry.nameOffset = cString entry.sym.name ++ tail
  symbolFits :
    (∀ place,
        entry.sym.def? = some place → place.1 < entry.obj.sections.length ∧ place.2 < 2 ^ 32) ∧
      entry.sym.size < 2 ^ 32 ∧ 0 ∉ entry.sym.name.toUTF8.toList
  count : entry.obj.sections.length < 2 ^ 15

public theorem readSymbol32_bytes (entry : SymbolEntry) (entryFits : entry.Fits32) :
    ∀ rest,
      readSymbol32 (symbolBytes32 entry.obj entry.nameOffset entry.sym ++ rest) entry.names
          ((List.range entry.obj.sections.length).map (· + 1)) 0 =
        .ok (some { entry.sym with global := elfGlobal entry.sym }) := by
  intro rest
  obtain ⟨obj, sym, names, nameOffset⟩ := entry
  obtain ⟨nameFits, named, ⟨placed, size, noZero⟩, count⟩ := entryFits
  simp only [Nat.reducePow] at nameFits size count placed ⊢
  cases defined : sym.def? <;>
    simp [readSymbol32, readLe_eq, symbolBytes32, drop_le_append, take_le_append, leValue_le,
      le_one, Core.Layout.bytesToNat, defined, symbolInfo, elfGlobal, Nat.mod_eq_of_lt nameFits,
      Nat.mod_eq_of_lt size, readName_of_drop named noZero, pure, Except.pure, bind, Except.bind]
  rename_i place; obtain ⟨inObject, offset⟩ := placed place defined
  have index' : place.1 + 1 < 65536 := by omega
  have notCommon : ¬place.1 + 1 ≥ 0xff00 := by omega
  simp [Nat.mod_eq_of_lt offset, Nat.mod_eq_of_lt index', notCommon, objectIndex_succ inObject]
  cases isTextSection obj place.1 <;> cases sym.global <;> simp

public theorem readReloc32_drop (machine : Machine) (file : List UInt8) (kept : List Nat)
    (sectionIdx offset : Nat) :
    readReloc32 machine file kept sectionIdx offset =
      readReloc32 machine (file.drop offset) kept sectionIdx 0 := by
  simp [readReloc32, readLe_eq, List.drop_drop]

public theorem relocBytes32_length (obj : Object) (reloc : Reloc) :
    (relocBytes32 obj reloc).length = relaEntrySize32 := by
  simp [relocBytes32, leInt32, length_le, relaEntrySize32]

public structure RelocEntryFits32 (obj : Object) (reloc : Reloc) (sectionIdx : Nat) : Prop where
  relocFits :
    reloc.sectionIdx < obj.sections.length ∧
      reloc.symbol < obj.symbols.length ∧
      reloc.offset < 2 ^ 32 ∧ -2 ^ 31 ≤ reloc.addend ∧ reloc.addend < 2 ^ 31
  symbols : obj.symbols.length < 2 ^ 24
  same : reloc.sectionIdx = sectionIdx
  kind : obj.machine.hasReloc reloc.kind

private theorem relocType_lt_256 {obj : Object} {reloc : Reloc}
    (h32 : obj.machine.width = .w32) (has : obj.machine.hasReloc reloc.kind) :
    relocType obj reloc < 2 ^ 8 := by
  unfold relocType
  cases machine : obj.machine <;> cases kind : reloc.kind <;>
    simp_all [Machine.width, Machine.hasReloc] <;> decide

public theorem readReloc32_bytes {obj : Object} {reloc : Reloc} {sectionIdx : Nat}
    (h32 : obj.machine.width = .w32) (entryFits : RelocEntryFits32 obj reloc sectionIdx) :
    ∀ rest,
      readReloc32 obj.machine (relocBytes32 obj reloc ++ rest)
          ((List.range obj.symbols.length).map (· + 1)) sectionIdx 0 =
        .ok { reloc with symbol := (symbolOrder obj).idxOf reloc.symbol } := by
  intro rest
  obtain ⟨⟨-, named, offset, low, high⟩, symbols, rfl, hasKind⟩ := entryFits
  have position := symbolOrder_length obj ▸ List.idxOf_lt_length_of_mem (mem_symbolOrder named)
  have type := relocType_lt_256 h32 hasKind
  have info : elfSymbolIndex obj reloc.symbol * 2 ^ 8 + relocType obj reloc < 2 ^ 32 := by
    simp only [elfSymbolIndex]; omega
  simp only [Nat.reducePow] at offset info
  have fields :
    readLe (relocBytes32 obj reloc ++ rest) 0 4 = reloc.offset ∧
      readLe (relocBytes32 obj reloc ++ rest) 4 4 =
        elfSymbolIndex obj reloc.symbol * 2 ^ 8 + relocType obj reloc ∧
      readLe (relocBytes32 obj reloc ++ rest) 8 4 = (reloc.addend % 2 ^ 32).toNat := by
    simp [readLe_eq, relocBytes32, leInt32, drop_le_append, take_le_append, leValue_le, offset,
      info, (by omega : reloc.addend % 4294967296 < 4294967296)]
  have addB :
    (if (reloc.addend % 2 ^ 32).toNat < 2 ^ 31 then ((reloc.addend % 2 ^ 32).toNat : Int)
      else ((reloc.addend % 2 ^ 32).toNat : Int) - 2 ^ 32) =
      reloc.addend := by
    split <;> omega
  simp only [readReloc32, Nat.zero_add, fields,
    show
        (elfSymbolIndex obj reloc.symbol * 2 ^ 8 + relocType obj reloc) / 2 ^ 8 =
          (symbolOrder obj).idxOf reloc.symbol + 1
        by
        simp only [elfSymbolIndex]; omega,
    show
        (elfSymbolIndex obj reloc.symbol * 2 ^ 8 + relocType obj reloc) % 2 ^ 8 =
          relocType obj reloc
        by omega,
    (relocKindOf_relocType hasKind).1, idxOf_succ_range position, addB,
    show
        ((List.range obj.symbols.length).map (· + 1)).contains
            ((symbolOrder obj).idxOf reloc.symbol + 1) =
          true
        by
        simp; omega,
    Bool.not_true, Bool.false_eq_true, ite_false, pure, Except.pure]
  rfl

theorem find_symtab32 (obj : Object) :
    (default :: fileHeaders32 obj).find? (fun header => header.type = shtSymtab) =
      some ((fileHeaders32 obj).getD (obj.sections.length + (withRelocs obj).length + 1) default) := by
  have total := placedFile32_length obj
  rw [List.find?_cons]
  conv =>
    lhs; rw [← map_range_getD (fileHeaders32 obj)]
  rw [show (fileHeaders32 obj).length = (placedFile32 obj).length by simp [fileHeaders32],
    List.find?_map,
    find?_range (j := obj.sections.length + (withRelocs obj).length + 1) (by omega)]
  · simp [show decide ((default : SectionHeader).type = shtSymtab) = false by decide]
  · simp only [Function.comp,
      fileHeader32_eq
        (by omega : obj.sections.length + (withRelocs obj).length + 1 < (placedFile32 obj).length),
      fileSections32_getD_tail, tailSections32]
    simp
  · intro k before
    simp only [Function.comp, fileHeader32_eq (by omega : k < (placedFile32 obj).length),
      fileSections32_getD]
    split
    · simp only [objectSection]; split <;> simp [shtNobits, shtProgbits, shtSymtab]
    · split
      · simp [relaEntry32, shtRela, shtSymtab]
      · simp [show k - obj.sections.length - (withRelocs obj).length = 0 by omega, tailSections32,
          shtProgbits, shtSymtab]

theorem filter_rela32 (obj : Object) :
    ((default :: fileHeaders32 obj).filter fun header =>
        header.type = shtRela &&
          ((List.range obj.sections.length).map (· + 1)).contains header.info) =
      (List.range (withRelocs obj).length).map fun j =>
        (fileHeaders32 obj).getD (obj.sections.length + j) default := by
  have total := placedFile32_length obj
  rw [List.filter_cons]
  conv =>
    lhs; rw [← map_range_getD (fileHeaders32 obj)]
  rw [show (fileHeaders32 obj).length = (placedFile32 obj).length by simp [fileHeaders32],
    List.filter_map,
    filter_range_interval (m := obj.sections.length) (r := (withRelocs obj).length) (by omega)]
  · simp [show decide ((default : SectionHeader).type = shtRela) = false by decide,
      Function.comp_def]
  · intro k inRange
    simp only [Function.comp, fileHeader32_eq inRange, fileSections32_getD]
    split
    · simp only [objectSection]; split <;> simp [shtNobits, shtProgbits, shtRela] <;> omega
    · split
      · have := withRelocs_getD_lt (obj := obj) (j := k - obj.sections.length) (by omega)
        simp only [List.getD_eq_getElem?_getD] at this; simp [relaEntry32, this]; omega
      · have small : k - obj.sections.length - (withRelocs obj).length < 4 := by omega
        have notBetween :
            ¬(obj.sections.length ≤ k ∧ k < obj.sections.length + (withRelocs obj).length) := by
          omega
        simp only [notBetween, decide_false]
        generalize k - obj.sections.length - (withRelocs obj).length = t at small
        rcases t with _ | _ | _ | _ | t <;>
          first
          | omega
          | simp [tailSections32, shtRela, shtProgbits, shtSymtab, shtStrtab]

public theorem symbols_read32 {obj : Object} (h32 : obj.machine.width = .w32)
    (wellFormed : WellFormed obj) :
    let symtab : SectionHeader :=
      (fileHeaders32 obj).getD (obj.sections.length + (withRelocs obj).length + 1) default
    List.filterMapM
        (fun i => do
          let sym ←
            readSymbol32 (relocatableBytes32 obj)
                (contents (relocatableBytes32 obj)
                  ((default :: fileHeaders32 obj).getD symtab.link default))
                ((List.range obj.sections.length).map (· + 1))
                (symtab.offset + i * symEntrySize32)
          pure (sym.map ((i, ·))))
        ((List.range (symtab.size / symEntrySize32)).drop 1) =
      .ok
        (((List.range obj.symbols.length).map (· + 1)).map fun i =>
          (i,
            { (orderedSymbols obj).getD (i - 1) default with
              global := elfGlobal ((orderedSymbols obj).getD (i - 1) default) })) := by
  intro symtab
  have total := placedFile32_length obj; have count := wellFormed.count
  have hFile := wellFormed.file
  simp only [relocatableBytes, h32] at hFile
  have sectionsLt : obj.sections.length < 2 ^ 15 := by omega
  have inRange : obj.sections.length + (withRelocs obj).length + 1 < (placedFile32 obj).length := by
    omega
  have header := fileHeader32_eq inRange
  rw [fileSections32_getD_tail] at header
  simp only [tailSections32, List.getD_cons_succ, List.getD_cons_zero] at header
  have names :
    contents (relocatableBytes32 obj)
        ((default :: fileHeaders32 obj).getD symtab.link default) =
      (symbolNames obj).bytes := by
    simpa only [symtab, header, List.getD_cons_succ, tailSections32, List.getD_cons_zero] using
      contents_tail32 obj (t := 2) (by decide)
  obtain ⟨rest, table⟩ := drop_section32 inRange
  rw [fileSections32_getD_tail] at table
  simp only [tailSections32, List.getD_cons_succ, List.getD_cons_zero] at table
  rw [names,
    show
        (List.range (symtab.size / symEntrySize32)).drop 1 =
          (List.range obj.symbols.length).map (· + 1)
      by
      simp only [symtab, header, symbolTable32_length, symEntrySize32,
        Nat.mul_div_cancel _ (by decide : 0 < 16), List.range_succ_eq_map, List.drop_one,
        List.tail_cons]]
  apply filterMapM_ok_of_mem
  simp only [List.mem_map, List.mem_range]; rintro _ ⟨j, below, rfl⟩
  have ordered : j < (orderedSymbols obj).length := by
    simpa [orderedSymbols, symbolOrder_length] using below
  rw [readSymbol32_drop, Nat.succ_mul, Nat.add_comm (j * _), ← Nat.add_assoc, ← List.drop_drop, ←
    List.drop_drop, table, symbolTable32, List.append_assoc,
    List.drop_left' (by simp [zeros, symEntrySize32]),
    drop_flatten_records
      (fun entry : Nat × Symbol => symbolBytes32 obj ((symbolNames obj).offset entry.1) entry.2)
      (fun _ => symbolBytes32_length _ _ _) _ _ (by simpa using ordered)]
  simp only [List.getElem_zip, List.getElem_range]
  have holds := StringTable.build_holds ((orderedSymbols obj).map Symbol.name)
  obtain ⟨tail, named⟩ := holds.2 j (by simpa using ordered)
  have hSym := wellFormed.symbols (orderedSymbols obj)[j]
    (by
      have := symbolOrder_lt (List.getElem_mem (by simpa [orderedSymbols] using ordered))
      simp [orderedSymbols, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this])
  simp only [wordBound, h32] at hSym
  rw [readSymbol32_bytes
      ⟨obj, (orderedSymbols obj)[j], (symbolNames obj).bytes, (symbolNames obj).offset j⟩
      ⟨Nat.lt_trans
          (Nat.lt_of_lt_of_le (StringTable.offset_lt holds j (by simpa using ordered))
            (by simpa [symbolNames, tailSections32] using tail32_body_le obj (t := 2) (by decide)))
          hFile,
        ⟨tail, by simpa [symbolNames] using named⟩,
        hSym,
        sectionsLt⟩]
  simp [List.getD_eq_getElem?_getD, ordered, pure, Except.pure, bind, Except.bind]

public theorem relocs_read32 {obj : Object} (h32 : obj.machine.width = .w32)
    (wellFormed : WellFormed obj) :
    List.mapM
        (fun rela => do
          let sectionIdx ← objectIndex ((List.range obj.sections.length).map (· + 1)) rela.info
          (List.range (rela.size / relaEntrySize32)).mapM fun i =>
              readReloc32 obj.machine (relocatableBytes32 obj)
                ((List.range obj.symbols.length).map (· + 1)) sectionIdx
                (rela.offset + i * relaEntrySize32))
        ((List.range (withRelocs obj).length).map fun j =>
          (fileHeaders32 obj).getD (obj.sections.length + j) default) =
      .ok
        ((List.range (withRelocs obj).length).map fun j =>
          relocsOf obj ((withRelocs obj).getD j default).1) := by
  have total := placedFile32_length obj
  rw [List.mapM_map]; apply mapM_ok_of_mem
  simp only [List.mem_range, Function.comp]; intro j below
  have inRange : obj.sections.length + j < (placedFile32 obj).length := by omega
  have entry :
    (fileSections32 obj).getD (obj.sections.length + j) default =
      relaEntry32 obj ((withRelocs obj).getD j default) := by
    rw [fileSections32_getD]
    simp [show ¬obj.sections.length + j < obj.sections.length by omega,
      show obj.sections.length + j < obj.sections.length + (withRelocs obj).length by omega]
  have header := fileHeader32_eq inRange; obtain ⟨rest, table⟩ := drop_section32 inRange
  rw [entry] at header table; simp only [relaEntry32] at header table
  simp only [header] at table ⊢
  rw [objectIndex_succ (withRelocs_getD_lt below),
    length_flatten_records _ (relocBytes32_length obj),
    Nat.mul_div_cancel _ (by decide : 0 < relaEntrySize32)]
  simp only [bind, Except.bind]
  let secRelocs :=
    obj.relocs.filter fun reloc => reloc.sectionIdx = ((withRelocs obj).getD j default).1
  rw [mapM_ok_of_mem (g := fun i =>
      { secRelocs.getD i default with
        symbol := (symbolOrder obj).idxOf (secRelocs.getD i default).symbol })]
  · simp only [Except.ok.injEq, relocsOf, secRelocs]
    (conv =>
        rhs; rw [← map_range_getD (List.filter _ obj.relocs)])
    simp only [List.map_map]; rfl
  · simp only [List.mem_range]; intro i inside
    rw [readReloc32_drop, ← List.drop_drop, table,
      drop_flatten_records _ (relocBytes32_length obj) _ _ (by simpa using inside)]
    have chosen :=
      List.mem_filter.mp (List.getElem_mem (l := secRelocs) (by simpa [secRelocs] using inside))
    have hRel := wellFormed.relocs _ chosen.1
    simp only [wordBound, addendBound, h32] at hRel
    rw [readReloc32_bytes h32
        ⟨hRel, symbols32_lt h32 wellFormed, by simpa using chosen.2,
          wellFormed.relocKinds _ chosen.1⟩]
    simp only [List.getD_eq_getElem?_getD] at inside
    simp [secRelocs, List.getD_eq_getElem?_getD, inside]

/-- Reading the ELF32 relocatable file the writer gives for a well-formed 32-bit object gives
the object in the form the writer stores it. -/
public theorem readRelocatable32_relocatableBytes {obj : Object} (h32 : obj.machine.width = .w32)
    (wellFormed : WellFormed obj) :
    readRelocatable32 (relocatableBytes32 obj) = .ok (normalize obj) := by
  have total := placedFile32_length obj; have relocs := withRelocs_length_le obj
  have count := wellFormed.count
  have hFile := wellFormed.file
  simp only [relocatableBytes, h32] at hFile
  have tableIn : headersOffset32 obj < (relocatableBytes32 obj).length := by
    have h := congrArg List.length (relocatableBytes32_drop_headers obj)
    simp only [headerTable32, List.length_append, zeros, List.length_replicate,
      sectionHeaderSize32, List.length_drop] at h
    omega
  have names :
    contents (relocatableBytes32 obj)
        ((default :: fileHeaders32 obj).getD (placedFile32 obj).length default) =
      (sectionNames32 obj).bytes := by
    rw [total, List.getD_cons_succ, contents_tail32 obj (t := 3) (by decide)]; rfl
  have headers :
    (List.range ((placedFile32 obj).length + 1)).map
        (fun i =>
          readSectionHeader32 (relocatableBytes32 obj)
            (headersOffset32 obj + i * sectionHeaderSize32)) =
      default :: fileHeaders32 obj :=
    sectionHeaders32_relocatableBytes (fun k inRange => fileHeaders32_fit h32 wellFormed inRange)
  simp only [readRelocatable32,
    show (relocatableBytes32 obj).take 8 = ident32.take 8 by
        rw [relocatableBytes32, FileHeader.read_magic32],
    show readLe (relocatableBytes32 obj) 16 2 = 1 by
        rw [relocatableBytes32, FileHeader.read_fileType32 _ _ (by simp [relocatableHeader32])]; rfl,
    show Machine.ofNumber .w32 (readLe (relocatableBytes32 obj) 18 2) = some obj.machine by
        rw [relocatableBytes32, FileHeader.read_machine32, ← h32]; exact Machine.ofNumber_number,
    show readLe (relocatableBytes32 obj) 32 4 = headersOffset32 obj by
        rw [relocatableBytes32,
          FileHeader.read_shoff32 _ _
            (by
              simp only [relocatableHeader32]; omega)]
        rfl,
    show readLe (relocatableBytes32 obj) 48 2 = (placedFile32 obj).length + 1 by
        rw [relocatableBytes32,
          FileHeader.read_shnum32 _ _
            (by
              simp only [relocatableHeader32]; omega)]
        rfl,
    show readLe (relocatableBytes32 obj) 50 2 = (placedFile32 obj).length by
        rw [relocatableBytes32,
          FileHeader.read_shstrndx32 _ _
            (by
              simp only [relocatableHeader32]; omega)]
        rfl,
    headers, names, loaded_relocatableBytes32, ne_eq, not_true_eq_false, ite_false]
  rw [mapM_ok_of_mem (g := fun i =>
      { obj.sections.getD (i - 1) default with
        align := max (obj.sections.getD (i - 1) default).align 1 })
      (by
        simp only [List.mem_map, List.mem_range]; rintro _ ⟨k, own, rfl⟩
        simp only [Nat.add_sub_cancel, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem own,
          Option.getD_some]
        exact section_read32 wellFormed own)]
  simp only [find_symtab32, filter_rela32]; rw [symbols_read32 h32 wellFormed]
  have relocsRead := relocs_read32 h32 wellFormed; simp only [bind, Except.bind] at relocsRead
  simp only [bind, Except.bind, List.map_map, Function.comp_def, relocsRead, relocsOf_withRelocs,
    pure, Except.pure, Except.ok.injEq, normalize, Nat.add_sub_cancel, Object.mk.injEq]
  refine ⟨?_, ?_, rfl, trivial⟩
  · (conv =>
        rhs; rw [← map_range_getD obj.sections])
    simp only [List.map_map]; rfl
  · have ordered : (orderedSymbols obj).length = obj.symbols.length := by
      simp [orderedSymbols, symbolOrder_length]
    calc
      _ = (orderedSymbols obj).map (fun sym => { sym with global := elfGlobal sym }) := by
        (conv =>
            rhs; rw [← map_range_getD (orderedSymbols obj)])
        rw [ordered]; simp only [List.map_map]; rfl
      _ = _ := by
        simp only [orderedSymbols, List.map_map]; rfl

/-- Reading the ELF relocatable file the writer gives for a well-formed object gives the object
in the form the writer stores it. -/
public theorem readRelocatable_relocatableBytes {obj : Object} (wellFormed : WellFormed obj) :
    readRelocatable (relocatableBytes obj) = .ok (normalize obj) := by
  cases h : obj.machine.width
  · simp only [readRelocatable, relocatableBytes, h]
    have magic : (relocatableBytes32 obj).take 8 = ident32.take 8 := by
      rw [relocatableBytes32, FileHeader.read_magic32]
    rw [magic]; simp only [ite_true]
    exact readRelocatable32_relocatableBytes h wellFormed
  · simp only [readRelocatable, relocatableBytes, h]
    have magic : (relocatableBytes64 obj).take 8 = ident64.take 8 := by
      rw [relocatableBytes64, FileHeader.read_magic64]
    rw [magic]
    simp only [show (ident64.take 8 = ident32.take 8) ↔ False by decide, ite_false]
    exact readRelocatable64_relocatableBytes h wellFormed

end Millipede.Elf

namespace Millipede

/-- The ELF format of every machine proves what an object format must: reading back an object's
file gives it in the writer's form by `readRelocatable_relocatableBytes`, the loader starts a
linked image's executable in its state by `load_executableBytes`, since the link checks that the
image fits, and the loader places the stack by `load_stackPlaced`. -/
public theorem ObjectFormat.elf_verified (machine : Obj.Machine) : (ObjectFormat.elf machine).Verified
    where
  readWrite _ wellFormed := by
    simp only [ObjectFormat.elf]; exact Elf.readRelocatable_relocatableBytes wellFormed
  loadLinked objects opts image links config loaded loads := by
    simp only [ObjectFormat.elf, Bytes.bind_eq_ok] at links
    obtain ⟨linked, linkedOk, links⟩ := links
    cases fits : Elf.imageFits linked
    · simp [fits, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at links
    · simp only [fits, Bool.not_true, Bool.false_eq_true, ite_false, pure, Except.pure, bind,
        Except.bind, Except.ok.injEq] at links
      subst links; have machine := Linker.link_machine linkedOk
      simp only [ObjectFormat.elf] at machine loads
      exact
        Elf.load_executableBytes (Elf.imageFits_fits (by simpa using fits)) loaded (machine ▸ loads)
  loadStack _ _ _ loads := by
    simp only [ObjectFormat.elf] at loads; exact Elf.load_stackPlaced loads

end Millipede

module

public import Millipede.Object.ElfLoadProofs
import Millipede.Object.LinkProofs

/-!
# Proofs about the reader

The headline is `readRelocatable_relocatableBytes`: reading the ELF relocatable file the writer
gives for a well-formed object gives the object in the form the writer stores it, `normalize`.

The proof follows the reader through the file generically over `WordWidth`:
`sectionHeaders_relocatableBytes` reads back the section header table, whose fields fit by
`fileHeaders_fit`; the loaded sections are the object's own, by `loaded_relocatableBytes`, and
each reads back by `section_read`; `symbols_read` and `relocs_read` read the entries of the tables
that `find_symtab` and `filter_rela` find.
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

/-- The contents of each placed section lie in an object's ELF file at the section's offset. -/
public theorem relocatableBytes_section {obj : Object} {placed : PlacedSection}
    (mem : placed ∈ placedFile obj.machine.width obj) :
    ∃ before tail : List UInt8,
      relocatableBytes obj = before ++ placed.entry.body ++ tail ∧
        before.length = placed.offset := by
  obtain ⟨before, tail, split, length⟩ := placedBodies_split mem
  exact
    ⟨(relocatableHeader obj.machine.width obj).bytes obj.machine.width ++ before, _, by
      rw [relocatableBytes, placedFile, split]; simp only [List.append_assoc]; rfl, by
      simp [FileHeader.bytes_length]; omega⟩

/-- An object's ELF section header table starts at the offset its file header names. -/
public theorem relocatableBytes_drop_headers (obj : Object) :
    (relocatableBytes obj).drop (headersOffset obj.machine.width obj) =
      headerTable obj.machine.width obj := by
  have ends :=
    placedBodies_length (fileHeaderSize obj.machine.width) (fileSections obj.machine.width obj)
  have aligned :=
    le_alignUp (placedEnd (fileHeaderSize obj.machine.width) (placedFile obj.machine.width obj))
      (wordAlign obj.machine.width)
  rw [relocatableBytes, ← List.append_assoc, ← List.append_assoc]
  exact
    List.drop_left'
      (by
        simp [FileHeader.bytes_length, zeros, headersOffset, placedFile, List.length_append,
          List.length_replicate] at ends aligned ⊢
        omega)

/-! ## Section headers -/

-- The proofs index the sections of a file with `getD`, which needs a default section.
deriving instance Inhabited for SectionEntry, PlacedSection

/-- The section header of a placed section named at `nameOffset`, as the reader reads it. -/
@[expose] public def PlacedSection.header (nameOffset : Nat) (placed : PlacedSection) :
    SectionHeader :=
  { name := nameOffset, type := placed.entry.type, flags := placed.entry.flags,
    offset := placed.offset, size := placed.entry.size, link := placed.entry.link,
    info := placed.entry.info, align := max placed.entry.align 1 }

/-- Every field of a section header for `w` fits its wire width. This is proof-only evidence. -/
@[expose] public def SectionHeader.Fits (w : WordWidth) (header : SectionHeader) : Prop :=
  header.name < 2 ^ 32 ∧
    header.type < 2 ^ 32 ∧
    header.flags < 256 ^ wordBytes w ∧
    header.offset < 256 ^ wordBytes w ∧
    header.size < 256 ^ wordBytes w ∧
    header.link < 2 ^ 32 ∧
    header.info < 2 ^ 32 ∧
    header.align < 256 ^ wordBytes w

/-- The section header of a placed section for `w` reads back, when its fields fit. -/
public theorem readSectionHeader_bytes (w : WordWidth) (nameOffset : Nat) (placed : PlacedSection)
    (rest : List UInt8) (fits : (placed.header nameOffset).Fits w) :
    readSectionHeader w (sectionHeaderBytes w nameOffset placed ++ rest) 0 =
      placed.header nameOffset := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := fits
  cases w <;>
    (simp only [PlacedSection.header, wordBytes, Nat.reducePow]
       at h0 h1 h2 h3 h4 h5 h6 h7 ⊢
     simp [readSectionHeader, readLe_eq, sectionHeaderBytes, wordBytes, drop_le_append,
       take_le_append, leValue_le, h0, h1, h2, h3, h4, h5, h6, h7])

/-- The null section header for `w` reads back as all zeros. -/
public theorem readSectionHeader_null (w : WordWidth) (rest : List UInt8) :
    readSectionHeader w (zeros (sectionHeaderSize w) ++ rest) 0 = default := by
  cases w <;>
    (simp [readSectionHeader, readLe_eq, zeros, sectionHeaderSize, wordBytes,
      Core.Layout.bytesToNat]
     rfl)

/-- A section header reads the same from the bytes after its offset. -/
public theorem readSectionHeader_drop (w : WordWidth) (file : List UInt8) (offset : Nat) :
    readSectionHeader w file offset = readSectionHeader w (file.drop offset) 0 := by
  simp [readSectionHeader, readLe_eq, List.drop_drop, Nat.add_assoc]

/-- A section header for `w` takes `sectionHeaderSize w` bytes. -/
public theorem sectionHeaderBytes_length (w : WordWidth) (nameOffset : Nat)
    (placed : PlacedSection) :
    (sectionHeaderBytes w nameOffset placed).length = sectionHeaderSize w := by
  cases w <;> simp [sectionHeaderBytes, length_le, sectionHeaderSize, wordBytes]

/-- A table of section headers preceded by the null header reads back as `default :: headers`
when each placed section's header fits. -/
public theorem readSectionHeaders_of_table {w : WordWidth} {file : List UInt8}
    {headersOffset : Nat} {placed : List PlacedSection} {names : StringTable}
    (hDrop :
      file.drop headersOffset =
        zeros (sectionHeaderSize w) ++
          ((List.range placed.length).zip placed |>.map fun entry =>
              sectionHeaderBytes w (names.offset entry.1) entry.2).flatten)
    (fits :
      ∀ k (inRange : k < placed.length),
        (placed[k].header (names.offset k)).Fits w) :
    (List.range (placed.length + 1)).map
        (fun i => readSectionHeader w file (headersOffset + i * sectionHeaderSize w)) =
      default ::
        (List.range placed.length).map
          (fun k => (placed.getD k default).header (names.offset k)) := by
  rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.cons.injEq]
  refine
    ⟨by rw [readSectionHeader_drop, Nat.zero_mul, Nat.add_zero, hDrop, readSectionHeader_null],
      List.ext_getElem (by simp) fun k inRange _ => ?_⟩
  simp only [List.length_map, List.length_range] at inRange
  simp only [List.getElem_map, List.getElem_range, Function.comp]
  rw [readSectionHeader_drop, Nat.succ_mul, Nat.add_comm (k * _), ← Nat.add_assoc, ← List.drop_drop,
    ← List.drop_drop, hDrop, List.drop_left' (by simp [zeros]), ← List.append_nil (List.flatten _),
    drop_flatten_records
      (fun entry : Nat × PlacedSection => sectionHeaderBytes w (names.offset entry.1) entry.2)
      (fun _ => sectionHeaderBytes_length _ _ _) _ [] (by simpa using inRange),
    List.getElem_zip, List.getElem_range, readSectionHeader_bytes _ _ _ _ (fits k inRange)]
  simp [List.getD_eq_getElem?_getD, inRange]

/-- A file's section headers read back as the null one and each placed section's, if they fit. -/
theorem sectionHeaders_relocatableBytes {obj : Object}
    (fits :
      ∀ k (inRange : k < (placedFile obj.machine.width obj).length),
        ((placedFile obj.machine.width obj)[k].header
            ((sectionNames obj.machine.width obj).offset k)).Fits obj.machine.width) :
    (List.range ((placedFile obj.machine.width obj).length + 1)).map
        (fun i =>
          readSectionHeader obj.machine.width (relocatableBytes obj)
            (headersOffset obj.machine.width obj +
              i * sectionHeaderSize obj.machine.width)) =
      default ::
        (List.range (placedFile obj.machine.width obj).length).map
          (fun k =>
            ((placedFile obj.machine.width obj).getD k default).header
              ((sectionNames obj.machine.width obj).offset k)) :=
  readSectionHeaders_of_table (relocatableBytes_drop_headers obj) fits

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

/-- An object's file holds its sections, its relocation sections and four more. -/
theorem placedFile_length (w : WordWidth) (obj : Object) :
    (placedFile w obj).length = obj.sections.length + (withRelocs obj).length + 4 := by
  rw [placedFile, ← List.length_map (f := PlacedSection.entry), placeSections_entries, fileSections]
  simp [tailSections]; omega

/-- The `k`-th section of an object's file: its own, a relocation section, or one of four more. -/
theorem fileSections_getD (w : WordWidth) (obj : Object) (k : Nat) :
    (fileSections w obj).getD k default =
      if k < obj.sections.length then objectSection (obj.sections.getD k default)
      else
        if k < obj.sections.length + (withRelocs obj).length then
          relaEntry w obj ((withRelocs obj).getD (k - obj.sections.length) default)
        else
          (tailSections w obj).getD (k - obj.sections.length - (withRelocs obj).length) default := by
  rw [fileSections]; simp only [List.getD_eq_getElem?_getD]
  split <;> rename_i h
  · rw [List.getElem?_append_left (by simp [h])]; simp [h]
  · rw [List.getElem?_append_right (by simp; omega)]
    split
    · rw [List.getElem?_append_left (by simp; omega)]
      simp [show k - obj.sections.length < (withRelocs obj).length by omega]
    · rw [List.getElem?_append_right (by simp; omega)]
      simp [Nat.sub_sub]

/-- The sections of a file after its relocation sections are the four the writer adds. -/
theorem fileSections_getD_tail (w : WordWidth) (obj : Object) (t : Nat) :
    (fileSections w obj).getD (obj.sections.length + (withRelocs obj).length + t) default =
      (tailSections w obj).getD t default := by
  rw [fileSections_getD]
  split
  · omega
  split
  · omega
  congr 1; omega

/-- The `k`-th placed section of an object's file holds the `k`-th section. -/
theorem placedFile_entry (w : WordWidth) {obj : Object} {k : Nat}
    (inRange : k < (placedFile w obj).length) :
    (placedFile w obj)[k].entry = (fileSections w obj).getD k default := by
  have := congrArg (·[k]?) (placeSections_entries (fileHeaderSize w) (fileSections w obj))
  simp only [placedFile] at inRange ⊢
  rw [List.getElem?_map, List.getElem?_eq_getElem inRange] at this
  rw [List.getD_eq_getElem?_getD, ← this]; rfl

/-- An object's file places each of its sections. -/
theorem fileSections_length (w : WordWidth) (obj : Object) :
    (fileSections w obj).length = (placedFile w obj).length := by
  simpa [placedFile] using
    (congrArg List.length (placeSections_entries (fileHeaderSize w) (fileSections w obj))).symm

/-- The section headers of an object's file after the null header. -/
@[expose] public def fileHeaders (w : WordWidth) (obj : Object) : List SectionHeader :=
  (List.range (placedFile w obj).length).map fun k =>
    ((placedFile w obj).getD k default).header ((sectionNames w obj).offset k)

/-- The `k`-th section header of an object's file holds the `k`-th section's fields, the offset of
its name and the offset of its contents. -/
theorem fileHeader_eq (w : WordWidth) {obj : Object} {k : Nat}
    (inRange : k < (placedFile w obj).length) :
    (fileHeaders w obj).getD k default =
      let sec : SectionEntry := (fileSections w obj).getD k default
      { name := (sectionNames w obj).offset k, type := sec.type, flags := sec.flags,
        offset := (placedFile w obj)[k].offset, size := sec.size, link := sec.link, info := sec.info,
        align := max sec.align 1 } := by
  rw [← placedFile_entry w inRange]
  simp [fileHeaders, List.getD_eq_getElem?_getD, inRange, PlacedSection.header]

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

/-- A symbol for `w` takes `symEntrySize w` bytes in the symbol table. -/
public theorem symbolBytes_length (w : WordWidth) (obj : Object) (nameOffset : Nat)
    (sym : Symbol) :
    (symbolBytes w obj nameOffset sym).length = symEntrySize w := by
  cases w <;> simp [symbolBytes, length_le, symEntrySize]

/-- The symbol table for `w` holds the null symbol and one entry per symbol. -/
public theorem symbolTable_length (w : WordWidth) (obj : Object) :
    (symbolTable w obj).length = (obj.symbols.length + 1) * symEntrySize w := by
  simp [symbolTable, zeros, orderedSymbols, symbolOrder_length,
    length_flatten_records
      (fun entry : Nat × Symbol => symbolBytes w obj ((symbolNames obj).offset entry.1) entry.2)
      (fun entry => symbolBytes_length w _ _ _),
    Nat.succ_mul, Nat.add_comm]

/-! ## The fields fit -/

/-- The section names' table holds the name of each section of an object's file. -/
theorem sectionNames_holds (w : WordWidth) (obj : Object) :
    (sectionNames w obj).Holds ((fileSections w obj).map SectionEntry.name) := by
  have :=
    StringTable.build_holds
      ((obj.sections.map objectSection ++ (withRelocs obj).map (relaEntry w obj)).map
          SectionEntry.name ++
        [".note.GNU-stack", ".symtab", ".strtab", ".shstrtab"])
  simpa [fileSections, tailSections, sectionNames] using this

/-- The contents of each section of an object's file lie in the file. -/
theorem fileSections_body_le {obj : Object} {k : Nat}
    (inRange : k < (placedFile obj.machine.width obj).length) :
    (placedFile obj.machine.width obj)[k].offset +
        ((fileSections obj.machine.width obj).getD k default).body.length ≤
      (relocatableBytes obj).length := by
  obtain ⟨before, tail, split, length⟩ := relocatableBytes_section (List.getElem_mem inRange)
  rw [← placedFile_entry _ inRange, split]; simp; omega

/-- The contents of each of the four sections after the relocation sections lie in the file. -/
theorem tail_body_le (obj : Object) {t : Nat} (small : t < 4) :
    ((tailSections obj.machine.width obj).getD t default).body.length ≤
      (relocatableBytes obj).length := by
  have :=
    fileSections_body_le (obj := obj) (k := obj.sections.length + (withRelocs obj).length + t)
      (by rw [placedFile_length]; omega)
  rw [fileSections_getD_tail] at this; omega

/-- The maximum number of symbols in a relocation's `r_info` field for `w`. -/
@[expose] public def relocSymBound : WordWidth → Nat
  | .w32 => 2 ^ 24
  | .w64 => 2 ^ 32

/-- A well-formed object has fewer than `relocSymBound obj.machine.width` symbols. -/
theorem symbols_lt {obj : Object} (wellFormed : WellFormed obj) :
    obj.symbols.length < relocSymBound obj.machine.width := by
  cases h : obj.machine.width
  · simpa [relocSymBound, h] using wellFormed.symCount h
  · have := tail_body_le obj (t := 1) (by decide)
    simp only [h, tailSections, List.getD_cons_succ, List.getD_cons_zero, symbolTable_length,
      symEntrySize] at this
    have hFile := wellFormed.file
    simp only [relocSymBound]
    omega

/-- Every field of every section header of a well-formed object's file fits in its field. -/
theorem fileHeaders_fit {obj : Object} (wellFormed : WellFormed obj) {k : Nat}
    (inRange : k < (placedFile obj.machine.width obj).length) :
    ((placedFile obj.machine.width obj)[k].header
        ((sectionNames obj.machine.width obj).offset k)).Fits obj.machine.width := by
  have file := wellFormed.file
  have count := wellFormed.count
  have symBound : obj.symbols.length < 2 ^ 32 := by
    have := symbols_lt wellFormed
    cases h : obj.machine.width <;> simp only [h, relocSymBound] at this <;> omega
  have relocs := withRelocs_length_le obj; have total := placedFile_length obj.machine.width obj
  have inFile := fileSections_body_le inRange
  have namesInFile := tail_body_le obj (t := 3) (by decide)
  simp only [tailSections, List.getD_cons_succ, List.getD_cons_zero] at namesInFile
  have nameIn :=
    StringTable.offset_lt (sectionNames_holds obj.machine.width obj) k
      (by simpa [fileSections_length] using inRange)
  have h2_32 : 2 ^ 32 ≤ 256 ^ wordBytes obj.machine.width := by
    cases obj.machine.width <;> simp [wordBytes]
  have fileLeWord : (relocatableBytes obj).length < 256 ^ wordBytes obj.machine.width := by omega
  simp only [SectionHeader.Fits, PlacedSection.header, placedFile_entry obj.machine.width inRange]
  refine ⟨by omega, ?_⟩
  rw [fileSections_getD] at inFile ⊢
  split
  · rename_i own
    obtain ⟨-, align, size, -⟩ := wellFormed.sections _ (List.getElem_mem own)
    have alignLt : obj.sections[k].align < 256 ^ wordBytes obj.machine.width := by
      cases h : obj.machine.width <;> simp only [wordBound, wordBytes, h] at align ⊢ <;> omega
    simp only [own, ↓reduceIte, objectSection, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem own, Option.getD_some] at inFile ⊢
    have hKind :=
      (fun x : SectionKind => by cases x <;> decide :
          ∀ x, shtNobits < 2 ^ 32 ∧ shtProgbits < 2 ^ 32 ∧ sectionFlags x < 2 ^ 32)
        obj.sections[k].kind
    have hFlags : sectionFlags obj.sections[k].kind < 256 ^ wordBytes obj.machine.width := by
      cases obj.machine.width <;> simp [wordBytes] <;> omega
    have hAlignMax : max obj.sections[k].align 1 < 256 ^ wordBytes obj.machine.width := by
      cases h : obj.machine.width <;> simp only [wordBytes, h, Nat.reducePow] at alignLt ⊢ <;> omega
    split <;> dsimp only <;>
      exact
        ⟨by first | exact hKind.1 | exact hKind.2.1, hFlags, by omega, by omega, by decide,
          by decide, by omega⟩
  · rename_i notOwn; split
    · rename_i isRela
      simp only [notOwn, isRela, ↓reduceIte, relaEntry, shtRela] at inFile ⊢
      have := withRelocs_getD_lt (obj := obj) (j := k - obj.sections.length) (by omega)
      have hAlign : max (wordAlign obj.machine.width) 1 < 256 ^ wordBytes obj.machine.width := by
        cases obj.machine.width <;> simp [wordAlign, wordBytes]
      have hRela : (0x40 : Nat) < 256 ^ wordBytes obj.machine.width := by
        cases obj.machine.width <;> simp [wordBytes]
      exact ⟨by decide, hRela, by omega, by omega, by omega, by omega, hAlign⟩
    · rename_i notRela
      simp only [notOwn, notRela, ↓reduceIte] at inFile
      have locals := List.length_filter_le (fun sym => !elfGlobal sym) obj.symbols
      have small : k - obj.sections.length - (withRelocs obj).length < 4 := by omega
      generalize k - obj.sections.length - (withRelocs obj).length = t at small inFile ⊢
      have hZero : (0 : Nat) < 256 ^ wordBytes obj.machine.width := by
        cases obj.machine.width <;> simp [wordBytes]
      have hOne : (1 : Nat) < 256 ^ wordBytes obj.machine.width := by
        cases obj.machine.width <;> simp [wordBytes]
      have hAlign : max (wordAlign obj.machine.width) 1 < 256 ^ wordBytes obj.machine.width := by
        cases obj.machine.width <;> simp [wordAlign, wordBytes]
      rcases t with _ | _ | _ | _ | t
      · simp only [tailSections, List.getD_cons_zero, shtProgbits]
        exact ⟨by decide, hZero, by omega, by omega, by decide, by decide, hOne⟩
      · simp only [tailSections, List.getD_cons_succ, List.getD_cons_zero, shtSymtab,
          localCount, symbolTable_length] at inFile ⊢
        have hSymSize : 1 ≤ symEntrySize obj.machine.width := by
          cases obj.machine.width <;> decide
        have hSymMul : obj.symbols.length + 1 ≤
            (obj.symbols.length + 1) * symEntrySize obj.machine.width :=
          Nat.le_mul_of_pos_right _ hSymSize
        exact ⟨by decide, hZero, by omega, by omega, by omega, by omega, hAlign⟩
      · simp only [tailSections, List.getD_cons_succ, List.getD_cons_zero, shtStrtab] at inFile ⊢
        exact ⟨by decide, hZero, by omega, by omega, by decide, by decide, hOne⟩
      · simp only [tailSections, List.getD_cons_succ, List.getD_cons_zero, shtStrtab] at inFile ⊢
        exact ⟨by decide, hZero, by omega, by omega, by decide, by decide, hOne⟩
      · omega

/-! ## The sections read back -/

/-- The bytes of an object's ELF file from a section's offset start with the section's contents. -/
public theorem drop_section {obj : Object} {k : Nat}
    (inRange : k < (placedFile obj.machine.width obj).length) :
    ∃ rest,
      (relocatableBytes obj).drop
          ((fileHeaders obj.machine.width obj).getD k default).offset =
        ((fileSections obj.machine.width obj).getD k default).body ++ rest := by
  obtain ⟨before, tail, split, length⟩ := relocatableBytes_section (List.getElem_mem inRange)
  simp only [fileHeader_eq _ inRange]
  exact
    ⟨tail, by
      rw [← placedFile_entry _ inRange, split, ← length, List.append_assoc, List.drop_left]⟩

/-- The reader takes an ELF file section's contents, when its size is its contents' length. -/
theorem contents_fileHeaders {obj : Object} {k : Nat}
    (inRange : k < (placedFile obj.machine.width obj).length)
    (sized :
      ((fileSections obj.machine.width obj).getD k default).size =
        ((fileSections obj.machine.width obj).getD k default).body.length) :
    contents (relocatableBytes obj) ((fileHeaders obj.machine.width obj).getD k default) =
      ((fileSections obj.machine.width obj).getD k default).body := by
  obtain ⟨rest, dropped⟩ := drop_section inRange
  rw [contents, dropped, fileHeader_eq _ inRange]; simp only [sized, List.take_left]

/-- The contents the reader takes for each of the four sections after the relocation sections. -/
theorem contents_tail (obj : Object) {t : Nat} (small : t < 4) :
    contents (relocatableBytes obj)
        ((fileHeaders obj.machine.width obj).getD
          (obj.sections.length + (withRelocs obj).length + t) default) =
      ((tailSections obj.machine.width obj).getD t default).body := by
  rw [contents_fileHeaders
      (by rw [placedFile_length]; omega)
      (by
        rw [fileSections_getD_tail]
        rcases t with _ | _ | _ | _ | _ <;>
          first
          | omega
          | simp [tailSections]),
    fileSections_getD_tail]

/-- Only the object's own sections are loaded in an ELF file. -/
theorem isLoaded_fileHeaders {obj : Object} {k : Nat}
    (inRange : k < (placedFile obj.machine.width obj).length) :
    isLoaded ((fileHeaders obj.machine.width obj).getD k default) =
      decide (k < obj.sections.length) := by
  have := placedFile_length obj.machine.width obj
  simp only [fileHeader_eq _ inRange, isLoaded, fileSections_getD]
  split
  · rename_i own
    have h1 :=
      ((fun x : SectionKind => by cases x <;> decide : ∀ x, sectionFlags x / 2 % 2 = 1)
        (obj.sections.getD k default).kind)
    simp only [objectSection, own, decide_true, List.getD_eq_getElem?_getD] at h1 ⊢
    split <;> simp [h1]
  · rename_i notOwn
    simp only [notOwn, decide_false]; split
    · simp [relaEntry, shtRela, shtProgbits, shtNobits]
    · have small : k - obj.sections.length - (withRelocs obj).length < 4 := by omega
      generalize k - obj.sections.length - (withRelocs obj).length = t at small ⊢
      rcases t with _ | _ | _ | _ | t <;>
        simp only [tailSections, List.getD_cons_zero, List.getD_cons_succ, shtProgbits,
          shtNobits] <;>
        first
        | rfl
        | omega
        | decide

/-- The sections the reader loads are the object's own, one after the null section each. -/
theorem loaded_relocatableBytes (obj : Object) :
    (List.range ((placedFile obj.machine.width obj).length + 1)).filter
        (fun i => isLoaded ((default :: fileHeaders obj.machine.width obj).getD i default)) =
      (List.range obj.sections.length).map (· + 1) := by
  have total := placedFile_length obj.machine.width obj
  rw [List.range_succ_eq_map, List.filter_cons, List.filter_map]
  simp only [List.getD_cons_zero, show isLoaded default = false by decide, Bool.false_eq_true,
    ite_false, List.getD_cons_succ, Function.comp_def]
  rw [filter_range_interval (m := 0) (r := obj.sections.length) (by omega)
      (fun k inRange => by rw [isLoaded_fileHeaders inRange]; simp)]
  simp [Nat.add_comm]

/-- An object's section keeps its name in the file. -/
theorem objectSection_name (sec : Section) : (objectSection sec).name = sec.name := by
  unfold objectSection; split <;> rfl

/-- Reading one loaded object section back from a file's header and section-name table. -/
public theorem readRelocatableSection_eq {obj : Object} (wellFormed : WellFormed obj)
    {file : List UInt8} {names : StringTable} {header : SectionHeader} {k offset : Nat}
    (own : k < obj.sections.length)
    (hNamed : ∃ tail, names.bytes.drop header.name = obj.sections[k].name.toUTF8.toList ++ [0] ++ tail)
    (hHeader :
      header =
        { name := header.name, type := (objectSection obj.sections[k]).type,
          flags := (objectSection obj.sections[k]).flags, offset := offset,
          size := (objectSection obj.sections[k]).size, link := 0, info := 0,
          align := max (objectSection obj.sections[k]).align 1 })
    (hContents : obj.sections[k].kind ≠ .bss → contents file header = obj.sections[k].bytes) :
    (do
        let name ← readName names.bytes header.name
        pure
            { name := name, kind := sectionKind header, align := header.align,
              bytes := if header.type = shtNobits then zeros header.size else contents file header } :
        Except String Section) =
      .ok { obj.sections[k] with align := max obj.sections[k].align 1 } := by
  obtain ⟨noZero, -, -, zeroed⟩ := wellFormed.sections _ (List.getElem_mem own)
  cases kind : obj.sections[k].kind
  case bss =>
    have zerosEq : zeros obj.sections[k].bytes.length = obj.sections[k].bytes :=
      (List.eq_replicate_iff.mpr ⟨rfl, zeroed kind⟩).symm
    rw [hHeader]
    simp [readName_of_drop hNamed noZero, sectionKind, objectSection, kind, sectionFlags, shtNobits,
      zerosEq, pure, Except.pure, bind, Except.bind]
  all_goals
    have hCont := hContents (by simp [kind])
    rw [hHeader] at hCont ⊢
    rw [hCont]
    simp [readName_of_drop hNamed noZero, sectionKind, objectSection, kind, sectionFlags, shtNobits,
      shtProgbits, pure, Except.pure, bind, Except.bind]

/-- Each section of an object reads back with its name, kind, bytes and alignment at least 1. -/
public theorem section_read {obj : Object} (wellFormed : WellFormed obj) {k : Nat}
    (own : k < obj.sections.length) :
    let header : SectionHeader := (fileHeaders obj.machine.width obj).getD k default
    (do
        let name ← readName (sectionNames obj.machine.width obj).bytes header.name
        pure
            { name := name, kind := sectionKind header, align := header.align,
              bytes :=
                if header.type = shtNobits then zeros header.size
                else contents (relocatableBytes obj) header } :
        Except String Section) =
      .ok { obj.sections[k] with align := max obj.sections[k].align 1 } := by
  have inRange : k < (placedFile obj.machine.width obj).length := by
    have := placedFile_length obj.machine.width obj; omega
  have sec :
      (fileSections obj.machine.width obj).getD k default = objectSection obj.sections[k] := by
    rw [fileSections_getD]; simp [List.getD_eq_getElem?_getD, own]
  obtain ⟨tail, named⟩ :=
    (sectionNames_holds obj.machine.width obj).2 k (by simpa [fileSections_length] using inRange)
  rw [List.getElem_map, List.getElem_eq_getD default, sec, objectSection_name] at named
  refine readRelocatableSection_eq wellFormed own
    (offset := (placedFile obj.machine.width obj)[k].offset) ?_ ?_ ?_
  · rw [fileHeader_eq obj.machine.width inRange]
    exact ⟨tail, by simpa [cString, List.append_assoc] using named⟩
  · rw [fileHeader_eq obj.machine.width inRange, sec]; simp [objectSection]; split <;> simp
  · intro hNotBss
    have hCont := contents_fileHeaders inRange
      (by rw [sec]; cases hk : obj.sections[k].kind <;> simp [objectSection, hk]; contradiction)
    rw [sec] at hCont
    cases hk : obj.sections[k].kind <;> simp [objectSection, hk] at hCont ⊢
    all_goals first | exact absurd hk hNotBss | exact hCont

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

/-- A symbol reads the same from the bytes after its offset. -/
public theorem readSymbol_drop (w : WordWidth) (file names : List UInt8) (loaded : List Nat)
    (offset : Nat) :
    readSymbol w file names loaded offset = readSymbol w (file.drop offset) names loaded 0 := by
  cases w <;> simp [readSymbol, readRawSymbol, readLe_eq, List.drop_drop]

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

/-- A symbol's entry for `w` fits its fields and its name is where it says. This is proof-only
evidence. -/
public structure SymbolEntry.Fits (w : WordWidth) (entry : SymbolEntry) : Prop where
  /-- the name's offset fits in 32 bits -/
  nameFits : entry.nameOffset < 2 ^ 32
  /-- the name, with its ending zero, is at its offset of the table -/
  named : ∃ tail, entry.names.drop entry.nameOffset = cString entry.sym.name ++ tail
  /-- the symbol's section exists, its offset and size fit in `wordBytes w` bytes and its name
  has no zero byte, as `WellFormed.symbols` says -/
  symbolFits :
    (∀ place,
        entry.sym.def? = some place →
          place.1 < entry.obj.sections.length ∧ place.2 < 256 ^ wordBytes w) ∧
      entry.sym.size < 256 ^ wordBytes w ∧ 0 ∉ entry.sym.name.toUTF8.toList
  /-- the object has fewer than `2^15` sections -/
  count : entry.obj.sections.length < 2 ^ 15

/-- The entry the writer gives a symbol for `w` reads back as the symbol with its ELF binding,
whatever bytes follow it, when its name is at its offset of the names' table and its numbers fit. -/
public theorem readSymbol_bytes (w : WordWidth) (entry : SymbolEntry) (entryFits : entry.Fits w) :
    ∀ rest,
      readSymbol w (symbolBytes w entry.obj entry.nameOffset entry.sym ++ rest) entry.names
          ((List.range entry.obj.sections.length).map (· + 1)) 0 =
        .ok (some { entry.sym with global := elfGlobal entry.sym }) := by
  intro rest
  obtain ⟨obj, sym, names, nameOffset⟩ := entry
  obtain ⟨nameFits, named, ⟨placed, size, noZero⟩, count⟩ := entryFits
  cases w <;>
    (simp only [wordBytes, Nat.reducePow] at nameFits size count placed ⊢
     cases defined : sym.def? <;>
       simp [readSymbol, readRawSymbol, readLe_eq, symbolBytes, drop_le_append, take_le_append,
         leValue_le, le_one, Core.Layout.bytesToNat, defined, symbolInfo, elfGlobal,
         Nat.mod_eq_of_lt nameFits, Nat.mod_eq_of_lt size, readName_of_drop named noZero, pure,
         Except.pure, bind, Except.bind]
     rename_i place; obtain ⟨inObject, offset⟩ := placed place defined
     have index' : place.1 + 1 < 65536 := by omega
     have notCommon : ¬place.1 + 1 ≥ 0xff00 := by omega
     simp [Nat.mod_eq_of_lt offset, Nat.mod_eq_of_lt index', notCommon, objectIndex_succ inObject]
     cases isTextSection obj place.1 <;> cases sym.global <;> simp)

/-- A relocation reads the same from the bytes after its offset. -/
public theorem readReloc_drop (w : WordWidth) (machine : Machine) (file : List UInt8)
    (kept : List Nat) (sectionIdx offset : Nat) :
    readReloc w machine file kept sectionIdx offset =
      readReloc w machine (file.drop offset) kept sectionIdx 0 := by
  simp [readReloc, readRawReloc, readLe_eq, List.drop_drop]

/-- A relocation for `w` takes `relaEntrySize w` bytes. -/
public theorem relocBytes_length (w : WordWidth) (obj : Object) (reloc : Reloc) :
    (relocBytes w obj reloc).length = relaEntrySize w := by
  cases w <;> simp [relocBytes, leInt32, leInt64, length_le, relaEntrySize, wordBytes]

/-- A relocation's entry for `w`, read for section `sectionIdx`, fits: its numbers fit their
fields and the section is the relocation's own. This is proof-only evidence. -/
public structure RelocEntryFits (w : WordWidth) (obj : Object) (reloc : Reloc)
    (sectionIdx : Nat) : Prop where
  /-- the relocation's section and symbol exist, and its offset and addend fit in `wordBytes w`
  bytes, as `WellFormed.relocs` says -/
  relocFits :
    reloc.sectionIdx < obj.sections.length ∧
      reloc.symbol < obj.symbols.length ∧
      reloc.offset < wordBound obj.machine ∧
      -addendBound obj.machine ≤ reloc.addend ∧ reloc.addend < addendBound obj.machine
  /-- the object's symbols fit in the `r_info` symbol field -/
  symbols : obj.symbols.length < relocSymBound w
  /-- the entry is read for the relocation's own section -/
  same : reloc.sectionIdx = sectionIdx
  /-- the relocation is of a kind the object's machine has -/
  kind : obj.machine.hasReloc reloc.kind
  /-- the machine has width `w` -/
  width : obj.machine.width = w

/-- The relocation type of a kind the machine has reads back as the kind and fits in the `r_info`
type field. -/
theorem relocKindOf_relocType {obj : Object} {reloc : Reloc}
    (has : obj.machine.hasReloc reloc.kind) :
    relocKindOf obj.machine (relocType obj reloc) = some reloc.kind ∧
      relocType obj reloc < relocSymShift obj.machine.width := by
  unfold relocType
  cases machine : obj.machine <;> cases kind : reloc.kind <;>
    simp only [machine, kind, Machine.hasReloc, Bool.false_eq_true] at has ⊢ <;>
    (try split) <;>
    (try split) <;>
    decide

/-- The entry the writer gives a relocation of a well-formed object reads back as the relocation
with its symbol renumbered in the order of the symbol table, whatever bytes follow it. -/
public theorem readReloc_bytes {w : WordWidth} {obj : Object} {reloc : Reloc} {sectionIdx : Nat}
    (entryFits : RelocEntryFits w obj reloc sectionIdx) :
    ∀ rest,
      readReloc w obj.machine (relocBytes w obj reloc ++ rest)
          ((List.range obj.symbols.length).map (· + 1)) sectionIdx 0 =
        .ok { reloc with symbol := (symbolOrder obj).idxOf reloc.symbol } := by
  intro rest
  obtain ⟨⟨-, named, offset, low, high⟩, symbols, rfl, hasKind, hWidth⟩ := entryFits
  have position := symbolOrder_length obj ▸ List.idxOf_lt_length_of_mem (mem_symbolOrder named)
  have hType := (relocKindOf_relocType hasKind).2
  rw [hWidth] at hType
  cases w
  · simp only [wordBound, addendBound, relocSymBound, relocSymShift, hWidth, Nat.reducePow]
      at offset low high symbols hType
    have info : elfSymbolIndex obj reloc.symbol * 2 ^ 8 + relocType obj reloc < 2 ^ 32 := by
      simp only [elfSymbolIndex]; omega
    have add32 : reloc.addend % (2 : Int) ^ 32 < (2 : Int) ^ 32 := by omega
    simp only [Int.reducePow] at add32
    have fields :
      readLe (relocBytes .w32 obj reloc ++ rest) 0 4 = reloc.offset ∧
        readLe (relocBytes .w32 obj reloc ++ rest) 4 4 =
          elfSymbolIndex obj reloc.symbol * 2 ^ 8 + relocType obj reloc ∧
        readLe (relocBytes .w32 obj reloc ++ rest) 8 4 = (reloc.addend % 2 ^ 32).toNat := by
      simp [readLe_eq, relocBytes, wordBytes, relocSymShift, leInt32, drop_le_append,
        take_le_append, leValue_le, offset, info, add32]
    have addB :
      (if (reloc.addend % 2 ^ 32).toNat < 2 ^ 31 then ((reloc.addend % 2 ^ 32).toNat : Int)
        else ((reloc.addend % 2 ^ 32).toNat : Int) - 2 ^ 32) =
        reloc.addend := by
      split <;> omega
    simp only [readReloc, readRawReloc, wordBytes, relocSymShift, Nat.zero_add,
      Nat.reduceMul, fields,
      show
          (elfSymbolIndex obj reloc.symbol * 2 ^ 8 + relocType obj reloc) / 2 ^ 8 =
            (symbolOrder obj).idxOf reloc.symbol + 1
          by simp only [elfSymbolIndex]; omega,
      show
          (elfSymbolIndex obj reloc.symbol * 2 ^ 8 + relocType obj reloc) % 2 ^ 8 =
            relocType obj reloc
          by omega,
      (relocKindOf_relocType hasKind).1, idxOf_succ_range position, addB,
      show
          ((List.range obj.symbols.length).map (· + 1)).contains
              ((symbolOrder obj).idxOf reloc.symbol + 1) =
            true
          by simp; omega,
      Bool.not_true, Bool.false_eq_true, ite_false]
    rfl
  · simp only [wordBound, addendBound, relocSymBound, relocSymShift, hWidth, Nat.reducePow]
      at offset low high symbols hType
    have info : elfSymbolIndex obj reloc.symbol * 2 ^ 32 + relocType obj reloc < 2 ^ 64 := by
      simp only [elfSymbolIndex]; omega
    have add64 : reloc.addend % (2 : Int) ^ 64 < (2 : Int) ^ 64 := by omega
    simp only [Int.reducePow] at add64
    have fields :
      readLe (relocBytes .w64 obj reloc ++ rest) 0 8 = reloc.offset ∧
        readLe (relocBytes .w64 obj reloc ++ rest) 8 8 =
          elfSymbolIndex obj reloc.symbol * 2 ^ 32 + relocType obj reloc ∧
        readLe (relocBytes .w64 obj reloc ++ rest) 16 8 = (reloc.addend % 2 ^ 64).toNat := by
      simp [readLe_eq, relocBytes, wordBytes, relocSymShift, leInt64, drop_le_append,
        take_le_append, leValue_le, offset, info, add64]
    have addB :
      (if (reloc.addend % 2 ^ 64).toNat < 2 ^ 63 then ((reloc.addend % 2 ^ 64).toNat : Int)
        else ((reloc.addend % 2 ^ 64).toNat : Int) - 2 ^ 64) =
        reloc.addend := by
      split <;> omega
    simp only [readReloc, readRawReloc, wordBytes, relocSymShift, Nat.zero_add,
      Nat.reduceMul, fields,
      show
          (elfSymbolIndex obj reloc.symbol * 2 ^ 32 + relocType obj reloc) / 2 ^ 32 =
            (symbolOrder obj).idxOf reloc.symbol + 1
          by simp only [elfSymbolIndex]; omega,
      show
          (elfSymbolIndex obj reloc.symbol * 2 ^ 32 + relocType obj reloc) % 2 ^ 32 =
            relocType obj reloc
          by omega,
      (relocKindOf_relocType hasKind).1, idxOf_succ_range position, addB,
      show
          ((List.range obj.symbols.length).map (· + 1)).contains
              ((symbolOrder obj).idxOf reloc.symbol + 1) =
            true
          by simp; omega,
      Bool.not_true, Bool.false_eq_true, ite_false]
    rfl

/-! ## The symbol table and relocation sections are found -/

/-- The symbol table is the first section of its type, after the relocation sections. -/
theorem find_symtab (w : WordWidth) (obj : Object) :
    (default :: fileHeaders w obj).find? (fun header => header.type = shtSymtab) =
      some
        ((fileHeaders w obj).getD (obj.sections.length + (withRelocs obj).length + 1) default) := by
  have total := placedFile_length w obj
  rw [List.find?_cons]
  conv =>
    lhs; rw [← map_range_getD (fileHeaders w obj)]
  rw [show (fileHeaders w obj).length = (placedFile w obj).length by simp [fileHeaders],
    List.find?_map,
    find?_range (j := obj.sections.length + (withRelocs obj).length + 1) (by omega)]
  · simp [show decide ((default : SectionHeader).type = shtSymtab) = false by decide]
  · simp only [Function.comp,
      fileHeader_eq w
        (by omega : obj.sections.length + (withRelocs obj).length + 1 < (placedFile w obj).length),
      fileSections_getD_tail, tailSections]
    simp
  · intro k before
    simp only [Function.comp, fileHeader_eq w (by omega : k < (placedFile w obj).length),
      fileSections_getD]
    split
    · simp only [objectSection]; split <;> simp [shtNobits, shtProgbits, shtSymtab]
    · split
      · simp [relaEntry, shtRela, shtSymtab]
      · simp [show k - obj.sections.length - (withRelocs obj).length = 0 by omega, tailSections,
          shtProgbits, shtSymtab]

/-- The relocation sections are those of their type whose section is loaded. -/
theorem filter_rela (w : WordWidth) (obj : Object) :
    (default :: fileHeaders w obj).filter
        (fun header =>
          decide (header.type = shtRela) &&
            ((List.range obj.sections.length).map (· + 1)).contains header.info) =
      (List.range (withRelocs obj).length).map fun j =>
        (fileHeaders w obj).getD (obj.sections.length + j) default := by
  have total := placedFile_length w obj
  rw [List.filter_cons]
  conv =>
    lhs; rw [← map_range_getD (fileHeaders w obj)]
  rw [show (fileHeaders w obj).length = (placedFile w obj).length by simp [fileHeaders],
    List.filter_map,
    filter_range_interval (m := obj.sections.length) (r := (withRelocs obj).length) (by omega)]
  · simp [show decide ((default : SectionHeader).type = shtRela) = false by decide,
      Function.comp_def]
  · intro k inRange
    simp only [Function.comp, fileHeader_eq w inRange, fileSections_getD]
    split
    · simp only [objectSection]; split <;> simp [shtNobits, shtProgbits, shtRela] <;> omega
    · split
      · have := withRelocs_getD_lt (obj := obj) (j := k - obj.sections.length) (by omega)
        simp only [List.getD_eq_getElem?_getD] at this; simp [relaEntry, this]; omega
      · have small : k - obj.sections.length - (withRelocs obj).length < 4 := by omega
        generalize k - obj.sections.length - (withRelocs obj).length = t at small ⊢
        rcases t with _ | _ | _ | _ | t <;>
          simp [tailSections, shtProgbits, shtSymtab, shtStrtab, shtRela] <;>
          omega

/-- Reading the symbol table of an ELF relocatable file from its `.symtab` and `.strtab`
slices. -/
public theorem readSymbolTable_eq {obj : Object} (wellFormed : WellFormed obj)
    {file : List UInt8} {headers : List SectionHeader} {symtab : SectionHeader}
    {rest : List UInt8}
    (hStr : contents file ((default :: headers).getD symtab.link default) = (symbolNames obj).bytes)
    (hDrop : file.drop symtab.offset = symbolTable obj.machine.width obj ++ rest)
    (hSize : symtab.size = (symbolTable obj.machine.width obj).length)
    (hStrLen : (symbolNames obj).bytes.length < 2 ^ 32) :
    List.filterMapM
        (fun i => do
          let sym ←
            readSymbol obj.machine.width file
                (contents file ((default :: headers).getD symtab.link default))
                ((List.range obj.sections.length).map (· + 1))
                (symtab.offset + i * symEntrySize obj.machine.width)
          pure (sym.map ((i, ·))))
        ((List.range (symtab.size / symEntrySize obj.machine.width)).drop 1) =
      .ok
        (((List.range obj.symbols.length).map (· + 1)).map fun i =>
          (i,
            { (orderedSymbols obj).getD (i - 1) default with
              global := elfGlobal ((orderedSymbols obj).getD (i - 1) default) })) := by
  have count := wellFormed.count
  have sectionsLt : obj.sections.length < 2 ^ 15 := by omega
  have symSizePos : 0 < symEntrySize obj.machine.width := by cases obj.machine.width <;> decide
  rw [hStr,
    show
        (List.range (symtab.size / symEntrySize obj.machine.width)).drop 1 =
          (List.range obj.symbols.length).map (· + 1)
      by
      simp only [hSize, symbolTable_length, Nat.mul_div_cancel _ symSizePos,
        List.range_succ_eq_map, List.drop_one, List.tail_cons]]
  apply filterMapM_ok_of_mem
  simp only [List.mem_map, List.mem_range]; rintro _ ⟨j, below, rfl⟩
  have ordered : j < (orderedSymbols obj).length := by
    simpa [orderedSymbols, symbolOrder_length] using below
  rw [readSymbol_drop, Nat.succ_mul, Nat.add_comm (j * _), ← Nat.add_assoc, ← List.drop_drop, ←
    List.drop_drop, hDrop, symbolTable, List.append_assoc,
    List.drop_left' (by simp [zeros, List.length_replicate]),
    drop_flatten_records
      (fun entry : Nat × Symbol =>
        symbolBytes obj.machine.width obj ((symbolNames obj).offset entry.1) entry.2)
      (fun _ => symbolBytes_length _ _ _ _) _ _ (by simpa using ordered)]
  simp only [List.getElem_zip, List.getElem_range]
  have holds := StringTable.build_holds ((orderedSymbols obj).map Symbol.name)
  obtain ⟨tail, named⟩ := holds.2 j (by simpa using ordered)
  have hSym := wellFormed.symbols (orderedSymbols obj)[j]
    (by
      have := symbolOrder_lt (List.getElem_mem (by simpa [orderedSymbols] using ordered))
      simp [orderedSymbols, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this])
  have hSymW :
      (∀ place,
          (orderedSymbols obj)[j].def? = some place →
            place.1 < obj.sections.length ∧ place.2 < 256 ^ wordBytes obj.machine.width) ∧
        (orderedSymbols obj)[j].size < 256 ^ wordBytes obj.machine.width ∧
          0 ∉ (orderedSymbols obj)[j].name.toUTF8.toList := by
    cases h : obj.machine.width <;> simp only [wordBound, wordBytes, h] at hSym ⊢ <;> exact hSym
  rw [readSymbol_bytes obj.machine.width
      ⟨obj, (orderedSymbols obj)[j], (symbolNames obj).bytes, (symbolNames obj).offset j⟩
      ⟨Nat.lt_trans (StringTable.offset_lt holds j (by simpa using ordered)) hStrLen,
        ⟨tail, by simpa [symbolNames] using named⟩, hSymW, sectionsLt⟩]
  simp [List.getD_eq_getElem?_getD, ordered, pure, Except.pure, bind, Except.bind]

/-- The symbol table reads back as each symbol in order, from one, with its ELF binding. -/
public theorem symbols_read {obj : Object} (wellFormed : WellFormed obj) :
    let symtab : SectionHeader :=
      (fileHeaders obj.machine.width obj).getD
        (obj.sections.length + (withRelocs obj).length + 1) default
    List.filterMapM
        (fun i => do
          let sym ←
            readSymbol obj.machine.width (relocatableBytes obj)
                (contents (relocatableBytes obj)
                  ((default :: fileHeaders obj.machine.width obj).getD symtab.link default))
                ((List.range obj.sections.length).map (· + 1))
                (symtab.offset + i * symEntrySize obj.machine.width)
          pure (sym.map ((i, ·))))
        ((List.range (symtab.size / symEntrySize obj.machine.width)).drop 1) =
      .ok
        (((List.range obj.symbols.length).map (· + 1)).map fun i =>
          (i,
            { (orderedSymbols obj).getD (i - 1) default with
              global := elfGlobal ((orderedSymbols obj).getD (i - 1) default) })) := by
  intro symtab
  have total := placedFile_length obj.machine.width obj
  have inRange :
      obj.sections.length + (withRelocs obj).length + 1 <
        (placedFile obj.machine.width obj).length := by
    omega
  have header := fileHeader_eq obj.machine.width inRange
  rw [fileSections_getD_tail] at header
  simp only [tailSections, List.getD_cons_succ, List.getD_cons_zero] at header
  obtain ⟨rest, table⟩ := drop_section inRange
  rw [fileSections_getD_tail] at table
  simp only [tailSections, List.getD_cons_succ, List.getD_cons_zero] at table
  exact readSymbolTable_eq wellFormed
    (by simpa only [symtab, header, List.getD_cons_succ, tailSections, List.getD_cons_zero] using
      contents_tail obj (t := 2) (by decide))
    table (by dsimp only [symtab]; rw [header])
    (Nat.lt_of_le_of_lt (by simpa [symbolNames, tailSections] using tail_body_le obj (t := 2) (by decide))
      wellFormed.file)

/-- The relocations of an object that patch section `sectionIdx`, as the reader gives them back,
with their symbols renumbered in the order of the symbol table. -/
@[expose] public def relocsOf (obj : Object) (sectionIdx : Nat) : List Reloc :=
  (obj.relocs.filter fun reloc => reloc.sectionIdx = sectionIdx).map fun reloc =>
    { reloc with symbol := (symbolOrder obj).idxOf reloc.symbol }

/-- Reading the relocation sections of an ELF relocatable file from its `.rela.*` headers
and slices. -/
public theorem readRelocs_eq {obj : Object} (wellFormed : WellFormed obj)
    {file : List UInt8} {headers : List SectionHeader}
    (hSlice :
      ∀ (j : Nat) (_below : j < (withRelocs obj).length),
        let rela := headers.getD (obj.sections.length + j) default
        let secIdx := ((withRelocs obj).getD j default).1
        let secRelocs := obj.relocs.filter fun reloc => reloc.sectionIdx = secIdx
        rela.info = secIdx + 1 ∧
          rela.size = (secRelocs.map (relocBytes obj.machine.width obj)).flatten.length ∧
          ∃ rest,
            file.drop rela.offset =
              (secRelocs.map (relocBytes obj.machine.width obj)).flatten ++ rest) :
    List.mapM
        (fun rela => do
          let sectionIdx ← objectIndex ((List.range obj.sections.length).map (· + 1)) rela.info
          (List.range (rela.size / relaEntrySize obj.machine.width)).mapM fun i =>
              readReloc obj.machine.width obj.machine file
                ((List.range obj.symbols.length).map (· + 1)) sectionIdx
                (rela.offset + i * relaEntrySize obj.machine.width))
        ((List.range (withRelocs obj).length).map fun j =>
          headers.getD (obj.sections.length + j) default) =
      .ok
        ((List.range (withRelocs obj).length).map fun j =>
          relocsOf obj ((withRelocs obj).getD j default).1) := by
  rw [List.mapM_map]; apply mapM_ok_of_mem
  simp only [List.mem_range, Function.comp]; intro j below
  obtain ⟨hInfo, hSize, rest, table⟩ := hSlice j below
  have relaSizePos : 0 < relaEntrySize obj.machine.width := by cases obj.machine.width <;> decide
  rw [hInfo, objectIndex_succ (withRelocs_getD_lt below), hSize,
    length_flatten_records _ (relocBytes_length obj.machine.width obj),
    Nat.mul_div_cancel _ relaSizePos]
  simp only [bind, Except.bind]
  let secRelocs :=
    obj.relocs.filter fun reloc => reloc.sectionIdx = ((withRelocs obj).getD j default).1
  rw [mapM_ok_of_mem (g := fun i =>
      { secRelocs.getD i default with
        symbol := (symbolOrder obj).idxOf (secRelocs.getD i default).symbol })]
  · simp only [Except.ok.injEq, relocsOf, secRelocs]
    (conv => rhs; rw [← map_range_getD (List.filter _ obj.relocs)])
    simp only [List.map_map]; rfl
  · simp only [List.mem_range]; intro i inside
    rw [readReloc_drop, ← List.drop_drop, table,
      drop_flatten_records _ (relocBytes_length obj.machine.width obj) _ _ (by simpa using inside)]
    have chosen :=
      List.mem_filter.mp (List.getElem_mem (l := secRelocs) (by simpa [secRelocs] using inside))
    rw [readReloc_bytes
        ⟨wellFormed.relocs _ chosen.1, symbols_lt wellFormed, by simpa using chosen.2,
          wellFormed.relocKinds _ chosen.1, rfl⟩]
    simp only [List.getD_eq_getElem?_getD] at inside
    simp [secRelocs, List.getD_eq_getElem?_getD, inside]

/-- Each relocation section reads back as the relocations of its section. -/
public theorem relocs_read {obj : Object} (wellFormed : WellFormed obj) :
    List.mapM
        (fun rela => do
          let sectionIdx ← objectIndex ((List.range obj.sections.length).map (· + 1)) rela.info
          (List.range (rela.size / relaEntrySize obj.machine.width)).mapM fun i =>
              readReloc obj.machine.width obj.machine (relocatableBytes obj)
                ((List.range obj.symbols.length).map (· + 1)) sectionIdx
                (rela.offset + i * relaEntrySize obj.machine.width))
        ((List.range (withRelocs obj).length).map fun j =>
          (fileHeaders obj.machine.width obj).getD (obj.sections.length + j) default) =
      .ok
        ((List.range (withRelocs obj).length).map fun j =>
          relocsOf obj ((withRelocs obj).getD j default).1) := by
  have total := placedFile_length obj.machine.width obj
  refine readRelocs_eq wellFormed fun j below => ?_
  have inRange : obj.sections.length + j < (placedFile obj.machine.width obj).length := by omega
  have entry :
    (fileSections obj.machine.width obj).getD (obj.sections.length + j) default =
      relaEntry obj.machine.width obj ((withRelocs obj).getD j default) := by
    rw [fileSections_getD]
    simp [show ¬obj.sections.length + j < obj.sections.length by omega,
      show obj.sections.length + j < obj.sections.length + (withRelocs obj).length by omega]
  have header := fileHeader_eq obj.machine.width inRange; obtain ⟨rest, table⟩ := drop_section inRange
  rw [entry] at header table; simp only [relaEntry] at header table
  exact ⟨by rw [header], by rw [header], rest, by simpa [header] using table⟩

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
      rhs
      rw [← List.map_fst_zip (l₁ := List.range obj.sections.length) (l₂ := obj.sections) (by simp)]
    rw [List.filter_map]; rfl
  have dropped :
    ∀ (indices : List Nat),
      (indices.filter (fun idx => obj.relocs.any fun reloc => reloc.sectionIdx = idx)).flatMap
          (relocsOf obj) =
        indices.flatMap (relocsOf obj) := by
    intro indices
    induction indices with
    | nil => rfl
    | cons idx rest ih =>
      by_cases some : obj.relocs.any fun reloc => reloc.sectionIdx = idx <;>
        simp_all [relocsOf, List.filter_eq_nil_iff]
  have regroup :
    (List.range (withRelocs obj).length).map
        (fun j => relocsOf obj ((withRelocs obj).getD j default).1) =
      ((withRelocs obj).map Prod.fst).map (relocsOf obj) := by
    conv => rhs; rw [← map_range_getD (withRelocs obj)]
    simp only [List.map_map]; rfl
  rw [regroup, indices, ← List.flatMap_def, dropped]

/-- Reading an ELF relocatable file with `readRelocatableOf` produces `normalize obj` whenever its
header, section table, loaded sections, symbol table, and relocation sections match `obj`. -/
public theorem readRelocatableOf_eq_normalize {obj : Object} {file : List UInt8}
    {headers : List SectionHeader} {names : StringTable} {headersOffset : Nat}
    (hMagic : file.take 8 = (ident obj.machine.width).take 8)
    (hFileType : readLe file 16 2 = 1)
    (hMachine : readLe file 18 2 = obj.machine.number)
    (hShoff : readLe file (shoffOffset obj.machine.width) (wordBytes obj.machine.width) = headersOffset)
    (hShnum : readLe file (shnumOffset obj.machine.width) 2 = headers.length + 1)
    (hShstrndx : readLe file (shstrndxOffset obj.machine.width) 2 = headers.length)
    (hHeaders :
      (List.range (headers.length + 1)).map
          (fun i => readSectionHeader obj.machine.width file (headersOffset + i * sectionHeaderSize obj.machine.width)) =
        default :: headers)
    (hNames : contents file ((default :: headers).getD headers.length default) = names.bytes)
    (hLoaded :
      (List.range (headers.length + 1)).filter
          (fun i => isLoaded ((default :: headers).getD i default)) =
        (List.range obj.sections.length).map (· + 1))
    (hSections :
      ∀ {k : Nat} (own : k < obj.sections.length),
        (do
            let header := headers.getD k default
            let name ← readName names.bytes header.name
            pure
                { name := name, kind := sectionKind header, align := header.align,
                  bytes := if header.type = shtNobits then zeros header.size else contents file header } :
            Except String Section) =
          .ok { obj.sections[k] with align := max obj.sections[k].align 1 })
    (hSymtab :
      (default :: headers).find? (fun header => header.type = shtSymtab) =
        some (headers.getD (obj.sections.length + (withRelocs obj).length + 1) default))
    (hRela :
      (default :: headers).filter
          (fun header =>
            decide (header.type = shtRela) &&
              ((List.range obj.sections.length).map (· + 1)).contains header.info) =
        (List.range (withRelocs obj).length).map fun j => headers.getD (obj.sections.length + j) default)
    (hSyms :
      let symtab := headers.getD (obj.sections.length + (withRelocs obj).length + 1) default
      List.filterMapM
          (fun i => do
            let sym ←
              readSymbol obj.machine.width file
                  (contents file ((default :: headers).getD symtab.link default))
                  ((List.range obj.sections.length).map (· + 1))
                  (symtab.offset + i * symEntrySize obj.machine.width)
            pure (sym.map ((i, ·))))
          ((List.range (symtab.size / symEntrySize obj.machine.width)).drop 1) =
        .ok
          (((List.range obj.symbols.length).map (· + 1)).map fun i =>
            (i,
              { (orderedSymbols obj).getD (i - 1) default with
                global := elfGlobal ((orderedSymbols obj).getD (i - 1) default) })))
    (hRelocs :
      List.mapM
          (fun rela => do
            let sectionIdx ← objectIndex ((List.range obj.sections.length).map (· + 1)) rela.info
            (List.range (rela.size / relaEntrySize obj.machine.width)).mapM fun i =>
                readReloc obj.machine.width obj.machine file
                  ((List.range obj.symbols.length).map (· + 1)) sectionIdx
                  (rela.offset + i * relaEntrySize obj.machine.width))
          ((List.range (withRelocs obj).length).map fun j =>
            headers.getD (obj.sections.length + j) default) =
        .ok
          ((List.range (withRelocs obj).length).map fun j =>
            relocsOf obj ((withRelocs obj).getD j default).1)) :
    readRelocatableOf obj.machine.width file = .ok (normalize obj) := by
  have hIdent : checkElfIdent obj.machine.width file = .ok () := by
    cases hw : obj.machine.width <;> simp [checkElfIdent, hMagic, hw] <;> rfl
  have hBind :
      ∀ {α : Type} (k : Except String α),
        (Bind.bind (Except.ok () : Except String Unit) (fun _ => k)) = k := fun _ => rfl
  simp only [readRelocatableOf, hIdent, hBind, hFileType, hMachine, Machine.ofNumber_number,
    hShoff, hShnum, hShstrndx, hHeaders, hNames, hLoaded, ne_eq, not_true_eq_false, ite_false]
  rw [mapM_ok_of_mem (g := fun i =>
      { obj.sections.getD (i - 1) default with
        align := max (obj.sections.getD (i - 1) default).align 1 })
      (by
        simp only [List.mem_map, List.mem_range]; rintro _ ⟨k, own, rfl⟩
        simp only [Nat.add_sub_cancel, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem own,
          Option.getD_some]
        exact hSections own)]
  rw [hSymtab, hRela]
  dsimp only; rw [hSyms]
  simp only [bind, Except.bind, List.map_map, Function.comp_def] at hRelocs ⊢
  simp only [hRelocs, relocsOf_withRelocs, pure, Except.pure, Except.ok.injEq, normalize,
    Nat.add_sub_cancel, Object.mk.injEq]
  refine ⟨?_, ?_, rfl, trivial⟩
  · (conv => rhs; rw [← map_range_getD obj.sections])
    simp only [List.map_map]; rfl
  · have ordered : (orderedSymbols obj).length = obj.symbols.length := by
      simp [orderedSymbols, symbolOrder_length]
    calc
      _ = (orderedSymbols obj).map (fun sym => { sym with global := elfGlobal sym }) := by
        (conv => rhs; rw [← map_range_getD (orderedSymbols obj)])
        rw [ordered]; simp only [List.map_map]; rfl
      _ = _ := by simp only [orderedSymbols, List.map_map]; rfl

/-- Reading the relocatable file the writer gives for a well-formed object with `readRelocatableOf`
gives the object in the form the writer stores it. -/
public theorem readRelocatableOf_relocatableBytes {obj : Object} (wellFormed : WellFormed obj) :
    readRelocatableOf obj.machine.width (relocatableBytes obj) = .ok (normalize obj) := by
  have total := placedFile_length obj.machine.width obj
  have relocs := withRelocs_length_le obj
  have count := wellFormed.count
  have hFile := wellFormed.file
  have hShoffFits : headersOffset obj.machine.width obj < 256 ^ wordBytes obj.machine.width := by
    have h := congrArg List.length (relocatableBytes_drop_headers obj)
    simp only [headerTable, List.length_append, zeros, List.length_replicate,
      List.length_drop] at h
    have hSecPos : 0 < sectionHeaderSize obj.machine.width := by
      cases obj.machine.width <;> decide
    have hLt : headersOffset obj.machine.width obj < (relocatableBytes obj).length := by omega
    cases hw : obj.machine.width <;> simp only [wordBytes, hw] at hLt ⊢ <;> omega
  have hHeadersLen : (fileHeaders obj.machine.width obj).length = (placedFile obj.machine.width obj).length := by
    simp [fileHeaders]
  exact readRelocatableOf_eq_normalize
    (headersOffset := headersOffset obj.machine.width obj)
    (by rw [relocatableBytes, FileHeader.read_magic])
    (by rw [relocatableBytes, FileHeader.read_fileType _ _ _ (by simp [relocatableHeader])]; rfl)
    (by rw [relocatableBytes, FileHeader.read_machine]; rfl)
    (by rw [relocatableBytes, FileHeader.read_shoff _ _ _ hShoffFits]; rfl)
    (by rw [relocatableBytes, FileHeader.read_shnum _ _ _ (by simp only [relocatableHeader]; omega), hHeadersLen]; rfl)
    (by rw [relocatableBytes, FileHeader.read_shstrndx _ _ _ (by simp only [relocatableHeader]; omega), hHeadersLen]; rfl)
    (by rw [hHeadersLen]; exact sectionHeaders_relocatableBytes (fun k inRange => fileHeaders_fit wellFormed inRange))
    (by rw [hHeadersLen, total, List.getD_cons_succ, contents_tail obj (t := 3) (by decide)]; rfl)
    (hHeadersLen ▸ loaded_relocatableBytes obj)
    (section_read wellFormed) (find_symtab _ _) (filter_rela _ _) (symbols_read wellFormed) (relocs_read wellFormed)

/-- **Reading the ELF relocatable file the writer gives for a well-formed object gives the object
in the form the writer stores it**: local symbols first, imports global, relocations grouped by
section and renumbered with the symbols, and every alignment at least one. -/
public theorem readRelocatable_relocatableBytes {obj : Object} (wellFormed : WellFormed obj) :
    readRelocatable (relocatableBytes obj) = .ok (normalize obj) := by
  have hMagic : (relocatableBytes obj).take 8 = (ident obj.machine.width).take 8 := by
    rw [relocatableBytes, FileHeader.read_magic]
  cases h : obj.machine.width
  · rw [readRelocatable, hMagic, h]; simp [← h, readRelocatableOf_relocatableBytes wellFormed]
  · have hEq : (ident .w64).take 8 = (ident .w32).take 8 ↔ False := by decide
    rw [readRelocatable, hMagic, h]; simp only [hEq, ite_false]
    exact h ▸ readRelocatableOf_relocatableBytes wellFormed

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

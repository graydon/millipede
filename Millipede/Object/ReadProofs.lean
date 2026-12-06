module

public import Millipede.Object.Read
public import Millipede.Object.LoaderProofs

/-!
# Proofs about the reader

The headline is `readRelocatable_relocatableBytes`: reading the ELF relocatable file the writer
gives for a well-formed object gives the object in the form the writer stores it, `normalize`.

The proof follows the reader through the file. The file header's fields read back with the lemmas
on `FileHeader.bytes`, and `sectionHeaders_relocatableBytes` reads back the section header table,
whose fields fit by `fileHeaders_fit`. `placedBodies_split` finds each section's contents at the
offset its header names, and `StringTable.build_holds` finds each name in its string table, which
`readName_of_drop` reads back. The sections that are loaded are the object's own, by
`loaded_relocatableBytes`, and each reads back by `section_read`. `find_symtab` and `filter_rela`
find the symbol table and the relocation sections, and `symbols_read` and `relocs_read` read
their entries back with `readSymbol_bytes` and `readReloc_bytes`.
-/

@[expose] public section

namespace Millipede.Reader

open Millipede.Obj Millipede.Elf Millipede.Loader

/-- Core's `ByteArray.toList` is the list of the array's bytes. -/
theorem byteArray_toList (bytes : ByteArray) : bytes.toList = bytes.data.toList := by
  have loop : ∀ i r, ByteArray.toList.loop bytes i r = r.reverse ++ bytes.data.toList.drop i := by
    intro i r
    fun_induction ByteArray.toList.loop bytes i r with
    | case1 i r inside ih =>
      have inData : i < bytes.data.toList.length := by rw [Array.length_toList]; exact inside
      rw [ih, List.drop_eq_getElem_cons (l := bytes.data.toList) inData]
      simp [ByteArray.get!, inside]
    | case2 i r outside =>
      have past : bytes.data.toList.length ≤ i := by
        rw [Array.length_toList]; exact Nat.le_of_not_lt outside
      simp [List.drop_eq_nil_of_le past]
  simp [ByteArray.toList, loop]

/-- The UTF-8 bytes of a string decode back to it. -/
theorem fromUTF8_toUTF8 (name : String) :
    String.fromUTF8? ⟨name.toUTF8.toList.toArray⟩ = some name := by
  simp [String.fromUTF8?, byteArray_toList]
  exact ⟨name.isValidUTF8, rfl⟩

/-- A name stored with its ending zero at an offset of a table reads back, when it holds no zero
byte. -/
theorem readName_of_drop {table : List UInt8} {offset : Nat} {name : String}
    (found : ∃ rest, table.drop offset = cString name ++ rest) (noZero : 0 ∉ name.toUTF8.toList) :
    readName table offset = .ok name := by
  obtain ⟨rest, found⟩ := found
  have before : (cString name ++ rest).takeWhile (· ≠ 0) = name.toUTF8.toList := by
    rw [cString, List.append_assoc, List.takeWhile_append_of_pos]
    · simp
    · intro byte mem; simp only [ne_eq, decide_eq_true_eq]; rintro rfl; exact noZero mem
  simp only [readName, found]
  rw [before, fromUTF8_toUTF8]; rfl

/-! ## String tables -/

/-- Every name of a table holds its bytes followed by a zero at its offset. -/
def _root_.Millipede.Elf.StringTable.Holds (table : StringTable) (names : List String) : Prop :=
  table.offsets.length = names.length ∧ ∀ i (inRange : i < names.length),
    ∃ rest, table.bytes.drop (table.offset i) = cString names[i] ++ rest

/-- Adding names to a table that holds names keeps them and holds the new ones too. -/
theorem _root_.Millipede.Elf.StringTable.holds_foldl (names : List String) {table : StringTable}
    {done : List String}
    (holds : table.Holds done) :
    (names.foldl (fun (table : StringTable) (name : String) =>
        { bytes := table.bytes ++ cString name, offsets := table.offsets ++ [table.bytes.length] })
      table).Holds (done ++ names) := by
  induction names generalizing table done with
  | nil => simpa using holds
  | cons name names ih =>
    rw [List.foldl_cons, show done ++ name :: names = (done ++ [name]) ++ names by simp]
    apply ih
    refine ⟨by simp [holds.1], fun i inRange => ?_⟩
    simp only [StringTable.offset, List.length_append, List.length_cons, List.length_nil]
      at inRange ⊢
    by_cases old : i < done.length
    · obtain ⟨rest, found⟩ := holds.2 i old
      have inside : table.offset i < table.bytes.length := by
        have := congrArg List.length found; simp [cString] at this; omega
      refine ⟨rest ++ cString name, ?_⟩
      simp only [StringTable.offset, List.getD_eq_getElem?_getD] at found inside ⊢
      rw [List.getElem?_append_left (by rw [holds.1]; exact old),
        List.drop_append_of_le_length (Nat.le_of_lt inside), found, List.getElem_append_left old]
      simp
    · have last : i = done.length := by omega
      subst last
      refine ⟨[], ?_⟩
      simp [List.getD_eq_getElem?_getD, holds.1]

/-- A string table holds the names it is built from. -/
theorem _root_.Millipede.Elf.StringTable.build_holds (names : List String) :
    (StringTable.build names).Holds names :=
  StringTable.holds_foldl names (done := []) ⟨rfl, fun _ inRange => by simp at inRange⟩

/-! ## Where the writer puts the sections -/

/-- The section names' table of an object's file. -/
def sectionNames (obj : Object) : StringTable :=
  StringTable.build ((relocatableSections obj).map SectionEntry.name ++ [".shstrtab"])

/-- The sections of an object's file after the null section, the section names' table last. -/
def fileSections (obj : Object) : List SectionEntry :=
  relocatableSections obj ++
    [{ name := ".shstrtab", type := shtStrtab, flags := 0, align := 1,
       body := (sectionNames obj).bytes, size := (sectionNames obj).bytes.length }]

/-- The sections of an object's file as the writer places them. -/
def placedFile (obj : Object) : List PlacedSection :=
  placeSections fileHeaderSize (fileSections obj)

/-- The file offset of an object's section header table. -/
def headersOffset (obj : Object) : Nat :=
  alignUp (placedEnd fileHeaderSize (placedFile obj)) 8

/-- The section header table of an object's file. -/
def headerTable (obj : Object) : List UInt8 :=
  zeros sectionHeaderSize ++ ((List.range (placedFile obj).length).zip (placedFile obj) |>.map
    fun entry => sectionHeaderBytes ((sectionNames obj).offset entry.1) entry.2).flatten

/-- The file header the writer gives an object. -/
def relocatableHeader (obj : Object) : FileHeader :=
  { fileType := 1, machine := obj.machine, entry := 0, phoff := 0, phnum := 0,
    shoff := headersOffset obj,
    shnum := (placedFile obj).length + 1, shstrndx := (placedFile obj).length }

/-- A relocatable file is its file header, its sections' contents and its section headers. -/
theorem relocatableBytes_eq (obj : Object) :
    relocatableBytes obj = (relocatableHeader obj).bytes ++
      (placedBodies fileHeaderSize (placedFile obj) ++
        zeros (headersOffset obj - placedEnd fileHeaderSize (placedFile obj)) ++
        headerTable obj) := by
  simp only [relocatableBytes, List.append_assoc]; rfl

/-- Placing sections keeps them in order. -/
theorem placeSections_entries (pos : Nat) (entries : List SectionEntry) :
    (placeSections pos entries).map PlacedSection.entry = entries := by
  induction entries generalizing pos <;> simp_all [placeSections]

/-- The contents of placed sections end where the last section ends. -/
theorem placedBodies_length (pos : Nat) (entries : List SectionEntry) :
    pos + (placedBodies pos (placeSections pos entries)).length =
      placedEnd pos (placeSections pos entries) := by
  induction entries generalizing pos with
  | nil => simp [placeSections, placedBodies, placedEnd]
  | cons entry rest ih =>
    have := Linker.le_alignUp pos entry.align
    have := ih (alignUp pos entry.align + entry.body.length)
    simp [placeSections, placedBodies, placedEnd, zeros] at this ⊢
    omega

/-- The contents of each placed section lie in the sections' part of the file at its offset. -/
theorem placedBodies_split {pos : Nat} {entries : List SectionEntry} {placed : PlacedSection}
    (mem : placed ∈ placeSections pos entries) :
    ∃ before tail : List UInt8,
      placedBodies pos (placeSections pos entries) = before ++ placed.entry.body ++ tail ∧
        pos + before.length = placed.offset := by
  induction entries generalizing pos with
  | nil => simp [placeSections] at mem
  | cons entry rest ih =>
    have above := Linker.le_alignUp pos entry.align
    simp only [placeSections, List.mem_cons] at mem
    rcases mem with rfl | mem
    · exact ⟨zeros (alignUp pos entry.align - pos),
        placedBodies (alignUp pos entry.align + entry.body.length)
          (placeSections (alignUp pos entry.align + entry.body.length) rest),
        by simp only [placeSections, placedBodies], by simp [zeros]; omega⟩
    · obtain ⟨before, tail, split, length⟩ := ih mem
      refine ⟨zeros (alignUp pos entry.align - pos) ++ entry.body ++ before, tail,
        by simp only [placeSections, placedBodies, split, List.append_assoc], ?_⟩
      simp [zeros]; omega

/-- The contents of each placed section lie in an object's file at the section's offset. -/
theorem relocatableBytes_section {obj : Object} {placed : PlacedSection}
    (mem : placed ∈ placedFile obj) :
    ∃ before tail : List UInt8,
      relocatableBytes obj = before ++ placed.entry.body ++ tail ∧
        before.length = placed.offset := by
  obtain ⟨before, tail, split, length⟩ := placedBodies_split mem
  refine ⟨(relocatableHeader obj).bytes ++ before, tail ++ (zeros (headersOffset obj -
    placedEnd fileHeaderSize (placedFile obj)) ++ headerTable obj), ?_, ?_⟩
  · rw [relocatableBytes_eq, placedFile, split]; simp
  · simp [FileHeader.bytes_length]; omega

/-- An object's section header table starts at the offset its file header names. -/
theorem relocatableBytes_drop_headers (obj : Object) :
    (relocatableBytes obj).drop (headersOffset obj) = headerTable obj := by
  have ends := placedBodies_length fileHeaderSize (fileSections obj)
  have aligned := Linker.le_alignUp (placedEnd fileHeaderSize (placedFile obj)) 8
  rw [relocatableBytes_eq, ← List.append_assoc, ← List.append_assoc]
  apply List.drop_left'
  simp [FileHeader.bytes_length, zeros, placedFile] at ends aligned ⊢
  simp [headersOffset, placedFile]
  omega

/-! ## Section headers -/

-- The proofs index the sections of a file with `getD`, which needs a default section.
deriving instance Inhabited for SectionEntry, PlacedSection

/-- The section header the writer gives a placed section whose name is at `nameOffset`, as the
reader reads it. -/
def _root_.Millipede.Elf.PlacedSection.header (nameOffset : Nat) (placed : PlacedSection) :
    SectionHeader :=
  { name := nameOffset, type := placed.entry.type, flags := placed.entry.flags,
    offset := placed.offset, size := placed.entry.size, link := placed.entry.link,
    info := placed.entry.info, align := max placed.entry.align 1 }

/-- Every field of a section header fits in the writer's field for it. This is proof-only
evidence. -/
def SectionHeader.Fits (header : SectionHeader) : Prop :=
  header.name < 2 ^ 32 ∧ header.type < 2 ^ 32 ∧ header.flags < 2 ^ 64 ∧
    header.offset < 2 ^ 64 ∧ header.size < 2 ^ 64 ∧ header.link < 2 ^ 32 ∧
    header.info < 2 ^ 32 ∧ header.align < 2 ^ 64

/-- The section header of a placed section reads back, when its fields fit. -/
theorem readSectionHeader_bytes (nameOffset : Nat) (placed : PlacedSection) (rest : List UInt8)
    (fits : (placed.header nameOffset).Fits) :
    readSectionHeader (sectionHeaderBytes nameOffset placed ++ rest) 0 =
      placed.header nameOffset := by
  simp only [SectionHeader.Fits, PlacedSection.header] at fits
  simp_all [readSectionHeader, readLe_eq, sectionHeaderBytes, drop_le_append, take_le_append,
    Linker.leValue_le, PlacedSection.header]

/-- The null section header reads back as all zeros. -/
theorem readSectionHeader_null (rest : List UInt8) :
    readSectionHeader (zeros sectionHeaderSize ++ rest) 0 = default := by
  simp [readSectionHeader, readLe_eq, zeros, sectionHeaderSize, Core.Layout.bytesToNat]
  rfl

/-- A section header reads the same from the bytes after its offset. -/
theorem readSectionHeader_drop (file : List UInt8) (offset : Nat) :
    readSectionHeader file offset = readSectionHeader (file.drop offset) 0 := by
  simp [readSectionHeader, readLe_eq, List.drop_drop]

/-- A section header takes `sectionHeaderSize` bytes. -/
theorem sectionHeaderBytes_length (nameOffset : Nat) (placed : PlacedSection) :
    (sectionHeaderBytes nameOffset placed).length = sectionHeaderSize := by
  simp [sectionHeaderBytes, Linker.length_le, sectionHeaderSize]

/-- The section headers of an object's file read back as the null header followed by the
header of each placed section, when every header fits. -/
theorem sectionHeaders_relocatableBytes {obj : Object}
    (fits : ∀ k (inRange : k < (placedFile obj).length),
      ((placedFile obj)[k].header ((sectionNames obj).offset k)).Fits) :
    (List.range ((placedFile obj).length + 1)).map (fun i =>
        readSectionHeader (relocatableBytes obj) (headersOffset obj + i * sectionHeaderSize)) =
      default :: (List.range (placedFile obj).length).map (fun k =>
        ((placedFile obj).getD k default).header ((sectionNames obj).offset k)) := by
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  rw [List.cons.injEq]; refine ⟨?_, ?_⟩
  · -- the null header comes first
    rw [readSectionHeader_drop, Nat.zero_mul, Nat.add_zero, relocatableBytes_drop_headers,
      headerTable, readSectionHeader_null]
  · -- the `k`-th placed section's header follows `k` others after the null header
    apply List.ext_getElem (by simp)
    intro k inRange _
    simp only [List.getElem_map, List.getElem_range, Function.comp] at inRange ⊢
    simp only [List.length_map, List.length_range] at inRange
    have items : k < ((List.range (placedFile obj).length).zip (placedFile obj)).length := by
      simpa using inRange
    rw [readSectionHeader_drop, Nat.succ_mul, Nat.add_comm (k * _), ← Nat.add_assoc,
      ← List.drop_drop, ← List.drop_drop, relocatableBytes_drop_headers, headerTable,
      List.drop_left' (by simp [zeros]), ← List.append_nil (List.flatten _),
      drop_flatten_records (fun entry : Nat × PlacedSection =>
          sectionHeaderBytes ((sectionNames obj).offset entry.1) entry.2)
        (fun entry => sectionHeaderBytes_length _ _) _ [] items]
    simp only [List.getElem_zip, List.getElem_range]
    rw [readSectionHeader_bytes _ _ _ (fits k inRange)]
    simp [List.getD_eq_getElem?_getD, inRange]

/-! ## The sections of a relocatable file -/

/-- The sections of an object that have relocations, with their indices. -/
def withRelocs (obj : Object) : List (Nat × Section) :=
  ((List.range obj.sections.length).zip obj.sections).filter fun entry =>
    obj.relocs.any fun reloc => reloc.sectionIdx = entry.1

/-- The `.rela` section the writer gives a section of an object with relocations. -/
def relaEntry (obj : Object) (entry : Nat × Section) : SectionEntry :=
  let body : List UInt8 :=
    ((obj.relocs.filter fun reloc => reloc.sectionIdx = entry.1).map (relocBytes obj)).flatten
  { name := ".rela" ++ entry.2.name, type := shtRela, flags := 0x40,
    link := obj.sections.length + (withRelocs obj).length + 2, info := entry.1 + 1, align := 8,
    entsize := entrySize, body := body, size := body.length }

/-- The symbols of an object in the order of its symbol table. -/
def orderedSymbols (obj : Object) : List Symbol :=
  (symbolOrder obj).map fun index => obj.symbols.getD index default

/-- The string table of an object's symbol names. -/
def symbolNames (obj : Object) : StringTable :=
  StringTable.build ((orderedSymbols obj).map Symbol.name)

/-- The symbol table of an object's file. -/
def symbolTable (obj : Object) : List UInt8 :=
  zeros entrySize ++ ((List.range (orderedSymbols obj).length).zip (orderedSymbols obj) |>.map
    fun entry => symbolBytes obj ((symbolNames obj).offset entry.1) entry.2).flatten

/-- The sections of an object's file that follow its relocation sections. -/
def tailSections (obj : Object) : List SectionEntry :=
  [{ name := ".note.GNU-stack", type := shtProgbits, flags := 0, align := 1, body := [],
     size := 0 },
   { name := ".symtab", type := shtSymtab, flags := 0,
     link := obj.sections.length + (withRelocs obj).length + 3,
     info := 1 + localCount obj, align := 8, entsize := entrySize, body := symbolTable obj,
     size := (symbolTable obj).length },
   { name := ".strtab", type := shtStrtab, flags := 0, align := 1,
     body := (symbolNames obj).bytes, size := (symbolNames obj).bytes.length },
   { name := ".shstrtab", type := shtStrtab, flags := 0, align := 1,
     body := (sectionNames obj).bytes, size := (sectionNames obj).bytes.length }]

/-- An object's file holds its own sections, then its relocation sections, then the rest. -/
theorem fileSections_eq (obj : Object) :
    fileSections obj = obj.sections.map objectSection ++
      ((withRelocs obj).map (relaEntry obj) ++ tailSections obj) := by
  simp only [fileSections, relocatableSections, List.append_assoc]; rfl

/-! ## Indices -/

/-- The indices below `n` that satisfy a predicate true exactly from `m` to `m + r` are those. -/
theorem filter_range_interval {p : Nat → Bool} {m r n : Nat} (within : m + r ≤ n)
    (exactly : ∀ k < n, p k = decide (m ≤ k ∧ k < m + r)) :
    (List.range n).filter p = (List.range r).map (m + ·) := by
  rw [show n = m + (r + (n - m - r)) by omega, List.range_add, List.range_add]
  simp only [List.filter_append, List.map_append, List.map_map]
  rw [List.filter_eq_nil_iff.mpr, List.filter_eq_self.mpr, List.filter_eq_nil_iff.mpr]
  · simp
  all_goals
    simp only [List.mem_map, List.mem_range, Function.comp]
    intro k mem
  all_goals first
    | (rw [exactly _ (by omega)]; simp; omega)
    | (obtain ⟨j, below, rfl⟩ := mem; rw [exactly _ (by omega)]; simp; try omega)

/-- The first index below `n` that satisfies a predicate is `j` when `j` satisfies it and no
smaller index does. -/
theorem find?_range {p : Nat → Bool} {j n : Nat} (inRange : j < n) (found : p j)
    (first : ∀ k < j, p k = false) : (List.range n).find? p = some j := by
  rw [show n = j + (1 + (n - j - 1)) by omega, List.range_add, List.range_add]
  simp only [List.find?_append, List.find?_map]
  rw [List.find?_eq_none.mpr (fun k mem => by simp [first k (List.mem_range.mp mem)])]
  simp [Function.comp, found]

/-- Mapping a list without error gives the image of each element, when each succeeds. -/
theorem mapM_ok_of_mem {α β ε : Type} {f : α → Except ε β} {g : α → β} {items : List α}
    (each : ∀ item ∈ items, f item = .ok (g item)) : items.mapM f = .ok (items.map g) := by
  induction items with
  | nil => rfl
  | cons item items ih =>
    simp [List.mapM_cons, each item List.mem_cons_self,
      ih (fun other mem => each other (List.mem_cons_of_mem _ mem)), pure, Except.pure,
      bind, Except.bind]

/-- Filtering and mapping a list without error keeps the image of each element, when each
succeeds and is kept. -/
theorem filterMapM_ok_of_mem {α β ε : Type} {f : α → Except ε (Option β)} {g : α → β}
    {items : List α} (each : ∀ item ∈ items, f item = .ok (some (g item))) :
    items.filterMapM f = .ok (items.map g) := by
  induction items with
  | nil => rfl
  | cons item items ih =>
    simp [List.filterMapM_cons, each item List.mem_cons_self,
      ih (fun other mem => each other (List.mem_cons_of_mem _ mem)), pure, Except.pure,
      bind, Except.bind]

/-- A section with relocations is one of the object's sections, at its index. -/
theorem withRelocs_mem {obj : Object} {entry : Nat × Section} (mem : entry ∈ withRelocs obj) :
    entry.1 < obj.sections.length ∧ obj.sections[entry.1]? = some entry.2 := by
  obtain ⟨zipped, -⟩ := List.mem_filter.mp mem
  obtain ⟨i, inRange, found⟩ := List.mem_iff_getElem.mp zipped
  subst found; simp at inRange ⊢; omega

/-- The relocation sections of an object number at most its sections. -/
theorem withRelocs_length_le (obj : Object) : (withRelocs obj).length ≤ obj.sections.length := by
  have := List.length_filter_le (fun entry : Nat × Section =>
    obj.relocs.any fun reloc => reloc.sectionIdx = entry.1)
    ((List.range obj.sections.length).zip obj.sections)
  simp_all [withRelocs]

/-- An object's file holds its sections, its relocation sections and four more. -/
theorem placedFile_length (obj : Object) :
    (placedFile obj).length = obj.sections.length + (withRelocs obj).length + 4 := by
  rw [placedFile, ← List.length_map (f := PlacedSection.entry), placeSections_entries,
    fileSections_eq]
  simp [tailSections]; omega

/-- The `k`-th placed section of an object's file holds the `k`-th section. -/
theorem placedFile_getElem_entry {obj : Object} {k : Nat} (inRange : k < (placedFile obj).length) :
    (placedFile obj)[k].entry = (fileSections obj)[k]'(by
      rw [← placeSections_entries fileHeaderSize (fileSections obj)]; simpa [placedFile]) := by
  have := placeSections_entries fileHeaderSize (fileSections obj)
  simp only [placedFile] at inRange ⊢
  conv => rhs; arg 1; rw [← this]
  simp

/-- The `k`-th section of an object's file: one of its own sections, a relocation section or
one of the four that follow them. -/
theorem fileSections_getD (obj : Object) (k : Nat) :
    (fileSections obj).getD k default =
      if k < obj.sections.length then objectSection (obj.sections.getD k default)
      else if k < obj.sections.length + (withRelocs obj).length then
        relaEntry obj ((withRelocs obj).getD (k - obj.sections.length) default)
      else (tailSections obj).getD (k - obj.sections.length - (withRelocs obj).length) default := by
  rw [fileSections_eq]
  simp only [List.getD_eq_getElem?_getD]
  split
  · rw [List.getElem?_append_left (by simpa)]; simp_all
  · rw [List.getElem?_append_right (by simp; omega)]
    split
    · rw [List.getElem?_append_left (by simp; omega)]
      simp [List.getElem?_eq_getElem (show k - obj.sections.length < (withRelocs obj).length by
        omega)]
    · rw [List.getElem?_append_right (by simp; omega)]; simp [Nat.sub_sub]

/-- The sections of an object's file after its relocation sections are the four the writer
always adds. -/
theorem fileSections_getD_tail (obj : Object) (t : Nat) :
    (fileSections obj).getD (obj.sections.length + (withRelocs obj).length + t) default =
      (tailSections obj).getD t default := by
  rw [fileSections_getD]
  split
  · omega
  split
  · omega
  congr 1; omega

/-- The section headers of an object's file after the null header. -/
def fileHeaders (obj : Object) : List SectionHeader :=
  (List.range (placedFile obj).length).map fun k =>
    ((placedFile obj).getD k default).header ((sectionNames obj).offset k)

/-- The `k`-th section header of an object's file holds the `k`-th section's type, flags,
link, information and alignment. -/
theorem fileHeaders_getD {obj : Object} {k : Nat} (inRange : k < (placedFile obj).length) :
    (fileHeaders obj).getD k default =
      ((placedFile obj).getD k default).header ((sectionNames obj).offset k) ∧
    ((placedFile obj).getD k default).entry = (fileSections obj).getD k default := by
  refine ⟨by simp [fileHeaders, List.getD_eq_getElem?_getD, inRange], ?_⟩
  have := congrArg (·[k]?) (placeSections_entries fileHeaderSize (fileSections obj))
  simp only [List.getElem?_map] at this
  simp only [List.getD_eq_getElem?_getD, placedFile, ← this]
  cases (placeSections fileHeaderSize (fileSections obj))[k]? <;> rfl

/-! ## Symbols -/

/-- The symbol table holds every symbol of an object once. -/
theorem symbolOrder_length (obj : Object) : (symbolOrder obj).length = obj.symbols.length := by
  have split := List.length_eq_countP_add_countP (fun entry : Nat × Symbol => elfGlobal entry.2)
    (l := (List.range obj.symbols.length).zip obj.symbols)
  simp [List.countP_eq_length_filter] at split
  simp [symbolOrder]
  omega

/-- Every symbol of an object has a place in the symbol table. -/
theorem mem_symbolOrder {obj : Object} {index : Nat} (below : index < obj.symbols.length) :
    index ∈ symbolOrder obj := by
  have pair : (index, obj.symbols[index]) ∈ (List.range obj.symbols.length).zip obj.symbols := by
    rw [List.mem_iff_getElem]; exact ⟨index, by simpa using below, by simp⟩
  simp only [symbolOrder, List.mem_append, List.mem_map, List.mem_filter]
  cases global : elfGlobal obj.symbols[index]
  · exact .inl ⟨_, ⟨pair, by simp [global]⟩, rfl⟩
  · exact .inr ⟨_, ⟨pair, by simp [global]⟩, rfl⟩

/-- The symbol table holds only the object's symbols. -/
theorem symbolOrder_lt {obj : Object} {index : Nat} (mem : index ∈ symbolOrder obj) :
    index < obj.symbols.length := by
  simp only [symbolOrder, List.mem_append, List.mem_map, List.mem_filter] at mem
  rcases mem with ⟨entry, ⟨zipped, -⟩, rfl⟩ | ⟨entry, ⟨zipped, -⟩, rfl⟩ <;>
    simpa using (List.of_mem_zip zipped).1

/-- A symbol takes `entrySize` bytes in the symbol table. -/
theorem symbolBytes_length (obj : Object) (nameOffset : Nat) (sym : Symbol) :
    (symbolBytes obj nameOffset sym).length = entrySize := by
  simp [symbolBytes, Linker.length_le, entrySize]

/-- The symbol table holds the null symbol and one entry per symbol. -/
theorem symbolTable_length (obj : Object) :
    (symbolTable obj).length = (obj.symbols.length + 1) * entrySize := by
  simp [symbolTable, zeros, orderedSymbols, symbolOrder_length,
    length_flatten_records (fun entry : Nat × Symbol =>
      symbolBytes obj ((symbolNames obj).offset entry.1) entry.2)
      (fun entry => symbolBytes_length _ _ _), Nat.succ_mul, Nat.add_comm]

/-! ## The fields fit -/

/-- Each name of a string table starts inside it. -/
theorem _root_.Millipede.Elf.StringTable.offset_lt {table : StringTable} {names : List String}
    (holds : table.Holds names) : ∀ k < names.length, table.offset k < table.bytes.length := by
  intro k inRange
  obtain ⟨rest, found⟩ := holds.2 k inRange
  have := congrArg List.length found
  simp [cString] at this; omega

/-- The section names' table holds the name of each section of an object's file. -/
theorem sectionNames_holds (obj : Object) :
    (sectionNames obj).Holds ((fileSections obj).map SectionEntry.name) := by
  have := StringTable.build_holds ((relocatableSections obj).map SectionEntry.name ++ [".shstrtab"])
  simpa [fileSections, sectionNames] using this

/-- The contents of each section of an object's file lie in the file. -/
theorem fileSections_body_le {obj : Object} {k : Nat} (inRange : k < (placedFile obj).length) :
    (placedFile obj)[k].offset + ((fileSections obj).getD k default).body.length ≤
      (relocatableBytes obj).length := by
  obtain ⟨before, tail, split, length⟩ := relocatableBytes_section (List.getElem_mem inRange)
  have := (fileHeaders_getD inRange).2
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inRange, Option.getD_some]
    at this
  rw [List.getD_eq_getElem?_getD, ← this, split]; simp; omega

/-- The symbols of a well-formed object number fewer than `2^32`, because the symbol table lies
in the file. -/
theorem symbols_lt {obj : Object} (wellFormed : WellFormed obj) :
    obj.symbols.length < 2 ^ 32 := by
  have := fileSections_body_le (obj := obj)
    (k := obj.sections.length + (withRelocs obj).length + 1) (by rw [placedFile_length]; omega)
  rw [fileSections_getD_tail] at this
  simp [tailSections, symbolTable_length, entrySize] at this
  have := wellFormed.file
  omega

/-- Every field of every section header of a well-formed object's file fits in its field. -/
theorem fileHeaders_fit {obj : Object} (wellFormed : WellFormed obj) {k : Nat}
    (inRange : k < (placedFile obj).length) :
    ((placedFile obj)[k].header ((sectionNames obj).offset k)).Fits := by
  have file := wellFormed.file
  have count := wellFormed.count
  have symbols := symbols_lt wellFormed
  have relocs := withRelocs_length_le obj
  have total := placedFile_length obj
  have locals := List.length_filter_le (fun sym => !elfGlobal sym) obj.symbols
  -- the section's contents and the section names' table lie in the file
  have inFile := fileSections_body_le inRange
  have namesInFile := fileSections_body_le (obj := obj)
    (k := obj.sections.length + (withRelocs obj).length + 3) (by omega)
  rw [fileSections_getD_tail] at namesInFile
  simp [tailSections] at namesInFile
  have nameIn := StringTable.offset_lt (sectionNames_holds obj) k
    (by rw [List.length_map, ← placeSections_entries fileHeaderSize (fileSections obj)]
        simpa [placedFile] using inRange)
  have entry := (fileHeaders_getD inRange).2
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inRange, Option.getD_some]
    at entry
  rw [← List.getD_eq_getElem?_getD] at entry
  simp only [SectionHeader.Fits, PlacedSection.header, entry]
  refine ⟨by omega, ?_⟩
  rw [fileSections_getD] at inFile ⊢
  split
  · -- one of the object's own sections
    rename_i own
    have eq : obj.sections.getD k default = obj.sections[k] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem own]; rfl
    obtain ⟨-, align, size, -⟩ := wellFormed.sections _ (List.getElem_mem own)
    simp only [objectSection, eq] at inFile ⊢
    split <;> cases kind : obj.sections[k].kind <;>
      simp_all [sectionFlags, shtNobits, shtProgbits] <;> omega
  · split
    · -- a relocation section
      rename_i own rela
      have := (withRelocs_mem (obj := obj) (entry := (withRelocs obj).getD (k -
        obj.sections.length) default) (by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
          exact List.getElem_mem _)).1
      simp_all [relaEntry, shtRela]; omega
    · -- one of the four that follow
      obtain ⟨t, rfl⟩ : ∃ t, k = obj.sections.length + (withRelocs obj).length + t :=
        ⟨k - obj.sections.length - (withRelocs obj).length, by omega⟩
      have small : t < 4 := by omega
      clear inFile
      have inFile := fileSections_body_le inRange
      rw [fileSections_getD_tail] at inFile
      have index : obj.sections.length + (withRelocs obj).length + t - obj.sections.length -
          (withRelocs obj).length = t := by omega
      rw [index]
      rcases t with _ | _ | _ | _ | t
      all_goals simp_all [tailSections, shtProgbits, shtSymtab, shtStrtab, localCount,
        symbolTable_length, entrySize] <;> omega

/-! ## The sections read back -/

/-- The contents the reader takes for a section of an object's file are the section's, when its
size is its contents' length. -/
theorem contents_fileHeaders {obj : Object} {k : Nat} (inRange : k < (placedFile obj).length)
    (sized : ((fileSections obj).getD k default).size =
      ((fileSections obj).getD k default).body.length) :
    contents (relocatableBytes obj) ((fileHeaders obj).getD k default) =
      ((fileSections obj).getD k default).body := by
  obtain ⟨before, tail, split, length⟩ := relocatableBytes_section (List.getElem_mem inRange)
  have ⟨header, entry⟩ := fileHeaders_getD inRange
  have placed : (placedFile obj).getD k default = (placedFile obj)[k] := by
    simp [List.getD_eq_getElem?_getD, inRange]
  rw [placed] at header entry
  rw [header, contents, PlacedSection.header]
  simp only
  rw [entry, sized, ← entry, split, ← length, List.append_assoc, List.drop_left, List.take_left]

/-- Only the object's own sections are loaded. -/
theorem isLoaded_fileHeaders {obj : Object} {k : Nat} (inRange : k < (placedFile obj).length) :
    isLoaded ((fileHeaders obj).getD k default) = decide (k < obj.sections.length) := by
  have total := placedFile_length obj
  rw [(fileHeaders_getD inRange).1]
  simp only [isLoaded, PlacedSection.header, (fileHeaders_getD inRange).2, fileSections_getD]
  split
  · simp only [objectSection]; split <;> cases (obj.sections.getD k default).kind <;>
      simp_all [sectionFlags, shtNobits, shtProgbits]
  · split
    · simp_all [relaEntry, shtRela, shtProgbits, shtNobits]
    · obtain ⟨t, rfl⟩ : ∃ t, k = obj.sections.length + (withRelocs obj).length + t :=
        ⟨k - obj.sections.length - (withRelocs obj).length, by omega⟩
      have index : obj.sections.length + (withRelocs obj).length + t - obj.sections.length -
          (withRelocs obj).length = t := by omega
      rw [index]
      rcases t with _ | _ | _ | _ | t
      all_goals simp_all [tailSections]; try omega

/-- The sections the reader loads are the object's own, one after the null section each. -/
theorem loaded_relocatableBytes (obj : Object) :
    (List.range ((placedFile obj).length + 1)).filter
        (fun i => isLoaded ((default :: fileHeaders obj).getD i default)) =
      (List.range obj.sections.length).map (· + 1) := by
  have total := placedFile_length obj
  rw [List.range_succ_eq_map, List.filter_cons, List.filter_map]
  have null : isLoaded default = false := by decide
  simp only [List.getD_cons_zero, null, Bool.false_eq_true, ite_false, List.getD_cons_succ,
    Function.comp_def]
  rw [filter_range_interval (m := 0) (r := obj.sections.length) (by omega)
    (fun k inRange => by rw [isLoaded_fileHeaders inRange]; simp)]
  simp [Nat.add_comm]

/-- Each of an object's own sections reads back with its name, kind, alignment at least one and
bytes. -/
theorem section_read {obj : Object} (wellFormed : WellFormed obj) {k : Nat}
    (own : k < obj.sections.length) :
    let header : SectionHeader := (fileHeaders obj).getD k default
    (do
      let name ← readName (sectionNames obj).bytes header.name
      pure { name := name, kind := sectionKind header, align := header.align,
             bytes := if header.type = shtNobits then zeros header.size
                      else contents (relocatableBytes obj) header } : Except String Section) =
      .ok { obj.sections[k] with align := max obj.sections[k].align 1 } := by
  have total := placedFile_length obj
  have inRange : k < (placedFile obj).length := by omega
  obtain ⟨noZero, -, -, zeroed⟩ := wellFormed.sections _ (List.getElem_mem own)
  have ⟨header, entry⟩ := fileHeaders_getD inRange
  have sec : (fileSections obj).getD k default = objectSection obj.sections[k] := by
    rw [fileSections_getD]; simp [List.getD_eq_getElem?_getD, own]
  -- the name is the `k`-th of the section names' table
  obtain ⟨tail, named⟩ := (sectionNames_holds obj).2 k (by
    rw [List.length_map, ← placeSections_entries fileHeaderSize (fileSections obj)]
    simpa [placedFile] using inRange)
  have name : (sectionNames obj).offset k = ((fileHeaders obj).getD k default).name := by
    rw [header]; rfl
  simp only [List.getElem_map] at named
  have nameIs : ∀ inside : k < (fileSections obj).length,
      ((fileSections obj)[k]'inside).name = obj.sections[k].name := by
    intro inside
    rw [show (fileSections obj)[k] = (fileSections obj).getD k default by
      simp [List.getD_eq_getElem?_getD, inside], sec]
    simp only [objectSection]; split <;> rfl
  rw [nameIs, name] at named
  simp only [readName_of_drop ⟨tail, named⟩ noZero]
  -- the kind, alignment and bytes come from the section
  have fields : ((fileHeaders obj).getD k default).type = (objectSection obj.sections[k]).type ∧
      ((fileHeaders obj).getD k default).flags = sectionFlags obj.sections[k].kind ∧
      ((fileHeaders obj).getD k default).align = max obj.sections[k].align 1 ∧
      ((fileHeaders obj).getD k default).size = obj.sections[k].bytes.length := by
    rw [header]; simp only [PlacedSection.header, entry, sec, objectSection]
    split <;> simp
  simp only [sectionKind, fields]
  cases kind : obj.sections[k].kind
  case bss =>
    have zeros : zeros obj.sections[k].bytes.length = obj.sections[k].bytes :=
      (List.eq_replicate_iff.mpr ⟨rfl, zeroed kind⟩).symm
    simp [objectSection, kind, sectionFlags, shtNobits, zeros, pure, Except.pure,
      bind, Except.bind]
  all_goals
    have body := contents_fileHeaders inRange (by rw [sec]; simp [objectSection, kind])
    rw [sec] at body
    simp only [objectSection, kind] at body
    rw [body]
    simp [objectSection, kind, sectionFlags, shtNobits, shtProgbits, pure, Except.pure, bind,
      Except.bind]

/-! ## Symbols and relocations read back -/

/-- In the indices from one, `k + 1` is at position `k`. -/
theorem idxOf_succ_range {k m : Nat} (below : k < m) :
    ((List.range m).map (· + 1)).idxOf (k + 1) = k := by
  have nodup : ((List.range m).map (· + 1)).Nodup :=
    List.Pairwise.map _ (fun _ _ different => by omega) List.nodup_range
  have := nodup.idxOf_getElem k (by simpa using below)
  simpa using this

/-- The reader finds a section by the index after the null section. -/
theorem objectIndex_succ {k m : Nat} (below : k < m) :
    objectIndex ((List.range m).map (· + 1)) (k + 1) = .ok k := by
  simp [objectIndex, idxOf_succ_range below, below, pure, Except.pure]

/-- A field of one byte is the byte. -/
theorem le_one (value : Nat) : le 1 value = [UInt8.ofNat value] := by
  simp [le, Memory.natBytes]

/-- A symbol reads the same from the bytes after its offset. -/
theorem readSymbol_drop (file names : List UInt8) (loaded : List Nat) (offset : Nat) :
    readSymbol file names loaded offset = readSymbol (file.drop offset) names loaded 0 := by
  simp [readSymbol, readLe_eq, List.drop_drop]

/-- One symbol's entry as the writer writes it: the object, the symbol, the names' table and the
offset of the symbol's name in it. This is data. -/
structure SymbolEntry where
  /-- the object the symbol belongs to -/
  obj : Object
  /-- the symbol -/
  sym : Symbol
  /-- the bytes of the names' table -/
  names : List UInt8
  /-- the offset of the symbol's name in the table -/
  nameOffset : Nat

/-- The numbers of a symbol's entry fit their fields and its name is where the entry says. This
is proof-only evidence. -/
structure SymbolEntry.Fits (entry : SymbolEntry) : Prop where
  /-- the name's offset fits in 32 bits -/
  nameFits : entry.nameOffset < 2 ^ 32
  /-- the name, with its ending zero, is at its offset of the table -/
  named : ∃ tail, entry.names.drop entry.nameOffset = cString entry.sym.name ++ tail
  /-- the symbol's section exists, its offset and size fit in 64 bits and its name has no zero
  byte, as `WellFormed.symbols` says -/
  symbolFits : (∀ place, entry.sym.def? = some place →
      place.1 < entry.obj.sections.length ∧ place.2 < 2 ^ 64) ∧ entry.sym.size < 2 ^ 64 ∧
      0 ∉ entry.sym.name.toUTF8.toList
  /-- the object has fewer than `2^15` sections -/
  count : entry.obj.sections.length < 2 ^ 15

/-- The entry the writer gives a symbol reads back as the symbol with its ELF binding, whatever
bytes follow it, when its name is at its offset of the names' table and its numbers fit. -/
theorem readSymbol_bytes (entry : SymbolEntry) (entryFits : entry.Fits) :
    ∀ rest, readSymbol (symbolBytes entry.obj entry.nameOffset entry.sym ++ rest) entry.names
        ((List.range entry.obj.sections.length).map (· + 1)) 0 =
      .ok (some { entry.sym with global := elfGlobal entry.sym }) := by
  intro rest
  -- the proof works on the fields themselves
  obtain ⟨obj, sym, names, nameOffset⟩ := entry
  obtain ⟨nameFits, named, fits, count⟩ := entryFits
  simp only at nameFits named fits count ⊢
  obtain ⟨placed, size, noZero⟩ := fits
  have info : symbolInfo obj sym < 2 ^ 8 := by
    simp only [symbolInfo]; split <;> (try split) <;> (try split) <;> simp
  -- every field reads back
  have nameFits' : nameOffset < 4294967296 := nameFits
  have info' : symbolInfo obj sym < 256 := info
  have size' : sym.size < 18446744073709551616 := size
  have name : readLe (symbolBytes obj nameOffset sym ++ rest) 0 4 = nameOffset := by
    simp [readLe_eq, symbolBytes, take_le_append, Linker.leValue_le, nameFits']
  have infoField : readLe (symbolBytes obj nameOffset sym ++ rest) 4 1 = symbolInfo obj sym := by
    simp [readLe_eq, symbolBytes, drop_le_append, info', le_one, Core.Layout.bytesToNat]
  have sizeField : readLe (symbolBytes obj nameOffset sym ++ rest) 16 8 = sym.size := by
    simp [readLe_eq, symbolBytes, drop_le_append, take_le_append, Linker.leValue_le, size',
      le_one]
  rw [readSymbol]
  simp only [name, readName_of_drop named noZero, infoField, sizeField, Nat.zero_add]
  cases defined : sym.def? with
  | none =>
    have shndx : readLe (symbolBytes obj nameOffset sym ++ rest) 6 2 = 0 := by
      simp [readLe_eq, symbolBytes, drop_le_append, take_le_append, Linker.leValue_le, defined,
        le_one]
    simp [shndx, symbolInfo, elfGlobal, defined, pure, Except.pure, bind, Except.bind]
  | some place =>
    obtain ⟨inObject, offset⟩ := placed place defined
    have offset' : place.2 < 18446744073709551616 := offset
    have index' : place.1 + 1 < 65536 := by omega
    have shndx : readLe (symbolBytes obj nameOffset sym ++ rest) 6 2 = place.1 + 1 := by
      simp [readLe_eq, symbolBytes, drop_le_append, take_le_append, Linker.leValue_le, defined,
        index', le_one]
    have value : readLe (symbolBytes obj nameOffset sym ++ rest) 8 8 = place.2 := by
      simp [readLe_eq, symbolBytes, drop_le_append, take_le_append, Linker.leValue_le, defined,
        offset', le_one]
    have notCommon : ¬ place.1 + 1 ≥ 0xff00 := by omega
    simp [shndx, value, symbolInfo, elfGlobal, defined, notCommon,
      objectIndex_succ inObject, pure, Except.pure, bind, Except.bind]
    cases isTextSection obj place.1 <;> cases sym.global <;> simp

/-- A relocation reads the same from the bytes after its offset. -/
theorem readReloc_drop (machine : Machine) (file : List UInt8) (kept : List Nat)
    (sectionIdx offset : Nat) :
    readReloc machine file kept sectionIdx offset =
      readReloc machine (file.drop offset) kept sectionIdx 0 := by
  simp [readReloc, readLe_eq, List.drop_drop]

/-- A relocation takes `entrySize` bytes. -/
theorem relocBytes_length (obj : Object) (reloc : Reloc) :
    (relocBytes obj reloc).length = entrySize := by
  simp [relocBytes, leInt64, Linker.length_le, entrySize]

/-- A relocation's entry, read for section `sectionIdx`, fits: its numbers fit their fields and
the section is the relocation's own. This is proof-only evidence. -/
structure RelocEntryFits (obj : Object) (reloc : Reloc) (sectionIdx : Nat) : Prop where
  /-- the relocation's section and symbol exist, and its offset and addend fit in 64 bits, as
  `WellFormed.relocs` says -/
  relocFits : reloc.sectionIdx < obj.sections.length ∧ reloc.symbol < obj.symbols.length ∧
      reloc.offset < 2 ^ 64 ∧ -2 ^ 63 ≤ reloc.addend ∧ reloc.addend < 2 ^ 63
  /-- the object has fewer than `2^32` symbols -/
  symbols : obj.symbols.length < 2 ^ 32
  /-- the entry is read for the relocation's own section -/
  same : reloc.sectionIdx = sectionIdx
  /-- the relocation is of a kind the object's machine has -/
  kind : obj.machine.hasReloc reloc.kind

/-- The relocation type the writer gives a relocation of a kind the machine has reads back as the
kind, and fits in 32 bits. -/
theorem relocKindOf_relocType {obj : Object} {reloc : Reloc}
    (has : obj.machine.hasReloc reloc.kind) :
    relocKindOf obj.machine (relocType obj reloc) = some reloc.kind ∧
      relocType obj reloc < 2 ^ 32 := by
  unfold relocType
  cases machine : obj.machine <;> cases kind : reloc.kind <;>
    simp only [machine, kind, Machine.hasReloc, Bool.false_eq_true] at has ⊢ <;> (try split) <;>
    (try split) <;>
    decide

/-- The entry the writer gives a relocation of a well-formed object reads back as the relocation
with its symbol renumbered in the order of the symbol table, whatever bytes follow it. -/
theorem readReloc_bytes {obj : Object} {reloc : Reloc} {sectionIdx : Nat}
    (entryFits : RelocEntryFits obj reloc sectionIdx) :
    ∀ rest, readReloc obj.machine (relocBytes obj reloc ++ rest)
        ((List.range obj.symbols.length).map (· + 1)) sectionIdx 0 =
      .ok { reloc with symbol := (symbolOrder obj).idxOf reloc.symbol } := by
  intro rest
  obtain ⟨fits, symbols, same, hasKind⟩ := entryFits
  subst same
  obtain ⟨-, named, offset, low, high⟩ := fits
  have position : (symbolOrder obj).idxOf reloc.symbol < obj.symbols.length := by
    rw [← symbolOrder_length]; exact List.idxOf_lt_length_of_mem (mem_symbolOrder named)
  have type : relocType obj reloc < 2 ^ 32 := (relocKindOf_relocType hasKind).2
  have offset' : reloc.offset < 18446744073709551616 := offset
  have info' : elfSymbolIndex obj reloc.symbol * 2 ^ 32 + relocType obj reloc <
      18446744073709551616 := by simp only [elfSymbolIndex]; omega
  have addend' : reloc.addend % 18446744073709551616 < 18446744073709551616 := by omega
  have offsetField : readLe (relocBytes obj reloc ++ rest) 0 8 = reloc.offset := by
    simp [readLe_eq, relocBytes, take_le_append, Linker.leValue_le, offset']
  have infoField : readLe (relocBytes obj reloc ++ rest) 8 8 =
      elfSymbolIndex obj reloc.symbol * 2 ^ 32 + relocType obj reloc := by
    simp [readLe_eq, relocBytes, drop_le_append, take_le_append, Linker.leValue_le, info']
  have addendField : readLe (relocBytes obj reloc ++ rest) 16 8 =
      (reloc.addend % 2 ^ 64).toNat := by
    simp [readLe_eq, relocBytes, leInt64, drop_le_append, take_le_append, Linker.leValue_le,
      addend']
  have symbolField : (elfSymbolIndex obj reloc.symbol * 2 ^ 32 + relocType obj reloc) / 2 ^ 32 =
      (symbolOrder obj).idxOf reloc.symbol + 1 := by
    simp only [elfSymbolIndex]; omega
  have typeField : (elfSymbolIndex obj reloc.symbol * 2 ^ 32 + relocType obj reloc) % 2 ^ 32 =
      relocType obj reloc := by omega
  have addendBack : (if (reloc.addend % 2 ^ 64).toNat < 2 ^ 63 then
      ((reloc.addend % 2 ^ 64).toNat : Int) else ((reloc.addend % 2 ^ 64).toNat : Int) - 2 ^ 64) =
      reloc.addend := by split <;> omega
  have kept : ((List.range obj.symbols.length).map (· + 1)).contains
      ((symbolOrder obj).idxOf reloc.symbol + 1) = true := by simp; omega
  -- the relocation type names the kind back
  simp only [readReloc, Nat.zero_add, offsetField, infoField, addendField, symbolField, typeField,
    (relocKindOf_relocType hasKind).1, kept, idxOf_succ_range position, addendBack,
    Bool.not_true, Bool.false_eq_true, ite_false]
  rfl

/-! ## The symbol table and relocation sections are found -/

/-- A list is its elements at the indices below its length. -/
theorem map_range_getD {α : Type} [Inhabited α] (items : List α) :
    (List.range items.length).map (fun k => items.getD k default) = items := by
  apply List.ext_getElem (by simp)
  intro k _ _; simp_all [List.getD_eq_getElem?_getD]

/-- Each section header holds its section's type, link, information and size. -/
theorem fileHeaders_entry {obj : Object} {k : Nat} (inRange : k < (placedFile obj).length) :
    ((fileHeaders obj).getD k default).type = ((fileSections obj).getD k default).type ∧
    ((fileHeaders obj).getD k default).link = ((fileSections obj).getD k default).link ∧
    ((fileHeaders obj).getD k default).info = ((fileSections obj).getD k default).info ∧
    ((fileHeaders obj).getD k default).size = ((fileSections obj).getD k default).size := by
  have ⟨header, entry⟩ := fileHeaders_getD inRange
  rw [header]; simp only [PlacedSection.header, entry]; simp

/-- The symbol table is the first section of its type, after the relocation sections. -/
theorem find_symtab (obj : Object) :
    (default :: fileHeaders obj).find? (fun header => header.type = shtSymtab) =
      some ((fileHeaders obj).getD (obj.sections.length + (withRelocs obj).length + 1)
        default) := by
  have total := placedFile_length obj
  have length : (fileHeaders obj).length = (placedFile obj).length := by simp [fileHeaders]
  rw [List.find?_cons]
  conv => lhs; rw [← map_range_getD (fileHeaders obj)]
  rw [length, List.find?_map,
    find?_range (j := obj.sections.length + (withRelocs obj).length + 1) (by omega)]
  · have null : decide ((default : SectionHeader).type = shtSymtab) = false := by decide
    simp only [null, Option.map_some]
  · simp only [Function.comp, (fileHeaders_entry (by omega : obj.sections.length +
      (withRelocs obj).length + 1 < (placedFile obj).length)).1, fileSections_getD_tail]
    simp [tailSections]
  · intro k before
    simp only [Function.comp, (fileHeaders_entry (by omega : k < (placedFile obj).length)).1,
      fileSections_getD]
    split
    · simp only [objectSection]; split <;> simp [shtNobits, shtProgbits, shtSymtab]
    · split
      · simp [relaEntry, shtRela, shtSymtab]
      · rw [show k - obj.sections.length - (withRelocs obj).length = 0 by omega]
        simp [tailSections, shtProgbits, shtSymtab]

/-- The relocation sections are those of their type whose section is loaded. -/
theorem filter_rela (obj : Object) :
    (default :: fileHeaders obj).filter (fun header => decide (header.type = shtRela) &&
        ((List.range obj.sections.length).map (· + 1)).contains header.info) =
      (List.range (withRelocs obj).length).map fun j =>
        (fileHeaders obj).getD (obj.sections.length + j) default := by
  have total := placedFile_length obj
  have length : (fileHeaders obj).length = (placedFile obj).length := by simp [fileHeaders]
  rw [List.filter_cons]
  conv => lhs; rw [← map_range_getD (fileHeaders obj)]
  rw [length, List.filter_map, filter_range_interval (m := obj.sections.length)
    (r := (withRelocs obj).length) (by omega)]
  · have null : decide ((default : SectionHeader).type = shtRela) = false := by decide
    simp [null, Function.comp_def]
  · intro k inRange
    simp only [Function.comp, (fileHeaders_entry inRange).1, (fileHeaders_entry inRange).2.2.1,
      fileSections_getD]
    split
    · simp only [objectSection]; split <;> simp [shtNobits, shtProgbits, shtRela] <;> omega
    · split
      · have := (withRelocs_mem (obj := obj) (entry := (withRelocs obj).getD
          (k - obj.sections.length) default) (by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
            exact List.getElem_mem _)).1
        simp only [List.getD_eq_getElem?_getD] at this
        simp [relaEntry, this]; omega
      · obtain ⟨t, rfl⟩ : ∃ t, k = obj.sections.length + (withRelocs obj).length + t :=
          ⟨k - obj.sections.length - (withRelocs obj).length, by omega⟩
        rw [show obj.sections.length + (withRelocs obj).length + t - obj.sections.length -
          (withRelocs obj).length = t by omega]
        rcases t with _ | _ | _ | _ | t
        all_goals simp [tailSections, shtProgbits, shtSymtab, shtStrtab, shtRela]; try omega

/-- The bytes of an object's file from a section's offset start with the section's contents. -/
theorem drop_section {obj : Object} {k : Nat} (inRange : k < (placedFile obj).length) :
    ∃ rest, (relocatableBytes obj).drop ((fileHeaders obj).getD k default).offset =
      ((fileSections obj).getD k default).body ++ rest := by
  obtain ⟨before, tail, split, length⟩ := relocatableBytes_section (List.getElem_mem inRange)
  have ⟨header, entry⟩ := fileHeaders_getD inRange
  have placed : (placedFile obj).getD k default = (placedFile obj)[k] := by
    simp [List.getD_eq_getElem?_getD, inRange]
  rw [placed] at header entry
  refine ⟨tail, ?_⟩
  rw [header, PlacedSection.header, ← entry, split, ← length, List.append_assoc, List.drop_left]

/-- The symbol table reads back as each symbol in its order, numbered from one, with its ELF
binding. -/
theorem symbols_read {obj : Object} (wellFormed : WellFormed obj) :
    let symtab : SectionHeader :=
      (fileHeaders obj).getD (obj.sections.length + (withRelocs obj).length + 1) default
    List.filterMapM (fun i => do
        let sym ← readSymbol (relocatableBytes obj)
          (contents (relocatableBytes obj) ((default :: fileHeaders obj).getD symtab.link default))
          ((List.range obj.sections.length).map (· + 1)) (symtab.offset + i * entrySize)
        pure (sym.map ((i, ·))))
      ((List.range (symtab.size / entrySize)).drop 1) =
    .ok (((List.range obj.symbols.length).map (· + 1)).map fun i =>
      (i, { (orderedSymbols obj).getD (i - 1) default with
            global := elfGlobal ((orderedSymbols obj).getD (i - 1) default) })) := by
  intro symtab
  have total := placedFile_length obj
  have count := wellFormed.count
  have inRange : obj.sections.length + (withRelocs obj).length + 1 < (placedFile obj).length := by
    omega
  have ⟨type, link, info, size⟩ := fileHeaders_entry inRange
  rw [fileSections_getD_tail] at type link info size
  simp only [tailSections, List.getD_cons_succ, List.getD_cons_zero] at link size
  -- the symbol names' table is the section after the symbol table
  have names : contents (relocatableBytes obj)
      ((default :: fileHeaders obj).getD symtab.link default) = (symbolNames obj).bytes := by
    have := contents_fileHeaders (obj := obj) (k := obj.sections.length +
      (withRelocs obj).length + 2) (by omega) (by rw [fileSections_getD_tail]; rfl)
    rw [fileSections_getD_tail] at this
    simp only [tailSections, List.getD_cons_succ, List.getD_cons_zero] at this
    simp only [symtab, link, List.getD_cons_succ, this]
  obtain ⟨rest, table⟩ := drop_section inRange
  rw [fileSections_getD_tail] at table
  simp only [tailSections, List.getD_cons_succ, List.getD_cons_zero] at table
  have entries : (List.range (symtab.size / entrySize)).drop 1 =
      (List.range obj.symbols.length).map (· + 1) := by
    simp only [symtab, size, symbolTable_length, entrySize,
      Nat.mul_div_cancel _ (by decide : 0 < 24),
      List.range_succ_eq_map, List.drop_one, List.tail_cons]
  rw [names, entries]
  apply filterMapM_ok_of_mem
  -- the `j`-th symbol follows the null symbol and `j` others
  simp only [List.mem_map, List.mem_range]
  rintro _ ⟨j, below, rfl⟩
  have ordered : j < (orderedSymbols obj).length := by
    simpa [orderedSymbols, symbolOrder_length] using below
  have items : j < ((List.range (orderedSymbols obj).length).zip (orderedSymbols obj)).length := by
    simpa using ordered
  rw [readSymbol_drop, Nat.succ_mul, Nat.add_comm (j * _), ← Nat.add_assoc, ← List.drop_drop,
    ← List.drop_drop, table, symbolTable, List.append_assoc,
    List.drop_left' (by simp [zeros, entrySize]),
    drop_flatten_records (fun entry : Nat × Symbol =>
        symbolBytes obj ((symbolNames obj).offset entry.1) entry.2)
      (fun entry => symbolBytes_length _ _ _) _ _ items]
  simp only [List.getElem_zip, List.getElem_range]
  -- the symbol is one of the object's, so its numbers fit
  have member : (orderedSymbols obj)[j] ∈ obj.symbols := by
    simp only [orderedSymbols, List.getElem_map, List.getD_eq_getElem?_getD]
    have : (symbolOrder obj)[j]'(by simpa [orderedSymbols] using ordered) < obj.symbols.length :=
      symbolOrder_lt (List.getElem_mem _)
    simp [List.getElem?_eq_getElem this]
  obtain ⟨tail, named⟩ := (StringTable.build_holds ((orderedSymbols obj).map Symbol.name)).2 j
    (by simpa using ordered)
  have nameFits : (symbolNames obj).offset j < 2 ^ 32 := by
    have inTable := StringTable.offset_lt (StringTable.build_holds
      ((orderedSymbols obj).map Symbol.name)) j (by simpa using ordered)
    have inFile := fileSections_body_le (obj := obj)
      (k := obj.sections.length + (withRelocs obj).length + 2) (by omega)
    rw [fileSections_getD_tail] at inFile
    simp only [tailSections, List.getD_cons_succ, List.getD_cons_zero] at inFile
    have := wellFormed.file
    simp only [symbolNames] at inFile ⊢
    omega
  -- the symbol's entry, whose name is the `j`-th of the names' table
  let entry : SymbolEntry :=
    { obj := obj
      sym := (orderedSymbols obj)[j]
      names := (symbolNames obj).bytes
      nameOffset := (symbolNames obj).offset j }
  -- `omega` and `simpa` do not see through `entry`, so each fact is stated in plain terms
  have entryFits : entry.Fits :=
    { nameFits := nameFits
      named := ⟨tail, show (symbolNames obj).bytes.drop ((symbolNames obj).offset j) =
        cString (orderedSymbols obj)[j].name ++ tail by simpa [symbolNames] using named⟩
      symbolFits := wellFormed.symbols _ member
      count := show obj.sections.length < 2 ^ 15 by omega }
  have readBack := readSymbol_bytes entry entryFits
  simp only [entry] at readBack
  rw [readBack]
  simp [List.getD_eq_getElem?_getD, ordered, pure, Except.pure, bind, Except.bind]

/-- The relocations of an object that patch section `sectionIdx`, as the reader gives them back,
with their symbols renumbered in the order of the symbol table. -/
def relocsOf (obj : Object) (sectionIdx : Nat) : List Reloc :=
  (obj.relocs.filter fun reloc => reloc.sectionIdx = sectionIdx).map fun reloc =>
    { reloc with symbol := (symbolOrder obj).idxOf reloc.symbol }

/-- Each relocation section reads back as the relocations of its section. -/
theorem relocs_read {obj : Object} (wellFormed : WellFormed obj) :
    List.mapM (fun rela => do
        let sectionIdx ← objectIndex ((List.range obj.sections.length).map (· + 1)) rela.info
        (List.range (rela.size / entrySize)).mapM fun i =>
          readReloc obj.machine (relocatableBytes obj) ((List.range obj.symbols.length).map (· + 1))
            sectionIdx
            (rela.offset + i * entrySize))
      ((List.range (withRelocs obj).length).map fun j =>
        (fileHeaders obj).getD (obj.sections.length + j) default) =
    .ok ((List.range (withRelocs obj).length).map fun j =>
      relocsOf obj ((withRelocs obj).getD j default).1) := by
  have total := placedFile_length obj
  rw [List.mapM_map]
  apply mapM_ok_of_mem
  simp only [List.mem_range, Function.comp]
  intro j below
  -- the `j`-th relocation section belongs to a section of the object with relocations
  have inRange : obj.sections.length + j < (placedFile obj).length := by omega
  have entry : (fileSections obj).getD (obj.sections.length + j) default =
      relaEntry obj ((withRelocs obj).getD j default) := by
    rw [fileSections_getD]
    simp only [show ¬obj.sections.length + j < obj.sections.length by omega,
      show obj.sections.length + j < obj.sections.length + (withRelocs obj).length by omega,
      ite_false, ite_true, Nat.add_sub_cancel_left]
  obtain ⟨-, -, info, size⟩ := fileHeaders_entry inRange
  obtain ⟨rest, table⟩ := drop_section inRange
  rw [entry] at info size table
  have section' := (withRelocs_mem (obj := obj) (entry := (withRelocs obj).getD j default) (by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem below]; exact List.getElem_mem _)).1
  simp only [relaEntry] at info size table
  rw [info, objectIndex_succ section', size, length_flatten_records _ (relocBytes_length obj),
    Nat.mul_div_cancel _ (by decide : 0 < entrySize)]
  simp only [bind, Except.bind]
  rw [mapM_ok_of_mem (g := fun i => { ((obj.relocs.filter fun reloc => reloc.sectionIdx =
      ((withRelocs obj).getD j default).1).getD i default) with
        symbol := (symbolOrder obj).idxOf ((obj.relocs.filter fun reloc => reloc.sectionIdx =
          ((withRelocs obj).getD j default).1).getD i default).symbol })]
  · simp only [Except.ok.injEq, relocsOf]
    conv => rhs; rw [← map_range_getD (List.filter _ obj.relocs)]
    simp only [List.map_map]; rfl
  · -- the `i`-th relocation follows `i` others in its section
    simp only [List.mem_range]
    intro i inside
    rw [readReloc_drop, ← List.drop_drop, table,
      drop_flatten_records _ (relocBytes_length obj) _ _
      (by simpa using inside)]
    have chosen := List.getElem_mem (l := obj.relocs.filter fun reloc => reloc.sectionIdx =
      ((withRelocs obj).getD j default).1) (by simpa using inside)
    have sameSection := (List.mem_filter.mp chosen).2
    simp only [decide_eq_true_eq] at sameSection
    rw [readReloc_bytes ⟨wellFormed.relocs _ (List.mem_filter.mp chosen).1,
      symbols_lt wellFormed, sameSection, wellFormed.relocKinds _ (List.mem_filter.mp chosen).1⟩]
    simp only [List.getD_eq_getElem?_getD] at inside
    simp [List.getD_eq_getElem?_getD, inside]

/-- Grouping the relocations by the sections that have them gives every relocation. -/
theorem relocsOf_withRelocs (obj : Object) :
    ((List.range (withRelocs obj).length).map fun j =>
      relocsOf obj ((withRelocs obj).getD j default).1).flatten =
    (List.range obj.sections.length).flatMap (relocsOf obj) := by
  -- the sections with relocations are the indices with relocations, and the others have none
  have indices : (withRelocs obj).map Prod.fst = (List.range obj.sections.length).filter
      (fun idx => obj.relocs.any fun reloc => reloc.sectionIdx = idx) := by
    rw [withRelocs]
    conv => rhs; rw [← List.map_fst_zip (l₁ := List.range obj.sections.length)
      (l₂ := obj.sections) (by simp)]
    rw [List.filter_map]; rfl
  have dropped : ∀ (indices : List Nat),
      (indices.filter (fun idx => obj.relocs.any fun reloc => reloc.sectionIdx = idx)).flatMap
        (relocsOf obj) = indices.flatMap (relocsOf obj) := by
    intro indices
    induction indices with
    | nil => rfl
    | cons idx rest ih =>
      by_cases some : obj.relocs.any fun reloc => reloc.sectionIdx = idx
      · simp [some, ih]
      · simp only [Bool.not_eq_true] at some
        have none : relocsOf obj idx = [] := by
          simp only [List.any_eq_false, decide_eq_true_eq] at some
          simpa [relocsOf] using some
        simp [some, ih, none]
  have regroup : (List.range (withRelocs obj).length).map (fun j =>
      relocsOf obj ((withRelocs obj).getD j default).1) =
        ((withRelocs obj).map Prod.fst).map (relocsOf obj) := by
    conv => rhs; rw [← map_range_getD (withRelocs obj)]
    simp only [List.map_map]; rfl
  rw [regroup, indices, ← List.flatMap_def, dropped]

/-- Reading the ELF relocatable file the writer gives for a well-formed object gives the object
in the form the writer stores it: its local symbols first, every import global, its relocations
grouped by section and every alignment at least one. The proof rewrites each step of the reader
with what it reads from the file, in the order the reader takes them. -/
theorem readRelocatable_relocatableBytes {obj : Object} (wellFormed : WellFormed obj) :
    readRelocatable (relocatableBytes obj) = .ok (normalize obj) := by
  have total := placedFile_length obj
  have relocs := withRelocs_length_le obj
  have count := wellFormed.count
  have tableIn : headersOffset obj < (relocatableBytes obj).length := by
    have := congrArg List.length (relocatableBytes_drop_headers obj)
    have : 0 < (headerTable obj).length := by simp [headerTable, zeros, sectionHeaderSize]
    rw [List.length_drop] at *; omega
  have magic : (relocatableBytes obj).take 8 = ident.take 8 := by
    rw [relocatableBytes_eq, FileHeader.read_magic]
  have fileType : readLe (relocatableBytes obj) 16 2 = 1 := by
    rw [relocatableBytes_eq, FileHeader.read_fileType _ _ (by simp [relocatableHeader])]; rfl
  have machine : Machine.ofNumber (readLe (relocatableBytes obj) 18 2) = some obj.machine := by
    rw [relocatableBytes_eq, FileHeader.read_machine]; exact Machine.ofNumber_number _
  have shoff : readLe (relocatableBytes obj) 40 8 = headersOffset obj := by
    rw [relocatableBytes_eq, FileHeader.read_shoff _ _ (by
      simp only [relocatableHeader]; have := wellFormed.file; omega)]; rfl
  have shnum : readLe (relocatableBytes obj) 60 2 = (placedFile obj).length + 1 := by
    rw [relocatableBytes_eq, FileHeader.read_shnum _ _ (by simp only [relocatableHeader]; omega)]
    rfl
  have shstrndx : readLe (relocatableBytes obj) 62 2 = (placedFile obj).length := by
    rw [relocatableBytes_eq,
      FileHeader.read_shstrndx _ _ (by simp only [relocatableHeader]; omega)]; rfl
  have headers : (List.range ((placedFile obj).length + 1)).map (fun i =>
        readSectionHeader (relocatableBytes obj) (headersOffset obj + i * sectionHeaderSize)) =
      default :: fileHeaders obj :=
    sectionHeaders_relocatableBytes (fun k inRange => fileHeaders_fit wellFormed inRange)
  have names : contents (relocatableBytes obj)
      ((default :: fileHeaders obj).getD (placedFile obj).length default) =
        (sectionNames obj).bytes := by
    have := contents_fileHeaders (obj := obj) (k := obj.sections.length +
      (withRelocs obj).length + 3) (by omega) (by rw [fileSections_getD_tail]; rfl)
    rw [fileSections_getD_tail] at this
    rw [total, List.getD_cons_succ, this]; rfl
  simp only [readRelocatable, magic, fileType, machine, shoff, shnum, shstrndx, headers, names,
    loaded_relocatableBytes, ne_eq, not_true_eq_false, ite_false]
  -- the object's own sections read back
  rw [mapM_ok_of_mem (g := fun i => { obj.sections.getD (i - 1) default with
      align := max (obj.sections.getD (i - 1) default).align 1 }) (by
    simp only [List.mem_map, List.mem_range]
    rintro _ ⟨k, own, rfl⟩
    simp only [Nat.add_sub_cancel, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem own, Option.getD_some]
    exact section_read wellFormed own)]
  simp only [find_symtab, filter_rela]
  rw [symbols_read wellFormed]
  simp only [bind, Except.bind, List.map_map, Function.comp_def]
  have relocsRead := relocs_read wellFormed
  simp only [bind, Except.bind] at relocsRead
  rw [relocsRead]
  -- what was read is the object in the writer's form
  simp only [relocsOf_withRelocs, pure, Except.pure, Except.ok.injEq, normalize,
    Nat.add_sub_cancel]
  rw [Object.mk.injEq]
  refine ⟨?_, ?_, rfl, rfl⟩
  · conv => rhs; rw [← map_range_getD obj.sections]
    simp only [List.map_map]; rfl
  · have ordered : (orderedSymbols obj).length = obj.symbols.length := by
      simp [orderedSymbols, symbolOrder_length]
    calc _ = (orderedSymbols obj).map (fun sym => { sym with global := elfGlobal sym }) := by
          conv => rhs; rw [← map_range_getD (orderedSymbols obj)]
          rw [ordered]; simp only [List.map_map]; rfl
      _ = _ := by simp only [orderedSymbols, List.map_map]; rfl

end Millipede.Reader

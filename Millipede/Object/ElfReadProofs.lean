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

/-- The section headers of an object's file after the null header. -/
@[expose] public def fileHeaders (w : WordWidth) (obj : Object) : List SectionHeader :=
  (List.range (placedFile w obj).length).map fun k =>
    ((placedFile w obj).getD k default).header ((sectionNames w obj).offset k)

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

/-- The maximum number of symbols in a relocation's `r_info` field for `w`. -/
@[expose] public def relocSymBound : WordWidth → Nat
  | .w32 => 2 ^ 24
  | .w64 => 2 ^ 32

/-- A well-formed object has fewer than `relocSymBound obj.machine.width` symbols. -/
theorem symbols_lt {obj : Object} (wellFormed : WellFormed obj) :
    obj.symbols.length < relocSymBound obj.machine.width := by
  cases h : obj.machine.width
  · simpa [relocSymBound, h] using wellFormed.symCount h
  · have hFile := wellFormed.file
    have hMem :
        ({ name := ".symtab", type := shtSymtab, flags := 0,
           link := obj.sections.length + (withRelocs obj).length + 3,
           info := 1 + localCount obj, align := wordAlign .w64, entsize := symEntrySize .w64,
           body := symbolTable .w64 obj, size := (symbolTable .w64 obj).length } : SectionEntry) ∈
          fileSections .w64 obj := by
      simp [fileSections, tailSections]
    have hPlaced :
        ∃ placed ∈ placedFile .w64 obj, placed.entry.body = symbolTable .w64 obj := by
      rw [← placeSections_entries (fileHeaderSize .w64) (fileSections .w64 obj)] at hMem
      obtain ⟨p, hp, hEq⟩ := List.mem_map.mp hMem
      exact ⟨p, hp, by rw [hEq]⟩
    obtain ⟨p, hp, hBody⟩ := hPlaced
    obtain ⟨before, tail, hSplit, _⟩ := placedBodies_split hp
    have hLen : (symbolTable .w64 obj).length ≤ (relocatableBytes obj).length := by
      rw [relocatableBytes, h, placedFile, hSplit, hBody]
      simp
      omega
    rw [symbolTable_length, symEntrySize] at hLen
    simp only [relocSymBound]
    omega

/-! ## The sections read back -/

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
  have hRelocBytes :
      relocBytes w obj reloc =
        le (wordBytes w) reloc.offset ++
          le (wordBytes w) (elfSymbolIndex obj reloc.symbol * relocSymShift w + relocType obj reloc) ++
          le (wordBytes w) (reloc.addend % (256 ^ wordBytes w : Int)).toNat := by
    cases w <;> rfl
  have hBounds :
      reloc.offset < 256 ^ wordBytes w ∧
        elfSymbolIndex obj reloc.symbol * relocSymShift w + relocType obj reloc < 256 ^ wordBytes w ∧
        (reloc.addend % (256 ^ wordBytes w : Int)).toNat < 256 ^ wordBytes w ∧
        (if (reloc.addend % (256 ^ wordBytes w : Int)).toNat < 2 ^ (8 * wordBytes w - 1) then
            ((reloc.addend % (256 ^ wordBytes w : Int)).toNat : Int)
          else ((reloc.addend % (256 ^ wordBytes w : Int)).toNat : Int) - 2 ^ (8 * wordBytes w)) =
          reloc.addend := by
    cases w <;>
      simp only [wordBound, addendBound, relocSymBound, relocSymShift, wordBytes, hWidth,
        elfSymbolIndex, Nat.reducePow, Nat.reduceMul, Nat.reduceSub, Int.reducePow]
        at offset low high symbols hType ⊢
    · refine ⟨offset, by omega, by omega, ?_⟩
      by_cases hS : (reloc.addend % 4294967296).toNat < 2147483648 <;> simp [hS] <;> omega
    · refine ⟨offset, by omega, by omega, ?_⟩
      by_cases hS : (reloc.addend % 18446744073709551616).toNat < 9223372036854775808 <;>
        simp [hS] <;> omega
  obtain ⟨hOff, hInfo, hAdd, hSigned⟩ := hBounds
  have hFields :
      readLe (relocBytes w obj reloc ++ rest) 0 (wordBytes w) = reloc.offset ∧
        readLe (relocBytes w obj reloc ++ rest) (wordBytes w) (wordBytes w) =
          elfSymbolIndex obj reloc.symbol * relocSymShift w + relocType obj reloc ∧
        readLe (relocBytes w obj reloc ++ rest) (2 * wordBytes w) (wordBytes w) =
          (reloc.addend % (256 ^ wordBytes w : Int)).toNat := by
    rw [hRelocBytes]
    have h1 : wordBytes w ≤ wordBytes w := Nat.le_refl _
    have h2 : wordBytes w ≤ 2 * wordBytes w := by omega
    have hAddNat : (reloc.addend % (256 ^ wordBytes w : Int)).toNat < 256 ^ wordBytes w := by
      cases w <;> simp [wordBytes] at hAdd ⊢ <;> exact hAdd
    simp [readLe_eq, drop_le_append, take_le_append, leValue_le, Nat.two_mul,
      Nat.mod_eq_of_lt hOff, Nat.mod_eq_of_lt hInfo, Nat.mod_eq_of_lt hAddNat]
  have hShiftPos : 0 < relocSymShift w := by cases w <;> decide
  have hDiv :
      (elfSymbolIndex obj reloc.symbol * relocSymShift w + relocType obj reloc) / relocSymShift w =
        (symbolOrder obj).idxOf reloc.symbol + 1 := by
    simp only [elfSymbolIndex]
    rw [Nat.mul_comm _ (relocSymShift w), Nat.mul_add_div hShiftPos, Nat.div_eq_of_lt hType,
      Nat.add_zero, Nat.add_comm]
  have hMod :
      (elfSymbolIndex obj reloc.symbol * relocSymShift w + relocType obj reloc) % relocSymShift w =
        relocType obj reloc := by
    rw [Nat.mul_comm _ (relocSymShift w), Nat.mul_add_mod, Nat.mod_eq_of_lt hType]
  have hSigned' :
      (if (reloc.addend % (256 ^ wordBytes w : Int)).toNat < 2 ^ (8 * wordBytes w - 1) then
          ((reloc.addend % (256 ^ wordBytes w : Int)).toNat : Int)
        else ((reloc.addend % (256 ^ wordBytes w : Int)).toNat : Int) - 256 ^ wordBytes w) =
        reloc.addend := by
    have hPow : (2 : Int) ^ (8 * wordBytes w) = (256 ^ wordBytes w : Int) := by
      cases w <;> decide
    simpa only [hPow] using hSigned
  simp only [readReloc, readRawReloc, Nat.zero_add, hFields, hDiv, hMod,
    (relocKindOf_relocType hasKind).1, idxOf_succ_range position,
    show
        ((List.range obj.symbols.length).map (· + 1)).contains
            ((symbolOrder obj).idxOf reloc.symbol + 1) =
          true
        by simp; omega,
    Bool.not_true, Bool.false_eq_true, ite_false]
  cases w <;> simp_all [wordBytes] <;> rfl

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

/-- A relocatable ELF file layout for `obj` at word width `w`, parameterized by any extra
non-loaded sections placed between `.strtab` and `.shstrtab` (such as DWARF debug sections).
This is a mix of the emitted section data and layout equations. -/
public structure RelocatableLayout (w : WordWidth) (obj : Object) where
  /-- extra sections inserted between `.strtab` and `.shstrtab` -/
  extra : List SectionEntry
  /-- all section entries after the null section -/
  sections : List SectionEntry
  /-- the section-name string table -/
  names : StringTable
  /-- the placed sections -/
  placed : List PlacedSection
  /-- the file offset of the section header table -/
  headersOffset : Nat
  /-- the encoded section header table -/
  headerTable : List UInt8
  /-- the ELF file header -/
  header : FileHeader
  /-- the complete ELF file bytes -/
  bytes : List UInt8
  /-- `sections` consists of object sections, `.rela.*`, `.note.GNU-stack`/`.symtab`/`.strtab`,
  `extra`, and `.shstrtab` -/
  sections_eq :
    sections =
      obj.sections.map objectSection ++ (withRelocs obj).map (relaEntry w obj) ++
        (tailSections w obj).take 3 ++ extra ++
        [{ name := ".shstrtab", type := shtStrtab, flags := 0, align := 1,
           body := names.bytes, size := names.bytes.length }]
  /-- `names` holds the names of all sections in `sections` -/
  names_eq : names = StringTable.build (sections.map SectionEntry.name)
  /-- `placed` places `sections` from the end of the file header -/
  placed_eq : placed = placeSections (fileHeaderSize w) sections
  /-- `headersOffset` aligns the end of `placed` to `wordAlign w` -/
  headersOffset_eq : headersOffset = alignUp (placedEnd (fileHeaderSize w) placed) (wordAlign w)
  /-- `headerTable` starts with the null header followed by `placed` headers -/
  headerTable_eq :
    headerTable =
      zeros (sectionHeaderSize w) ++
        ((List.range placed.length).zip placed |>.map fun entry =>
          sectionHeaderBytes w (names.offset entry.1) entry.2).flatten
  /-- `header` is the relocatable ELF header for `obj.machine` and `placed` -/
  header_eq :
    header =
      { fileType := 1, machine := obj.machine, entry := 0, phoff := 0, phnum := 0,
        shoff := headersOffset, shnum := placed.length + 1, shstrndx := placed.length }
  /-- `bytes` is the file header, placed section bodies, alignment padding, and `headerTable` -/
  bytes_eq :
    bytes =
      header.bytes w ++
        (placedBodies (fileHeaderSize w) placed ++
          zeros (headersOffset - placedEnd (fileHeaderSize w) placed) ++ headerTable)

/-- Bounds and extra-section invariants ensuring a `RelocatableLayout` fits ELF header fields and
reads back as `normalize obj`. This is proof-only evidence. -/
public structure RelocatableLayout.Fits {w : WordWidth} {obj : Object}
    (layout : RelocatableLayout w obj) : Prop where
  /-- the object's machine has width `w` -/
  width : obj.machine.width = w
  /-- the object is ELF-well-formed -/
  wellFormed : WellFormed obj
  /-- total section headers fit in 16 bits -/
  sectionCount : layout.placed.length + 1 < 2 ^ 16
  /-- total ELF file length fits in 32 bits -/
  fileSize : layout.bytes.length < 2 ^ 32
  /-- every extra section is non-loaded, not a `.rela.*` for an object section, and fits its
  header fields -/
  extraOk :
    ∀ entry ∈ layout.extra,
      isLoaded
            { name := 0, type := entry.type, flags := entry.flags, offset := 0, size := entry.size,
              link := entry.link, info := entry.info, align := max entry.align 1 } =
          false ∧
        ¬(entry.type = shtRela ∧
            ((List.range obj.sections.length).map (· + 1)).contains entry.info) ∧
        entry.type < 2 ^ 32 ∧
        entry.flags < 256 ^ wordBytes w ∧
        entry.link < 2 ^ 32 ∧
        entry.info < 2 ^ 32 ∧
        max entry.align 1 < 256 ^ wordBytes w ∧
        entry.size = entry.body.length

private def RelocatableLayout.headers {w : WordWidth} {obj : Object}
    (layout : RelocatableLayout w obj) : List SectionHeader :=
  (List.range layout.placed.length).map fun k =>
    (layout.placed.getD k default).header (layout.names.offset k)

private theorem RelocatableLayout.sections_length {w : WordWidth} {obj : Object}
    (layout : RelocatableLayout w obj) : layout.sections.length = layout.placed.length := by
  rw [layout.placed_eq, ← List.length_map (f := PlacedSection.entry), placeSections_entries]

private theorem RelocatableLayout.placed_length {w : WordWidth} {obj : Object}
    (layout : RelocatableLayout w obj) :
    layout.placed.length =
      obj.sections.length + (withRelocs obj).length + 3 + layout.extra.length + 1 := by
  rw [← layout.sections_length, layout.sections_eq]
  simp [tailSections]; omega

private theorem RelocatableLayout.placed_entry {w : WordWidth} {obj : Object}
    (layout : RelocatableLayout w obj) {k : Nat} (inRange : k < layout.placed.length) :
    layout.placed[k].entry = layout.sections.getD k default := by
  have := congrArg (·[k]?) (placeSections_entries (fileHeaderSize w) layout.sections)
  have inRange' : k < (placeSections (fileHeaderSize w) layout.sections).length :=
    layout.placed_eq ▸ inRange
  rw [List.getElem?_map, List.getElem?_eq_getElem inRange'] at this
  rw [List.getD_eq_getElem?_getD, ← this]
  simp [layout.placed_eq]

private theorem RelocatableLayout.bytes_section {w : WordWidth} {obj : Object}
    (layout : RelocatableLayout w obj) {placed : PlacedSection} (mem : placed ∈ layout.placed) :
    ∃ before tail : List UInt8,
      layout.bytes = before ++ placed.entry.body ++ tail ∧ before.length = placed.offset := by
  obtain ⟨before, tail, split, length⟩ := placedBodies_split (layout.placed_eq ▸ mem)
  refine
    ⟨layout.header.bytes w ++ before,
      tail ++
        (zeros (layout.headersOffset - placedEnd (fileHeaderSize w) layout.placed) ++
          layout.headerTable),
      ?_, ?_⟩
  · rw [layout.bytes_eq, layout.placed_eq, split]; simp
  · simp [FileHeader.bytes_length]; omega

private theorem RelocatableLayout.bytes_drop_headers {w : WordWidth} {obj : Object}
    (layout : RelocatableLayout w obj) :
    layout.bytes.drop layout.headersOffset = layout.headerTable := by
  have ends := placedBodies_length (fileHeaderSize w) layout.sections
  have aligned := le_alignUp (placedEnd (fileHeaderSize w) layout.placed) (wordAlign w)
  rw [layout.bytes_eq, ← List.append_assoc, ← List.append_assoc]
  apply List.drop_left'
  simp [FileHeader.bytes_length, zeros, ← layout.placed_eq, layout.headersOffset_eq] at ends aligned ⊢
  omega

private theorem RelocatableLayout.body_le {w : WordWidth} {obj : Object}
    (layout : RelocatableLayout w obj) {k : Nat} (inRange : k < layout.placed.length) :
    layout.placed[k].offset + (layout.sections.getD k default).body.length ≤ layout.bytes.length := by
  obtain ⟨before, tail, split, _⟩ := layout.bytes_section (List.getElem_mem inRange)
  rw [← layout.placed_entry inRange, split]; simp; omega

private theorem RelocatableLayout.sections_getD_own {w : WordWidth} {obj : Object}
    (layout : RelocatableLayout w obj) {k : Nat} (own : k < obj.sections.length) :
    layout.sections.getD k default = objectSection (obj.sections.getD k default) := by
  rw [layout.sections_eq]; simp only [List.getD_eq_getElem?_getD, List.append_assoc]
  rw [List.getElem?_append_left (by simp [own])]; simp [own]

private theorem RelocatableLayout.sections_getD_rela {w : WordWidth} {obj : Object}
    (layout : RelocatableLayout w obj) {j : Nat} (below : j < (withRelocs obj).length) :
    layout.sections.getD (obj.sections.length + j) default =
      relaEntry w obj ((withRelocs obj).getD j default) := by
  rw [layout.sections_eq]; simp only [List.getD_eq_getElem?_getD, List.append_assoc]
  rw [List.getElem?_append_right (by simp), List.getElem?_append_left (by simp [below])]; simp [below]

private theorem RelocatableLayout.sections_getD_rela_at {w : WordWidth} {obj : Object}
    (layout : RelocatableLayout w obj) {k : Nat} (ge : obj.sections.length ≤ k)
    (lt : k < obj.sections.length + (withRelocs obj).length) :
    layout.sections.getD k default =
      relaEntry w obj ((withRelocs obj).getD (k - obj.sections.length) default) := by
  have h := layout.sections_getD_rela (j := k - obj.sections.length) (by omega)
  rwa [Nat.add_sub_cancel' ge] at h

private theorem RelocatableLayout.sections_getD_tail {w : WordWidth} {obj : Object}
    (layout : RelocatableLayout w obj) (t : Nat) :
    layout.sections.getD (obj.sections.length + (withRelocs obj).length + t) default =
      ((tailSections w obj).take 3 ++ layout.extra ++
            ([{ name := ".shstrtab", type := shtStrtab, flags := 0, align := 1,
                body := layout.names.bytes, size := layout.names.bytes.length }] :
              List SectionEntry)).getD t default := by
  rw [layout.sections_eq]; simp only [List.getD_eq_getElem?_getD, List.append_assoc]
  rw [List.getElem?_append_right (by simp; omega), List.getElem?_append_right (by simp; omega)]
  simp only [List.length_map]
  rw [show obj.sections.length + (withRelocs obj).length + t - obj.sections.length -
      (withRelocs obj).length = t by omega]

private theorem RelocatableLayout.sections_getD_symtab {w : WordWidth} {obj : Object}
    (layout : RelocatableLayout w obj) :
    layout.sections.getD (obj.sections.length + (withRelocs obj).length + 1) default =
      { name := ".symtab", type := shtSymtab, flags := 0,
        link := obj.sections.length + (withRelocs obj).length + 3,
        info := 1 + localCount obj, align := wordAlign w, entsize := symEntrySize w,
        body := symbolTable w obj, size := (symbolTable w obj).length } := by
  rw [layout.sections_getD_tail]; simp [tailSections]

private theorem RelocatableLayout.sections_getD_strtab {w : WordWidth} {obj : Object}
    (layout : RelocatableLayout w obj) :
    layout.sections.getD (obj.sections.length + (withRelocs obj).length + 2) default =
      { name := ".strtab", type := shtStrtab, flags := 0, align := 1,
        body := (symbolNames obj).bytes, size := (symbolNames obj).bytes.length } := by
  rw [layout.sections_getD_tail]; simp [tailSections]

private theorem RelocatableLayout.sections_getD_extra {w : WordWidth} {obj : Object}
    (layout : RelocatableLayout w obj) {d : Nat} (hd : d < layout.extra.length) :
    layout.sections.getD (obj.sections.length + (withRelocs obj).length + (d + 3)) default =
      layout.extra.getD d default := by
  rw [layout.sections_getD_tail]; simp only [List.getD_eq_getElem?_getD, List.append_assoc]
  rw [List.getElem?_append_right (by simp [tailSections]),
    List.getElem?_append_left (by simp [tailSections, hd])]; simp [tailSections]

private theorem RelocatableLayout.sections_getD_shstrtab {w : WordWidth} {obj : Object}
    (layout : RelocatableLayout w obj) :
    layout.sections.getD (obj.sections.length + (withRelocs obj).length + 3 + layout.extra.length) default =
      { name := ".shstrtab", type := shtStrtab, flags := 0, align := 1,
        body := layout.names.bytes, size := layout.names.bytes.length } := by
  rw [show obj.sections.length + (withRelocs obj).length + 3 + layout.extra.length =
      obj.sections.length + (withRelocs obj).length + (3 + layout.extra.length) by omega,
    layout.sections_getD_tail]
  simp only [List.getD_eq_getElem?_getD, List.append_assoc]
  rw [List.getElem?_append_right (by simp [tailSections]), List.getElem?_append_right (by simp [tailSections])]
  simp [tailSections]

private theorem RelocatableLayout.names_holds {w : WordWidth} {obj : Object}
    (layout : RelocatableLayout w obj) :
    layout.names.Holds (layout.sections.map SectionEntry.name) := by
  rw [layout.names_eq]; exact StringTable.build_holds _

private theorem RelocatableLayout.header_eq_at {w : WordWidth} {obj : Object}
    (layout : RelocatableLayout w obj) {k : Nat} (inRange : k < layout.placed.length) :
    layout.headers.getD k default =
      let sec := layout.sections.getD k default
      { name := layout.names.offset k, type := sec.type, flags := sec.flags,
        offset := layout.placed[k].offset, size := sec.size, link := sec.link,
        info := sec.info, align := max sec.align 1 } := by
  rw [← layout.placed_entry inRange]
  simp [RelocatableLayout.headers, List.getD_eq_getElem?_getD, inRange, PlacedSection.header]

private theorem RelocatableLayout.tail_spec {w : WordWidth} {obj : Object}
    (layout : RelocatableLayout w obj) (fits : layout.Fits) {k : Nat}
    (ge : obj.sections.length + (withRelocs obj).length ≤ k)
    (lt : k < layout.placed.length) :
    let sec := layout.sections.getD k default
    isLoaded
          { name := layout.names.offset k, type := sec.type, flags := sec.flags,
            offset := layout.placed[k].offset, size := sec.size, link := sec.link,
            info := sec.info, align := max sec.align 1 } =
        false ∧
      ¬(sec.type = shtRela ∧ ((List.range obj.sections.length).map (· + 1)).contains sec.info) ∧
      sec.type < 2 ^ 32 ∧
      sec.flags < 256 ^ wordBytes w ∧
      sec.link < 2 ^ 32 ∧
      max sec.align 1 < 256 ^ wordBytes w ∧
      sec.size = sec.body.length ∧
      (k ≠ obj.sections.length + (withRelocs obj).length + 1 → sec.info < 2 ^ 32) := by
  have lenPlaced := layout.placed_length
  have count := fits.wellFormed.count
  have relocs := withRelocs_length_le obj
  have hZero : (0 : Nat) < 256 ^ wordBytes w := by cases w <;> simp [wordBytes]
  have hOne : (1 : Nat) < 256 ^ wordBytes w := by cases w <;> simp [wordBytes]
  have hAlign : max (wordAlign w) 1 < 256 ^ wordBytes w := by cases w <;> simp [wordAlign, wordBytes]
  dsimp only
  by_cases hGnu : k = obj.sections.length + (withRelocs obj).length
  · subst hGnu; have hSec := layout.sections_getD_tail 0; rw [Nat.add_zero] at hSec; rw [hSec]
    simp [tailSections, isLoaded, shtProgbits, shtRela, hZero, hOne] <;> omega
  · by_cases hSym : k = obj.sections.length + (withRelocs obj).length + 1
    · subst hSym; rw [layout.sections_getD_symtab]
      simp [isLoaded, shtSymtab, shtProgbits, shtNobits, shtRela, symbolTable_length, hZero, hAlign] <;>
        omega
    · by_cases hStr : k = obj.sections.length + (withRelocs obj).length + 2
      · subst hStr; rw [layout.sections_getD_strtab]
        simp [isLoaded, shtStrtab, shtProgbits, shtNobits, shtRela, hZero, hOne] <;> omega
      · by_cases hExtra : k < obj.sections.length + (withRelocs obj).length + 3 + layout.extra.length
        · let d := k - (obj.sections.length + (withRelocs obj).length + 3)
          have dLt : d < layout.extra.length := by omega
          have hSec := layout.sections_getD_extra dLt
          rw [show obj.sections.length + (withRelocs obj).length + (d + 3) = k by omega] at hSec
          rw [hSec]
          obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := fits.extraOk (layout.extra.getD d default)
            (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem dLt]; exact List.getElem_mem dLt)
          exact ⟨by simpa [isLoaded] using h1, h2, h3, h4, h5, h7, h8, fun _ => h6⟩
        · have hSh : k = obj.sections.length + (withRelocs obj).length + 3 + layout.extra.length := by
            omega
          subst hSh; rw [layout.sections_getD_shstrtab]
          simp [isLoaded, shtStrtab, shtProgbits, shtNobits, shtRela, hZero, hOne] <;> omega

private theorem RelocatableLayout.headers_fit {w : WordWidth} {obj : Object}
    (layout : RelocatableLayout w obj) (fits : layout.Fits) {k : Nat}
    (inRange : k < layout.placed.length) :
    (layout.placed[k].header (layout.names.offset k)).Fits w := by
  have wellFormed := fits.wellFormed
  have relocsLe := withRelocs_length_le obj
  have lenPlaced := layout.placed_length
  have count := wellFormed.count
  have fileLt := fits.fileSize
  have h2_32 : 2 ^ 32 ≤ 256 ^ wordBytes w := by cases w <;> simp [wordBytes]
  have fileLeWord : layout.bytes.length < 256 ^ wordBytes w := by omega
  have symBound : obj.symbols.length < 2 ^ 32 := by
    cases hW : obj.machine.width
    · have := wellFormed.symCount hW; omega
    · have hSymMul : obj.symbols.length + 1 ≤ (obj.symbols.length + 1) * symEntrySize w :=
        Nat.le_mul_of_pos_right _ (by cases w <;> decide)
      have symLe := layout.body_le (k := obj.sections.length + (withRelocs obj).length + 1) (by omega)
      rw [layout.sections_getD_symtab, symbolTable_length] at symLe
      omega
  have shstrLe := layout.body_le
    (k := obj.sections.length + (withRelocs obj).length + 3 + layout.extra.length) (by omega)
  rw [layout.sections_getD_shstrtab] at shstrLe
  dsimp only at shstrLe
  have inFile := layout.body_le inRange
  have nameIn :=
    StringTable.offset_lt layout.names_holds k
      (by rw [List.length_map, layout.sections_length]; exact inRange)
  simp only [SectionHeader.Fits, PlacedSection.header, layout.placed_entry inRange]
  refine ⟨by omega, ?_⟩
  by_cases hOwn : k < obj.sections.length
  · rw [layout.sections_getD_own hOwn] at inFile ⊢
    have eq : obj.sections.getD k default = obj.sections[k] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hOwn]; rfl
    obtain ⟨-, align, size, -⟩ := wellFormed.sections _ (List.getElem_mem hOwn)
    have alignLt : obj.sections[k].align < 256 ^ wordBytes w := by
      have hB : ∀ m : Machine, wordBound m = 256 ^ wordBytes m.width := fun m => by cases m <;> decide
      rw [← fits.width]; exact (hB obj.machine) ▸ align
    have hAlignMax : max obj.sections[k].align 1 < 256 ^ wordBytes w := by
      have h1 : 1 < 256 ^ wordBytes w := by cases w <;> simp [wordBytes]
      omega
    have hKind :=
      (fun x : SectionKind => by cases x <;> decide :
          ∀ x, shtNobits < 2 ^ 32 ∧ shtProgbits < 2 ^ 32 ∧ sectionFlags x < 2 ^ 32)
        obj.sections[k].kind
    have hFlags : sectionFlags obj.sections[k].kind < 256 ^ wordBytes w := by
      cases w <;> simp [wordBytes] <;> omega
    simp only [objectSection, eq] at inFile ⊢
    split <;> dsimp only <;>
      exact ⟨by first | exact hKind.1 | exact hKind.2.1, hFlags, by omega, by omega, by decide,
        by decide, hAlignMax⟩
  · by_cases hRela : k < obj.sections.length + (withRelocs obj).length
    · rw [layout.sections_getD_rela_at (by omega) hRela] at inFile ⊢
      have := withRelocs_getD_lt (obj := obj) (j := k - obj.sections.length) (by omega)
      have hAlign : max (wordAlign w) 1 < 256 ^ wordBytes w := by
        cases w <;> simp [wordAlign, wordBytes]
      have hRelaFlag : (0x40 : Nat) < 256 ^ wordBytes w := by cases w <;> simp [wordBytes]
      simp only [relaEntry, shtRela] at inFile ⊢
      exact ⟨by decide, hRelaFlag, by omega, by omega, by omega, by omega, hAlign⟩
    · obtain ⟨_, _, ht, hf, hl, ha, hs, hi⟩ := layout.tail_spec fits (by omega) inRange
      rw [hs]
      by_cases hSym : k = obj.sections.length + (withRelocs obj).length + 1
      · subst hSym; rw [layout.sections_getD_symtab] at inFile hf ha ⊢
        dsimp only at hf ha
        have := List.length_filter_le (fun sym => !elfGlobal sym) obj.symbols
        simp only [shtSymtab, localCount, symbolTable_length] at inFile this ⊢
        have hSymSize : 1 ≤ symEntrySize w := by cases w <;> decide
        have hSymMul : obj.symbols.length + 1 ≤ (obj.symbols.length + 1) * symEntrySize w :=
          Nat.le_mul_of_pos_right _ hSymSize
        exact ⟨by decide, hf, by omega, by omega, by omega, by omega, ha⟩
      · exact ⟨ht, hf, by omega, by omega, hl, hi hSym, ha⟩

private theorem RelocatableLayout.isLoaded_eq {w : WordWidth} {obj : Object}
    (layout : RelocatableLayout w obj) (fits : layout.Fits) {k : Nat}
    (inRange : k < layout.placed.length) :
    isLoaded (layout.headers.getD k default) = decide (k < obj.sections.length) := by
  rw [layout.header_eq_at inRange]
  by_cases hOwn : k < obj.sections.length
  · rw [layout.sections_getD_own hOwn]
    have h1 :=
      ((fun x : SectionKind => by cases x <;> decide : ∀ x, sectionFlags x / 2 % 2 = 1)
        (obj.sections.getD k default).kind)
    simp only [isLoaded, objectSection, hOwn, decide_true, List.getD_eq_getElem?_getD] at h1 ⊢
    split <;> simp [h1]
  · simp only [hOwn, decide_false]
    by_cases hRela : k < obj.sections.length + (withRelocs obj).length
    · rw [layout.sections_getD_rela_at (by omega) hRela]
      simp [isLoaded, relaEntry, shtRela, shtProgbits, shtNobits]
    · exact (layout.tail_spec fits (by omega) inRange).1

private theorem RelocatableLayout.find_symtab {w : WordWidth} {obj : Object}
    (layout : RelocatableLayout w obj) :
    (default :: layout.headers).find? (fun header => header.type = shtSymtab) =
      some (layout.headers.getD (obj.sections.length + (withRelocs obj).length + 1) default) := by
  have lenPlaced := layout.placed_length
  have symtabInRange : obj.sections.length + (withRelocs obj).length + 1 < layout.placed.length := by omega
  rw [List.find?_cons]; conv => lhs; rw [← map_range_getD layout.headers]
  rw [show layout.headers.length = layout.placed.length by simp [RelocatableLayout.headers],
    List.find?_map, find?_range symtabInRange]
  · simp [show decide ((default : SectionHeader).type = shtSymtab) = false by decide]
  · simp only [Function.comp, layout.header_eq_at symtabInRange, layout.sections_getD_symtab]; decide
  · intro k hk
    simp only [Function.comp, layout.header_eq_at (by omega : k < layout.placed.length)]
    by_cases hOwn : k < obj.sections.length
    · rw [layout.sections_getD_own hOwn]
      simp only [objectSection]; split <;> simp [shtNobits, shtProgbits, shtSymtab]
    · by_cases hRela : k < obj.sections.length + (withRelocs obj).length
      · rw [layout.sections_getD_rela_at (by omega) hRela]; simp [relaEntry, shtRela, shtSymtab]
      · have hGnu : k = obj.sections.length + (withRelocs obj).length := by omega
        subst hGnu; have hSec := layout.sections_getD_tail 0
        rw [Nat.add_zero] at hSec; rw [hSec]; simp [tailSections, shtProgbits, shtSymtab]

private theorem RelocatableLayout.filter_rela {w : WordWidth} {obj : Object}
    (layout : RelocatableLayout w obj) (fits : layout.Fits) :
    (default :: layout.headers).filter
        (fun header => decide (header.type = shtRela) &&
          ((List.range obj.sections.length).map (· + 1)).contains header.info) =
      (List.range (withRelocs obj).length).map fun j =>
        layout.headers.getD (obj.sections.length + j) default := by
  have lenPlaced := layout.placed_length
  rw [List.filter_cons]; conv => lhs; rw [← map_range_getD layout.headers]
  rw [show layout.headers.length = layout.placed.length by simp [RelocatableLayout.headers],
    List.filter_map,
    filter_range_interval (m := obj.sections.length) (r := (withRelocs obj).length) (by omega)]
  · simp [show decide ((default : SectionHeader).type = shtRela) = false by decide, Function.comp_def]
  · intro k inRange
    simp only [Function.comp, layout.header_eq_at inRange]
    by_cases hOwn : k < obj.sections.length
    · rw [layout.sections_getD_own hOwn]
      simp only [objectSection]; split <;> simp [shtNobits, shtProgbits, shtRela] <;> omega
    · by_cases hRela : k < obj.sections.length + (withRelocs obj).length
      · rw [layout.sections_getD_rela_at (by omega) hRela]
        have := withRelocs_getD_lt (obj := obj) (j := k - obj.sections.length) (by omega)
        simp only [List.getD_eq_getElem?_getD] at this; simp [relaEntry, this]; omega
      · have hNoRela := (layout.tail_spec fits (by omega) inRange).2.1
        simp only [show ¬(obj.sections.length ≤ k ∧ k < obj.sections.length + (withRelocs obj).length) by omega,
          decide_false, Bool.and_eq_false_iff, decide_eq_false_iff_not]
        by_cases ht : (layout.sections.getD k default).type = shtRela
        · exact .inr (Bool.eq_false_of_ne_true fun hCont => hNoRela ⟨ht, hCont⟩)
        · exact .inl ht

private theorem RelocatableLayout.drop_section {w : WordWidth} {obj : Object}
    (layout : RelocatableLayout w obj) {k : Nat} (inRange : k < layout.placed.length) :
    ∃ rest,
      layout.bytes.drop (layout.headers.getD k default).offset =
        (layout.sections.getD k default).body ++ rest := by
  obtain ⟨before, tail, split, length⟩ := layout.bytes_section (List.getElem_mem inRange)
  refine ⟨tail, ?_⟩
  rw [layout.header_eq_at inRange, ← layout.placed_entry inRange, split, ← length,
    List.append_assoc, List.drop_left]

private theorem RelocatableLayout.contents_eq {w : WordWidth} {obj : Object}
    (layout : RelocatableLayout w obj) {k : Nat} (inRange : k < layout.placed.length)
    (sized : (layout.sections.getD k default).size = (layout.sections.getD k default).body.length) :
    contents layout.bytes (layout.headers.getD k default) =
      (layout.sections.getD k default).body := by
  obtain ⟨rest, dropped⟩ := layout.drop_section inRange
  rw [contents, dropped, layout.header_eq_at inRange]; simp only [sized, List.take_left]

private theorem RelocatableLayout.sec_read {w : WordWidth} {obj : Object}
    (layout : RelocatableLayout w obj) (fits : layout.Fits) {k : Nat}
    (own : k < obj.sections.length) :
    (do
        let header := layout.headers.getD k default
        let name ← readName layout.names.bytes header.name
        pure
            { name := name, kind := sectionKind header, align := header.align,
              bytes :=
                if header.type = shtNobits then zeros header.size
                else contents layout.bytes header } :
        Except String Section) =
      .ok { obj.sections[k] with align := max obj.sections[k].align 1 } := by
  have lenPlaced := layout.placed_length
  have inRange : k < layout.placed.length := by omega
  have secEq := layout.sections_getD_own own
  obtain ⟨tail, named⟩ :=
    layout.names_holds.2 k (by rw [List.length_map, layout.sections_length]; exact inRange)
  have objK : obj.sections.getD k default = obj.sections[k] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem own]; rfl
  rw [List.getElem_map, List.getElem_eq_getD default, secEq, objK, objectSection_name] at named
  rw [objK] at secEq
  refine readRelocatableSection_eq fits.wellFormed own (offset := layout.placed[k].offset)
    (by rw [layout.header_eq_at inRange]; exact ⟨tail, by simpa [cString, List.append_assoc] using named⟩)
    (by rw [layout.header_eq_at inRange, secEq]; simp [objectSection]; split <;> simp)
    (fun hNotBss => by
      have hCont := layout.contents_eq inRange
        (by rw [secEq]; cases hk : obj.sections[k].kind <;> simp [objectSection, hk]; contradiction)
      rw [layout.header_eq_at inRange, secEq] at hCont ⊢
      cases hk : obj.sections[k].kind <;> simp [objectSection, hk] at hCont ⊢
      all_goals first | exact absurd hk hNotBss | exact hCont)

private theorem RelocatableLayout.syms_read {w : WordWidth} {obj : Object}
    (layout : RelocatableLayout w obj) (fits : layout.Fits) :
    let symtab := layout.headers.getD (obj.sections.length + (withRelocs obj).length + 1) default
    List.filterMapM
        (fun i => do
          let sym ← readSymbol w layout.bytes
            (contents layout.bytes ((default :: layout.headers).getD symtab.link default))
            ((List.range obj.sections.length).map (· + 1)) (symtab.offset + i * symEntrySize w)
          pure (sym.map ((i, ·))))
        ((List.range (symtab.size / symEntrySize w)).drop 1) =
      .ok (((List.range obj.symbols.length).map (· + 1)).map fun i =>
        (i, { (orderedSymbols obj).getD (i - 1) default with
          global := elfGlobal ((orderedSymbols obj).getD (i - 1) default) })) := by
  intro symtab
  have lenPlaced := layout.placed_length
  have symtabInRange : obj.sections.length + (withRelocs obj).length + 1 < layout.placed.length := by omega
  have strtabInRange : obj.sections.length + (withRelocs obj).length + 2 < layout.placed.length := by omega
  have hSymHdr :
      symtab =
        { name := layout.names.offset (obj.sections.length + (withRelocs obj).length + 1),
          type := shtSymtab, flags := 0,
          offset := layout.placed[obj.sections.length + (withRelocs obj).length + 1].offset,
          size := (symbolTable w obj).length, link := obj.sections.length + (withRelocs obj).length + 3,
          info := 1 + localCount obj, align := max (wordAlign w) 1 } := by
    simp only [symtab, layout.header_eq_at symtabInRange, layout.sections_getD_symtab]
  have hStrContents : contents layout.bytes ((default :: layout.headers).getD symtab.link default) =
      (symbolNames obj).bytes := by
    rw [hSymHdr, List.getD_cons_succ]
    have hStr := layout.contents_eq strtabInRange (by rw [layout.sections_getD_strtab])
    rwa [layout.sections_getD_strtab] at hStr
  obtain ⟨restSym, tableDrop⟩ := layout.drop_section symtabInRange
  rw [layout.sections_getD_symtab] at tableDrop
  have strtabLe := layout.body_le strtabInRange; rw [layout.sections_getD_strtab] at strtabLe
  dsimp only at strtabLe; have fileLt := fits.fileSize
  have hRead := readSymbolTable_eq fits.wellFormed (headers := layout.headers) (symtab := symtab)
    (rest := restSym) hStrContents (fits.width.symm ▸ tableDrop) (by simp [hSymHdr, fits.width]) (by omega)
  simpa only [fits.width] using hRead

private theorem RelocatableLayout.relocs_read {w : WordWidth} {obj : Object}
    (layout : RelocatableLayout w obj) (fits : layout.Fits) :
    List.mapM
        (fun rela => do
          let sectionIdx ← objectIndex ((List.range obj.sections.length).map (· + 1)) rela.info
          (List.range (rela.size / relaEntrySize w)).mapM fun i =>
              readReloc w obj.machine layout.bytes
                ((List.range obj.symbols.length).map (· + 1)) sectionIdx
                (rela.offset + i * relaEntrySize w))
        ((List.range (withRelocs obj).length).map fun j =>
          layout.headers.getD (obj.sections.length + j) default) =
      .ok
        ((List.range (withRelocs obj).length).map fun j =>
          relocsOf obj ((withRelocs obj).getD j default).1) := by
  have lenPlaced := layout.placed_length
  have hRead := readRelocs_eq fits.wellFormed
    (file := layout.bytes) (headers := layout.headers)
    fun j below => by
      have inRange : obj.sections.length + j < layout.placed.length := by omega
      have entryEq := layout.sections_getD_rela below
      have hHdr := layout.header_eq_at inRange
      obtain ⟨restRela, tableRela⟩ := layout.drop_section inRange
      rw [entryEq] at hHdr tableRela
      simp only [relaEntry, fits.width] at hHdr tableRela ⊢
      exact ⟨by rw [hHdr], by rw [hHdr], restRela, by simpa [hHdr] using tableRela⟩
  simpa only [fits.width] using hRead

private theorem RelocatableLayout.readRelocatableOf_eq {w : WordWidth} {obj : Object}
    (layout : RelocatableLayout w obj) (fits : layout.Fits) :
    readRelocatableOf w layout.bytes = .ok (normalize obj) := by
  have lenPlaced := layout.placed_length
  have count := fits.sectionCount
  have fileLt := fits.fileSize
  have shstrIdx : obj.sections.length + (withRelocs obj).length + 3 + layout.extra.length <
      layout.placed.length := by omega
  have hHeadersLen : layout.headers.length = layout.placed.length := by simp [RelocatableLayout.headers]
  have hMagic : layout.bytes.take 8 = (ident w).take 8 := by rw [layout.bytes_eq, FileHeader.read_magic]
  have hShoffFits : layout.headersOffset < 256 ^ wordBytes w := by
    have h := congrArg List.length layout.bytes_drop_headers
    simp only [layout.headerTable_eq, List.length_append, zeros, List.length_replicate,
      List.length_drop] at h
    have hSecPos : 0 < sectionHeaderSize w := by cases w <;> decide
    have h232 : 2 ^ 32 ≤ 256 ^ wordBytes w := by cases w <;> simp [wordBytes]
    omega
  have hLoaded :
      (List.range (layout.headers.length + 1)).filter
          (fun i => isLoaded ((default :: layout.headers).getD i default)) =
        (List.range obj.sections.length).map (· + 1) := by
    rw [hHeadersLen, List.range_succ_eq_map, List.filter_cons, List.filter_map]
    simp only [List.getD_cons_zero, show isLoaded default = false by decide, Bool.false_eq_true,
      ite_false, List.getD_cons_succ, Function.comp_def]
    rw [filter_range_interval (m := 0) (r := obj.sections.length) (by omega)
        (fun k hk => by rw [layout.isLoaded_eq fits hk]; simp)]
    simp [Nat.add_comm]
  rw [show readRelocatableOf w layout.bytes = readRelocatableOf obj.machine.width layout.bytes by
      rw [fits.width]]
  exact readRelocatableOf_eq_normalize (headersOffset := layout.headersOffset) (fits.width.symm ▸ hMagic)
    (by rw [layout.bytes_eq, FileHeader.read_fileType _ w _ (by rw [layout.header_eq]; simp), layout.header_eq])
    (by rw [layout.bytes_eq, FileHeader.read_machine, layout.header_eq])
    (by rw [layout.bytes_eq]; simpa [shoffOffset, wordBytes, fits.width, layout.header_eq] using
        FileHeader.read_shoff layout.header w _ (by rw [layout.header_eq]; exact hShoffFits))
    (by rw [layout.bytes_eq, hHeadersLen]; simpa [shnumOffset, fits.width, layout.header_eq] using
        FileHeader.read_shnum layout.header w _ (by rw [layout.header_eq]; exact count))
    (by rw [layout.bytes_eq, hHeadersLen]; simpa [shstrndxOffset, fits.width, layout.header_eq] using
        FileHeader.read_shstrndx layout.header w _ (by rw [layout.header_eq]; dsimp; omega))
    (by
      rw [hHeadersLen]
      have hTbl : (List.range (layout.placed.length + 1)).map (fun i =>
          readSectionHeader w layout.bytes (layout.headersOffset + i * sectionHeaderSize w)) =
          default :: layout.headers :=
        readSectionHeaders_of_table (layout.headerTable_eq ▸ layout.bytes_drop_headers)
          (fun _ inRange => layout.headers_fit fits inRange)
      simpa only [fits.width] using hTbl)
    (by
      rw [hHeadersLen, lenPlaced, List.getD_cons_succ]
      have h := layout.contents_eq shstrIdx (by rw [layout.sections_getD_shstrtab])
      rwa [layout.sections_getD_shstrtab] at h)
    hLoaded (layout.sec_read fits) layout.find_symtab (layout.filter_rela fits)
    (by simpa only [← fits.width] using layout.syms_read fits)
    (by simpa only [← fits.width] using layout.relocs_read fits)

/-- Reading a relocatable ELF file built from a `RelocatableLayout` that satisfies `Fits`
ignores all non-loaded extra sections and returns `normalize obj`. -/
public theorem RelocatableLayout.readRelocatable_eq {w : WordWidth} {obj : Object}
    (layout : RelocatableLayout w obj) (fits : layout.Fits) :
    readRelocatable layout.bytes = .ok (normalize obj) := by
  have hMagic : layout.bytes.take 8 = (ident w).take 8 := by
    rw [layout.bytes_eq, FileHeader.read_magic]
  have hReadOf := layout.readRelocatableOf_eq fits
  match w, layout, fits, hMagic, hReadOf with
  | .w32, _, _, hMagic, hReadOf =>
    rw [readRelocatable, hMagic]; exact hReadOf
  | .w64, _, _, hMagic, hReadOf =>
    have hEq : (ident .w64).take 8 = (ident .w32).take 8 ↔ False := by decide
    rw [readRelocatable, hMagic]; simp only [hEq, ite_false]; exact hReadOf

private def elfLayout (obj : Object) : RelocatableLayout obj.machine.width obj where
  extra := []
  sections := fileSections obj.machine.width obj
  names := sectionNames obj.machine.width obj
  placed := placedFile obj.machine.width obj
  headersOffset := headersOffset obj.machine.width obj
  headerTable := headerTable obj.machine.width obj
  header := relocatableHeader obj.machine.width obj
  bytes := relocatableBytes obj
  sections_eq := by
    unfold fileSections tailSections
    simp [List.append_assoc]
  names_eq := by
    unfold sectionNames fileSections tailSections
    simp [List.map_append, List.append_assoc]
  placed_eq := rfl
  headersOffset_eq := rfl
  headerTable_eq := rfl
  header_eq := rfl
  bytes_eq := rfl

private theorem elfLayout_fits {obj : Object} (wellFormed : WellFormed obj) :
    (elfLayout obj).Fits := by
  have hLen := (elfLayout obj).placed_length
  have hCount := wellFormed.count
  have hRelocs := withRelocs_length_le obj
  exact
    { width := rfl
      wellFormed
      sectionCount := by dsimp [elfLayout] at hLen ⊢; omega
      fileSize := wellFormed.file
      extraOk := by simp [elfLayout] }

/-- The contents of each placed section lie in an object's ELF file at the section's offset. -/
public theorem relocatableBytes_section {obj : Object} {placed : PlacedSection}
    (mem : placed ∈ placedFile obj.machine.width obj) :
    ∃ before tail : List UInt8,
      relocatableBytes obj = before ++ placed.entry.body ++ tail ∧
        before.length = placed.offset :=
  (elfLayout obj).bytes_section mem

/-- An object's ELF section header table starts at the offset its file header names. -/
public theorem relocatableBytes_drop_headers (obj : Object) :
    (relocatableBytes obj).drop (headersOffset obj.machine.width obj) =
      headerTable obj.machine.width obj :=
  (elfLayout obj).bytes_drop_headers

/-- The bytes of an object's ELF file from a section's offset start with the section's contents. -/
public theorem drop_section {obj : Object} {k : Nat}
    (inRange : k < (placedFile obj.machine.width obj).length) :
    ∃ rest,
      (relocatableBytes obj).drop
          ((fileHeaders obj.machine.width obj).getD k default).offset =
        ((fileSections obj.machine.width obj).getD k default).body ++ rest :=
  (elfLayout obj).drop_section inRange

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
      .ok { obj.sections[k] with align := max obj.sections[k].align 1 } :=
  (elfLayout obj).sec_read (elfLayout_fits wellFormed) own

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
              global := elfGlobal ((orderedSymbols obj).getD (i - 1) default) })) :=
  (elfLayout obj).syms_read (elfLayout_fits wellFormed)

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
          relocsOf obj ((withRelocs obj).getD j default).1) :=
  (elfLayout obj).relocs_read (elfLayout_fits wellFormed)

/-- Reading the relocatable file the writer gives for a well-formed object with `readRelocatableOf`
gives the object in the form the writer stores it. -/
public theorem readRelocatableOf_relocatableBytes {obj : Object} (wellFormed : WellFormed obj) :
    readRelocatableOf obj.machine.width (relocatableBytes obj) = .ok (normalize obj) :=
  (elfLayout obj).readRelocatableOf_eq (elfLayout_fits wellFormed)

/-- **Reading the ELF relocatable file the writer gives for a well-formed object gives the object
in the form the writer stores it**: local symbols first, imports global, relocations grouped by
section and renumbered with the symbols, and every alignment at least one. -/
public theorem readRelocatable_relocatableBytes {obj : Object} (wellFormed : WellFormed obj) :
    readRelocatable (relocatableBytes obj) = .ok (normalize obj) :=
  (elfLayout obj).readRelocatable_eq (elfLayout_fits wellFormed)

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

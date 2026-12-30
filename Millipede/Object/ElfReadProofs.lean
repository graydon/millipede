module

public import Millipede.Object.ElfLoadProofs
import Millipede.Object.LinkProofs
import Millipede.Object.WireProofs

/-!
# Proofs about the reader

The headline is `readRelocatable_relocatableBytes`: reading the ELF relocatable file the writer
gives for a well-formed object gives the object in the form the writer stores it, `normalize`.

The proof follows the reader through the file generically over `WordWidth` using `WireProofs`:
`elfPlacement` lifts section placement to `Wire.Placement`, `RelocatableLayout.headers_read` reads
back the section header table via `RecordTableView.Valid.drop_at`, `RelocatableLayout.sec_read`
reads each loaded section, `RelocatableLayout.syms_read` reads the symbol table via
`range_filterMapM_some_ok` and `StringTable.build_read_at`, `RelocatableLayout.relocs_read` reads
the `.rela.*` tables via `RecordTableView.Valid.mapM_ok`, and
`RelocatableLayout.readRelocatableOf_eq` closes via `Wire.RelocRoundTrip.ok`.
-/

namespace Millipede.Elf

open Millipede.Obj Millipede.Bytes Millipede.Loader Millipede.Wire

/-! ## Where the writer puts the sections -/

private def elfPlacement : Placement SectionEntry :=
  { nextOffset := fun pos entry => alignUp pos entry.align, bodyOf := SectionEntry.body }

private theorem elfPlacement_mono : elfPlacement.Monotone := fun pos entry =>
  le_alignUp pos entry.align

private theorem placeSections_eq (pos : Nat) (entries : List SectionEntry) :
    placeSections pos entries =
      (elfPlacement.place pos entries).map fun p => ⟨p.item, p.offset⟩ := by
  induction entries generalizing pos <;> simp_all [placeSections, Placement.place, elfPlacement]

private theorem placedBodies_eq (pos : Nat) (entries : List SectionEntry) :
    placedBodies pos (placeSections pos entries) =
      elfPlacement.bodies pos (elfPlacement.place pos entries) := by
  induction entries generalizing pos <;>
    simp_all [placeSections, placedBodies, Placement.place, Placement.bodies, elfPlacement]

private theorem placedEnd_eq (pos : Nat) (entries : List SectionEntry) :
    placedEnd pos (placeSections pos entries) =
      elfPlacement.endPos pos (elfPlacement.place pos entries) := by
  induction entries generalizing pos <;>
    simp_all [placeSections, placedEnd, Placement.place, Placement.endPos, elfPlacement]

private theorem placeSections_entries (pos : Nat) (entries : List SectionEntry) :
    (placeSections pos entries).map PlacedSection.entry = entries := by
  rw [placeSections_eq, List.map_map]
  exact elfPlacement.place_items pos entries

private theorem placedBodies_length (pos : Nat) (entries : List SectionEntry) :
    pos + (placedBodies pos (placeSections pos entries)).length =
      placedEnd pos (placeSections pos entries) := by
  rw [placedBodies_eq, placedEnd_eq]
  exact elfPlacement.bodies_length elfPlacement_mono pos entries

private theorem placedBodies_split {pos : Nat} {entries : List SectionEntry}
    {placed : PlacedSection} (mem : placed ∈ placeSections pos entries) :
    ∃ before tail : List UInt8,
      placedBodies pos (placeSections pos entries) = before ++ placed.entry.body ++ tail ∧
        pos + before.length = placed.offset := by
  rw [placeSections_eq, List.mem_map] at mem
  obtain ⟨p, hp, rfl⟩ := mem
  rw [placedBodies_eq]
  exact elfPlacement.bodies_split elfPlacement_mono hp

/-! ## Section headers -/

-- The proofs index the sections of a file with `getD`, which needs a default section.
deriving instance Inhabited for SectionEntry, PlacedSection

private def PlacedSection.header (nameOffset : Nat) (placed : PlacedSection) : SectionHeader :=
  { name := nameOffset, type := placed.entry.type, flags := placed.entry.flags,
    offset := placed.offset, size := placed.entry.size, link := placed.entry.link,
    info := placed.entry.info, align := max placed.entry.align 1 }

/-- Bounds ensuring every field of an ELF section header fits its wire width for `w`. This is
proof-only evidence. -/
private structure SectionHeader.Fits (w : WordWidth) (header : SectionHeader) : Prop where
  /-- the section-name string table offset fits in 32 bits -/
  name : header.name < 2 ^ 32
  /-- the section type fits in 32 bits -/
  type : header.type < 2 ^ 32
  /-- the section flags fit in `wordBytes w` bytes -/
  flags : header.flags < 256 ^ wordBytes w
  /-- the file offset fits in `wordBytes w` bytes -/
  offset : header.offset < 256 ^ wordBytes w
  /-- the section size fits in `wordBytes w` bytes -/
  size : header.size < 256 ^ wordBytes w
  /-- the linked section index fits in 32 bits -/
  link : header.link < 2 ^ 32
  /-- the info field fits in 32 bits -/
  info : header.info < 2 ^ 32
  /-- the alignment fits in `wordBytes w` bytes -/
  align : header.align < 256 ^ wordBytes w

private theorem sectionHeaderBytes_length (w : WordWidth) (nameOffset : Nat)
    (placed : PlacedSection) :
    (sectionHeaderBytes w nameOffset placed).length = sectionHeaderSize w := by
  cases w <;> simp [sectionHeaderBytes, length_le, sectionHeaderSize, wordBytes]

private theorem readSectionHeader_bytes {w : WordWidth} {nameOffset : Nat} {placed : PlacedSection}
    (fits : (placed.header nameOffset).Fits w) (rest : List UInt8) :
    readSectionHeader w (sectionHeaderBytes w nameOffset placed ++ rest) 0 =
      placed.header nameOffset := by
  have hName := fits.name
  have hType := fits.type
  have hFlags := fits.flags
  have hOffset := fits.offset
  have hSize := fits.size
  have hLink := fits.link
  have hInfo := fits.info
  have hAlign := fits.align
  cases w <;>
    ( simp only [PlacedSection.header, wordBytes,
        Nat.reducePow] at hName hType hFlags hOffset hSize hLink hInfo hAlign ⊢
      simp only [readSectionHeader, sectionHeaderBytes, wordBytes, List.append_assoc, Nat.zero_add,
        Nat.reduceMul, Nat.reduceAdd, readLe_skip_le, Nat.reduceLeDiff, Nat.reduceSub, Nat.le_refl,
        Nat.sub_self]
      rw [readLe_here_le hName, readLe_here_le hType, readLe_here_le hFlags, readLe_here_le hOffset,
        readLe_here_le hSize, readLe_here_le hLink, readLe_here_le hInfo, readLe_here_le hAlign])

private theorem readSectionHeader_null (w : WordWidth) (rest : List UInt8) :
    readSectionHeader w (zeros (sectionHeaderSize w) ++ rest) 0 = default := by
  cases w <;>
    ( simp [readSectionHeader, readLe_eq, zeros, sectionHeaderSize, wordBytes,
        Core.Layout.bytesToNat]
      rfl)

private theorem readSectionHeader_drop (w : WordWidth) (file : List UInt8) (offset : Nat) :
    readSectionHeader w file offset = readSectionHeader w (file.drop offset) 0 := by
  simp [readSectionHeader, readLe_eq, List.drop_drop, Nat.add_assoc]

/-! ## Indices and symbol order -/

private theorem filter_range_interval {p : Nat → Bool} {m r n : Nat} (within : m + r ≤ n)
    (exactly : ∀ k < n, p k = decide (m ≤ k ∧ k < m + r)) :
    (List.range n).filter p = (List.range r).map (m + ·) := by
  rw [show n = m + (r + (n - m - r)) by omega, List.range_add, List.range_add]
  simp only [List.filter_append, List.map_append, List.map_map]
  rw [List.filter_eq_nil_iff.mpr, List.filter_eq_self.mpr, List.filter_eq_nil_iff.mpr]
  · simp
  all_goals
    intro k mem
    simp only [List.mem_map, List.mem_range, Function.comp] at mem
    first
    | ( rw [exactly _ (by omega)]
        simp
        omega)
    | ( obtain ⟨j, below, rfl⟩ := mem
        rw [exactly _ (by omega)]
        simp
        try omega)

private theorem find?_range {p : Nat → Bool} {j n : Nat} (inRange : j < n) (found : p j)
    (first : ∀ k < j, p k = false) : (List.range n).find? p = some j := by
  rw [show n = j + (1 + (n - j - 1)) by omega, List.range_add, List.range_add]
  simp only [List.find?_append, List.find?_map]
  rw [List.find?_eq_none.mpr (fun k mem => by simp [first k (List.mem_range.mp mem)])]
  simp [Function.comp, found]

private theorem withRelocs_getD_lt {obj : Object} {j : Nat} (below : j < (withRelocs obj).length) :
    ((withRelocs obj).getD j default).1 < obj.sections.length := by
  obtain ⟨zipped, -⟩ := List.mem_filter.mp (List.getElem_mem below)
  obtain ⟨i, inRange, found⟩ := List.mem_iff_getElem.mp zipped
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem below, Option.getD_some, ← found]
  simp at inRange ⊢
  omega

/-- The relocation sections of an object number at most its sections. -/
public theorem withRelocs_length_le (obj : Object) :
    (withRelocs obj).length ≤ obj.sections.length := by
  simpa [withRelocs] using
    List.length_filter_le
      (fun entry : Nat × Section => obj.relocs.any fun reloc => reloc.sectionIdx = entry.1)
      ((List.range obj.sections.length).zip obj.sections)

private theorem symbolOrder_length (obj : Object) :
    (symbolOrder obj).length = obj.symbols.length := by
  have split :=
    List.length_eq_countP_add_countP (fun entry : Nat × Symbol => elfGlobal entry.2) (l :=
      (List.range obj.symbols.length).zip obj.symbols)
  simp [List.countP_eq_length_filter] at split
  simp [symbolOrder]
  omega

private theorem mem_symbolOrder {obj : Object} {index : Nat} (below : index < obj.symbols.length) :
    index ∈ symbolOrder obj := by
  have pair : (index, obj.symbols[index]) ∈ (List.range obj.symbols.length).zip obj.symbols := by
    rw [List.mem_iff_getElem]
    exact ⟨index, by simpa using below, by simp⟩
  simp only [symbolOrder, List.mem_append, List.mem_map, List.mem_filter]
  cases global : elfGlobal obj.symbols[index]
  · exact .inl ⟨_, ⟨pair, by simp [global]⟩, rfl⟩
  · exact .inr ⟨_, ⟨pair, by simp [global]⟩, rfl⟩

private theorem symbolOrder_lt {obj : Object} {index : Nat} (mem : index ∈ symbolOrder obj) :
    index < obj.symbols.length := by
  simp only [symbolOrder, List.mem_append, List.mem_map, List.mem_filter] at mem
  rcases mem with ⟨entry, ⟨zipped, -⟩, rfl⟩ | ⟨entry, ⟨zipped, -⟩, rfl⟩ <;>
    simpa using (List.of_mem_zip zipped).1

/-! ## Symbols and relocations -/

private theorem symbolBytes_length (w : WordWidth) (obj : Object) (nameOffset : Nat)
    (sym : Symbol) : (symbolBytes w obj nameOffset sym).length = symEntrySize w := by
  cases w <;> simp [symbolBytes, length_le, symEntrySize]

private theorem symbolTable_length (w : WordWidth) (obj : Object) :
    (symbolTable w obj).length = (obj.symbols.length + 1) * symEntrySize w := by
  simp [symbolTable, zeros, orderedSymbols, symbolOrder_length,
    length_flatten_records
        (fun entry : Nat × Symbol => symbolBytes w obj ((symbolNames obj).offset entry.1) entry.2)
        (fun entry => symbolBytes_length w _ _ _),
    Nat.succ_mul, Nat.add_comm]

private def relocSymBound : WordWidth → Nat
  | .w32 => 2 ^ 24
  | .w64 => 2 ^ 32

private theorem wordBound_eq (m : Machine) : wordBound m = 256 ^ wordBytes m.width := by
  cases m <;> decide

private abbrev symtabEntry (w : WordWidth) (obj : Object) : SectionEntry :=
  { name := ".symtab", type := shtSymtab, flags := 0,
    link := obj.sections.length + (withRelocs obj).length + 3, info := 1 + localCount obj,
    align := wordAlign w, entsize := symEntrySize w, body := symbolTable w obj,
    size := (symbolTable w obj).length }

private abbrev strtabEntry (obj : Object) : SectionEntry :=
  { name := ".strtab", type := shtStrtab, flags := 0, align := 1, body := (symbolNames obj).bytes,
    size := (symbolNames obj).bytes.length }

private theorem symbols_lt {obj : Object} (wellFormed : WellFormed obj) :
    obj.symbols.length < relocSymBound obj.machine.width := by
  cases h : obj.machine.width
  · simpa [relocSymBound, h] using wellFormed.symCount h
  · have hIn : symtabEntry .w64 obj ∈ (placedFile .w64 obj).map PlacedSection.entry := by
      rw [placedFile, placeSections_entries]
      simp [fileSections, tailSections, symtabEntry]
    obtain ⟨p, hp, hEq⟩ := List.mem_map.mp hIn
    obtain ⟨_, _, hSplit⟩ := placedBodies_split hp
    have hLen : (symbolTable .w64 obj).length ≤ (relocatableBytes obj).length := by
      rw [relocatableBytes, h, placedFile, hSplit.1, hEq]
      simp
      omega
    have := wellFormed.file
    rw [symbolTable_length, symEntrySize] at hLen
    simp only [relocSymBound]
    omega

private theorem objectSection_name (sec : Section) : (objectSection sec).name = sec.name := by
  unfold objectSection
  split <;> rfl

private theorem idxOf_succ_range {k m : Nat} (below : k < m) :
    ((List.range m).map (· + 1)).idxOf (k + 1) = k := by
  have nodup : ((List.range m).map (· + 1)).Nodup :=
    List.Pairwise.map _ (fun _ _ different => by omega) List.nodup_range
  have h := nodup.idxOf_getElem k (by simpa using below)
  simpa using h

private theorem objectIndex_succ {k m : Nat} (below : k < m) :
    objectIndex ((List.range m).map (· + 1)) (k + 1) = .ok k := by
  simp [objectIndex, idxOf_succ_range below, below, pure, Except.pure]

private theorem readSymbol_drop (w : WordWidth) (file names : List UInt8) (loaded : List Nat)
    (offset : Nat) :
    readSymbol w file names loaded offset = readSymbol w (file.drop offset) names loaded 0 := by
  cases w <;> simp [readSymbol, readRawSymbol, readLe_eq, List.drop_drop]

private theorem symbolInfo_lt (obj : Object) (sym : Symbol) : symbolInfo obj sym < 256 ^ 1 := by
  unfold symbolInfo
  cases elfGlobal sym <;> cases sym.def? <;> simp <;> split <;> decide

private theorem readSymbol_bytes {obj : Object} {sym : Symbol} {nameOffset : Nat}
    (wellFormed : WellFormed obj) (hMem : sym ∈ obj.symbols)
    (hName : nameOffset < 2 ^ 32 ∧ readName (symbolNames obj).bytes nameOffset = .ok sym.name) :
    ∀ rest,
      readSymbol obj.machine.width (symbolBytes obj.machine.width obj nameOffset sym ++ rest)
          (symbolNames obj).bytes ((List.range obj.sections.length).map (· + 1)) 0 =
        .ok (some { sym with global := elfGlobal sym }) := by
  intro rest
  have hSym := wellFormed.symbols sym hMem
  rw [wordBound_eq] at hSym
  have count := wellFormed.count
  have hVal : (sym.def?.getD (0, 0)).2 < 256 ^ wordBytes obj.machine.width := by
    cases h : sym.def? with
    | none => cases obj.machine.width <;> decide
    | some place => exact (hSym.1 place h).2
  have hShndx : (if sym.def?.isSome then (sym.def?.getD (0, 0)).1 + 1 else 0) < 256 ^ 2 := by
    cases h : sym.def? with
    | none => decide
    | some place =>
      have := (hSym.1 place h).1
      simp only [Option.isSome_some, Option.getD_some, ite_true]
      omega
  have hRaw :
    readRawSymbol obj.machine.width (symbolBytes obj.machine.width obj nameOffset sym ++ rest) 0 =
      (nameOffset, (sym.def?.getD (0, 0)).2, sym.size, symbolInfo obj sym,
        if sym.def?.isSome then (sym.def?.getD (0, 0)).1 + 1 else 0) := by
    have hInfo := symbolInfo_lt obj sym
    have hSize := hSym.2.1
    cases hW : obj.machine.width <;>
      ( simp only [hW, wordBytes, readRawSymbol, symbolBytes, List.append_assoc, Nat.zero_add,
          readLe_skip_le, Nat.reduceLeDiff, Nat.reduceSub, Nat.le_refl, Nat.sub_self,
          Prod.mk.injEq] at hVal hSize ⊢
        exact
          ⟨readLe_here_le (by omega), readLe_here_le hVal, readLe_here_le hSize,
            readLe_here_le hInfo, readLe_here_le hShndx⟩)
  rw [readSymbol, hRaw]
  cases defined : sym.def? with
  | none => simp [defined, hName.2, symbolInfo, elfGlobal, pure, Except.pure, bind, Except.bind]
  | some place =>
    obtain ⟨inObject, -⟩ := hSym.1 place defined
    have hInfo :
      symbolInfo obj sym % 16 ≠ 4 ∧
        symbolInfo obj sym % 16 ≠ 3 ∧ decide (16 ≤ symbolInfo obj sym) = elfGlobal sym := by
      simp only [symbolInfo, defined]
      cases elfGlobal sym <;> cases isTextSection obj place.1 <;> decide
    simp [hName.2, hInfo.1, hInfo.2.1, hInfo.2.2, show ¬place.1 + 1 ≥ 0xff00 by omega,
      objectIndex_succ inObject, pure, Except.pure, bind, Except.bind]

private theorem readReloc_drop {w : WordWidth} {machine : Machine} (file : List UInt8)
    (kept : List Nat) (sectionIdx offset : Nat) :
    readReloc w machine file kept sectionIdx offset =
      readReloc w machine (file.drop offset) kept sectionIdx 0 := by
  simp [readReloc, readRawReloc, readLe_eq, List.drop_drop]

private theorem relocBytes_length (w : WordWidth) (obj : Object) (reloc : Reloc) :
    (relocBytes w obj reloc).length = relaEntrySize w := by
  cases w <;> simp [relocBytes, leInt32, leInt64, length_le, relaEntrySize, wordBytes]

private theorem relocKindOf_relocType {obj : Object} {reloc : Reloc}
    (has : obj.machine.hasReloc reloc.kind) :
    relocKindOf obj.machine (relocType obj reloc) = some reloc.kind ∧
      relocType obj reloc < relocSymShift obj.machine.width := by
  unfold relocType
  cases machine : obj.machine <;> cases kind : reloc.kind <;>
    simp only [machine, kind, Machine.hasReloc, Bool.false_eq_true] at has ⊢ <;>
    (try split) <;>
    (try split) <;>
    decide

private theorem readReloc_bytes {obj : Object} {reloc : Reloc} (wellFormed : WellFormed obj)
    (hMem : reloc ∈ obj.relocs) (rest : List UInt8) :
    readReloc obj.machine.width obj.machine (relocBytes obj.machine.width obj reloc ++ rest)
        ((List.range obj.symbols.length).map (· + 1)) reloc.sectionIdx 0 =
      .ok { reloc with symbol := (symbolOrder obj).idxOf reloc.symbol } := by
  have hRel := wellFormed.relocs reloc hMem
  have hasKind := wellFormed.relocKinds reloc hMem
  have symbols := symbols_lt wellFormed
  have position : (symbolOrder obj).idxOf reloc.symbol < obj.symbols.length := by
    rw [← symbolOrder_length]
    exact List.idxOf_lt_length_of_mem (mem_symbolOrder hRel.2.1)
  have hType := (relocKindOf_relocType hasKind).2
  have hOff : reloc.offset < 256 ^ wordBytes obj.machine.width := by
    rw [← wordBound_eq obj.machine]
    exact hRel.2.2.1
  have hInfo :
    elfSymbolIndex obj reloc.symbol * relocSymShift obj.machine.width + relocType obj reloc <
      256 ^ wordBytes obj.machine.width := by
    cases hW : obj.machine.width <;>
      simp only [hW, relocSymBound, relocSymShift, wordBytes, elfSymbolIndex] at symbols hType ⊢ <;>
      omega
  have hShiftPos : 0 < relocSymShift obj.machine.width := by cases obj.machine.width <;> decide
  have hDiv :
    (elfSymbolIndex obj reloc.symbol * relocSymShift obj.machine.width + relocType obj reloc) /
        relocSymShift obj.machine.width =
      (symbolOrder obj).idxOf reloc.symbol + 1 := by
    simp only [elfSymbolIndex]
    rw [Nat.mul_comm _ (relocSymShift _), Nat.mul_add_div hShiftPos, Nat.div_eq_of_lt hType,
      Nat.add_zero, Nat.add_comm]
  have hMod :
    (elfSymbolIndex obj reloc.symbol * relocSymShift obj.machine.width + relocType obj reloc) %
        relocSymShift obj.machine.width =
      relocType obj reloc := by
    rw [Nat.mul_comm _ (relocSymShift _), Nat.mul_add_mod, Nat.mod_eq_of_lt hType]
  have hSigned :=
    decodeSigned_mod (bits := 8 * wordBytes obj.machine.width)
      (by cases obj.machine.width <;> decide)
      (by cases hW : obj.machine.width <;> simpa [hW, addendBound, wordBytes] using hRel.2.2.2.1)
      (by cases hW : obj.machine.width <;> simpa [hW, addendBound, wordBytes] using hRel.2.2.2.2)
  have hRaw :
    readRawReloc obj.machine.width (relocBytes obj.machine.width obj reloc ++ rest) 0 =
      (reloc.offset, (symbolOrder obj).idxOf reloc.symbol + 1, relocType obj reloc,
        reloc.addend) := by
    cases hW : obj.machine.width <;>
      ( simp only [hW, wordBytes, readRawReloc, relocBytes, leInt32, leInt64, List.append_assoc,
          Nat.zero_add, Nat.reduceMul, Nat.reduceSub, readLe_skip_le, Nat.reduceLeDiff, Nat.le_refl,
          Nat.sub_self, Prod.mk.injEq] at hOff hInfo hSigned hDiv hMod ⊢
        rw [readLe_here_le hOff, readLe_here_le hInfo,
          readLe_here_le (by simpa only [Nat.reducePow] using hSigned.1)]
        exact ⟨rfl, hDiv, hMod, hSigned.2⟩)
  simp only [readReloc, hRaw, (relocKindOf_relocType hasKind).1, idxOf_succ_range position,
    show
        ((List.range obj.symbols.length).map (· + 1)).contains
            ((symbolOrder obj).idxOf reloc.symbol + 1) =
          true
        by
        simp
        omega,
    Bool.not_true, Bool.false_eq_true, ite_false, pure, Except.pure, bind, Except.bind]

/-! ## Generic relocatable layout -/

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
        (tailSections w obj).take 3 ++
        extra ++
        [{ name := ".shstrtab", type := shtStrtab, flags := 0, align := 1, body := names.bytes,
           size := names.bytes.length }]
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
          zeros (headersOffset - placedEnd (fileHeaderSize w) placed) ++
          headerTable)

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
        entry.info < 2 ^ 32 ∧ max entry.align 1 < 256 ^ wordBytes w ∧ entry.size = entry.body.length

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
  simp [tailSections]
  omega

private theorem RelocatableLayout.placed_entry {w : WordWidth} {obj : Object}
    (layout : RelocatableLayout w obj) {k : Nat} (inRange : k < layout.placed.length) :
    layout.placed[k].entry = layout.sections.getD k default := by
  have h := congrArg (·[k]?) (placeSections_entries (fileHeaderSize w) layout.sections)
  have inPlaced : k < (placeSections (fileHeaderSize w) layout.sections).length := by
    rw [← layout.placed_eq]
    exact inRange
  rw [List.getElem?_map, List.getElem?_eq_getElem inPlaced] at h
  rw [List.getD_eq_getElem?_getD, ← h]
  simp [layout.placed_eq]

private theorem RelocatableLayout.bytes_section {w : WordWidth} {obj : Object}
    (layout : RelocatableLayout w obj) {placed : PlacedSection} (mem : placed ∈ layout.placed) :
    ∃ before tail : List UInt8,
      layout.bytes = before ++ placed.entry.body ++ tail ∧ before.length = placed.offset := by
  have hMem : placed ∈ placeSections (fileHeaderSize w) layout.sections := by
    rwa [← layout.placed_eq]
  obtain ⟨before, tail, hSplit⟩ := placedBodies_split hMem
  have length := hSplit.2
  exact
    ⟨layout.header.bytes w ++ before,
      tail ++
        (zeros (layout.headersOffset - placedEnd (fileHeaderSize w) layout.placed) ++
          layout.headerTable),
      by
      rw [layout.bytes_eq, layout.placed_eq, hSplit.1]
      simp, by
      simp [FileHeader.bytes_length]
      omega⟩

private theorem RelocatableLayout.bytes_drop_headers {w : WordWidth} {obj : Object}
    (layout : RelocatableLayout w obj) :
    layout.bytes.drop layout.headersOffset = layout.headerTable := by
  have ends := placedBodies_length (fileHeaderSize w) layout.sections
  have aligned := le_alignUp (placedEnd (fileHeaderSize w) layout.placed) (wordAlign w)
  let parts : PartList :=
    [layout.header.bytes w, placedBodies (fileHeaderSize w) layout.placed,
      zeros (layout.headersOffset - placedEnd (fileHeaderSize w) layout.placed), layout.headerTable]
  have hDrop :=
    PartList.drop_at_eq (file := layout.bytes) (off := layout.headersOffset) (parts := parts)
      (index := 3)
      (by
        rw [layout.bytes_eq]
        simp [parts, PartList.bytes])
      (by
        simp [parts, FileHeader.bytes_length, zeros, ← layout.placed_eq,
          layout.headersOffset_eq] at ends aligned ⊢
        omega)
  simpa [parts, PartList.bytes] using hDrop

private theorem RelocatableLayout.body_le {w : WordWidth} {obj : Object}
    (layout : RelocatableLayout w obj) {k : Nat} (inRange : k < layout.placed.length) :
    layout.placed[k].offset + (layout.sections.getD k default).body.length ≤
      layout.bytes.length := by
  obtain ⟨before, tail, hSplit⟩ := layout.bytes_section (List.getElem_mem inRange)
  have hLen := hSplit.2
  rw [← layout.placed_entry inRange, hSplit.1]
  simp
  omega

private theorem RelocatableLayout.names_holds {w : WordWidth} {obj : Object}
    (layout : RelocatableLayout w obj) :
    layout.names.Holds (layout.sections.map SectionEntry.name) := by
  rw [layout.names_eq]
  exact StringTable.build_holds _

private theorem RelocatableLayout.header_eq_at {w : WordWidth} {obj : Object}
    (layout : RelocatableLayout w obj) {k : Nat} (inRange : k < layout.placed.length) :
    layout.headers.getD k default =
      let sec := layout.sections.getD k default
      { name := layout.names.offset k, type := sec.type, flags := sec.flags,
        offset := layout.placed[k].offset, size := sec.size, link := sec.link, info := sec.info,
        align := max sec.align 1 } := by
  rw [← layout.placed_entry inRange]
  simp [RelocatableLayout.headers, List.getD_eq_getElem?_getD, inRange, PlacedSection.header]

private theorem getD_append {α : Type} [Inhabited α] (xs ys : List α) (k : Nat) :
    (xs ++ ys).getD k default =
      if k < xs.length then xs.getD k default else ys.getD (k - xs.length) default := by
  simp only [List.getD_eq_getElem?_getD]
  split
  · rw [List.getElem?_append_left (by omega)]
  · rw [List.getElem?_append_right (by omega)]

private abbrev RelocatableLayout.shstrEntry {w : WordWidth} {obj : Object}
    (layout : RelocatableLayout w obj) : SectionEntry :=
  { name := ".shstrtab", type := shtStrtab, flags := 0, align := 1, body := layout.names.bytes,
    size := layout.names.bytes.length }

private inductive SectionSlot {w : WordWidth} {obj : Object} (layout : RelocatableLayout w obj)
    (k : Nat) : Prop where
  |
  own (hk : k < obj.sections.length)
    (eq : layout.sections.getD k default = objectSection obj.sections[k])
  |
  rela (hge : obj.sections.length ≤ k) (hlt : k < obj.sections.length + (withRelocs obj).length)
    (eq :
      layout.sections.getD k default =
        relaEntry w obj ((withRelocs obj).getD (k - obj.sections.length) default))
  |
  gnuStack (heq : k = obj.sections.length + (withRelocs obj).length)
    (eq :
      layout.sections.getD k default =
        { name := ".note.GNU-stack", type := shtProgbits, flags := 0, align := 1, body := [],
          size := 0 })
  |
  symtab (heq : k = obj.sections.length + (withRelocs obj).length + 1)
    (eq : layout.sections.getD k default = symtabEntry w obj)
  |
  strtab (heq : k = obj.sections.length + (withRelocs obj).length + 2)
    (eq : layout.sections.getD k default = strtabEntry obj)
  |
  extra (hge : obj.sections.length + (withRelocs obj).length + 3 ≤ k)
    (hlt : k < obj.sections.length + (withRelocs obj).length + 3 + layout.extra.length)
    (mem : layout.sections.getD k default ∈ layout.extra)
  |
  shstrtab (heq : k = obj.sections.length + (withRelocs obj).length + 3 + layout.extra.length)
    (eq : layout.sections.getD k default = layout.shstrEntry)

private theorem RelocatableLayout.slot_at {w : WordWidth} {obj : Object}
    (layout : RelocatableLayout w obj) {k : Nat} (inRange : k < layout.placed.length) :
    SectionSlot layout k := by
  have lenPlaced := layout.placed_length
  have hSec :
    layout.sections.getD k default =
      (obj.sections.map objectSection ++
            ((withRelocs obj).map (relaEntry w obj) ++
              ((tailSections w obj).take 3 ++ (layout.extra ++ [layout.shstrEntry])))).getD
        k default := by
    rw [layout.sections_eq]
    simp only [List.append_assoc, RelocatableLayout.shstrEntry]
  simp only [getD_append, List.length_map, List.length_take, tailSections, List.length_cons,
    List.length_nil, show min 3 4 = 3 from rfl] at hSec
  by_cases h1 : k < obj.sections.length
  · exact .own h1 (by simpa [h1, List.getD_eq_getElem?_getD] using hSec)
  · by_cases h2 : k - obj.sections.length < (withRelocs obj).length
    · exact .rela (by omega) (by omega) (by simpa [h1, h2, List.getD_eq_getElem?_getD] using hSec)
    · by_cases h3 : k - obj.sections.length - (withRelocs obj).length < 3
      · simp only [h1, h2, h3, ite_false, ite_true] at hSec
        match hm : k - obj.sections.length - (withRelocs obj).length with
        | 0 => exact .gnuStack (by omega) (by simpa [hm] using hSec)
        | 1 => exact .symtab (by omega) (by simpa [hm, symtabEntry] using hSec)
        | 2 => exact .strtab (by omega) (by simpa [hm, strtabEntry] using hSec)
        | _ + 3 => omega
      · by_cases h4 : k - obj.sections.length - (withRelocs obj).length - 3 < layout.extra.length
        · refine .extra (by omega) (by omega) ?_
          simp only [h1, h2, h3, h4, ite_false, ite_true, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem h4, Option.getD_some] at hSec
          rw [List.getD_eq_getElem?_getD, hSec]
          exact List.getElem_mem h4
        · exact
            .shstrtab (by omega)
              (by
                simp only [h1, h2, h3, h4, ite_false,
                  show
                      k - obj.sections.length - (withRelocs obj).length - 3 - layout.extra.length =
                        0
                      by omega] at hSec
                simpa using hSec)

private theorem RelocatableLayout.sections_getD_fixed {w : WordWidth} {obj : Object}
    (layout : RelocatableLayout w obj) :
    layout.sections.getD (obj.sections.length + (withRelocs obj).length + 1) default =
        symtabEntry w obj ∧
      layout.sections.getD (obj.sections.length + (withRelocs obj).length + 2) default =
        strtabEntry obj ∧
      layout.sections.getD (obj.sections.length + (withRelocs obj).length + 3 + layout.extra.length)
          default =
        layout.shstrEntry := by
  have := layout.placed_length
  refine ⟨?_, ?_, ?_⟩
  · cases layout.slot_at (k := obj.sections.length + (withRelocs obj).length + 1) (by omega) with
    | symtab _ h => exact h
    | _ => omega
  · cases layout.slot_at (k := obj.sections.length + (withRelocs obj).length + 2) (by omega) with
    | strtab _ h => exact h
    | _ => omega
  · cases
      layout.slot_at (k := obj.sections.length + (withRelocs obj).length + 3 + layout.extra.length)
        (by omega) with
    | shstrtab _ h => exact h
    | _ => omega

private theorem RelocatableLayout.nameOffset_lt {w : WordWidth} {obj : Object}
    (layout : RelocatableLayout w obj) (fits : layout.Fits) {k : Nat}
    (inRange : k < layout.placed.length) : layout.names.offset k < 2 ^ 32 := by
  have lenPlaced := layout.placed_length
  have fileLt := fits.fileSize
  have shstrLe :=
    layout.body_le (k := obj.sections.length + (withRelocs obj).length + 3 + layout.extra.length)
      (by omega)
  rw [layout.sections_getD_fixed.2.2] at shstrLe
  have nameIn :=
    StringTable.offset_lt layout.names_holds k
      (by
        rw [List.length_map, layout.sections_length]
        exact inRange)
  dsimp only at shstrLe
  omega

private theorem RelocatableLayout.own_header_fits {w : WordWidth} {obj : Object}
    (layout : RelocatableLayout w obj) (fits : layout.Fits) {k : Nat}
    (hk : k < obj.sections.length) :
    (layout.placed[k]'(by
              have := layout.placed_length
              omega)).header
        (layout.names.offset k) |>.Fits
      w := by
  have inRange : k < layout.placed.length := by
    have := layout.placed_length
    omega
  have fileLt := fits.fileSize
  have h2_32 : 2 ^ 32 ≤ 256 ^ wordBytes w := by cases w <;> simp [wordBytes]
  have inFile := layout.body_le inRange
  have hNameLt := layout.nameOffset_lt fits inRange
  have hEntry := layout.placed_entry inRange
  have secWf := fits.wellFormed.sections _ (List.getElem_mem hk)
  have size := secWf.2.2.1
  have hAlign : obj.sections[k].align < 256 ^ wordBytes w := by
    rw [← fits.width, ← wordBound_eq obj.machine]
    exact secWf.2.1
  have hKind :
    shtNobits < 2 ^ 32 ∧ shtProgbits < 2 ^ 32 ∧ sectionFlags obj.sections[k].kind < 2 ^ 32 := by
    cases obj.sections[k].kind <;> decide
  have hEq : layout.sections.getD k default = objectSection obj.sections[k] := by
    cases layout.slot_at inRange with
    | own _ h => exact h
    | _ => omega
  rw [hEq] at inFile hEntry
  simp only [PlacedSection.header, hEntry, objectSection] at inFile ⊢
  split <;>
    ( refine ⟨hNameLt, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only at inFile ⊢
      all_goals
        first
        | decide
        | omega)

private theorem RelocatableLayout.headers_fit {w : WordWidth} {obj : Object}
    (layout : RelocatableLayout w obj) (fits : layout.Fits) {k : Nat}
    (inRange : k < layout.placed.length) :
    (layout.placed[k].header (layout.names.offset k)).Fits w := by
  have lenPlaced := layout.placed_length
  have count := fits.wellFormed.count
  have relocsLe := withRelocs_length_le obj
  have fileLt := fits.fileSize
  have h2_32 : 2 ^ 32 ≤ 256 ^ wordBytes w := by cases w <;> simp [wordBytes]
  have hAlignW : max (wordAlign w) 1 < 256 ^ wordBytes w := by
    cases w <;> simp [wordAlign, wordBytes]
  have inFile := layout.body_le inRange
  have hNameLt := layout.nameOffset_lt fits inRange
  have hEntry := layout.placed_entry inRange
  cases layout.slot_at inRange with
  | own hk _ => exact layout.own_header_fits fits hk
  | rela _ _
    hEq =>
    have := withRelocs_getD_lt (obj := obj) (j := k - obj.sections.length) (by omega)
    rw [hEq] at inFile hEntry
    simp only [PlacedSection.header, hEntry, relaEntry, shtRela] at inFile ⊢
    refine ⟨hNameLt, ?_, ?_, ?_, ?_, ?_, ?_, hAlignW⟩ <;> dsimp only at inFile ⊢ <;>
      first
      | decide
      | omega
  | gnuStack _ hEq
  | strtab _ hEq
  | shstrtab _ hEq =>
    rw [hEq] at inFile hEntry
    dsimp only [PlacedSection.header] at inFile ⊢
    rw [hEntry]
    refine ⟨hNameLt, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only at inFile ⊢ <;>
      first
      | decide
      | omega
  | symtab _ hEq =>
    rw [hEq] at inFile hEntry
    have hLoc := List.length_filter_le (fun sym => !elfGlobal sym) obj.symbols
    have hMul : obj.symbols.length + 1 ≤ (obj.symbols.length + 1) * symEntrySize w :=
      Nat.le_mul_of_pos_right _ (by cases w <;> decide)
    simp only [PlacedSection.header, hEntry, shtSymtab, localCount,
      symbolTable_length] at inFile hLoc ⊢
    refine ⟨hNameLt, ?_, ?_, ?_, ?_, ?_, ?_, hAlignW⟩ <;> dsimp only at inFile ⊢ <;>
      first
      | decide
      | omega
  | extra _ _ mem =>
    have hEx := fits.extraOk _ mem
    refine ⟨hNameLt, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp only [PlacedSection.header, hEntry]
    · exact hEx.2.2.1
    · exact hEx.2.2.2.1
    · omega
    · rw [hEx.2.2.2.2.2.2.2]
      omega
    · exact hEx.2.2.2.2.1
    · exact hEx.2.2.2.2.2.1
    · exact hEx.2.2.2.2.2.2.1

private theorem RelocatableLayout.isLoaded_eq {w : WordWidth} {obj : Object}
    (layout : RelocatableLayout w obj) (fits : layout.Fits) {k : Nat}
    (inRange : k < layout.placed.length) :
    isLoaded (layout.headers.getD k default) = decide (k < obj.sections.length) := by
  rw [layout.header_eq_at inRange]
  cases layout.slot_at inRange with
  | own hk
    hEq =>
    have h1 : sectionFlags obj.sections[k].kind / 2 % 2 = 1 := by
      cases obj.sections[k].kind <;> decide
    rw [hEq]
    simp only [isLoaded, objectSection, hk, decide_true]
    split <;> simp [h1]
  | extra _ _ mem =>
    simpa [show ¬k < obj.sections.length by omega, isLoaded] using (fits.extraOk _ mem).1
  | rela _ _ hEq
  | gnuStack _ hEq
  | symtab _ hEq
  | strtab _ hEq
  | shstrtab _ hEq =>
    rw [hEq]
    simp [show ¬k < obj.sections.length by omega, isLoaded, relaEntry, shtRela, shtProgbits,
      shtNobits, shtSymtab, shtStrtab]

private theorem RelocatableLayout.headers_length {w : WordWidth} {obj : Object}
    (layout : RelocatableLayout w obj) : layout.headers.length = layout.placed.length := by
  simp [RelocatableLayout.headers]

private theorem RelocatableLayout.find_symtab {w : WordWidth} {obj : Object}
    (layout : RelocatableLayout w obj) :
    (default :: layout.headers).find? (fun header => header.type = shtSymtab) =
      some (layout.headers.getD (obj.sections.length + (withRelocs obj).length + 1) default) := by
  have lenPlaced := layout.placed_length
  have symIdx : obj.sections.length + (withRelocs obj).length + 1 < layout.placed.length := by omega
  rw [List.find?_cons]
  conv =>
    lhs
    rw [← map_range_getD layout.headers]
  rw [layout.headers_length, List.find?_map, find?_range symIdx]
  · simp [show decide ((default : SectionHeader).type = shtSymtab) = false by decide]
  · simp only [Function.comp, layout.header_eq_at symIdx, layout.sections_getD_fixed.1]
    decide
  · intro k hk
    simp only [Function.comp, layout.header_eq_at (by omega : k < layout.placed.length)]
    cases layout.slot_at (by omega : k < layout.placed.length) with
    | own _ hEq =>
      rw [hEq]
      simp only [objectSection]
      split <;> simp [shtNobits, shtProgbits, shtSymtab]
    | rela _ _ hEq
    | gnuStack _ hEq =>
      rw [hEq]
      simp [relaEntry, shtRela, shtProgbits, shtSymtab]
    | _ => omega

private theorem RelocatableLayout.filter_rela {w : WordWidth} {obj : Object}
    (layout : RelocatableLayout w obj) (fits : layout.Fits) :
    (default :: layout.headers).filter
        (fun header =>
          decide (header.type = shtRela) &&
            ((List.range obj.sections.length).map (· + 1)).contains header.info) =
      (List.range (withRelocs obj).length).map fun j =>
        layout.headers.getD (obj.sections.length + j) default := by
  have lenPlaced := layout.placed_length
  rw [List.filter_cons]
  conv =>
    lhs
    rw [← map_range_getD layout.headers]
  rw [layout.headers_length, List.filter_map,
    filter_range_interval (m := obj.sections.length) (r := (withRelocs obj).length) (by omega)]
  · simp [show decide ((default : SectionHeader).type = shtRela) = false by decide,
      Function.comp_def]
  · intro k inRange
    simp only [Function.comp, layout.header_eq_at inRange]
    cases layout.slot_at inRange with
    | own _ hEq =>
      rw [hEq]
      simp only [objectSection]
      split <;> simp [shtNobits, shtProgbits, shtRela] <;> omega
    | rela _ _
      hEq =>
      have := withRelocs_getD_lt (obj := obj) (j := k - obj.sections.length) (by omega)
      rw [hEq]
      simp only [List.getD_eq_getElem?_getD] at this
      simp [relaEntry, this]
      omega
    | gnuStack _ hEq
    | symtab _ hEq
    | strtab _ hEq
    | shstrtab _ hEq =>
      rw [hEq]
      simp [show ¬(obj.sections.length ≤ k ∧ k < obj.sections.length + (withRelocs obj).length) by
            omega,
        shtProgbits, shtSymtab, shtStrtab, shtRela]
    | extra _ _ mem =>
      have hNoRela := (fits.extraOk _ mem).2.1
      simp only [show ¬(obj.sections.length ≤ k ∧ k < obj.sections.length + (withRelocs obj).length)
            by omega,
        decide_false, Bool.and_eq_false_iff, decide_eq_false_iff_not]
      by_cases ht : (layout.sections.getD k default).type = shtRela
      · exact .inr (Bool.eq_false_of_ne_true fun hCont => hNoRela ⟨ht, hCont⟩)
      · exact .inl ht

private theorem RelocatableLayout.drop_section {w : WordWidth} {obj : Object}
    (layout : RelocatableLayout w obj) {k : Nat} (inRange : k < layout.placed.length) :
    ∃ rest,
      layout.bytes.drop (layout.headers.getD k default).offset =
        (layout.sections.getD k default).body ++ rest := by
  obtain ⟨before, tail, hSplit⟩ := layout.bytes_section (List.getElem_mem inRange)
  exact
    ⟨tail, by
      rw [layout.header_eq_at inRange, ← layout.placed_entry inRange, hSplit.1, ← hSplit.2,
        List.append_assoc, List.drop_left]⟩

private theorem RelocatableLayout.contents_eq {w : WordWidth} {obj : Object}
    (layout : RelocatableLayout w obj) {k : Nat} (inRange : k < layout.placed.length)
    (sized : (layout.sections.getD k default).size = (layout.sections.getD k default).body.length) :
    contents layout.bytes (layout.headers.getD k default) =
      (layout.sections.getD k default).body := by
  obtain ⟨rest, dropped⟩ := layout.drop_section inRange
  rw [contents, dropped, layout.header_eq_at inRange]
  simp only [sized, List.take_left]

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
  have inRange : k < layout.placed.length := by
    have := layout.placed_length
    omega
  have secEq : layout.sections.getD k default = objectSection obj.sections[k] := by
    cases layout.slot_at inRange with
    | own _ h => exact h
    | _ => omega
  have secWf := fits.wellFormed.sections _ (List.getElem_mem own)
  have hNameAt :
    (layout.sections.map SectionEntry.name)[k]'(by
          rw [List.length_map, layout.sections_length]
          exact inRange) =
      obj.sections[k].name := by
    rw [List.getElem_map, List.getElem_eq_getD default, secEq, objectSection_name]
  have hName : readName layout.names.bytes (layout.names.offset k) = .ok obj.sections[k].name := by
    have hAt :=
      StringTable.readName_at layout.names_holds (index := k)
        (by
          rw [List.length_map, layout.sections_length]
          exact inRange)
        (by
          rw [hNameAt]
          exact secWf.1)
        []
    simpa only [List.append_nil, hNameAt] using hAt
  cases kind : obj.sections[k].kind
  case bss =>
    dsimp only
    rw [layout.header_eq_at inRange, secEq]
    simp [objectSection, kind, hName, sectionKind, sectionFlags, shtNobits,
      zeros_eq_of_all_zero (secWf.2.2.2 kind), pure, Except.pure, bind, Except.bind]
  all_goals
    have hCont :=
      layout.contents_eq inRange
        (by
          rw [secEq]
          simp [objectSection, kind])
    dsimp only
    rw [layout.header_eq_at inRange, secEq] at hCont ⊢
    simp [objectSection, kind, hName, sectionKind, sectionFlags, shtNobits, shtProgbits, pure,
      Except.pure, bind, Except.bind] at hCont ⊢
    simp [hCont]

private theorem RelocatableLayout.sym_read_at {obj : Object}
    (layout : RelocatableLayout obj.machine.width obj) (fits : layout.Fits) {j : Nat}
    (hj : j < (orderedSymbols obj).length) :
    let symtab := layout.headers.getD (obj.sections.length + (withRelocs obj).length + 1) default
    readSymbol obj.machine.width layout.bytes (symbolNames obj).bytes
        ((List.range obj.sections.length).map (· + 1))
        (symtab.offset + (j + 1) * symEntrySize obj.machine.width) =
      .ok (some { (orderedSymbols obj)[j] with global := elfGlobal (orderedSymbols obj)[j] }) := by
  intro symtab
  have lenPlaced := layout.placed_length
  have symIdx : obj.sections.length + (withRelocs obj).length + 1 < layout.placed.length := by omega
  have strIdx : obj.sections.length + (withRelocs obj).length + 2 < layout.placed.length := by omega
  obtain ⟨restSym, tableDrop⟩ := layout.drop_section symIdx
  rw [layout.sections_getD_fixed.1] at tableDrop
  have strtabLe := layout.body_le strIdx
  rw [layout.sections_getD_fixed.2.1] at strtabLe
  have fileLt := fits.fileSize
  have table :
    RecordTableView.Valid
      { file := layout.bytes, base := symtab.offset + symEntrySize obj.machine.width,
        stride := symEntrySize obj.machine.width,
        enc := fun entry : Nat × Symbol =>
          symbolBytes obj.machine.width obj ((symbolNames obj).offset entry.1) entry.2,
        items := (List.range (orderedSymbols obj).length).zip (orderedSymbols obj) } :=
    ⟨fun entry => symbolBytes_length obj.machine.width obj _ entry.2, restSym, by
      rw [← List.drop_drop, tableDrop]
      dsimp only [symtabEntry]
      rw [symbolTable, List.append_assoc, List.drop_left' (by simp [zeros, List.length_replicate])]⟩
  obtain ⟨tail, hDrop⟩ := table.drop_at (index := j) (by simpa using hj)
  simp only [List.getElem_zip, List.getElem_range] at hDrop
  have hOff :
    symtab.offset + (j + 1) * symEntrySize obj.machine.width =
      symtab.offset + symEntrySize obj.machine.width + symEntrySize obj.machine.width * j := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
    omega
  have hMemSym : (orderedSymbols obj)[j] ∈ obj.symbols := by
    have hIdx : (symbolOrder obj)[j]'(by simpa [orderedSymbols] using hj) < obj.symbols.length :=
      symbolOrder_lt (List.getElem_mem _)
    simp only [orderedSymbols, List.getElem_map, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hIdx, Option.getD_some]
    exact List.getElem_mem hIdx
  have hName :=
    StringTable.build_read_at (names := (orderedSymbols obj).map Symbol.name) (index := j)
      (by simpa using hj) (by simpa using (fits.wellFormed.symbols _ hMemSym).2.2) []
  simp only [List.append_nil, List.getElem_map] at hName
  dsimp only at strtabLe
  rw [readSymbol_drop, hOff, hDrop]
  exact
    readSymbol_bytes (nameOffset := (symbolNames obj).offset j) fits.wellFormed hMemSym
      ⟨by
        simp only [symbolNames] at *
        omega, hName.2⟩
      tail

private theorem RelocatableLayout.syms_read {w : WordWidth} {obj : Object}
    (layout : RelocatableLayout w obj) (fits : layout.Fits) :
    let symtab := layout.headers.getD (obj.sections.length + (withRelocs obj).length + 1) default
    List.filterMapM
        (fun i => do
          let sym ←
            readSymbol w layout.bytes
                (contents layout.bytes ((default :: layout.headers).getD symtab.link default))
                ((List.range obj.sections.length).map (· + 1)) (symtab.offset + i * symEntrySize w)
          pure (sym.map ((i, ·))))
        ((List.range (symtab.size / symEntrySize w)).drop 1) =
      .ok
        (((List.range obj.symbols.length).map (· + 1)).zip
          ((orderedSymbols obj).map fun sym => { sym with global := elfGlobal sym })) := by
  cases fits.width
  intro symtab
  have lenPlaced := layout.placed_length
  have symIdx : obj.sections.length + (withRelocs obj).length + 1 < layout.placed.length := by omega
  have strIdx : obj.sections.length + (withRelocs obj).length + 2 < layout.placed.length := by omega
  have hSymHdr := layout.header_eq_at symIdx
  rw [layout.sections_getD_fixed.1] at hSymHdr
  have hStrContents :
    contents layout.bytes ((default :: layout.headers).getD symtab.link default) =
      (symbolNames obj).bytes := by
    dsimp only [symtab]
    rw [hSymHdr]
    dsimp only
    rw [List.getD_cons_succ]
    have hStr := layout.contents_eq strIdx (by rw [layout.sections_getD_fixed.2.1])
    rwa [layout.sections_getD_fixed.2.1] at hStr
  have symSizePos : 0 < symEntrySize obj.machine.width := by cases obj.machine.width <;> decide
  have hOrdLen : (orderedSymbols obj).length = obj.symbols.length := by
    simp [orderedSymbols, symbolOrder_length]
  rw [hStrContents,
    show
      (List.range (symtab.size / symEntrySize obj.machine.width)).drop 1 =
        (List.range ((List.range (orderedSymbols obj).length).zip (orderedSymbols obj)).length).map
          (· + 1)
      by
      simp only [List.length_zip, List.length_range, Nat.min_self, symtab, hSymHdr,
        symbolTable_length, Nat.mul_div_cancel _ symSizePos, hOrdLen, List.range_succ_eq_map]
      rfl,
    filterMapM_map]
  rw [range_filterMapM_some_ok (items :=
      (List.range (orderedSymbols obj).length).zip (orderedSymbols obj)) (g := fun entry =>
      (entry.1 + 1, { entry.2 with global := elfGlobal entry.2 })) fun j hj => by
      have hj' : j < (orderedSymbols obj).length := by simpa using hj
      simp only [List.getElem_zip, List.getElem_range, Function.comp_apply]
      rw [layout.sym_read_at fits hj']
      rfl]
  congr 1
  apply List.ext_getElem (by simp [hOrdLen])
  intro j hj _
  simp [hOrdLen]

private theorem RelocatableLayout.relocs_read {w : WordWidth} {obj : Object}
    (layout : RelocatableLayout w obj) (fits : layout.Fits) :
    List.mapM
        (fun rela => do
          let sectionIdx ← objectIndex ((List.range obj.sections.length).map (· + 1)) rela.info
          (List.range (rela.size / relaEntrySize w)).mapM fun i =>
              readReloc w obj.machine layout.bytes ((List.range obj.symbols.length).map (· + 1))
                sectionIdx (rela.offset + i * relaEntrySize w))
        ((List.range (withRelocs obj).length).map fun j =>
          layout.headers.getD (obj.sections.length + j) default) =
      .ok
        ((List.range (withRelocs obj).length).map fun j =>
          (sectionRelocs obj ((withRelocs obj).getD j default).1).map fun r =>
            { r with symbol := (symbolOrder obj).idxOf r.symbol }) := by
  cases fits.width
  have lenPlaced := layout.placed_length
  have relaSizePos : 0 < relaEntrySize obj.machine.width := by cases obj.machine.width <;> decide
  rw [List.mapM_map]
  refine mapM_ok_of_mem fun j mem => ?_
  have below : j < (withRelocs obj).length := List.mem_range.mp mem
  have inRange : obj.sections.length + j < layout.placed.length := by omega
  have entryEq :
    layout.sections.getD (obj.sections.length + j) default =
      relaEntry obj.machine.width obj ((withRelocs obj).getD j default) := by
    cases layout.slot_at inRange with
    | rela _ _ h => simpa using h
    | _ => omega
  have hHdr := layout.header_eq_at inRange
  obtain ⟨restRela, tableRela⟩ := layout.drop_section inRange
  rw [entryEq] at hHdr tableRela
  simp only [Function.comp, hHdr, relaEntry] at tableRela ⊢
  rw [objectIndex_succ (withRelocs_getD_lt below),
    length_flatten_records _ (relocBytes_length obj.machine.width obj),
    Nat.mul_div_cancel _ relaSizePos]
  simp only [bind, Except.bind]
  let secIdx := ((withRelocs obj).getD j default).1
  have table :
    RecordTableView.Valid
      { file := layout.bytes, base := layout.placed[obj.sections.length + j].offset,
        stride := relaEntrySize obj.machine.width, enc := relocBytes obj.machine.width obj,
        items := sectionRelocs obj secIdx } :=
    ⟨relocBytes_length obj.machine.width obj, restRela, tableRela⟩
  simpa only [Nat.mul_comm, secIdx, sectionRelocs] using
    table.mapM_ok (read := fun f o =>
      readReloc obj.machine.width obj.machine f ((List.range obj.symbols.length).map (· + 1)) secIdx
        o)
      (decode := fun r => { r with symbol := (symbolOrder obj).idxOf r.symbol })
      fun i hi tail hDrop => by
      dsimp only at hDrop ⊢
      rw [readReloc_drop, hDrop]
      have chosen := List.mem_filter.mp (List.getElem_mem hi)
      have hSame : (sectionRelocs obj secIdx)[i].sectionIdx = secIdx := by simpa using chosen.2
      simpa only [hSame] using readReloc_bytes fits.wellFormed chosen.1 tail

private theorem RelocatableLayout.loaded_eq {w : WordWidth} {obj : Object}
    (layout : RelocatableLayout w obj) (fits : layout.Fits) :
    (List.range (layout.headers.length + 1)).filter
        (fun i => isLoaded ((default :: layout.headers).getD i default)) =
      (List.range obj.sections.length).map (· + 1) := by
  have lenPlaced := layout.placed_length
  rw [layout.headers_length, List.range_succ_eq_map, List.filter_cons, List.filter_map]
  simp only [List.getD_cons_zero, show isLoaded default = false by decide, Bool.false_eq_true,
    ite_false, List.getD_cons_succ, Function.comp_def]
  rw [filter_range_interval (m := 0) (r := obj.sections.length) (by omega)
      (fun k hk => by
        rw [layout.isLoaded_eq fits hk]
        simp)]
  simp [Nat.add_comm]

private theorem RelocatableLayout.headers_read {w : WordWidth} {obj : Object}
    (layout : RelocatableLayout w obj) (fits : layout.Fits) :
    (List.range (layout.headers.length + 1)).map
        (fun i =>
          readSectionHeader w layout.bytes (layout.headersOffset + i * sectionHeaderSize w)) =
      default :: layout.headers := by
  have table :
    RecordTableView.Valid
      { file := layout.bytes, base := layout.headersOffset + sectionHeaderSize w,
        stride := sectionHeaderSize w,
        enc := fun entry : Nat × PlacedSection =>
          sectionHeaderBytes w (layout.names.offset entry.1) entry.2,
        items := (List.range layout.placed.length).zip layout.placed } :=
    ⟨fun _ => sectionHeaderBytes_length w _ _, [], by
      rw [← List.drop_drop, layout.bytes_drop_headers, layout.headerTable_eq,
        List.drop_left' (by simp [zeros]), List.append_nil]⟩
  rw [layout.headers_length, List.range_succ_eq_map, List.map_cons, List.map_map, List.cons.injEq]
  refine ⟨?_, ?_⟩
  · rw [readSectionHeader_drop, Nat.zero_mul, Nat.add_zero, layout.bytes_drop_headers,
      layout.headerTable_eq, readSectionHeader_null]
  · apply List.ext_getElem (by simp [RelocatableLayout.headers])
    intro k hk _
    have hk' : k < layout.placed.length := by simpa using hk
    obtain ⟨tail, hDrop⟩ := table.drop_at (index := k) (by simpa using hk')
    simp only [List.getElem_zip, List.getElem_range] at hDrop
    have hOff :
      layout.headersOffset + (k + 1) * sectionHeaderSize w =
        layout.headersOffset + sectionHeaderSize w + sectionHeaderSize w * k := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
      omega
    simp only [List.getElem_map, List.getElem_range, Function.comp_apply, RelocatableLayout.headers,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk', Option.getD_some]
    rw [readSectionHeader_drop, hOff, hDrop]
    exact readSectionHeader_bytes (layout.headers_fit fits hk') tail

private theorem RelocatableLayout.names_read {w : WordWidth} {obj : Object}
    (layout : RelocatableLayout w obj) :
    contents layout.bytes ((default :: layout.headers).getD layout.headers.length default) =
      layout.names.bytes := by
  have lenPlaced := layout.placed_length
  rw [layout.headers_length, lenPlaced, List.getD_cons_succ]
  have h :=
    layout.contents_eq (k :=
      obj.sections.length + (withRelocs obj).length + 3 + layout.extra.length) (by omega)
      (by rw [layout.sections_getD_fixed.2.2])
  rwa [layout.sections_getD_fixed.2.2] at h

private theorem RelocatableLayout.header_reads {w : WordWidth} {obj : Object}
    (layout : RelocatableLayout w obj) (fits : layout.Fits) :
    checkElfIdent w layout.bytes = .ok () ∧
      readLe layout.bytes 16 2 = 1 ∧
      readLe layout.bytes 18 2 = obj.machine.number ∧
      readLe layout.bytes (shoffOffset w) (wordBytes w) = layout.headersOffset ∧
      readLe layout.bytes (shnumOffset w) 2 = layout.headers.length + 1 ∧
      readLe layout.bytes (shstrndxOffset w) 2 = layout.headers.length := by
  have hShoffFits : layout.headersOffset < 256 ^ wordBytes w := by
    have fileLt := fits.fileSize
    have h := congrArg List.length layout.bytes_drop_headers
    simp only [layout.headerTable_eq, List.length_append, zeros, List.length_replicate,
      List.length_drop] at h
    have : 0 < sectionHeaderSize w := by cases w <;> decide
    have : 2 ^ 32 ≤ 256 ^ wordBytes w := by cases w <;> simp [wordBytes]
    omega
  have hMagic : layout.bytes.take 8 = (ident w).take 8 := by
    rw [layout.bytes_eq, FileHeader.read_magic]
  rw [layout.headers_length]
  refine ⟨by cases w <;> simp [checkElfIdent, hMagic] <;> rfl, ?_⟩
  rw [layout.bytes_eq, layout.header_eq]
  exact
    ⟨FileHeader.read_fileType _ w _ (by simp), FileHeader.read_machine _ w _,
      FileHeader.read_shoff _ w _ hShoffFits, FileHeader.read_shnum _ w _ fits.sectionCount,
      FileHeader.read_shstrndx _ w _ (Nat.lt_of_succ_lt fits.sectionCount)⟩

private def elfNorm : RelocNorm where
  sectionOf sec := { sec with align := max sec.align 1 }
  symOrder := symbolOrder
  symbolOf sym := { sym with global := elfGlobal sym }
  relocOf obj reloc := { reloc with symbol := (symbolOrder obj).idxOf reloc.symbol }

private theorem elfNorm_apply (obj : Object) : elfNorm.apply obj = normalize obj := by
  simp only [elfNorm, RelocNorm.apply, normalize, groupedRelocs, sectionRelocs, List.map_flatMap]

private theorem withRelocs_flatten (obj : Object) :
    ((List.range (withRelocs obj).length).map fun j =>
          (sectionRelocs obj ((withRelocs obj).getD j default).1).map
            (elfNorm.relocOf obj)).flatten =
      (groupedRelocs obj).map (elfNorm.relocOf obj) := by
  have hIdx :
    (withRelocs obj).map Prod.fst =
      (List.range obj.sections.length).filter
        (fun idx => obj.relocs.any fun r => r.sectionIdx = idx) := by
    rw [withRelocs]
    conv =>
      rhs
      rw [← List.map_fst_zip (l₁ := List.range obj.sections.length) (l₂ := obj.sections) (by simp)]
    rw [List.filter_map]
    rfl
  rw [show
      ((List.range (withRelocs obj).length).map fun j =>
          (sectionRelocs obj ((withRelocs obj).getD j default).1).map (elfNorm.relocOf obj)) =
        ((withRelocs obj).map Prod.fst).map fun k => (sectionRelocs obj k).map (elfNorm.relocOf obj)
      by
      rw [List.map_map]
      exact range_map_eq fun j hj => by simp [List.getD_eq_getElem?_getD, hj],
    hIdx]
  exact groupedRelocs_filter_nonempty obj (elfNorm.relocOf obj)

private theorem RelocatableLayout.readRelocatableOf_eq {w : WordWidth} {obj : Object}
    (layout : RelocatableLayout w obj) (fits : layout.Fits) :
    readRelocatableOf w layout.bytes = .ok (normalize obj) := by
  have hdr := layout.header_reads fits
  have hOfNum : Machine.ofNumber w obj.machine.number = some obj.machine := by
    rw [← fits.width]
    exact Machine.ofNumber_number
  have hSections :
    ((List.range obj.sections.length).map (· + 1)).mapM
        (fun i =>
          (do
            let header := (default :: layout.headers).getD i default
            let name ← readName layout.names.bytes header.name
            pure
                { name := name, kind := sectionKind header, align := header.align,
                  bytes :=
                    if header.type = shtNobits then zeros header.size
                    else contents layout.bytes header } :
            Except String Section)) =
      .ok (obj.sections.map elfNorm.sectionOf) := by
    rw [List.mapM_map]
    exact range_mapM_ok fun k own => layout.sec_read fits own
  have hOrdLen : (orderedSymbols obj).length = obj.symbols.length := by
    simp [orderedSymbols, symbolOrder_length]
  have hFst :
    (((List.range obj.symbols.length).map (· + 1)).zip
            ((orderedSymbols obj).map fun sym => { sym with global := elfGlobal sym })).map
        Prod.fst =
      (List.range obj.symbols.length).map (· + 1) :=
    List.map_fst_zip (by simp [hOrdLen])
  simp only [readRelocatableOf, hdr.1, hdr.2.1, hdr.2.2.1, hOfNum, hdr.2.2.2.1, hdr.2.2.2.2.1,
    hdr.2.2.2.2.2, layout.headers_read fits, layout.names_read, layout.loaded_eq fits,
    layout.find_symtab, layout.filter_rela fits, ne_eq, not_true_eq_false, ite_false]
  rw [ok_bind (rfl : (Except.ok () : Except String Unit) = .ok ()), ok_bind hSections,
    ok_bind (layout.syms_read fits), hFst, ok_bind (layout.relocs_read fits)]
  apply congrArg Except.ok
  refine (RelocRoundTrip.ok (norm := elfNorm) (obj := obj) ?_).trans (elfNorm_apply obj)
  exact
    ⟨rfl, by
      rw [List.map_snd_zip (by simp [hOrdLen])]
      simp [orderedSymbols, elfNorm, List.map_map, Function.comp_def], withRelocs_flatten obj, rfl⟩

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
    rw [readRelocatable, hMagic]
    exact hReadOf
  | .w64, _, _, hMagic,
    hReadOf =>
    have hEq : (ident .w64).take 8 = (ident .w32).take 8 ↔ False := by decide
    rw [readRelocatable, hMagic]
    simp only [hEq, ite_false]
    exact hReadOf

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
  refine ⟨rfl, wellFormed, ?_, wellFormed.file, by simp [elfLayout]⟩
  dsimp [elfLayout] at hLen ⊢
  omega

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
public theorem ObjectFormat.elf_verified (machine : Obj.Machine) :
    (ObjectFormat.elf machine).Verified
    where
  readWrite _ wellFormed := by
    simp only [ObjectFormat.elf]
    exact Elf.readRelocatable_relocatableBytes wellFormed
  loadLinked objects opts image links config loaded loads := by
    simp only [ObjectFormat.elf, Bytes.bind_eq_ok] at links
    obtain ⟨linked, linkedOk, links⟩ := links
    cases fits : Elf.imageFits linked
    · simp [fits, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at links
    · simp only [fits, Bool.not_true, Bool.false_eq_true, ite_false, pure, Except.pure, bind,
        Except.bind, Except.ok.injEq] at links
      subst links
      have machine := Linker.link_machine linkedOk
      simp only [ObjectFormat.elf] at machine loads
      rw [← machine] at loads
      exact Elf.load_executableBytes (Elf.imageFits_fits (by simpa using fits)) loaded loads
  loadStack _ _ _ loads := by
    simp only [ObjectFormat.elf] at loads
    exact Elf.load_stackPlaced loads

end Millipede

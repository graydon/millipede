module

public import Millipede.Object.ElfLoadProofs
import Millipede.Object.LinkProofs
import Millipede.Object.WireProofs

/-!
# Proofs about the ELF reader

The headlines are `nonAllocAppend_readRelocatable_eq` and `readRelocatable_relocatableBytes`:
reading an ELF relocatable file emitted for a well-formed object—even with non-`SHF_ALLOC`
trailing sections inserted between `.strtab` and `.shstrtab`—recovers `normalize obj`.
`ObjectFormat.elf_verified` assembles `ObjectFormat.Verified` for every ELF machine.

Theorem map:
- `sectionHeaderWire`, `symbolWire`, and `relocWire` express ELF section headers, symbols, and
  relocations as `Wire.Record` layouts so length and field readback reduce to `Record.readLe_at_eq`.
- `nonAllocPlaced` and `nonAllocAppendBytes` define the canonical relocatable ELF emitter with
  arbitrary non-loaded trailing sections.
- `NonAllocLayout` indexes placed sections and headers directly by section position, proving header
  readback, `.symtab`/`.rela.*` lookup, loaded-section filtering, and section/symbol/relocation
  decoding.
- `readRelocatable_relocatableBytes` specializes `nonAllocAppend_readRelocatable_eq` to `extra = []`.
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

private theorem placeSections_length (pos : Nat) (entries : List SectionEntry) :
    (placeSections pos entries).length = entries.length := by
  rw [← List.length_map (f := PlacedSection.entry), placeSections_entries]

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
  obtain ⟨_, hp, rfl⟩ := mem
  rw [placedBodies_eq]
  exact elfPlacement.bodies_split elfPlacement_mono hp

/-! ## Section header, symbol, and relocation wire records -/

deriving instance Inhabited for SectionEntry, PlacedSection

private def PlacedSection.header (nameOffset : Nat) (placed : PlacedSection) : SectionHeader :=
  { name := nameOffset, type := placed.entry.type, flags := placed.entry.flags,
    offset := placed.offset, size := placed.entry.size, link := placed.entry.link,
    info := placed.entry.info, align := max placed.entry.align 1 }

/-- Bounds ensuring every field of an ELF section header fits its wire width for `w`. This is
proof-only evidence. -/
private structure SectionHeader.Fits (w : WordWidth) (header : SectionHeader) : Prop where
  /-- `sh_name` fits in 32 bits -/
  name : header.name < 2 ^ 32
  /-- `sh_type` fits in 32 bits -/
  type : header.type < 2 ^ 32
  /-- `sh_flags` fits in `wordBytes w` bytes -/
  flags : header.flags < 256 ^ wordBytes w
  /-- `sh_offset` fits in `wordBytes w` bytes -/
  offset : header.offset < 256 ^ wordBytes w
  /-- `sh_size` fits in `wordBytes w` bytes -/
  size : header.size < 256 ^ wordBytes w
  /-- `sh_link` fits in 32 bits -/
  link : header.link < 2 ^ 32
  /-- `sh_info` fits in 32 bits -/
  info : header.info < 2 ^ 32
  /-- `sh_addralign` fits in `wordBytes w` bytes -/
  align : header.align < 256 ^ wordBytes w

private def sectionHeaderWire (w : WordWidth) (nameOffset : Nat) (placed : PlacedSection) :
    Record :=
  let wb := wordBytes w
  let e := placed.entry
  [.le 4 nameOffset, .le 4 e.type, .le wb e.flags, .le wb 0, .le wb placed.offset, .le wb e.size,
    .le 4 e.link, .le 4 e.info, .le wb (max e.align 1), .le wb e.entsize]

private theorem sectionHeaderBytes_eq_wire (w : WordWidth) (nameOffset : Nat)
    (placed : PlacedSection) :
    sectionHeaderBytes w nameOffset placed =
      Record.bytes (sectionHeaderWire w nameOffset placed) := by
  simp [sectionHeaderBytes, sectionHeaderWire, Record.bytes, Field.bytes]

private theorem sectionHeaderBytes_length (w : WordWidth) (nameOffset : Nat)
    (placed : PlacedSection) :
    (sectionHeaderBytes w nameOffset placed).length = sectionHeaderSize w := by
  rw [sectionHeaderBytes_eq_wire, Record.bytes_length]
  cases w <;> rfl

private theorem readSectionHeader_bytes {w : WordWidth} {nameOffset : Nat} {placed : PlacedSection}
    (fits : (placed.header nameOffset).Fits w) (rest : List UInt8) :
    readSectionHeader w (sectionHeaderBytes w nameOffset placed ++ rest) 0 =
      placed.header nameOffset := by
  cases fits
  rw [sectionHeaderBytes_eq_wire]
  cases w <;>
    ( simp only [PlacedSection.header, wordBytes, Nat.reducePow, readSectionHeader, Nat.zero_add,
        SectionHeader.mk.injEq] at *
      exact
        ⟨Record.readLe_at_eq (index := 0) rfl rfl (by omega),
          Record.readLe_at_eq (index := 1) rfl rfl (by omega),
          Record.readLe_at_eq (index := 2) rfl rfl ‹_›,
          Record.readLe_at_eq (index := 4) rfl rfl ‹_›,
          Record.readLe_at_eq (index := 5) rfl rfl ‹_›,
          Record.readLe_at_eq (index := 6) rfl rfl (by omega),
          Record.readLe_at_eq (index := 7) rfl rfl (by omega),
          Record.readLe_at_eq (index := 8) rfl rfl ‹_›⟩)

private theorem readSectionHeader_null (w : WordWidth) (rest : List UInt8) :
    readSectionHeader w (zeros (sectionHeaderSize w) ++ rest) 0 = default := by
  cases w <;>
    ( simp [readSectionHeader, readLe_eq, zeros, sectionHeaderSize, wordBytes,
        Core.Layout.bytesToNat]
      rfl)

private theorem readSectionHeader_drop (w : WordWidth) (file : List UInt8) (offset : Nat) :
    readSectionHeader w file offset = readSectionHeader w (file.drop offset) 0 := by
  simp [readSectionHeader, readLe_eq, List.drop_drop, Nat.add_assoc]

/-! ## Indices, symbols, and relocations -/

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
  have pair : (index, obj.symbols[index]) ∈ (List.range obj.symbols.length).zip obj.symbols :=
    List.mem_iff_getElem.mpr ⟨index, by simpa using below, by simp⟩
  simp only [symbolOrder, List.mem_append, List.mem_map, List.mem_filter]
  cases global : elfGlobal obj.symbols[index]
  · exact .inl ⟨_, ⟨pair, by simp [global]⟩, rfl⟩
  · exact .inr ⟨_, ⟨pair, by simp [global]⟩, rfl⟩

private theorem symbolOrder_lt {obj : Object} {index : Nat} (mem : index ∈ symbolOrder obj) :
    index < obj.symbols.length := by
  simp only [symbolOrder, List.mem_append, List.mem_map, List.mem_filter] at mem
  rcases mem with ⟨_, ⟨zipped, -⟩, rfl⟩ | ⟨_, ⟨zipped, -⟩, rfl⟩ <;>
    simpa using (List.of_mem_zip zipped).1

private def symbolWire (w : WordWidth) (obj : Object) (nameOffset : Nat) (sym : Symbol) : Record :=
  let place := sym.def?.getD (0, 0)
  let shndx := if sym.def?.isSome then place.1 + 1 else 0
  match w with
  | .w32 =>
    [.le 4 nameOffset, .le 4 place.2, .le 4 sym.size, .le 1 (symbolInfo obj sym), .le 1 0,
      .le 2 shndx]
  | .w64 =>
    [.le 4 nameOffset, .le 1 (symbolInfo obj sym), .le 1 0, .le 2 shndx, .le 8 place.2,
      .le 8 sym.size]

private theorem symbolBytes_eq_wire (w : WordWidth) (obj : Object) (nameOffset : Nat)
    (sym : Symbol) :
    symbolBytes w obj nameOffset sym = Record.bytes (symbolWire w obj nameOffset sym) := by
  cases w <;> simp [symbolBytes, symbolWire, Record.bytes, Field.bytes]

private theorem symbolBytes_length (w : WordWidth) (obj : Object) (nameOffset : Nat)
    (sym : Symbol) : (symbolBytes w obj nameOffset sym).length = symEntrySize w := by
  rw [symbolBytes_eq_wire, Record.bytes_length]
  cases w <;> rfl

private theorem symbolTable_length (w : WordWidth) (obj : Object) :
    (symbolTable w obj).length = (obj.symbols.length + 1) * symEntrySize w := by
  simp [symbolTable, zeros, orderedSymbols, symbolOrder_length,
    length_flatten_records
        (fun entry : Nat × Symbol => symbolBytes w obj ((symbolNames obj).offset entry.1) entry.2)
        (fun entry => symbolBytes_length w _ _ _),
    Nat.succ_mul, Nat.add_comm]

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
    obj.symbols.length <
      match obj.machine.width with
      | .w32 => 2 ^ 24
      | .w64 => 2 ^ 32 := by
  cases h : obj.machine.width
  · simpa [h] using wellFormed.symCount h
  · have hIn : symtabEntry .w64 obj ∈ (placedFile .w64 obj).map PlacedSection.entry := by
      rw [placedFile, placeSections_entries]
      simp [fileSections, tailSections, symtabEntry]
    obtain ⟨_, hp, hEq⟩ := List.mem_map.mp hIn
    obtain ⟨_, _, hSplit⟩ := placedBodies_split hp
    have hLen : (symbolTable .w64 obj).length ≤ (relocatableBytes obj).length := by
      rw [relocatableBytes, h, placedFile, hSplit.1, hEq]
      simp
      omega
    have := wellFormed.file
    rw [symbolTable_length, symEntrySize] at hLen
    dsimp only
    omega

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

private theorem readReloc_drop {w : WordWidth} {machine : Machine} (file : List UInt8)
    (kept : List Nat) (sectionIdx offset : Nat) :
    readReloc w machine file kept sectionIdx offset =
      readReloc w machine (file.drop offset) kept sectionIdx 0 := by
  simp [readReloc, readRawReloc, readLe_eq, List.drop_drop]

private theorem readRawSymbol_bytes {obj : Object} {sym : Symbol} (wellFormed : WellFormed obj)
    (hMem : sym ∈ obj.symbols) :
    ∀ {nameOffset : Nat},
      nameOffset < 2 ^ 32 →
        ∀ rest : List UInt8,
          readRawSymbol obj.machine.width (symbolBytes obj.machine.width obj nameOffset sym ++ rest)
              0 =
            (nameOffset, (sym.def?.getD (0, 0)).2, sym.size, symbolInfo obj sym,
              if sym.def?.isSome then (sym.def?.getD (0, 0)).1 + 1 else 0) := by
  intro nameOffset hName rest
  have hSym := wellFormed.symbols sym hMem
  rw [wordBound_eq] at hSym
  have count := wellFormed.count
  have hInfoLt : symbolInfo obj sym < 256 ^ 1 := by
    unfold symbolInfo
    cases elfGlobal sym <;> cases sym.def? <;> simp <;> split <;> decide
  have hVal : (sym.def?.getD (0, 0)).2 < 256 ^ wordBytes obj.machine.width := by
    cases h : sym.def? with
    | none => cases obj.machine.width <;> decide
    | some place => exact (hSym.1 place h).2
  have hShndx : (if sym.def?.isSome then (sym.def?.getD (0, 0)).1 + 1 else 0) < 256 ^ 2 := by
    cases h : sym.def? with
    | none => decide
    | some place =>
      have := (hSym.1 place h).1
      grind
  have hSize := hSym.2.1
  rw [symbolBytes_eq_wire]
  cases hW : obj.machine.width <;>
    simp only [hW, wordBytes, readRawSymbol, Nat.zero_add, Prod.mk.injEq] at hVal hSize ⊢
  · exact
      ⟨Record.readLe_at_eq (index := 0) rfl rfl (by omega),
        Record.readLe_at_eq (index := 1) rfl rfl hVal,
        Record.readLe_at_eq (index := 2) rfl rfl hSize,
        Record.readLe_at_eq (index := 3) rfl rfl hInfoLt,
        Record.readLe_at_eq (index := 5) rfl rfl hShndx⟩
  · exact
      ⟨Record.readLe_at_eq (index := 0) rfl rfl (by omega),
        Record.readLe_at_eq (index := 4) rfl rfl hVal,
        Record.readLe_at_eq (index := 5) rfl rfl hSize,
        Record.readLe_at_eq (index := 1) rfl rfl hInfoLt,
        Record.readLe_at_eq (index := 3) rfl rfl hShndx⟩

private theorem readSymbol_bytes {obj : Object} {sym : Symbol} {nameOffset : Nat}
    (wellFormed : WellFormed obj) (hMem : sym ∈ obj.symbols)
    (hName : nameOffset < 2 ^ 32 ∧ readName (symbolNames obj).bytes nameOffset = .ok sym.name) :
    ∀ rest,
      readSymbol obj.machine.width (symbolBytes obj.machine.width obj nameOffset sym ++ rest)
          (symbolNames obj).bytes ((List.range obj.sections.length).map (· + 1)) 0 =
        .ok (some { sym with global := elfGlobal sym }) := by
  intro rest
  rw [readSymbol, readRawSymbol_bytes wellFormed hMem hName.1 rest]
  have count := wellFormed.count
  cases defined : sym.def? with
  | none => simp [defined, hName.2, symbolInfo, elfGlobal, pure, Except.pure, bind, Except.bind]
  | some place =>
    have inObject := ((wellFormed.symbols sym hMem).1 place defined).1
    have hInfo :
      symbolInfo obj sym % 16 ≠ 4 ∧
        symbolInfo obj sym % 16 ≠ 3 ∧ decide (16 ≤ symbolInfo obj sym) = elfGlobal sym := by
      simp only [symbolInfo, defined]
      cases elfGlobal sym <;> cases isTextSection obj place.1 <;> decide
    simp [hName.2, hInfo.1, hInfo.2.1, hInfo.2.2, show ¬place.1 + 1 ≥ 0xff00 by omega,
      objectIndex_succ inObject, pure, Except.pure, bind, Except.bind]

private def relocWire (w : WordWidth) (obj : Object) (reloc : Reloc) : Record :=
  let wb := wordBytes w
  let addU :=
    match w with
    | .w32 => (reloc.addend % (2 ^ 32 : Int)).toNat
    | .w64 => (reloc.addend % (2 ^ 64 : Int)).toNat
  [.le wb reloc.offset,
    .le wb (elfSymbolIndex obj reloc.symbol * relocSymShift w + relocType obj reloc), .le wb addU]

private theorem relocBytes_eq_wire (w : WordWidth) (obj : Object) (reloc : Reloc) :
    relocBytes w obj reloc = Record.bytes (relocWire w obj reloc) := by
  cases w <;> simp [relocBytes, relocWire, wordBytes, leInt32, leInt64, Record.bytes, Field.bytes]

private theorem relocBytes_length (w : WordWidth) (obj : Object) (reloc : Reloc) :
    (relocBytes w obj reloc).length = relaEntrySize w := by
  rw [relocBytes_eq_wire, Record.bytes_length]
  cases w <;> rfl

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

private abbrev relocInfo (obj : Object) (reloc : Reloc) : Nat :=
  elfSymbolIndex obj reloc.symbol * relocSymShift obj.machine.width + relocType obj reloc

/-- Decomposition of an ELF relocation's packed `r_info` word into its symbol index and type code.
This is proof-only evidence. -/
private structure RelocInfoSplit (obj : Object) (reloc : Reloc) : Prop where
  /-- `r_info` fits in a machine word -/
  fits : relocInfo obj reloc < 256 ^ wordBytes obj.machine.width
  /-- the upper bits recover the 1-based ordered symbol index -/
  symIdx :
    relocInfo obj reloc / relocSymShift obj.machine.width = (symbolOrder obj).idxOf reloc.symbol + 1
  /-- the lower bits recover the relocation type code -/
  kindCode : relocInfo obj reloc % relocSymShift obj.machine.width = relocType obj reloc

private theorem relocInfo_split {obj : Object} {reloc : Reloc} (wellFormed : WellFormed obj)
    (hMem : reloc ∈ obj.relocs) : RelocInfoSplit obj reloc := by
  have hType := (relocKindOf_relocType (wellFormed.relocKinds reloc hMem)).2
  have symbols := symbols_lt wellFormed
  have pos : (symbolOrder obj).idxOf reloc.symbol < obj.symbols.length := by
    rw [← symbolOrder_length]
    exact List.idxOf_lt_length_of_mem (mem_symbolOrder (wellFormed.relocs reloc hMem).2.1)
  have hPos : 0 < relocSymShift obj.machine.width := by cases obj.machine.width <;> decide
  refine
    { fits := by
        cases hW : obj.machine.width <;>
          simp only [hW, relocInfo, relocSymShift, wordBytes, elfSymbolIndex] at symbols hType ⊢ <;>
          omega
      symIdx := by
        simp only [relocInfo, elfSymbolIndex]
        rw [Nat.mul_comm _ (relocSymShift _), Nat.mul_add_div hPos, Nat.div_eq_of_lt hType]
        omega
      kindCode := by
        simp only [relocInfo]
        rw [Nat.mul_comm _ (relocSymShift _), Nat.mul_add_mod, Nat.mod_eq_of_lt hType] }

private theorem readReloc_bytes {obj : Object} {reloc : Reloc} (wellFormed : WellFormed obj)
    (hMem : reloc ∈ obj.relocs) (rest : List UInt8) :
    readReloc obj.machine.width obj.machine (relocBytes obj.machine.width obj reloc ++ rest)
        ((List.range obj.symbols.length).map (· + 1)) reloc.sectionIdx 0 =
      .ok { reloc with symbol := (symbolOrder obj).idxOf reloc.symbol } := by
  have hRel := wellFormed.relocs reloc hMem
  have hKind := relocKindOf_relocType (wellFormed.relocKinds reloc hMem)
  have hInfo := relocInfo_split wellFormed hMem
  have pos : (symbolOrder obj).idxOf reloc.symbol < obj.symbols.length := by
    rw [← symbolOrder_length]
    exact List.idxOf_lt_length_of_mem (mem_symbolOrder hRel.2.1)
  have hOff : reloc.offset < 256 ^ wordBytes obj.machine.width := by
    rw [← wordBound_eq obj.machine]
    exact hRel.2.2.1
  have hSigned :=
    decodeSigned_mod (bits := 8 * wordBytes obj.machine.width)
      (by cases obj.machine.width <;> decide)
      (by cases hW : obj.machine.width <;> simpa [hW, addendBound, wordBytes] using hRel.2.2.2.1)
      (by cases hW : obj.machine.width <;> simpa [hW, addendBound, wordBytes] using hRel.2.2.2.2)
  have hRaw :
    readRawReloc obj.machine.width (relocBytes obj.machine.width obj reloc ++ rest) 0 =
      (reloc.offset, (symbolOrder obj).idxOf reloc.symbol + 1, relocType obj reloc,
        reloc.addend) := by
    rw [relocBytes_eq_wire]
    have h0 :=
      Record.readLe_at_eq (record := relocWire obj.machine.width obj reloc) (rest := rest) (index :=
        0) (off := 0) rfl rfl hOff
    have h1 :=
      Record.readLe_at_eq (record := relocWire obj.machine.width obj reloc) (rest := rest) (index :=
        1) (off := wordBytes obj.machine.width) rfl (by simp [relocWire]) hInfo.fits
    have h2 :=
      Record.readLe_at_eq (record := relocWire obj.machine.width obj reloc) (rest := rest) (index :=
        2) (off := 2 * wordBytes obj.machine.width) rfl
        (by
          simp [relocWire]
          omega)
        (by cases hW : obj.machine.width <;> simpa [hW, wordBytes, Nat.reducePow] using hSigned.1)
    have hSym := hInfo.symIdx
    have hCode := hInfo.kindCode
    cases hW : obj.machine.width <;>
      ( simp only [hW, wordBytes, readRawReloc, Nat.zero_add, Nat.reduceMul, relocInfo,
          Prod.mk.injEq] at h0 h1 h2 hSigned hSym hCode ⊢
        rw [h0, h1, h2]
        exact ⟨rfl, hSym, hCode, hSigned.2⟩)
  simp [readReloc, hRaw, hKind.1, idxOf_succ_range pos, pos, pure, Except.pure, bind, Except.bind]

/-! ## Canonical relocatable ELF layout with non-`SHF_ALLOC` trailing sections -/

/-- The placed sections of a relocatable ELF file for `obj` at width `w` with `extra` non-loaded
trailing sections inserted between `.strtab` and `.shstrtab`. -/
@[expose]
public def nonAllocPlaced (w : WordWidth) (obj : Object) (extra : List SectionEntry) :
    List PlacedSection :=
  let front :=
    obj.sections.map objectSection ++ (withRelocs obj).map (relaEntry w obj) ++
      (tailSections w obj).take 3 ++
      extra
  let shstr := StringTable.build (front.map SectionEntry.name ++ [".shstrtab"])
  placeSections (fileHeaderSize w)
    (front ++
      [{ name := ".shstrtab", type := shtStrtab, flags := 0, align := 1, body := shstr.bytes,
         size := shstr.bytes.length }])

/-- Emit a relocatable ELF file for `obj` at width `w` with `extra` non-loaded trailing sections
inserted between `.strtab` and `.shstrtab`. -/
@[expose]
public def nonAllocAppendBytes (w : WordWidth) (obj : Object) (extra : List SectionEntry) :
    List UInt8 :=
  let front :=
    obj.sections.map objectSection ++ (withRelocs obj).map (relaEntry w obj) ++
      (tailSections w obj).take 3 ++
      extra
  let names := StringTable.build (front.map SectionEntry.name ++ [".shstrtab"])
  let placed := nonAllocPlaced w obj extra
  let shoff := alignUp (placedEnd (fileHeaderSize w) placed) (wordAlign w)
  let hdrTable :=
    zeros (sectionHeaderSize w) ++
      ((List.range placed.length).zip placed |>.map fun entry =>
          sectionHeaderBytes w (names.offset entry.1) entry.2).flatten
  let hdr : FileHeader :=
    { fileType := 1, machine := obj.machine, entry := 0, phoff := 0, phnum := 0, shoff,
      shnum := placed.length + 1, shstrndx := placed.length }
  hdr.bytes w ++
    (placedBodies (fileHeaderSize w) placed ++
      zeros (shoff - placedEnd (fileHeaderSize w) placed) ++
      hdrTable)

/-- Invariants ensuring an extra trailing section entry is non-loaded, is not a `.rela.*`
targeting an object section, and fits ELF section-header field widths for `w`. This is proof-only
evidence. -/
public structure NonAllocSectionOk (w : WordWidth) (obj : Object) (entry : SectionEntry) :
    Prop where
  /-- the section is ignored by `isLoaded` -/
  notLoaded :
    isLoaded
        { name := 0, type := entry.type, flags := entry.flags, offset := 0, size := entry.size,
          link := entry.link, info := entry.info, align := max entry.align 1 } =
      false
  /-- the section is not a relocation table targeting one of `obj`'s loaded sections -/
  notObjRela :
    ¬(entry.type = shtRela ∧ ((List.range obj.sections.length).map (· + 1)).contains entry.info)
  /-- `sh_type` fits in 32 bits -/
  typeLt : entry.type < 2 ^ 32
  /-- `sh_flags` fits in `wordBytes w` bytes -/
  flagsLt : entry.flags < 256 ^ wordBytes w
  /-- `sh_link` fits in 32 bits -/
  linkLt : entry.link < 2 ^ 32
  /-- `sh_info` fits in 32 bits -/
  infoLt : entry.info < 2 ^ 32
  /-- `sh_addralign` fits in `wordBytes w` bytes -/
  alignLt : max entry.align 1 < 256 ^ wordBytes w
  /-- `sh_size` equals the section's emitted byte length -/
  sized : entry.size = entry.body.length

/-- Bounds and extra-section invariants ensuring `nonAllocAppendBytes w obj extra` fits ELF header
fields and reads back as `normalize obj`. This is proof-only evidence. -/
public structure NonAllocAppendFits (w : WordWidth) (obj : Object) (extra : List SectionEntry) :
    Prop where
  /-- the object's machine has width `w` -/
  width : obj.machine.width = w
  /-- the object is ELF-well-formed -/
  wellFormed : WellFormed obj
  /-- total section headers fit in 16 bits -/
  sectionCount : (nonAllocPlaced w obj extra).length + 1 < 2 ^ 16
  /-- total ELF file length fits in 32 bits -/
  fileSize : (nonAllocAppendBytes w obj extra).length < 2 ^ 32
  /-- every extra trailing section satisfies `NonAllocSectionOk` -/
  extraOk : ∀ entry ∈ extra, NonAllocSectionOk w obj entry

/-! ## Direct index-based layout bundle -/

/-- Parameters of a relocatable ELF file with appended non-loaded sections. This is data. -/
private structure NonAllocLayout where
  /-- ELF word width -/
  w : WordWidth
  /-- underlying relocatable object -/
  obj : Object
  /-- extra non-loaded sections inserted before `.shstrtab` -/
  extra : List SectionEntry

private abbrev NonAllocLayout.front (L : NonAllocLayout) : List SectionEntry :=
  L.obj.sections.map objectSection ++ (withRelocs L.obj).map (relaEntry L.w L.obj) ++
    (tailSections L.w L.obj).take 3 ++
    L.extra

private abbrev NonAllocLayout.names (L : NonAllocLayout) : StringTable :=
  StringTable.build (L.front.map SectionEntry.name ++ [".shstrtab"])

private abbrev NonAllocLayout.shstrEntry (L : NonAllocLayout) : SectionEntry :=
  { name := ".shstrtab", type := shtStrtab, flags := 0, align := 1, body := L.names.bytes,
    size := L.names.bytes.length }

private abbrev NonAllocLayout.gnuEntry : SectionEntry :=
  { name := ".note.GNU-stack", type := shtProgbits, flags := 0, align := 1, body := [], size := 0 }

private abbrev NonAllocLayout.tailEntries (L : NonAllocLayout) : List SectionEntry :=
  [NonAllocLayout.gnuEntry, symtabEntry L.w L.obj, strtabEntry L.obj] ++ L.extra ++ [L.shstrEntry]

private abbrev NonAllocLayout.sections (L : NonAllocLayout) : List SectionEntry :=
  L.front ++ [L.shstrEntry]

private abbrev NonAllocLayout.placed (L : NonAllocLayout) : List PlacedSection :=
  nonAllocPlaced L.w L.obj L.extra

private abbrev NonAllocLayout.shoff (L : NonAllocLayout) : Nat :=
  alignUp (placedEnd (fileHeaderSize L.w) L.placed) (wordAlign L.w)

private abbrev NonAllocLayout.fileHeader (L : NonAllocLayout) : FileHeader :=
  { fileType := 1, machine := L.obj.machine, entry := 0, phoff := 0, phnum := 0, shoff := L.shoff,
    shnum := L.placed.length + 1, shstrndx := L.placed.length }

private abbrev NonAllocLayout.headerTable (L : NonAllocLayout) : List UInt8 :=
  zeros (sectionHeaderSize L.w) ++
    ((List.range L.placed.length).zip L.placed |>.map fun entry =>
        sectionHeaderBytes L.w (L.names.offset entry.1) entry.2).flatten

private abbrev NonAllocLayout.bytes (L : NonAllocLayout) : List UInt8 :=
  nonAllocAppendBytes L.w L.obj L.extra

private abbrev NonAllocLayout.Fits (L : NonAllocLayout) : Prop :=
  NonAllocAppendFits L.w L.obj L.extra

private abbrev NonAllocLayout.hdrAt (L : NonAllocLayout) (k : Nat) : SectionHeader :=
  (L.placed[k]?.getD default).header (L.names.offset k)

private abbrev NonAllocLayout.headers (L : NonAllocLayout) : List SectionHeader :=
  (List.range L.placed.length).map L.hdrAt

private abbrev NonAllocLayout.coreBase (L : NonAllocLayout) : Nat :=
  L.obj.sections.length + (withRelocs L.obj).length

private theorem NonAllocLayout.placed_def (L : NonAllocLayout) :
    L.placed = placeSections (fileHeaderSize L.w) L.sections :=
  rfl

private theorem NonAllocLayout.bytes_def (L : NonAllocLayout) :
    L.bytes =
      L.fileHeader.bytes L.w ++
        (placedBodies (fileHeaderSize L.w) L.placed ++
          zeros (L.shoff - placedEnd (fileHeaderSize L.w) L.placed) ++
          L.headerTable) :=
  rfl

private theorem NonAllocLayout.placed_len (L : NonAllocLayout) :
    L.placed.length = L.coreBase + L.tailEntries.length := by
  rw [L.placed_def, placeSections_length]
  simp only [NonAllocLayout.sections, NonAllocLayout.front, NonAllocLayout.coreBase,
    NonAllocLayout.tailEntries, tailSections, List.length_append, List.length_map, List.length_take,
    List.length_cons, List.length_nil]
  omega

private theorem NonAllocLayout.tail_len (L : NonAllocLayout) :
    L.tailEntries.length = 3 + L.extra.length + 1 := by
  simp [NonAllocLayout.tailEntries]
  omega

private theorem NonAllocLayout.placed_entry (L : NonAllocLayout) {k : Nat}
    (hk : k < L.placed.length) :
    (L.placed[k]?.getD default).entry = L.sections[k]?.getD default := by
  have hk' : k < L.sections.length := by rwa [L.placed_def, placeSections_length] at hk
  have h := congrArg (·[k]?) (placeSections_entries (fileHeaderSize L.w) L.sections)
  rw [L.placed_def] at hk ⊢
  simp only [List.getElem?_map, List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hk',
    Option.map_some, Option.some.injEq] at h ⊢
  exact h

private theorem NonAllocLayout.sections_eq (L : NonAllocLayout) :
    L.sections =
      (L.obj.sections.map objectSection ++ (withRelocs L.obj).map (relaEntry L.w L.obj)) ++
        L.tailEntries := by
  simp [NonAllocLayout.sections, NonAllocLayout.front, NonAllocLayout.tailEntries,
    NonAllocLayout.gnuEntry, tailSections, symtabEntry, strtabEntry, List.append_assoc]

private theorem NonAllocLayout.entry_own (L : NonAllocLayout) {k : Nat}
    (hk : k < L.obj.sections.length) :
    (L.placed[k]?.getD default).entry = objectSection L.obj.sections[k] := by
  rw [L.placed_entry (by grind [L.placed_len]), L.sections_eq, List.append_assoc,
    List.getElem?_append_left (by simp [hk]), List.getElem?_map, List.getElem?_eq_getElem hk]
  rfl

private theorem NonAllocLayout.entry_rela (L : NonAllocLayout) {j : Nat}
    (hj : j < (withRelocs L.obj).length) :
    (L.placed[L.obj.sections.length + j]?.getD default).entry =
      relaEntry L.w L.obj (withRelocs L.obj)[j] := by
  rw [L.placed_entry (by grind [L.placed_len]), L.sections_eq, List.append_assoc,
    List.getElem?_append_right (by simp), List.length_map, Nat.add_sub_cancel_left,
    List.getElem?_append_left (by simp [hj]), List.getElem?_map, List.getElem?_eq_getElem hj]
  rfl

private theorem NonAllocLayout.entry_tail (L : NonAllocLayout) {j : Nat}
    (hj : j < L.tailEntries.length) :
    (L.placed[L.coreBase + j]?.getD default).entry = L.tailEntries[j] := by
  rw [L.placed_entry (by grind [L.placed_len]), ← List.getElem?_drop, L.sections_eq,
    List.drop_left' (by simp [NonAllocLayout.coreBase]), List.getElem?_eq_getElem hj]
  rfl

private theorem NonAllocLayout.headers_getD (L : NonAllocLayout) {k : Nat}
    (hk : k < L.placed.length) : L.headers.getD k default = L.hdrAt k := by
  simp [NonAllocLayout.headers, List.getD_eq_getElem?_getD, hk]

private theorem NonAllocLayout.headers_split (L : NonAllocLayout) :
    L.headers =
      (List.range L.obj.sections.length).map L.hdrAt ++
        (List.range (withRelocs L.obj).length).map (fun j => L.hdrAt (L.obj.sections.length + j)) ++
        (List.range L.tailEntries.length).map fun j => L.hdrAt (L.coreBase + j) := by
  rw [NonAllocLayout.headers, L.placed_len, List.range_add, List.map_append,
    NonAllocLayout.coreBase, List.range_add, List.map_append, List.map_map, List.map_map]
  rfl

private theorem NonAllocLayout.tail_shstr (L : NonAllocLayout) :
    L.tailEntries[3 + L.extra.length]'(by grind [L.tail_len]) = L.shstrEntry := by
  have h : L.tailEntries[3 + L.extra.length]? = some L.shstrEntry := by
    simp only [NonAllocLayout.tailEntries, List.cons_append,
      show 3 + L.extra.length = L.extra.length + 1 + 1 + 1 by omega, List.getElem?_cons_succ]
    simp
  have hLt : 3 + L.extra.length < L.tailEntries.length := by grind [L.tail_len]
  rw [List.getElem?_eq_getElem hLt] at h
  exact Option.some.inj h

private theorem NonAllocLayout.tail_props {L : NonAllocLayout} (fits : L.Fits) {e : SectionEntry}
    (he : e ∈ L.tailEntries) :
    isLoaded
          { name := 0, type := e.type, flags := e.flags, offset := 0, size := e.size,
            link := e.link, info := e.info, align := max e.align 1 } =
        false ∧
      ¬(e.type = shtRela ∧ ((List.range L.obj.sections.length).map (· + 1)).contains e.info) := by
  simp only [NonAllocLayout.tailEntries, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false] at he
  rcases he with ((rfl | rfl | rfl) | hEx) | rfl
  · exact ⟨by decide, by simp [shtProgbits, shtRela]⟩
  · exact ⟨by simp [isLoaded, shtSymtab, shtProgbits, shtNobits], by simp [shtSymtab, shtRela]⟩
  · exact ⟨by simp [isLoaded, shtStrtab, shtProgbits, shtNobits], by simp [shtStrtab, shtRela]⟩
  · exact ⟨(fits.extraOk _ hEx).notLoaded, (fits.extraOk _ hEx).notObjRela⟩
  · exact ⟨by simp [isLoaded, shtStrtab, shtProgbits, shtNobits], by simp [shtStrtab, shtRela]⟩

private theorem NonAllocLayout.bytes_section {L : NonAllocLayout} {p : PlacedSection}
    (mem : p ∈ L.placed) :
    ∃ before tail : List UInt8,
      L.bytes = before ++ p.entry.body ++ tail ∧ before.length = p.offset := by
  rw [L.placed_def] at mem
  obtain ⟨before, tail, hSplit⟩ := placedBodies_split mem
  exact
    ⟨L.fileHeader.bytes L.w ++ before,
      tail ++ (zeros (L.shoff - placedEnd (fileHeaderSize L.w) L.placed) ++ L.headerTable), by
      rw [L.bytes_def, L.placed_def, hSplit.1]
      simp [List.append_assoc], by simp [FileHeader.bytes_length, ← hSplit.2]⟩

private theorem NonAllocLayout.entry_len_lt {L : NonAllocLayout} (fits : L.Fits) {p : PlacedSection}
    (mem : p ∈ L.placed) : p.offset + p.entry.body.length < 2 ^ 32 := by
  obtain ⟨_, _, hSplit⟩ := L.bytes_section mem
  have hFile : L.bytes.length < 2 ^ 32 := fits.fileSize
  rw [hSplit.1, List.length_append, List.length_append, hSplit.2] at hFile
  omega

private theorem NonAllocLayout.drop_at {L : NonAllocLayout} {k : Nat} (hk : k < L.placed.length) :
    ∃ rest,
      L.bytes.drop (L.placed[k]?.getD default).offset =
        (L.placed[k]?.getD default).entry.body ++ rest := by
  obtain ⟨_, tail, hSplit⟩ := L.bytes_section (by simp [hk] : L.placed[k]?.getD default ∈ L.placed)
  exact ⟨tail, by rw [hSplit.1, ← hSplit.2, List.append_assoc, List.drop_left]⟩

private theorem NonAllocLayout.contents_at {L : NonAllocLayout} {k : Nat} (hk : k < L.placed.length)
    (hSized :
      (L.placed[k]?.getD default).entry.size = (L.placed[k]?.getD default).entry.body.length) :
    contents L.bytes (L.hdrAt k) = (L.placed[k]?.getD default).entry.body := by
  obtain ⟨_, hDrop⟩ := L.drop_at hk
  simp [contents, NonAllocLayout.hdrAt, PlacedSection.header, hDrop, hSized]

private theorem NonAllocLayout.drop_headers (L : NonAllocLayout) :
    L.bytes.drop L.shoff = L.headerTable := by
  have ends := placedBodies_length (fileHeaderSize L.w) L.sections
  have aligned := le_alignUp (placedEnd (fileHeaderSize L.w) L.placed) (wordAlign L.w)
  let parts : PartList :=
    [L.fileHeader.bytes L.w, placedBodies (fileHeaderSize L.w) L.placed,
      zeros (L.shoff - placedEnd (fileHeaderSize L.w) L.placed), L.headerTable]
  simpa [parts, PartList.bytes] using
    PartList.drop_at_eq (file := L.bytes) (off := L.shoff) (parts := parts) (index := 3)
      (by simp [L.bytes_def, parts, PartList.bytes])
      (by
        simp [parts, FileHeader.bytes_length, zeros, NonAllocLayout.shoff,
          L.placed_def] at ends aligned ⊢
        omega)

private theorem NonAllocLayout.names_holds (L : NonAllocLayout) :
    L.names.Holds (L.sections.map SectionEntry.name) := by
  simpa [NonAllocLayout.names, NonAllocLayout.sections, List.map_append] using
    StringTable.build_holds (L.front.map SectionEntry.name ++ [".shstrtab"])

/-! ## Header readback, filtering, and section/symbol/relocation decoding -/

private theorem NonAllocLayout.entry_fits {L : NonAllocLayout} (fits : L.Fits) {p : PlacedSection}
    (hMem : p ∈ L.placed) : ∀ nameOffset < 2 ^ 32, (p.header nameOffset).Fits L.w := by
  intro nameOffset hNameLt
  have hW : L.obj.machine.width = L.w := fits.width
  have h2_32 : 2 ^ 32 ≤ 256 ^ wordBytes L.w := by cases L.w <;> simp [wordBytes]
  have hAlignW : max (wordAlign L.w) 1 < 256 ^ wordBytes L.w := by
    cases L.w <;> simp [wordAlign, wordBytes]
  have inFile := L.entry_len_lt fits hMem
  have hEntryMem : p.entry ∈ L.sections := by
    rw [L.placed_def] at hMem
    rw [← placeSections_entries (fileHeaderSize L.w) L.sections]
    exact List.mem_map_of_mem hMem
  have count := fits.wellFormed.count
  have relocsLe := withRelocs_length_le L.obj
  rw [L.sections_eq] at hEntryMem
  simp only [NonAllocLayout.tailEntries, List.mem_append, List.mem_map, List.mem_cons,
    List.not_mem_nil, or_false] at hEntryMem
  rcases hEntryMem with (⟨sec, secMem, hEq⟩ | ⟨entry, entryMem, hEq⟩) |
    (((hEq | hEq | hEq) | hEx) | hEq)
  · have secWf := fits.wellFormed.sections sec secMem
    have hAlign : sec.align < 256 ^ wordBytes L.w := by
      rw [← hW, ← wordBound_eq L.obj.machine]
      exact secWf.2.1
    have hKind : shtNobits < 2 ^ 32 ∧ shtProgbits < 2 ^ 32 ∧ sectionFlags sec.kind < 2 ^ 32 := by
      cases sec.kind <;> decide
    simp only [PlacedSection.header, ← hEq, objectSection] at inFile ⊢
    split <;> (refine ⟨hNameLt, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only at inFile ⊢ <;> omega)
  · have hIdx : entry.1 < L.obj.sections.length := by
      simpa using (List.of_mem_zip (List.mem_filter.mp entryMem).1).1
    simp only [PlacedSection.header, ← hEq, relaEntry, shtRela] at inFile ⊢
    refine ⟨hNameLt, ?_, ?_, ?_, ?_, ?_, ?_, hAlignW⟩ <;> dsimp only at inFile ⊢ <;> omega
  · simp only [PlacedSection.header, hEq, NonAllocLayout.gnuEntry, shtProgbits] at inFile ⊢
    refine ⟨hNameLt, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only at inFile ⊢ <;> omega
  · have hLoc := List.length_filter_le (fun sym => !elfGlobal sym) L.obj.symbols
    have hMul : L.obj.symbols.length + 1 ≤ (L.obj.symbols.length + 1) * symEntrySize L.w :=
      Nat.le_mul_of_pos_right _ (by cases L.w <;> decide)
    simp only [PlacedSection.header, hEq, shtSymtab, localCount,
      symbolTable_length] at inFile hLoc ⊢
    refine ⟨hNameLt, ?_, ?_, ?_, ?_, ?_, ?_, hAlignW⟩ <;> dsimp only at inFile ⊢ <;> omega
  · simp only [PlacedSection.header, hEq, shtStrtab] at inFile ⊢
    refine ⟨hNameLt, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only at inFile ⊢ <;> omega
  · have exOk := fits.extraOk _ hEx
    have hSz := exOk.sized
    exact
      ⟨hNameLt, exOk.typeLt, exOk.flagsLt, by grind [PlacedSection.header], by
        grind [PlacedSection.header], exOk.linkLt, exOk.infoLt, exOk.alignLt⟩
  · simp only [PlacedSection.header, hEq, shtStrtab] at inFile ⊢
    refine ⟨hNameLt, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only at inFile ⊢ <;> omega

private theorem NonAllocLayout.headers_read {L : NonAllocLayout} (fits : L.Fits) :
    (List.range (L.headers.length + 1)).map
        (fun i => readSectionHeader L.w L.bytes (L.shoff + i * sectionHeaderSize L.w)) =
      default :: L.headers := by
  have table :
    RecordTableView.Valid
      { file := L.bytes, base := L.shoff + sectionHeaderSize L.w, stride := sectionHeaderSize L.w,
        enc := fun entry : Nat × PlacedSection =>
          sectionHeaderBytes L.w (L.names.offset entry.1) entry.2,
        items := (List.range L.placed.length).zip L.placed } :=
    ⟨fun _ => sectionHeaderBytes_length _ _ _, [], by
      rw [← List.drop_drop, L.drop_headers, List.drop_left' (by simp [zeros]), List.append_nil]⟩
  have hShstrLe : L.names.bytes.length < 2 ^ 32 := by
    have hj : 3 + L.extra.length < L.tailEntries.length := by grind [L.tail_len]
    have hLast : L.coreBase + (3 + L.extra.length) < L.placed.length := by grind [L.placed_len]
    have hLt :=
      L.entry_len_lt fits
        (by simp [hLast] : L.placed[L.coreBase + (3 + L.extra.length)]?.getD default ∈ L.placed)
    rw [L.entry_tail hj, L.tail_shstr] at hLt
    dsimp only [NonAllocLayout.shstrEntry] at hLt
    omega
  rw [List.range_succ_eq_map, List.map_cons, Nat.zero_mul, Nat.add_zero, readSectionHeader_drop,
    L.drop_headers, readSectionHeader_null, List.map_map]
  congr 1
  rw [show L.headers.length = (List.range L.placed.length).length by simp]
  refine range_map_eq fun k hk => ?_
  have hk' : k < L.placed.length := by simpa using hk
  obtain ⟨tail, hDrop⟩ := table.drop_at (index := k) (by simpa using hk')
  simp only [List.getElem_zip, List.getElem_range] at hDrop
  have hNameLt : L.names.offset k < 2 ^ 32 := by
    have :=
      StringTable.offset_lt L.names_holds k
        (by
          rw [List.length_map, ← placeSections_length (fileHeaderSize L.w), ← L.placed_def]
          exact hk')
    omega
  simp only [Function.comp_apply, List.getElem_range, NonAllocLayout.hdrAt,
    List.getElem?_eq_getElem hk', Option.getD_some]
  rw [readSectionHeader_drop,
    show
      L.shoff + (k + 1) * sectionHeaderSize L.w =
        L.shoff + sectionHeaderSize L.w + sectionHeaderSize L.w * k
      by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
      omega,
    hDrop]
  exact readSectionHeader_bytes (L.entry_fits fits (List.getElem_mem hk') _ hNameLt) tail

private theorem NonAllocLayout.find_symtab (L : NonAllocLayout) :
    (default :: L.headers).find? (fun hdr => hdr.type = shtSymtab) =
      some (L.hdrAt (L.coreBase + 1)) := by
  have hTLen := L.tail_len
  refine
    List.find?_eq_some_iff_getElem.mpr
      ⟨by
        simp [NonAllocLayout.hdrAt, PlacedSection.header, L.entry_tail (j := 1) (by omega),
          NonAllocLayout.tailEntries, symtabEntry],
        L.coreBase + 2, by
        simp [L.placed_len]
        omega, by simp, fun j hj => ?_⟩
  cases j with
  | zero => simp [shtSymtab]
  | succ
    k =>
    simp only [List.getElem_cons_succ, List.getElem_map, List.getElem_range, NonAllocLayout.hdrAt,
      PlacedSection.header]
    by_cases hOwn : k < L.obj.sections.length
    · rw [L.entry_own hOwn]
      cases hK : L.obj.sections[k].kind <;>
        simp [hK, objectSection, shtProgbits, shtNobits, shtSymtab]
    · by_cases hRela : k < L.coreBase
      · rw [show k = L.obj.sections.length + (k - L.obj.sections.length) by omega,
          L.entry_rela
            (by
              unfold NonAllocLayout.coreBase at hRela
              omega)]
        simp [relaEntry, shtRela, shtSymtab]
      · rw [show k = L.coreBase + 0 by omega, L.entry_tail (by omega)]
        simp [NonAllocLayout.tailEntries, NonAllocLayout.gnuEntry, shtProgbits, shtSymtab]

private theorem NonAllocLayout.filter_rela {L : NonAllocLayout} (fits : L.Fits) :
    (default :: L.headers).filter
        (fun header =>
          decide (header.type = shtRela) &&
            ((List.range L.obj.sections.length).map (· + 1)).contains header.info) =
      (List.range (withRelocs L.obj).length).map fun j => L.hdrAt (L.obj.sections.length + j) := by
  let p (h : SectionHeader) : Bool :=
    decide (h.type = shtRela) && ((List.range L.obj.sections.length).map (· + 1)).contains h.info
  change (default :: L.headers).filter p = _
  simp only [List.filter_cons, show p default = false by simp [p, shtRela], Bool.false_eq_true,
    ite_false]
  rw [L.headers_split, List.filter_append, List.filter_append]
  have hOwn : ((List.range L.obj.sections.length).map L.hdrAt).filter p = [] :=
    List.filter_eq_nil_iff.mpr fun _ hm => by
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hm
      have hk' := List.mem_range.mp hk
      simp only [p, NonAllocLayout.hdrAt, PlacedSection.header, L.entry_own hk']
      cases hK : L.obj.sections[k].kind <;>
        simp [hK, objectSection, shtProgbits, shtNobits, shtRela]
  have hRela :
    ((List.range (withRelocs L.obj).length).map fun j => L.hdrAt (L.obj.sections.length + j)).filter
        p =
      (List.range (withRelocs L.obj).length).map fun j => L.hdrAt (L.obj.sections.length + j) :=
    List.filter_eq_self.mpr fun _ hm => by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hm
      have hj' := List.mem_range.mp hj
      have hLt : (withRelocs L.obj)[j].1 < L.obj.sections.length := by
        simpa using (List.of_mem_zip (List.mem_filter.mp (List.getElem_mem hj')).1).1
      simp only [p, NonAllocLayout.hdrAt, PlacedSection.header, L.entry_rela hj', relaEntry,
        List.contains_iff_mem, List.mem_map, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨trivial, _, hLt, rfl⟩
  have hTail :
    ((List.range L.tailEntries.length).map fun j => L.hdrAt (L.coreBase + j)).filter p = [] :=
    List.filter_eq_nil_iff.mpr fun _ hm => by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hm
      have hj' := List.mem_range.mp hj
      simp only [p, NonAllocLayout.hdrAt, PlacedSection.header, L.entry_tail hj', Bool.and_eq_true,
        decide_eq_true_eq]
      exact (L.tail_props fits (List.getElem_mem hj')).2
  rw [hOwn, hRela, hTail]
  simp

private theorem NonAllocLayout.loaded_eq {L : NonAllocLayout} (fits : L.Fits) :
    (List.range (L.headers.length + 1)).filter
        (fun i => isLoaded ((default :: L.headers).getD i default)) =
      (List.range L.obj.sections.length).map (· + 1) := by
  rw [List.range_succ_eq_map, List.filter_cons]
  simp only [List.getD_cons_zero, show isLoaded default = false by decide, Bool.false_eq_true,
    ite_false, List.filter_map]
  congr 1
  simp only [Function.comp_def, List.getD_cons_succ, List.length_map, List.length_range]
  rw [L.placed_len, NonAllocLayout.coreBase, List.range_add, List.range_add, List.filter_append,
    List.filter_append, List.filter_map, List.filter_map]
  have hOwn :
    (List.range L.obj.sections.length).filter (fun k => isLoaded (L.headers.getD k default)) =
      List.range L.obj.sections.length :=
    List.filter_eq_self.mpr fun k hk => by
      have hk' := List.mem_range.mp hk
      rw [L.headers_getD (by grind [L.placed_len])]
      simp only [NonAllocLayout.hdrAt, PlacedSection.header, L.entry_own hk']
      cases hK : L.obj.sections[k].kind <;>
        simp [hK, objectSection, isLoaded, sectionFlags, shtProgbits, shtNobits]
  have hRela :
    (List.range (withRelocs L.obj).length).filter
        (fun j => isLoaded (L.headers.getD (L.obj.sections.length + j) default)) =
      [] :=
    List.filter_eq_nil_iff.mpr fun j hj => by
      have hj' := List.mem_range.mp hj
      rw [L.headers_getD (by grind [L.placed_len])]
      simp [NonAllocLayout.hdrAt, PlacedSection.header, L.entry_rela hj', relaEntry, isLoaded,
        shtRela, shtProgbits, shtNobits]
  have hTail :
    (List.range L.tailEntries.length).filter
        (fun j => isLoaded (L.headers.getD (L.coreBase + j) default)) =
      [] :=
    List.filter_eq_nil_iff.mpr fun j hj => by
      have hj' := List.mem_range.mp hj
      rw [L.headers_getD (by grind [L.placed_len])]
      simp only [NonAllocLayout.hdrAt, PlacedSection.header, L.entry_tail hj']
      simpa [isLoaded] using (L.tail_props fits (List.getElem_mem hj')).1
  simp only [Function.comp_def]
  simp only [NonAllocLayout.coreBase] at hTail
  rw [hOwn, hRela, hTail]
  simp

private theorem WellFormed.bss_zeros {obj : Object} (wf : WellFormed obj) {sec : Section}
    (mem : sec ∈ obj.sections) (bss : sec.kind = .bss) : ∀ b ∈ sec.bytes, b = 0 := by
  obtain ⟨_, _, hRest⟩ := wf.sections sec mem
  exact hRest.2 bss

private theorem NonAllocLayout.sec_read {L : NonAllocLayout} (fits : L.Fits) {k : Nat}
    (own : k < L.obj.sections.length) :
    (do
        let header := L.headers.getD k default
        let name ← readName L.names.bytes header.name
        pure
            { name := name, kind := sectionKind header, align := header.align,
              bytes :=
                if header.type = shtNobits then zeros header.size else contents L.bytes header } :
        Except String Section) =
      .ok { L.obj.sections[k] with align := max L.obj.sections[k].align 1 } := by
  have hk : k < L.placed.length := by
    rw [L.placed_len]
    simp [NonAllocLayout.coreBase]
    omega
  have hkS : k < L.sections.length := by rwa [L.placed_def, placeSections_length] at hk
  have hEnt := L.entry_own own
  have secWf := fits.wellFormed.sections _ (List.getElem_mem own)
  have hNameAt :
    (L.sections.map SectionEntry.name)[k]'(by simpa using hkS) = L.obj.sections[k].name := by
    have hSec : L.sections[k]'hkS = objectSection L.obj.sections[k] := by
      have := (L.placed_entry hk).symm.trans hEnt
      simpa only [List.getElem?_eq_getElem hkS, Option.getD_some] using this
    simp only [List.getElem_map, hSec, objectSection]
    split <;> rfl
  have hName : readName L.names.bytes (L.names.offset k) = .ok L.obj.sections[k].name := by
    simpa only [List.append_nil, hNameAt] using
      StringTable.readName_at L.names_holds (index := k) (by simpa using hkS)
        (by
          rw [hNameAt]
          exact secWf.1)
        []
  dsimp only
  rw [L.headers_getD hk]
  cases kind : L.obj.sections[k].kind
  case bss =>
    simp [NonAllocLayout.hdrAt, PlacedSection.header, hEnt, objectSection, kind, hName, sectionKind,
      sectionFlags, shtNobits,
      zeros_eq_of_all_zero (fits.wellFormed.bss_zeros (List.getElem_mem own) kind), pure,
      Except.pure, bind, Except.bind]
  all_goals
    have hCont := L.contents_at hk (by simp [hEnt, objectSection, kind])
    simp only [NonAllocLayout.hdrAt, PlacedSection.header, hEnt, objectSection, kind, hName,
      sectionKind, sectionFlags, shtNobits, shtProgbits, pure, Except.pure, bind,
      Except.bind] at hCont ⊢
    simpa using hCont

private abbrev NonAllocLayout.symtabHdr (L : NonAllocLayout) : SectionHeader :=
  L.hdrAt (L.coreBase + 1)

private theorem NonAllocLayout.symtab_table (L : NonAllocLayout) :
    RecordTableView.Valid
      { file := L.bytes, base := L.symtabHdr.offset + symEntrySize L.w, stride := symEntrySize L.w,
        enc := fun entry : Nat × Symbol =>
          symbolBytes L.w L.obj ((symbolNames L.obj).offset entry.1) entry.2,
        items := (List.range (orderedSymbols L.obj).length).zip (orderedSymbols L.obj) } := by
  have hTLen := L.tail_len
  have hSymEnt : (L.placed[L.coreBase + 1]?.getD default).entry = symtabEntry L.w L.obj :=
    L.entry_tail (j := 1) (by omega)
  obtain ⟨restSym, tableDrop⟩ := L.drop_at (k := L.coreBase + 1) (by grind [L.placed_len])
  exact
    ⟨fun entry => symbolBytes_length _ _ _ entry.2, restSym, by
      rw [← List.drop_drop,
        show L.symtabHdr.offset = (L.placed[L.coreBase + 1]?.getD default).offset from rfl,
        tableDrop, hSymEnt]
      simp only [symbolTable, List.append_assoc]
      exact List.drop_left' (by simp [zeros])⟩

private theorem NonAllocLayout.sym_read_at {L : NonAllocLayout} (fits : L.Fits) {j : Nat}
    (hj : j < (orderedSymbols L.obj).length) :
    ∀ {tail},
      L.bytes.drop (L.symtabHdr.offset + (j + 1) * symEntrySize L.w) =
          symbolBytes L.w L.obj ((symbolNames L.obj).offset j) (orderedSymbols L.obj)[j] ++ tail →
        readSymbol L.w L.bytes (symbolNames L.obj).bytes
            ((List.range L.obj.sections.length).map (· + 1))
            (L.symtabHdr.offset + (j + 1) * symEntrySize L.w) =
          .ok
            (some
              { (orderedSymbols L.obj)[j] with
                global := elfGlobal (orderedSymbols L.obj)[j] }) := by
  intro tail hDrop
  have hW : L.obj.machine.width = L.w := fits.width
  have h2 : 2 < L.tailEntries.length := by
    rw [L.tail_len]
    omega
  have hStrLt : (symbolNames L.obj).bytes.length < 2 ^ 32 := by
    have hLt :=
      L.entry_len_lt fits
        (by simp [L.placed_len] : L.placed[L.coreBase + 2]?.getD default ∈ L.placed)
    rw [L.entry_tail h2] at hLt
    simp only [NonAllocLayout.tailEntries, List.cons_append, List.getElem_cons_succ,
      List.getElem_cons_zero] at hLt
    omega
  have hIdx : (symbolOrder L.obj)[j]'(by simpa [orderedSymbols] using hj) < L.obj.symbols.length :=
    symbolOrder_lt (List.getElem_mem _)
  have hMemSym : (orderedSymbols L.obj)[j] ∈ L.obj.symbols := by
    simp only [orderedSymbols, List.getElem_map, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hIdx, Option.getD_some]
    exact List.getElem_mem hIdx
  have hName :=
    StringTable.build_read_at (names := (orderedSymbols L.obj).map Symbol.name) (index := j)
      (by simpa using hj) (by simpa using (fits.wellFormed.symbols _ hMemSym).2.2) []
  simp only [List.append_nil, List.getElem_map] at hName
  rw [readSymbol_drop, hDrop, ← hW]
  exact
    readSymbol_bytes (nameOffset := (symbolNames L.obj).offset j) fits.wellFormed hMemSym
      ⟨by
        simp only [symbolNames] at *
        omega, hName.2⟩
      tail

private theorem NonAllocLayout.syms_read {L : NonAllocLayout} (fits : L.Fits) :
    List.filterMapM
        (fun i => do
          let sym ←
            readSymbol L.w L.bytes
                (contents L.bytes ((default :: L.headers).getD L.symtabHdr.link default))
                ((List.range L.obj.sections.length).map (· + 1))
                (L.symtabHdr.offset + i * symEntrySize L.w)
          pure (sym.map ((i, ·))))
        ((List.range (L.symtabHdr.size / symEntrySize L.w)).drop 1) =
      .ok
        (((List.range L.obj.symbols.length).map (· + 1)).zip
          ((orderedSymbols L.obj).map fun sym => { sym with global := elfGlobal sym })) := by
  have hTLen := L.tail_len
  have hSymEnt : (L.placed[L.coreBase + 1]?.getD default).entry = symtabEntry L.w L.obj :=
    L.entry_tail (j := 1) (by omega)
  have hStrEnt : (L.placed[L.coreBase + 2]?.getD default).entry = strtabEntry L.obj :=
    L.entry_tail (j := 2) (by omega)
  have hStrCont :
    contents L.bytes ((default :: L.headers).getD L.symtabHdr.link default) =
      (symbolNames L.obj).bytes := by
    have hLink : L.symtabHdr.link = L.coreBase + 3 := by
      simp only [NonAllocLayout.symtabHdr, NonAllocLayout.hdrAt, PlacedSection.header, hSymEnt,
        symtabEntry, NonAllocLayout.coreBase]
    rw [hLink, List.getD_cons_succ, L.headers_getD (by grind [L.placed_len]),
      L.contents_at (by grind [L.placed_len]) (by rw [hStrEnt]), hStrEnt]
  have hOrdLen : (orderedSymbols L.obj).length = L.obj.symbols.length := by
    simp [orderedSymbols, symbolOrder_length]
  rw [hStrCont,
    show
      (List.range (L.symtabHdr.size / symEntrySize L.w)).drop 1 =
        (List.range
              ((List.range (orderedSymbols L.obj).length).zip (orderedSymbols L.obj)).length).map
          (· + 1)
      by
      simp only [NonAllocLayout.symtabHdr, NonAllocLayout.hdrAt, PlacedSection.header, hSymEnt,
        symtabEntry, symbolTable_length,
        Nat.mul_div_cancel _ (by cases L.w <;> decide : 0 < symEntrySize L.w), hOrdLen,
        List.length_zip, List.length_range, Nat.min_self, List.range_succ_eq_map]
      rfl,
    filterMapM_map,
    range_filterMapM_some_ok (g := fun entry : Nat × Symbol =>
      (entry.1 + 1, { entry.2 with global := elfGlobal entry.2 })) fun j hj => by
      have hj' : j < (orderedSymbols L.obj).length := by simpa using hj
      obtain ⟨tail, hDrop⟩ := L.symtab_table.drop_at (index := j) hj
      simp only [List.getElem_zip, List.getElem_range] at hDrop ⊢
      have hRead :=
        L.sym_read_at fits hj' (tail := tail)
          (by
            rw [show
                L.symtabHdr.offset + (j + 1) * symEntrySize L.w =
                  L.symtabHdr.offset + symEntrySize L.w + symEntrySize L.w * j
                by
                rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
                omega]
            exact hDrop)
      dsimp only [Function.comp_apply]
      rw [hRead]
      rfl]
  simp [List.zip_map, hOrdLen]

private theorem NonAllocLayout.relocs_read {L : NonAllocLayout} (fits : L.Fits) :
    List.mapM
        (fun rela => do
          let sectionIdx ← objectIndex ((List.range L.obj.sections.length).map (· + 1)) rela.info
          (List.range (rela.size / relaEntrySize L.w)).mapM fun i =>
              readReloc L.w L.obj.machine L.bytes ((List.range L.obj.symbols.length).map (· + 1))
                sectionIdx (rela.offset + i * relaEntrySize L.w))
        ((List.range (withRelocs L.obj).length).map fun j => L.hdrAt (L.obj.sections.length + j)) =
      .ok
        ((withRelocs L.obj).map fun entry =>
          (sectionRelocs L.obj entry.1).map fun r =>
            { r with symbol := (symbolOrder L.obj).idxOf r.symbol }) := by
  have hW : L.obj.machine.width = L.w := fits.width
  rw [List.mapM_map]
  refine range_mapM_ok fun j hj => ?_
  have hk : L.obj.sections.length + j < L.placed.length := by
    rw [L.placed_len]
    simp [NonAllocLayout.coreBase]
    omega
  obtain ⟨restRela, tableRela⟩ := L.drop_at hk
  have hIdxLt : (withRelocs L.obj)[j].1 < L.obj.sections.length := by
    simpa using (List.of_mem_zip (List.mem_filter.mp (List.getElem_mem hj)).1).1
  simp only [Function.comp_apply, NonAllocLayout.hdrAt, PlacedSection.header, L.entry_rela hj,
    relaEntry] at tableRela ⊢
  rw [objectIndex_succ hIdxLt, length_flatten_records _ (relocBytes_length L.w L.obj),
    Nat.mul_div_cancel _ (by cases L.w <;> decide : 0 < relaEntrySize L.w)]
  let secIdx := (withRelocs L.obj)[j].1
  have table :
    RecordTableView.Valid
      { file := L.bytes, base := (L.placed[L.obj.sections.length + j]?.getD default).offset,
        stride := relaEntrySize L.w, enc := relocBytes L.w L.obj,
        items := sectionRelocs L.obj secIdx } :=
    ⟨relocBytes_length L.w L.obj, restRela, tableRela⟩
  simpa only [bind, Except.bind, Nat.mul_comm, secIdx, sectionRelocs] using
    table.mapM_ok (read := fun f o =>
      readReloc L.w L.obj.machine f ((List.range L.obj.symbols.length).map (· + 1)) secIdx o)
      (decode := fun r => { r with symbol := (symbolOrder L.obj).idxOf r.symbol })
      fun i hi tail hDrop => by
      dsimp only at hDrop ⊢
      rw [readReloc_drop, hDrop, ← hW]
      have chosen := List.mem_filter.mp (List.getElem_mem hi)
      have hSame : (sectionRelocs L.obj secIdx)[i].sectionIdx = secIdx := by simpa using chosen.2
      simpa only [hSame] using readReloc_bytes fits.wellFormed chosen.1 tail

private theorem NonAllocLayout.fileHeader_reads {L : NonAllocLayout} (fits : L.Fits) :
    L.fileHeader.Reads L.w L.bytes := by
  have hShoffFits : L.shoff < 256 ^ wordBytes L.w := by
    have fileLt : L.bytes.length < 2 ^ 32 := fits.fileSize
    have h := congrArg List.length L.drop_headers
    simp only [List.length_append, zeros, List.length_replicate, List.length_drop,
      NonAllocLayout.headerTable] at h
    have : 0 < sectionHeaderSize L.w := by cases L.w <;> decide
    have : 2 ^ 32 ≤ 256 ^ wordBytes L.w := by cases L.w <;> simp [wordBytes]
    omega
  rw [L.bytes_def]
  exact
    FileHeader.reads_back
      { fileType := by simp
        entry := by cases L.w <;> simp [wordBytes]
        phoff := by cases L.w <;> simp [wordBytes]
        shoff := hShoffFits
        phnum := by simp
        shnum := fits.sectionCount
        shstrndx := Nat.lt_of_succ_lt fits.sectionCount } _

private def elfNorm : RelocNorm where
  sectionOf sec := { sec with align := max sec.align 1 }
  symOrder := symbolOrder
  symbolOf sym := { sym with global := elfGlobal sym }
  relocOf obj reloc := { reloc with symbol := (symbolOrder obj).idxOf reloc.symbol }

private theorem withRelocs_flatten (obj : Object) :
    ((withRelocs obj).map fun entry =>
          (sectionRelocs obj entry.1).map (elfNorm.relocOf obj)).flatten =
      (groupedRelocs obj).map (elfNorm.relocOf obj) := by
  have hIdx :
    (withRelocs obj).map Prod.fst =
      (List.range obj.sections.length).filter
        (fun idx => obj.relocs.any fun r => r.sectionIdx = idx) := by
    simpa [withRelocs, List.filter_map, Function.comp_def] using
      congrArg (List.filter fun idx => obj.relocs.any fun r => r.sectionIdx = idx)
        (List.map_fst_zip (l₁ := List.range obj.sections.length) (l₂ := obj.sections) (by simp))
  rw [← groupedRelocs_filter_nonempty obj (elfNorm.relocOf obj), ← hIdx, List.map_map]
  rfl

private theorem NonAllocLayout.readRelocatableOf_eq {L : NonAllocLayout} (fits : L.Fits) :
    readRelocatableOf L.w L.bytes = .ok (normalize L.obj) := by
  have hdr := L.fileHeader_reads fits
  have hIdent : checkElfIdent L.w L.bytes = .ok () := by
    cases hW : L.w <;> simp [checkElfIdent, hW, hdr.magic] <;> rfl
  have hOfNum : Machine.ofNumber L.w L.obj.machine.number = some L.obj.machine := by
    rw [← fits.width]
    exact Machine.ofNumber_number
  have hNamesRead :
    contents L.bytes ((default :: L.headers).getD L.headers.length default) = L.names.bytes := by
    have hj : 3 + L.extra.length < L.tailEntries.length := by grind [L.tail_len]
    have hLast : L.coreBase + (3 + L.extra.length) < L.placed.length := by grind [L.placed_len]
    have hEnt := (L.entry_tail hj).trans L.tail_shstr
    rw [show L.headers.length = L.coreBase + (3 + L.extra.length) + 1 by
        grind [L.placed_len, L.tail_len],
      List.getD_cons_succ, L.headers_getD hLast, L.contents_at hLast (by rw [hEnt]), hEnt]
  have hOrdLen : (orderedSymbols L.obj).length = L.obj.symbols.length := by
    simp [orderedSymbols, symbolOrder_length]
  simp only [readRelocatableOf, hIdent, hdr.fileType, hdr.machine, hOfNum, hdr.shoff, hdr.shnum,
    hdr.shstrndx, show L.placed.length = L.headers.length by simp, L.headers_read fits, hNamesRead,
    L.loaded_eq fits, L.find_symtab, L.filter_rela fits, ne_eq, not_true_eq_false, ite_false]
  rw [ok_bind (rfl : (Except.ok () : Except String Unit) = .ok ()),
    ok_bind
      (by
        rw [List.mapM_map]
        exact range_mapM_ok (g := elfNorm.sectionOf) fun k own => L.sec_read fits own),
    ok_bind (L.syms_read fits), List.map_fst_zip (by simp [hOrdLen]), ok_bind (L.relocs_read fits)]
  apply congrArg Except.ok
  refine
    (RelocRoundTrip.ok (norm := elfNorm) (obj := L.obj) ?_).trans
      (by
        simp only [elfNorm, RelocNorm.apply, normalize, groupedRelocs, sectionRelocs,
          List.map_flatMap])
  exact
    ⟨rfl, by
      rw [List.map_snd_zip (by simp [hOrdLen])]
      simp [orderedSymbols, elfNorm, List.map_map, Function.comp_def], withRelocs_flatten L.obj,
      rfl⟩

/-- Reading a relocatable ELF file emitted with `nonAllocAppendBytes w obj extra` ignores all
non-`SHF_ALLOC` trailing sections in `extra` and returns `normalize obj`. -/
public theorem nonAllocAppend_readRelocatable_eq {w : WordWidth} {obj : Object}
    {extra : List SectionEntry} (fits : NonAllocAppendFits w obj extra) :
    readRelocatable (nonAllocAppendBytes w obj extra) = .ok (normalize obj) := by
  have hMagic : (nonAllocAppendBytes w obj extra).take 8 = (ident w).take 8 :=
    ((NonAllocLayout.mk w obj extra).fileHeader_reads fits).magic
  have hReadOf : readRelocatableOf w (nonAllocAppendBytes w obj extra) = .ok (normalize obj) :=
    (NonAllocLayout.mk w obj extra).readRelocatableOf_eq fits
  cases w
  · rw [readRelocatable, hMagic]
    exact hReadOf
  · have hEq : (ident .w64).take 8 = (ident .w32).take 8 ↔ False := by decide
    rw [readRelocatable, hMagic]
    simp only [hEq, ite_false]
    exact hReadOf

private theorem nonAllocAppendBytes_nil (obj : Object) :
    nonAllocAppendBytes obj.machine.width obj [] = relocatableBytes obj := by
  let L : NonAllocLayout := ⟨obj.machine.width, obj, []⟩
  have hNames : L.names = sectionNames obj.machine.width obj := by
    simp [L, NonAllocLayout.names, NonAllocLayout.front, sectionNames, tailSections,
      List.map_append]
  have hSecs : L.sections = fileSections obj.machine.width obj := by
    simp only [L, NonAllocLayout.sections, NonAllocLayout.front, NonAllocLayout.shstrEntry,
      fileSections, List.append_nil]
    rw [hNames]
    simp [tailSections, List.append_assoc]
  have hPlaced : L.placed = placedFile obj.machine.width obj := by
    rw [L.placed_def, hSecs]
    rfl
  change L.bytes = _
  rw [L.bytes_def, relocatableBytes, relocatableHeader, headersOffset, headerTable]
  simp only [NonAllocLayout.fileHeader, NonAllocLayout.shoff, NonAllocLayout.headerTable, hPlaced,
    hNames]
  rfl

/-- Reading the ELF relocatable file the writer gives for a well-formed object gives the object in
the form the writer stores it: local symbols first, imports global, relocations grouped by section
and renumbered with the symbols, and every alignment at least one. -/
public theorem readRelocatable_relocatableBytes {obj : Object} (wellFormed : WellFormed obj) :
    readRelocatable (relocatableBytes obj) = .ok (normalize obj) := by
  rw [← nonAllocAppendBytes_nil obj]
  have hCount := wellFormed.count
  have hRelocs := withRelocs_length_le obj
  have hLen := (NonAllocLayout.mk obj.machine.width obj []).placed_len
  have hTLen := (NonAllocLayout.mk obj.machine.width obj []).tail_len
  simp only [NonAllocLayout.placed, NonAllocLayout.coreBase] at hLen
  simp only [List.length_nil] at hTLen
  exact
    nonAllocAppend_readRelocatable_eq
      { width := rfl, wellFormed := wellFormed, sectionCount := by omega
        fileSize := by
          rw [nonAllocAppendBytes_nil]
          exact wellFormed.file
        extraOk := fun _ mem => by cases mem }

end Millipede.Elf

namespace Millipede

/-- The ELF format of every machine proves what an object format must: reading back an object's
file gives it in the writer's form by `readRelocatable_relocatableBytes`, the loader starts a
linked image's executable in its state by `load_executableBytes`, and the loader places the stack
by `load_stackPlaced`. -/
public theorem ObjectFormat.elf_verified (machine : Obj.Machine) :
    (ObjectFormat.elf machine).Verified
    where
  readWrite _ wellFormed := by
    simp only [ObjectFormat.elf]
    exact Elf.readRelocatable_relocatableBytes wellFormed
  loadLinked _ _ _ links _ loaded loads := by
    simp only [ObjectFormat.elf] at links loads
    obtain ⟨linkedOk, fits⟩ := Wire.link_guard_ok links
    have hMachine := Linker.link_machine linkedOk
    dsimp only at hMachine
    rw [← hMachine] at loads
    exact Elf.load_executableBytes (Elf.imageFits_fits fits) loaded loads
  loadStack _ _ _ loads := by
    simp only [ObjectFormat.elf] at loads
    exact Elf.load_stackPlaced loads

end Millipede

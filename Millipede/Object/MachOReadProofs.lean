module

public import Millipede.Object.MachOProofs

/-!
# Proofs about the Mach-O reader

The headline is `readRelocatable_relocatableBytes`: reading the Mach-O relocatable file the
writer gives for a well-formed object gives the object in the form the writer stores it,
`normalize`.

The proof follows the reader through the file. `machoPlacement` lifts section layout to
`Wire.Placement`, `relocatable_parts` cuts the file via `Wire.PartList`, `commands_flatten` walks
the four load commands and `SegmentCommand.readsBack` reads the section headers back,
`section_read` reads each section, `symbols_read` reads each symbol via `RecordTableView` and
`Wire.Record`, and `relocs_read` reads each section's relocations.
-/

namespace Millipede.MachO

open Millipede.Obj Millipede.Bytes Millipede.Wire

/-! ## The layout -/

private def machoPlacement : Placement Section :=
  { nextOffset := fun pos sec => alignUp pos sec.align, bodyOf := Section.bytes }

private theorem machoPlacement_mono : machoPlacement.Monotone := fun pos sec =>
  le_alignUp pos sec.align

private theorem placeSections_eq (pos : Nat) (sections : List Section) :
    placeSections pos sections =
      (machoPlacement.place pos sections).map fun p => ⟨p.item, p.offset⟩ := by
  induction sections generalizing pos <;> simp_all [placeSections, Placement.place, machoPlacement]

private theorem sectionBodies_eq (pos : Nat) (sections : List Section) :
    sectionBodies pos (placeSections pos sections) =
      machoPlacement.bodies pos (machoPlacement.place pos sections) := by
  induction sections generalizing pos <;>
    simp_all [placeSections, sectionBodies, Placement.place, Placement.bodies, machoPlacement]

/-- Placing sections keeps them in order. -/
theorem placeSections_sec (pos : Nat) (sections : List Section) :
    (placeSections pos sections).map PlacedSection.sec = sections := by
  rw [placeSections_eq, List.map_map]
  exact machoPlacement.place_items pos sections

/-- The contents of each placed section lie in the sections' bytes at its address. -/
theorem sectionBodies_split {pos : Nat} {sections : List Section} {placed : PlacedSection}
    (mem : placed ∈ placeSections pos sections) :
    ∃ before tail : List UInt8,
      sectionBodies pos (placeSections pos sections) = before ++ placed.sec.bytes ++ tail ∧
        pos + before.length = placed.addr := by
  rw [placeSections_eq, List.mem_map] at mem
  obtain ⟨p, hp, rfl⟩ := mem
  rw [sectionBodies_eq]
  exact machoPlacement.bodies_split machoPlacement_mono hp

/-- The `k`-th placed section of an object is one of them and holds its `k`-th section. -/
theorem placed_getD {obj : Object} {k : Nat} (own : k < obj.sections.length) :
    (layout obj).placed.getD k default ∈ (layout obj).placed ∧
      ((layout obj).placed.getD k default).sec = obj.sections[k] := by
  have sections := placeSections_sec 0 obj.sections
  have inRange : k < (layout obj).placed.length := by
    have := congrArg List.length sections
    simp only [List.length_map] at this
    simp only [layout]
    omega
  have getD : (layout obj).placed.getD k default = (layout obj).placed[k] := by
    simp [List.getD_eq_getElem?_getD, inRange]
  refine
    ⟨by
      rw [getD]
      exact List.getElem_mem inRange, ?_⟩
  have := congrArg (·[k]?) sections
  simp only [List.getElem?_map, layout] at this inRange getD ⊢
  rw [List.getElem?_eq_getElem inRange, List.getElem?_eq_getElem own] at this
  rw [getD]
  simpa using this

/-- The contents of the `k`-th section lie in the sections' bytes at its address. -/
theorem bodies_section {obj : Object} {k : Nat} (own : k < obj.sections.length) :
    ∃ before tail : List UInt8,
      (layout obj).bodies = before ++ obj.sections[k].bytes ++ tail ∧
        before.length = ((layout obj).placed.getD k default).addr := by
  obtain ⟨mem, sec⟩ := placed_getD own
  obtain ⟨before, tail, hSplit⟩ := sectionBodies_split (pos := 0) mem
  exact
    ⟨before, tail, by
      rw [← sec]
      exact hSplit.1, by simpa using hSplit.2⟩

/-- A symbol takes 16 bytes. -/
public theorem symbolBytes_length (placed : List PlacedSection) (nameOffset : Nat) (sym : Symbol) :
    (symbolBytes placed nameOffset sym).length = nlistSize := by
  unfold symbolBytes
  cases sym.def? <;> simp [length_le, nlistSize]

/-- A relocation takes 8 bytes. -/
public theorem relocBytes_length (obj : Object) (reloc : Reloc) :
    (relocBytes obj reloc).length = relocSize := by simp [relocBytes, length_le, relocSize]

/-- The symbol table order holds every symbol once. -/
theorem orderedSymbols_length (obj : Object) :
    (orderedSymbols obj).length = obj.symbols.length := by simp [orderedSymbols, symbolOrder]

/-- The symbol table holds one record per symbol. -/
public theorem symbolTable_length (obj : Object) :
    (symbolTable obj).length = nlistSize * obj.symbols.length := by
  simp [symbolTable,
    length_flatten_records
        (fun entry : Nat × Symbol =>
          symbolBytes (layout obj).placed ((symbolNames obj).offset entry.1) entry.2)
        (fun entry => symbolBytes_length _ _ _),
    orderedSymbols_length, Nat.mul_comm]

/-- The load commands of an object take `commandsSize` bytes. -/
theorem objectCommands_length (obj : Object) :
    (objectCommands obj).flatten.length = commandsSize obj := by
  simp [objectCommands, objectSegment, SegmentCommand.bytes, buildVersionCommand, symtabCommand,
    Dysymtab.bytes, command_length, length_le, zeros, field16_length, Function.comp_def,
    SectionHeader.bytes_length, List.map_const', List.sum_replicate_nat, commandsSize, alignUp,
    segmentHeaderSize, sectionHeaderSize]
  omega

/-- Where the parts of an object's file start, as the layout says. This is proof-only
evidence. -/
public structure FileParts (obj : Object) : Prop where
  /-- the sections' contents start after the load commands -/
  data : (relocatableBytes obj).drop (layout obj).dataStart = objectData obj
  /-- the relocations start at `relStart` -/
  relocs :
    (relocatableBytes obj).drop (layout obj).relStart =
      ((groupedRelocs obj).map (relocBytes obj)).flatten ++
        (symbolTable obj ++ paddedTable (symbolNames obj))
  /-- the symbols start at `symStart` -/
  symbols :
    (relocatableBytes obj).drop (layout obj).symStart =
      symbolTable obj ++ paddedTable (symbolNames obj)
  /-- the string table starts at `strStart` and ends the file -/
  strings : (relocatableBytes obj).drop (layout obj).strStart = paddedTable (symbolNames obj)

private def relocatableParts (obj : Object) : PartList :=
  [headerBytes mhObject 4 (commandsSize obj) 0, (objectCommands obj).flatten, (layout obj).bodies,
    zeros ((layout obj).relStart - ((layout obj).dataStart + (layout obj).bodies.length)),
    ((groupedRelocs obj).map (relocBytes obj)).flatten, symbolTable obj,
    paddedTable (symbolNames obj)]

private theorem relocatableBytes_eq_parts (obj : Object) :
    relocatableBytes obj = PartList.bytes (relocatableParts obj) := by
  simp [relocatableBytes, objectData, relocatableParts, PartList.bytes]

/-- An object's file holds each part where the layout says. -/
public theorem relocatable_parts (obj : Object) : FileParts obj := by
  have aligned := le_alignUp ((layout obj).dataStart + (layout obj).bodies.length) 8
  have hRelLen := length_flatten_records _ (relocBytes_length obj) (groupedRelocs obj)
  have hAt := fun {idx off} (h : off = PartList.offset (relocatableParts obj) idx) =>
    PartList.drop_at_eq (relocatableBytes_eq_parts obj) h
  refine
    ⟨by
      simpa [relocatableParts, PartList.bytes, objectData] using
        hAt (idx := 2)
          (by
            simp only [relocatableParts, PartList.offset, headerBytes_length, objectCommands_length,
              layout, Nat.add_zero]),
      by
      simpa [relocatableParts, PartList.bytes] using
        hAt (idx := 4)
          (by
            simp only [relocatableParts, PartList.offset, headerBytes_length, objectCommands_length,
              zeros, List.length_replicate, layout] at aligned ⊢
            omega),
      by
      simpa [relocatableParts, PartList.bytes] using
        hAt (idx := 5)
          (by
            simp only [relocatableParts, PartList.offset, headerBytes_length, objectCommands_length,
              zeros, List.length_replicate, hRelLen, layout, relocSize] at aligned ⊢
            omega),
      by
      simpa [relocatableParts, PartList.bytes] using
        hAt (idx := 6)
          (by
            simp only [relocatableParts, PartList.offset, headerBytes_length, objectCommands_length,
              zeros, List.length_replicate, hRelLen, symbolTable_length, layout, relocSize,
              nlistSize] at aligned ⊢
            omega)⟩

/-- An object's file ends with its string table. -/
public theorem relocatable_length (obj : Object) :
    (relocatableBytes obj).length =
      (layout obj).strStart + (paddedTable (symbolNames obj)).length := by
  have aligned := le_alignUp ((layout obj).dataStart + (layout obj).bodies.length) 8
  rw [relocatableBytes_eq_parts, PartList.bytes_length]
  simp only [relocatableParts, List.length_cons, List.length_nil, PartList.offset,
    headerBytes_length, objectCommands_length, zeros, List.length_replicate,
    length_flatten_records _ (relocBytes_length obj), symbolTable_length, layout, headerSize,
    relocSize, nlistSize] at aligned ⊢
  omega

/-- The relocations of the sections before the `k`-th, then its own, then the others'. -/
public theorem groupedRelocs_split {obj : Object} {k : Nat} (own : k < obj.sections.length) :
    ∃ rest,
      groupedRelocs obj =
        (List.range k).flatMap (sectionRelocs obj) ++ (sectionRelocs obj k ++ rest) := by
  obtain ⟨more, count⟩ : ∃ more, obj.sections.length = k + 1 + more :=
    ⟨_, (Nat.add_sub_cancel' own).symm⟩
  refine ⟨((List.range more).map (k + 1 + ·)).flatMap (sectionRelocs obj), ?_⟩
  rw [groupedRelocs, count, List.range_add, List.range_succ]
  simp [List.flatMap_append]

/-- The parts of an object's file lie in order and within its first `2^32` bytes. This is
proof-only evidence. -/
public structure Bounded (obj : Object) : Prop where
  /-- the relocations follow the sections' contents -/
  data : (layout obj).dataStart + (layout obj).bodies.length ≤ (layout obj).relStart
  /-- the symbols follow the relocations -/
  relocs : (layout obj).relStart + relocSize * (groupedRelocs obj).length = (layout obj).symStart
  /-- the string table follows the symbols and lies below `2^32` -/
  file : (layout obj).symStart ≤ (layout obj).strStart ∧ (layout obj).strStart < 2 ^ 32

/-- A well-formed object's file lies within `2^32` bytes, its parts in order. -/
public theorem bounded {obj : Object} (wellFormed : WellFormed obj) : Bounded obj := by
  have := relocatable_length obj
  have := wellFormed.file
  exact
    ⟨le_alignUp ((layout obj).dataStart + (layout obj).bodies.length) 8, rfl,
      ⟨by simp [layout], by omega⟩⟩

/-- Each section header of a well-formed object's file fits its fields. -/
public theorem objectSectionHeader_fits {obj : Object} (wellFormed : WellFormed obj) {k : Nat}
    (own : k < obj.sections.length) : (objectSectionHeader obj k).Fits := by
  have bound := bounded wellFormed
  have data := bound.data
  have relocs := bound.relocs
  have file := bound.file
  obtain ⟨before, tail, hSplit⟩ := bodies_section own
  have addr := hSplit.2
  obtain ⟨-, sec⟩ := placed_getD own
  obtain ⟨rest, grouped⟩ := groupedRelocs_split own
  have bodies := congrArg List.length hSplit.1
  have count := congrArg List.length grouped
  have align := (wellFormed.sections _ (List.getElem_mem own)).1
  have log : Nat.log2 obj.sections[k].align < 64 :=
    if z : obj.sections[k].align = 0 then by simp [z] else (Nat.log2_lt z).mpr align
  simp only [List.length_append] at bodies count
  simp only [relocSize] at relocs
  refine ⟨⟨field16_length _, field16_length _⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  all_goals simp only [objectSectionHeader, sec, relocSize]
  all_goals
    first
    | omega
    | decide
    | (split <;> omega)
    | cases obj.sections[k].kind <;> decide

/-- The segment command of a well-formed object's file fits its fields. -/
theorem objectSegment_fits {obj : Object} (wellFormed : WellFormed obj) :
    (objectSegment obj).Fits := by
  have bound := bounded wellFormed
  have data := bound.data
  have relocs := bound.relocs
  have file := bound.file
  refine
    ⟨by
      simp [objectSegment]
      omega, by simp [objectSegment], ?_, ?_⟩
  · simp only [objectSegment, List.length_map, List.length_range]
    have := wellFormed.count
    omega
  · simp only [objectSegment, List.mem_map, List.mem_range]
    rintro _ ⟨k, own, rfl⟩
    exact objectSectionHeader_fits wellFormed own

/-- Walking the load commands of a well-formed object's file finds the four the writer wrote. -/
theorem object_commands {obj : Object} (wellFormed : WellFormed obj) :
    commands (relocatableBytes obj) 4 headerSize =
      suffixes (objectCommands obj) (objectData obj) := by
  have walk :=
    commands_flatten (headerBytes mhObject 4 (commandsSize obj) 0) (objectCommands obj)
      (objectData obj)
      (by
        simp only [objectCommands, List.mem_cons, List.not_mem_nil, or_false]
        rintro cmd (rfl | rfl | rfl | rfl)
        · exact SegmentCommand.sized (objectSegment_fits wellFormed).count
        all_goals exact command_sized _ _ (by simp [length_le, zeros, alignUp]))
  rw [headerBytes_length] at walk
  exact walk

/-! ## The sections read back -/

/-- The bytes of an object's file at the offset of its `k`-th section's contents start with
them. -/
public theorem drop_section {obj : Object} {k : Nat} (own : k < obj.sections.length) :
    ((relocatableBytes obj).drop
            ((layout obj).dataStart + ((layout obj).placed.getD k default).addr)).take
        obj.sections[k].bytes.length =
      obj.sections[k].bytes := by
  obtain ⟨before, tail, hSplit⟩ := bodies_section own
  rw [← List.drop_drop, (relocatable_parts obj).data, objectData, hSplit.1, ← hSplit.2]
  simp

/-- The kind of a section reads back from the segment and flags the writer gives it. -/
theorem sectionKind_written (kind : SectionKind) {header : SectionHeader}
    (segname : header.segname = field16 (segName kind)) (flags : header.flags = sectionFlags kind) :
    sectionKind header = kind := by cases kind <;> simp [sectionKind, segname, flags] <;> decide

/-- Each section of a well-formed object reads back named for its kind, with its alignment a
power of two. -/
public theorem section_read {obj : Object} (wellFormed : WellFormed obj) {k : Nat}
    (own : k < obj.sections.length) :
    readSection (relocatableBytes obj) (objectSectionHeader obj k) =
      .ok
        { obj.sections[k] with
          name := sectName obj.sections[k].kind, align := 2 ^ Nat.log2 obj.sections[k].align } := by
  obtain ⟨-, sec⟩ := placed_getD own
  obtain ⟨align, zeroed⟩ := wellFormed.sections _ (List.getElem_mem own)
  have log : Nat.log2 obj.sections[k].align < 64 :=
    if z : obj.sections[k].align = 0 then by simp [z] else (Nat.log2_lt z).mpr align
  have kind : sectionKind (objectSectionHeader obj k) = obj.sections[k].kind :=
    sectionKind_written _ (by simp only [objectSectionHeader, sec])
      (by simp only [objectSectionHeader, sec])
  have zerofill :
    ((objectSectionHeader obj k).flags % 256 = sZerofill) = (obj.sections[k].kind = .bss) := by
    simp only [objectSectionHeader, sec]
    cases obj.sections[k].kind <;> decide
  have fields :
    (objectSectionHeader obj k).align = Nat.log2 obj.sections[k].align ∧
      (objectSectionHeader obj k).size = obj.sections[k].bytes.length ∧
      (objectSectionHeader obj k).offset =
        if obj.sections[k].kind = .bss then 0
        else (layout obj).dataStart + ((layout obj).placed.getD k default).addr := by
    simp only [objectSectionHeader, sec]
    simp
  rw [readSection]
  simp only [kind, zerofill, fields.1, fields.2.1, fields.2.2, Nat.not_le.mpr log, ite_false]
  by_cases bss : obj.sections[k].kind = .bss
  · have zeros : zeros obj.sections[k].bytes.length = obj.sections[k].bytes :=
      (List.eq_replicate_iff.mpr ⟨rfl, zeroed bss⟩).symm
    simp [bss, zeros, pure, Except.pure]
  · have contents := drop_section own
    simp only [List.getD_eq_getElem?_getD] at contents
    simp [bss, contents, pure, Except.pure]

/-! ## Symbols read back -/

/-- A symbol reads the same from the bytes after its offset. -/
public theorem readSymbol_drop (file strings : List UInt8) (headers : List SectionHeader)
    (offset : Nat) :
    readSymbol file strings headers offset = readSymbol (file.drop offset) strings headers 0 := by
  simp only [readSymbol, readLe_drop, Nat.add_zero]

/-- One symbol's record as the writer writes it and the reader reads it: the sections' addresses
the writer gives and the section headers the reader reads, the string table, the offset of the
symbol's name and the symbol. This is data. -/
public structure SymbolRecord where
  /-- the sections at the addresses the writer gives them -/
  placed : List PlacedSection
  /-- the section headers the reader reads -/
  headers : List SectionHeader
  /-- the string table -/
  strings : List UInt8
  /-- the offset of the symbol's name -/
  nameOffset : Nat
  /-- the symbol -/
  sym : Symbol

/-- A symbol's record reads back: its name is at its offset and has no zero byte, its numbers fit,
and the header of its section holds the section's address. This is proof-only evidence. -/
public structure SymbolRecord.Fits (record : SymbolRecord) : Prop where
  /-- the name's offset fits in 32 bits -/
  nameFits : record.nameOffset < 2 ^ 32
  /-- the name, with its ending zero, is at its offset of the string table -/
  named : ∃ tail, record.strings.drop record.nameOffset = cString record.sym.name ++ tail
  /-- the name has no zero byte -/
  noZero : 0 ∉ record.sym.name.toUTF8.toList
  /-- the section is one of fewer than 255 whose header holds its address, and the symbol's
  address fits in 64 bits -/
  defined :
    ∀ place,
      record.sym.def? = some place →
        place.1 < record.headers.length ∧
          place.1 < 255 ∧
          (record.headers.getD place.1 default).addr = (record.placed.getD place.1 default).addr ∧
          (record.placed.getD place.1 default).addr + place.2 < 2 ^ 64

/-- The record the writer gives a symbol reads back as the symbol, external when it is undefined
and without a size, whatever bytes follow it. -/
public theorem readSymbol_bytes {record : SymbolRecord} (fits : record.Fits) (rest : List UInt8) :
    readSymbol (symbolBytes record.placed record.nameOffset record.sym ++ rest) record.strings
        record.headers 0 =
      .ok
        { record.sym with
          global := machoGlobal record.sym, size := 0 } := by
  have nameFits := fits.nameFits
  have named := fits.named
  have noZero := fits.noZero
  have defined := fits.defined
  cases record with
  | mk placed headers strings nameOffset sym =>
    cases sym with
    | mk name def? global size =>
      dsimp only at nameFits named noZero defined ⊢
      cases def? with
      | none =>
        simp only [readSymbol, symbolBytes, List.append_assoc, Nat.zero_add, readLe_skip_le,
          Nat.reduceLeDiff, Nat.reduceSub, Nat.le_refl, Nat.sub_self,
          readLe_here_le (by omega : nameOffset < 256 ^ 4),
          readLe_here_le (by decide : 0x01 < 256 ^ 1), readLe_here_le (by decide : 0 < 256 ^ 1),
          readLe_here_le (by decide : 0 < 256 ^ 8)]
        simp [readName_of_drop named noZero, machoGlobal, pure, Except.pure, bind, Except.bind]
      | some place =>
        have hDef := defined place rfl
        have inRange := hDef.1
        have small := hDef.2.1
        have addr := hDef.2.2.1
        have addrFits := hDef.2.2.2
        have header : headers[place.1]? = some headers[place.1] := List.getElem?_eq_getElem inRange
        have ty :
          (if global then 0x0f else 0x0e) < 256 ^ 1 ∧
            (if global then 0x0f else 0x0e) / 32 = 0 ∧
            (if global then 0x0f else 0x0e) % 16 / 2 = 7 ∧
            decide ((if global then 0x0f else 0x0e) % 2 = 1) = global := by
          cases global <;> decide
        simp only [List.getD_eq_getElem?_getD, header, Option.getD_some] at addr
        simp only [readSymbol, symbolBytes, List.append_assoc, Nat.zero_add, readLe_skip_le,
          Nat.reduceLeDiff, Nat.reduceSub, Nat.le_refl, Nat.sub_self,
          readLe_here_le (by omega : nameOffset < 256 ^ 4), readLe_here_le ty.1,
          readLe_here_le (by omega : place.1 + 1 < 256 ^ 1),
          readLe_here_le (by omega : (placed.getD place.1 default).addr + place.2 < 256 ^ 8)]
        simp [readName_of_drop named noZero, ty.2.1, ty.2.2.1, ty.2.2.2, header, machoGlobal, addr,
          pure, Except.pure, bind, Except.bind]

/-- The string table the reader takes is the writer's. -/
theorem strings_read (obj : Object) :
    ((relocatableBytes obj).drop (layout obj).strStart).take
        (paddedTable (symbolNames obj)).length =
      paddedTable (symbolNames obj) := by
  rw [(relocatable_parts obj).strings, List.take_length]

/-- The symbol table order holds only the indices of the object's symbols. -/
public theorem symbolOrder_lt {obj : Object} {index : Nat} (mem : index ∈ symbolOrder obj) :
    index < obj.symbols.length := by simpa [symbolOrder] using mem

/-- The symbol table order holds the index of each of the object's symbols. -/
public theorem mem_symbolOrder {obj : Object} {index : Nat} (below : index < obj.symbols.length) :
    index ∈ symbolOrder obj := by simpa [symbolOrder] using below

/-- Each symbol of the symbol table order is one of the object's. -/
theorem orderedSymbols_mem {obj : Object} {j : Nat} (inRange : j < (orderedSymbols obj).length) :
    (orderedSymbols obj)[j] ∈ obj.symbols := by
  have below :=
    symbolOrder_lt
      (List.getElem_mem (l := symbolOrder obj) (by simpa [orderedSymbols] using inRange))
  simp [orderedSymbols, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem below]

private theorem orderedSymbol_fits {obj : Object} (wellFormed : WellFormed obj) {j : Nat}
    (inRange : j < (orderedSymbols obj).length) :
    SymbolRecord.Fits
      ⟨(layout obj).placed, (List.range obj.sections.length).map (objectSectionHeader obj),
        paddedTable (symbolNames obj), (symbolNames obj).offset j, (orderedSymbols obj)[j]⟩ := by
  have bound := bounded wellFormed
  have := relocatable_length obj
  have := wellFormed.file
  have holds := StringTable.build_holds ((orderedSymbols obj).map Symbol.name)
  obtain ⟨nameFits, noZero⟩ := (wellFormed.symbols _ (orderedSymbols_mem inRange)).symm.imp_left id
  obtain ⟨stail, named⟩ := holds.2 j (by simpa using inRange)
  have nameIn := StringTable.offset_lt holds j (by simpa using inRange)
  have tableIn : (symbolNames obj).bytes.length ≤ (paddedTable (symbolNames obj)).length := by
    simp [paddedTable]
  refine
    ⟨by
      simp only [symbolNames] at *
      omega,
      ⟨stail ++ zeros (alignUp (symbolNames obj).bytes.length 8 - (symbolNames obj).bytes.length),
        by
        rw [paddedTable,
          List.drop_append_of_le_length
            (by
              simp only [symbolNames] at *
              omega)]
        simp only [symbolNames] at named ⊢
        rw [List.getElem_map] at named
        rw [named]
        simp⟩,
      nameFits, fun place defined => by
      dsimp only at defined ⊢
      obtain ⟨own, offset⟩ := noZero place defined
      obtain ⟨before, btail, hSplit⟩ := bodies_section own
      have addr := hSplit.2
      have bodies := congrArg List.length hSplit.1
      simp only [List.length_append] at bodies
      have data := bound.data
      have relocs := bound.relocs
      have file := bound.file
      have := wellFormed.count
      exact
        ⟨by simpa using own, by omega, by
          simp [List.getD_eq_getElem?_getD, own, objectSectionHeader], by omega⟩⟩

/-- The symbol table reads back as the symbols in its order, undefined ones external and none
with a size. Each record is found with `RecordTableView.Valid.mapM_snd_ok_mul`. -/
public theorem symbols_read {obj : Object} (wellFormed : WellFormed obj) :
    (List.range obj.symbols.length).mapM
        (fun i =>
          readSymbol (relocatableBytes obj) (paddedTable (symbolNames obj))
            ((List.range obj.sections.length).map (objectSectionHeader obj))
            ((layout obj).symStart + nlistSize * i)) =
      .ok
        ((orderedSymbols obj).map fun sym =>
          { sym with
            global := machoGlobal sym, size := 0 }) := by
  have table :
    RecordTableView.Valid
      { file := relocatableBytes obj, base := (layout obj).symStart, stride := nlistSize,
        enc := fun entry : Nat × Symbol =>
          symbolBytes (layout obj).placed ((symbolNames obj).offset entry.1) entry.2,
        items := (List.range (orderedSymbols obj).length).zip (orderedSymbols obj) } :=
    ⟨fun _ => symbolBytes_length _ _ _, paddedTable (symbolNames obj),
      (relocatable_parts obj).symbols⟩
  have hMap :=
    table.mapM_snd_ok_mul (read := fun f o =>
      readSymbol f (paddedTable (symbolNames obj))
        ((List.range obj.sections.length).map (objectSectionHeader obj)) o)
      (decode := fun sym =>
      { sym with
        global := machoGlobal sym, size := 0 })
      fun j hj tail hDrop => by
      have inRange : j < (orderedSymbols obj).length := by simpa using hj
      rw [readSymbol_drop, hDrop]
      simp only [List.getElem_zip, List.getElem_range]
      exact readSymbol_bytes (orderedSymbol_fits wellFormed inRange) tail
  rw [List.length_zip, List.length_range, Nat.min_self, orderedSymbols_length,
    List.map_snd_zip (by simp [orderedSymbols_length])] at hMap
  exact hMap

/-! ## Relocations read back -/

/-- A relocation reads the same from the bytes after its offset. -/
public theorem readReloc_drop (file : List UInt8) (sections : List Section) (nsyms k offset : Nat) :
    readReloc file sections nsyms k offset = readReloc (file.drop offset) sections nsyms k 0 := by
  simp [readReloc, readLe_drop]

/-- A relocation of an object, read for section `k` with the sections read, reads back: it
patches that section, its symbol's place in the symbol table and its offset fit, and it is a
`call26` with addend zero or an `abs64` whose patched word holds its addend. This is proof-only
evidence. -/
public structure RelocFits (obj : Object) (sections : List Section) (reloc : Reloc) (k : Nat) :
    Prop where
  /-- the relocation patches section `k` -/
  same : reloc.sectionIdx = k
  /-- its symbol's place in the symbol table is one of fewer than `2^24` -/
  symbol : (symbolOrder obj).idxOf reloc.symbol < obj.symbols.length ∧ obj.symbols.length < 2 ^ 24
  /-- its offset fits in 32 bits -/
  offset : reloc.offset < 2 ^ 32
  /-- its kind and addend -/
  kind :
    (reloc.kind = .call26 ∧ reloc.addend = 0) ∨
      (reloc.kind = .abs64 ∧
        -2 ^ 63 ≤ reloc.addend ∧
        reloc.addend < 2 ^ 63 ∧
        readLe (sections.getD k default).bytes reloc.offset 8 = (reloc.addend % 2 ^ 64).toNat)

/-- The record the writer gives a relocation reads back as the relocation with its symbol
renumbered in the symbol table's order, whatever bytes follow it. -/
public theorem readReloc_bytes {obj : Object} {sections : List Section} {reloc : Reloc} {k : Nat}
    (fits : RelocFits obj sections reloc k) (rest : List UInt8) :
    readReloc (relocBytes obj reloc ++ rest) sections obj.symbols.length k 0 =
      .ok { reloc with symbol := (symbolOrder obj).idxOf reloc.symbol } := by
  have same := fits.same
  have symbol := fits.symbol.1
  have count := fits.symbol.2
  have offset := fits.offset
  have kind := fits.kind
  subst same
  have top : relocTop reloc.kind ≤ relocBranch26Top := by cases reloc.kind <;> decide
  have info : (symbolOrder obj).idxOf reloc.symbol + relocTop reloc.kind * 2 ^ 24 < 256 ^ 4 := by
    simp only [relocBranch26Top] at top
    omega
  have hF0 : readLe (relocBytes obj reloc ++ rest) 0 4 = reloc.offset := by
    simp only [relocBytes, List.append_assoc]
    exact readLe_here_le (by omega)
  have hF1 :
    readLe (relocBytes obj reloc ++ rest) 4 4 =
      (symbolOrder obj).idxOf reloc.symbol + relocTop reloc.kind * 2 ^ 24 := by
    simp only [relocBytes, List.append_assoc, readLe_skip_le, Nat.le_refl, Nat.sub_self]
    exact readLe_here_le info
  rcases reloc with ⟨sectionIdx, off, sym, rkind, value⟩
  dsimp only at symbol hF0 hF1 kind ⊢
  simp only [Nat.reducePow] at count
  have symbolField :
    ((symbolOrder obj).idxOf sym + relocTop rkind * 2 ^ 24) % 2 ^ 24 =
      (symbolOrder obj).idxOf sym := by
    omega
  have topField :
    ((symbolOrder obj).idxOf sym + relocTop rkind * 2 ^ 24) / 2 ^ 24 = relocTop rkind := by omega
  rcases kind with ⟨rfl, rfl⟩ | ⟨rfl, low, high, addend⟩
  · simp only [Nat.reducePow, relocTop, relocBranch26Top] at symbolField topField hF1
    simp [readReloc, hF0, hF1, symbolField, topField, Nat.not_le.mpr symbol, relocBranch26Top, pure,
      Except.pure]
  · have back : signed64 (value % 2 ^ 64).toNat = value := by
      simp only [signed64]
      split <;> omega
    simp only [Nat.reducePow, relocTop, relocUnsignedTop] at symbolField topField hF1
    simp only [List.getD_eq_getElem?_getD] at addend
    simp [readReloc, hF0, hF1, symbolField, topField, Nat.not_le.mpr symbol, relocBranch26Top,
      relocUnsignedTop, addend, pure, Except.pure]
    exact back

/-- A section as the writer stores it: named for its kind, with its alignment a power of two. -/
@[expose]
public def normalSection (sec : Section) : Section :=
  { sec with
    name := sectName sec.kind, align := 2 ^ Nat.log2 sec.align }

/-- A relocation of an object with its symbol renumbered in the symbol table's order. -/
@[expose]
public def renumber (obj : Object) (reloc : Reloc) : Reloc :=
  { reloc with symbol := (symbolOrder obj).idxOf reloc.symbol }

/-- The sections of a well-formed object read back in the writer's form. -/
theorem sections_read {obj : Object} (wellFormed : WellFormed obj) :
    ((List.range obj.sections.length).map (objectSectionHeader obj)).mapM
        (readSection (relocatableBytes obj)) =
      .ok (obj.sections.map normalSection) := by
  rw [List.mapM_map]
  conv =>
    rhs
    rw [← map_range_getD obj.sections, List.map_map]
  apply mapM_ok_of_mem
  simp only [List.mem_range, Function.comp]
  intro k own
  rw [section_read wellFormed own]
  simp [normalSection, List.getD_eq_getElem?_getD, own]

/-- Each section's relocations read back from the table of relocations grouped by section, each
renumbered in the symbol table's order. Each record is found with `RecordTableView.Valid.mapM_ok_mul`. -/
public theorem relocs_read {obj : Object} (wellFormed : WellFormed obj) :
    (List.range obj.sections.length).mapM
        (fun k =>
          let header : SectionHeader :=
            ((List.range obj.sections.length).map (objectSectionHeader obj)).getD k default
          (List.range header.nreloc).mapM fun j =>
            readReloc (relocatableBytes obj) (obj.sections.map normalSection) obj.symbols.length k
              (header.reloff + relocSize * j)) =
      .ok
        ((List.range obj.sections.length).map fun k =>
          (sectionRelocs obj k).map (renumber obj)) := by
  apply mapM_ok_of_mem
  simp only [List.mem_range]
  intro k own
  simp only [show
        ((List.range obj.sections.length).map (objectSectionHeader obj)).getD k default =
          objectSectionHeader obj k
        by simp [List.getD_eq_getElem?_getD, own],
    objectSectionHeader]
  obtain ⟨rest, grouped⟩ := groupedRelocs_split own
  have table :
    RecordTableView.Valid
      { file := relocatableBytes obj,
        base :=
          (layout obj).relStart + relocSize * ((List.range k).flatMap (sectionRelocs obj)).length,
        stride := relocSize, enc := relocBytes obj, items := sectionRelocs obj k } :=
    ⟨relocBytes_length obj,
      (rest.map (relocBytes obj)).flatten ++ (symbolTable obj ++ paddedTable (symbolNames obj)), by
      rw [← List.drop_drop, (relocatable_parts obj).relocs, grouped]
      simp only [List.map_append, List.flatten_append, List.append_assoc]
      exact
        List.drop_left' (by rw [length_flatten_records _ (relocBytes_length obj), Nat.mul_comm])⟩
  exact
    table.mapM_ok_mul (read := fun f o =>
      readReloc f (obj.sections.map normalSection) obj.symbols.length k o) (decode := renumber obj)
      fun j inside tail hDrop => by
      rw [readReloc_drop, hDrop]
      obtain ⟨member, same⟩ := List.mem_filter.mp (List.getElem_mem inside)
      simp only [decide_eq_true_eq] at same
      have relocOk := wellFormed.relocs _ member
      have position :
        (symbolOrder obj).idxOf (sectionRelocs obj k)[j].symbol < obj.symbols.length := by
        simpa [symbolOrder] using List.idxOf_lt_length_of_mem (mem_symbolOrder relocOk.2.1)
      refine readReloc_bytes ⟨same, ⟨position, wellFormed.count.2⟩, relocOk.2.2.1, ?_⟩ tail
      rcases relocOk.2.2.2 with call | ⟨abs, low, high, addend⟩
      · exact .inl call
      · refine .inr ⟨abs, low, high, ?_⟩
        rw [← addend, same]
        simp [normalSection, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem own]

/-- The fields of the symbol table's command read back, when they fit in 32 bits. -/
public theorem symtabCommand_reads {symoff nsyms stroff strsize : Nat}
    (fits : symoff < 2 ^ 32 ∧ nsyms < 2 ^ 32 ∧ stroff < 2 ^ 32 ∧ strsize < 2 ^ 32)
    (rest : List UInt8) :
    let cmd : List UInt8 := symtabCommand symoff nsyms stroff strsize ++ rest
    readLe cmd 8 4 = symoff ∧
      readLe cmd 12 4 = nsyms ∧ readLe cmd 16 4 = stroff ∧ readLe cmd 20 4 = strsize := by
  let fields : Record := [.le 4 symoff, .le 4 nsyms, .le 4 stroff, .le 4 strsize]
  have hCmd :
    symtabCommand symoff nsyms stroff strsize = command lcSymtab (Record.bytes fields) := by
    simp [symtabCommand, fields, Record.bytes, Field.bytes]
  dsimp only
  rw [hCmd]
  exact
    ⟨command_readLe_record (index := 0) rfl rfl (by omega),
      command_readLe_record (index := 1) rfl rfl (by omega),
      command_readLe_record (index := 2) rfl rfl (by omega),
      command_readLe_record (index := 3) rfl rfl (by omega)⟩

/-- Reading the Mach-O relocatable file the writer gives for a well-formed object gives the
object in the form the writer stores it. The proof rewrites each step of the reader in turn. -/
public theorem readRelocatable_relocatableBytes {obj : Object} (wellFormed : WellFormed obj) :
    readRelocatable (relocatableBytes obj) = .ok (normalize obj) := by
  have bound := bounded wellFormed
  have data := bound.data
  have relocs := bound.relocs
  have file := bound.file
  have := relocatable_length obj
  have := wellFormed.file
  have header :=
    headerBytes_readsBack (fileType := mhObject) (ncmds := 4) (sizeofcmds := commandsSize obj)
      (flags := 0) ⟨by decide, by decide, by decide⟩
      ((objectCommands obj).flatten ++ objectData obj)
  have segment : ∀ rest, (objectSegment obj).ReadsBack ((objectSegment obj).bytes ++ rest) :=
    SegmentCommand.readsBack (objectSegment_fits wellFormed)
  have build : ∀ rest, readLe (buildVersionCommand ++ rest) 0 4 = lcBuildVersion := fun _ =>
    read_command _ _ _ (by decide)
  have symtab :
    ∀ rest,
      readLe
          (symtabCommand (layout obj).symStart obj.symbols.length (layout obj).strStart
              (paddedTable (symbolNames obj)).length ++
            rest)
          0 4 =
        lcSymtab :=
    fun _ => read_command _ _ _ (by decide)
  have hSymCount : obj.symbols.length < 2 ^ 32 := by
    have := wellFormed.count.2
    omega
  have fields := fun rest =>
    symtabCommand_reads (symoff := (layout obj).symStart) (nsyms := obj.symbols.length) (stroff :=
      (layout obj).strStart) (strsize := (paddedTable (symbolNames obj)).length)
      ⟨by omega, hSymCount, by omega, by omega⟩ rest
  simp only [readRelocatable, relocatableBytes] at header ⊢
  simp only [header.magic, header.cpu, header.fileType, header.ncmds, ne_eq, not_true_eq_false,
    ite_false]
  rw [← relocatableBytes, object_commands wellFormed]
  simp [objectCommands, suffixes, fun r => (segment r).isSegment, build, symtab, lcSegment64,
    lcBuildVersion, lcSymtab, fun r => (segment r).sections, fields]
  have relocs := relocs_read wellFormed
  simp only [List.getD_eq_getElem?_getD] at relocs
  simp only [objectSegment, sections_read wellFormed, strings_read, List.length_map,
    List.length_range, symbols_read wellFormed, relocs, bind, Except.bind, Functor.map, Except.map,
    normalize, groupedRelocs, List.flatMap_def, Except.ok.injEq, Object.mk.injEq,
    wellFormed.machine]
  simp [normalSection, Function.comp_def]
  rfl

end Millipede.MachO

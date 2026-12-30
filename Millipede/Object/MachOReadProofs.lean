module

public import Millipede.Object.MachOProofs

/-!
# Proofs about the Mach-O reader

The headline is `readRelocatable_relocatableBytes`: reading the Mach-O relocatable file the
writer gives for a well-formed object gives the object in the form the writer stores it,
`normalize`.

`machoPlacement` lifts section placement to `Wire.Placement`, `relocatableParts` slices the file
via `Wire.PartList`, `commands_flatten` walks the four load commands, `symbols_read` reads the
symbol table via `RecordTableView.Valid.mapM_zip_ok` and `StringTable.build_read_at`,
`relocs_read` reads grouped relocations via `RecordTableView.Valid.groupedRelocs_section_ok`, and
`readRelocatable_relocatableBytes` closes via `Wire.RelocRoundTrip.ok`.
-/

namespace Millipede.MachO

open Millipede.Obj Millipede.Bytes Millipede.Wire

/-! ## Layout and placement -/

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

private theorem placed_and_body {obj : Object} {k : Nat} (own : k < obj.sections.length) :
    ((layout obj).placed.getD k default).sec = obj.sections[k] ∧
      ∃ before tail : List UInt8,
        (layout obj).bodies = before ++ obj.sections[k].bytes ++ tail ∧
          before.length = ((layout obj).placed.getD k default).addr := by
  have hItems : (layout obj).placed.map PlacedSection.sec = obj.sections := by
    rw [layout, placeSections_eq, List.map_map]
    exact machoPlacement.place_items 0 obj.sections
  have inRange : k < (layout obj).placed.length := by
    have := congrArg List.length hItems
    simp only [List.length_map] at this
    omega
  have hGetD : (layout obj).placed.getD k default = (layout obj).placed[k] := by
    simp [List.getD_eq_getElem?_getD, inRange]
  have hSec : ((layout obj).placed.getD k default).sec = obj.sections[k] := by
    have h := congrArg (·[k]?) hItems
    rw [List.getElem?_map, List.getElem?_eq_getElem inRange, List.getElem?_eq_getElem own] at h
    rw [hGetD]
    exact Option.some.inj h
  refine ⟨hSec, ?_⟩
  have hMem : (layout obj).placed.getD k default ∈ placeSections 0 obj.sections := by
    rw [hGetD]
    exact List.getElem_mem inRange
  rw [placeSections_eq, List.mem_map] at hMem
  obtain ⟨p, hp, hEq⟩ := hMem
  obtain ⟨before, tail, hSplit⟩ := machoPlacement.bodies_split machoPlacement_mono hp
  exact
    ⟨before, tail, by
      rw [layout, sectionBodies_eq, ← show p.item = obj.sections[k] by rw [← hSec, ← hEq]]
      exact hSplit.1, by
      rw [show ((layout obj).placed.getD k default).addr = p.offset by rw [← hEq]]
      simpa using hSplit.2⟩

private theorem symbolBytes_length (placed : List PlacedSection) (nameOffset : Nat) (sym : Symbol) :
    (symbolBytes placed nameOffset sym).length = nlistSize := by
  unfold symbolBytes
  cases sym.def? <;> simp [length_le, nlistSize]

private theorem relocBytes_length (obj : Object) (reloc : Reloc) :
    (relocBytes obj reloc).length = relocSize := by simp [relocBytes, length_le, relocSize]

private theorem orderedSymbols_length (obj : Object) :
    (orderedSymbols obj).length = obj.symbols.length := by simp [orderedSymbols, symbolOrder]

private theorem symbolTable_length (obj : Object) :
    (symbolTable obj).length = nlistSize * obj.symbols.length := by
  simp [symbolTable,
    length_flatten_records
        (fun entry : Nat × Symbol =>
          symbolBytes (layout obj).placed ((symbolNames obj).offset entry.1) entry.2)
        (fun _ => symbolBytes_length _ _ _),
    orderedSymbols_length, Nat.mul_comm]

private theorem objectCommands_length (obj : Object) :
    (objectCommands obj).flatten.length = commandsSize obj := by
  simp [objectCommands, objectSegment, SegmentCommand.bytes, buildVersionCommand, symtabCommand,
    Dysymtab.bytes, command_length, length_le, zeros, field16_length, Function.comp_def,
    SectionHeader.bytes_length, List.map_const', List.sum_replicate_nat, commandsSize, alignUp,
    segmentHeaderSize, sectionHeaderSize]
  omega

private def relocatableParts (obj : Object) : PartList :=
  [headerBytes mhObject 4 (commandsSize obj) 0, (objectCommands obj).flatten, (layout obj).bodies,
    zeros ((layout obj).relStart - ((layout obj).dataStart + (layout obj).bodies.length)),
    ((groupedRelocs obj).map (relocBytes obj)).flatten, symbolTable obj,
    paddedTable (symbolNames obj)]

private theorem relocatableBytes_eq_parts (obj : Object) :
    relocatableBytes obj = PartList.bytes (relocatableParts obj) := by
  simp [relocatableBytes, objectData, relocatableParts, PartList.bytes]

/-- The slices and total length of `relocatableBytes obj`. This is proof-only evidence. -/
private structure FileParts (obj : Object) : Prop where
  /-- dropping to `dataStart` exposes `objectData obj` -/
  data : (relocatableBytes obj).drop (layout obj).dataStart = objectData obj
  /-- dropping to `relStart` exposes the grouped relocations, symbol table, and string table -/
  relocs :
    (relocatableBytes obj).drop (layout obj).relStart =
      ((groupedRelocs obj).map (relocBytes obj)).flatten ++
        (symbolTable obj ++ paddedTable (symbolNames obj))
  /-- dropping to `symStart` exposes the symbol table and string table -/
  symbols :
    (relocatableBytes obj).drop (layout obj).symStart =
      symbolTable obj ++ paddedTable (symbolNames obj)
  /-- dropping to `strStart` exposes the padded string table -/
  strings : (relocatableBytes obj).drop (layout obj).strStart = paddedTable (symbolNames obj)
  /-- the file ends right after the padded string table -/
  length :
    (relocatableBytes obj).length = (layout obj).strStart + (paddedTable (symbolNames obj)).length

private theorem relocatable_parts (obj : Object) : FileParts obj := by
  have aligned := le_alignUp ((layout obj).dataStart + (layout obj).bodies.length) 8
  have hRelLen := length_flatten_records _ (relocBytes_length obj) (groupedRelocs obj)
  have hDrop := fun {idx off} (h : off = PartList.offset (relocatableParts obj) idx) =>
    PartList.drop_at_eq (relocatableBytes_eq_parts obj) h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa [relocatableParts, PartList.bytes, objectData] using
      hDrop (idx := 2)
        (by
          simp only [relocatableParts, PartList.offset, headerBytes_length, objectCommands_length,
            layout, Nat.add_zero])
  · simpa [relocatableParts, PartList.bytes] using
      hDrop (idx := 4)
        (by
          simp only [relocatableParts, PartList.offset, headerBytes_length, objectCommands_length,
            zeros, List.length_replicate, layout] at aligned ⊢
          omega)
  · simpa [relocatableParts, PartList.bytes] using
      hDrop (idx := 5)
        (by
          simp only [relocatableParts, PartList.offset, headerBytes_length, objectCommands_length,
            zeros, List.length_replicate, hRelLen, layout, relocSize] at aligned ⊢
          omega)
  · simpa [relocatableParts, PartList.bytes] using
      hDrop (idx := 6)
        (by
          simp only [relocatableParts, PartList.offset, headerBytes_length, objectCommands_length,
            zeros, List.length_replicate, hRelLen, symbolTable_length, layout, relocSize,
            nlistSize] at aligned ⊢
          omega)
  · rw [relocatableBytes_eq_parts, PartList.bytes_length]
    simp only [relocatableParts, List.length_cons, List.length_nil, PartList.offset,
      headerBytes_length, objectCommands_length, zeros, List.length_replicate, hRelLen,
      symbolTable_length, layout, headerSize, relocSize, nlistSize] at aligned ⊢
    omega

private theorem objectSectionHeader_fits {obj : Object} (wellFormed : WellFormed obj) {k : Nat}
    (own : k < obj.sections.length) : (objectSectionHeader obj k).Fits := by
  have hAligned := le_alignUp ((layout obj).dataStart + (layout obj).bodies.length) 8
  have hFileLen := (relocatable_parts obj).length
  have hFile := wellFormed.file
  have hPlaced := placed_and_body own
  have sec := hPlaced.1
  obtain ⟨before, tail, hSplit⟩ := hPlaced.2
  have addr := hSplit.2
  obtain ⟨rest, grouped⟩ := Wire.groupedRelocs_split own
  have bodies := congrArg List.length hSplit.1
  have count := congrArg List.length grouped
  have align := (wellFormed.sections _ (List.getElem_mem own)).1
  have log : Nat.log2 obj.sections[k].align < 64 :=
    if z : obj.sections[k].align = 0 then by simp [z] else (Nat.log2_lt z).mpr align
  have hSecRel : Wire.sectionRelocs obj = sectionRelocs obj := rfl
  have hData : (layout obj).dataStart + (layout obj).bodies.length ≤ (layout obj).relStart :=
    hAligned
  have hRel :
    (layout obj).relStart + relocSize * (groupedRelocs obj).length = (layout obj).symStart := rfl
  have hSym : (layout obj).symStart ≤ (layout obj).strStart := by simp [layout]
  simp only [List.length_append, Wire.groupedRelocs, hSecRel] at bodies count
  simp only [relocSize, groupedRelocs] at hRel
  refine ⟨⟨field16_length _, field16_length _⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  all_goals simp only [objectSectionHeader, sec, relocSize]
  all_goals
    first
    | omega
    | decide
    | (split <;> omega)
    | cases obj.sections[k].kind <;> decide

private theorem objectSegment_fits {obj : Object} (wellFormed : WellFormed obj) :
    (objectSegment obj).Fits := by
  have hAligned := le_alignUp ((layout obj).dataStart + (layout obj).bodies.length) 8
  have hFileLen := (relocatable_parts obj).length
  have hFile := wellFormed.file
  have hCount := wellFormed.count.1
  refine ⟨?_, by simp [objectSegment], ?_, ?_⟩
  · simp only [objectSegment, layout, relocSize, nlistSize] at hAligned hFileLen ⊢
    omega
  · simp only [objectSegment, List.length_map, List.length_range]
    omega
  · simp only [objectSegment, List.mem_map, List.mem_range]
    rintro _ ⟨k, own, rfl⟩
    exact objectSectionHeader_fits wellFormed own

private theorem object_commands {obj : Object} (wellFormed : WellFormed obj) :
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

/-! ## Sections, symbols, and relocations read back -/

private def normalSection (sec : Section) : Section :=
  { sec with
    name := sectName sec.kind, align := 2 ^ Nat.log2 sec.align }

private def renumber (obj : Object) (reloc : Reloc) : Reloc :=
  { reloc with symbol := (symbolOrder obj).idxOf reloc.symbol }

private theorem section_read {obj : Object} (wellFormed : WellFormed obj) {k : Nat}
    (own : k < obj.sections.length) :
    readSection (relocatableBytes obj) (objectSectionHeader obj k) =
      .ok (normalSection obj.sections[k]) := by
  have hPlaced := placed_and_body own
  have sec := hPlaced.1
  obtain ⟨before, tail, hSplit⟩ := hPlaced.2
  obtain ⟨align, zeroed⟩ := wellFormed.sections _ (List.getElem_mem own)
  have log : Nat.log2 obj.sections[k].align < 64 :=
    if z : obj.sections[k].align = 0 then by simp [z] else (Nat.log2_lt z).mpr align
  have kind : sectionKind (objectSectionHeader obj k) = obj.sections[k].kind := by
    simp only [sectionKind, objectSectionHeader, sec]
    cases obj.sections[k].kind <;> decide
  have zerofill :
    ((objectSectionHeader obj k).flags % 256 = sZerofill) = (obj.sections[k].kind = .bss) := by
    simp only [objectSectionHeader, sec]
    cases obj.sections[k].kind <;> decide
  rw [readSection]
  simp only [kind, zerofill]
  simp only [objectSectionHeader, sec, Nat.not_le.mpr log, ite_false, normalSection]
  by_cases bss : obj.sections[k].kind = .bss
  · simp [bss, zeros_eq_of_all_zero (zeroed bss), pure, Except.pure]
  · have contents :
      ((relocatableBytes obj).drop
              ((layout obj).dataStart + ((layout obj).placed.getD k default).addr)).take
          obj.sections[k].bytes.length =
        obj.sections[k].bytes := by
      rw [← List.drop_drop, (relocatable_parts obj).data, objectData, hSplit.1, ← hSplit.2]
      simp
    simp only [List.getD_eq_getElem?_getD] at contents
    simp [bss, contents, pure, Except.pure]

private theorem readSymbol_bytes {obj : Object} {sym : Symbol} {nameOffset : Nat}
    (wellFormed : WellFormed obj) (hMem : sym ∈ obj.symbols)
    (hName :
      nameOffset < 2 ^ 32 ∧ readName (paddedTable (symbolNames obj)) nameOffset = .ok sym.name) :
    ∀ rest,
      readSymbol (symbolBytes (layout obj).placed nameOffset sym ++ rest)
          (paddedTable (symbolNames obj))
          ((List.range obj.sections.length).map (objectSectionHeader obj)) 0 =
        .ok
          { sym with
            global := machoGlobal sym, size := 0 } := by
  intro rest
  have hAligned := le_alignUp ((layout obj).dataStart + (layout obj).bodies.length) 8
  have hFileLen := (relocatable_parts obj).length
  have hFile := wellFormed.file
  have hSym := wellFormed.symbols sym hMem
  have hCount := wellFormed.count.1
  cases sym with
  | mk name def? global size =>
    dsimp only at hName hSym ⊢
    cases def? with
    | none =>
      simp only [readSymbol, symbolBytes, List.append_assoc, Nat.zero_add, readLe_skip_le,
        Nat.reduceLeDiff, Nat.reduceSub, Nat.le_refl, Nat.sub_self,
        readLe_here_le (by omega : nameOffset < 256 ^ 4), readLe_here_le (by decide : 1 < 256 ^ 1),
        readLe_here_le (by decide : 0 < 256 ^ 8)]
      simp [hName.2, machoGlobal, pure, Except.pure, bind, Except.bind]
    | some place =>
      obtain ⟨own, offset⟩ := hSym.1 place rfl
      obtain ⟨before, btail, hSplit⟩ := (placed_and_body own).2
      have addr := hSplit.2
      have bodies := congrArg List.length hSplit.1
      have hData : (layout obj).dataStart + (layout obj).bodies.length ≤ (layout obj).relStart :=
        hAligned
      have hRel :
        (layout obj).relStart + relocSize * (groupedRelocs obj).length = (layout obj).symStart :=
        rfl
      have hSymLe : (layout obj).symStart ≤ (layout obj).strStart := by simp [layout]
      simp only [List.length_append] at bodies
      have header :
        ((List.range obj.sections.length).map (objectSectionHeader obj))[place.1]? =
          some (objectSectionHeader obj place.1) := by
        simp [own]
      have hTy : (if global then 0x0f else 0x0e) < 256 ^ 1 := by cases global <;> decide
      simp only [readSymbol, symbolBytes, List.append_assoc, Nat.zero_add, readLe_skip_le,
        Nat.reduceLeDiff, Nat.reduceSub, Nat.le_refl, Nat.sub_self,
        readLe_here_le (by omega : nameOffset < 256 ^ 4), readLe_here_le hTy,
        readLe_here_le (by omega : place.1 + 1 < 256 ^ 1),
        readLe_here_le
            (by omega : ((layout obj).placed.getD place.1 default).addr + place.2 < 256 ^ 8)]
      cases global <;>
        simp [hName.2, header, objectSectionHeader, machoGlobal, pure, Except.pure, bind,
          Except.bind, Nat.not_lt.mpr (Nat.le_add_right _ _)]

private theorem symbols_read {obj : Object} (wellFormed : WellFormed obj) :
    (List.range obj.symbols.length).mapM
        (fun i =>
          readSymbol (relocatableBytes obj) (paddedTable (symbolNames obj))
            ((List.range obj.sections.length).map (objectSectionHeader obj))
            ((layout obj).symStart + nlistSize * i)) =
      .ok
        ((orderedSymbols obj).map fun sym =>
          { sym with
            global := machoGlobal sym, size := 0 }) := by
  have hFileLen := (relocatable_parts obj).length
  have hFile := wellFormed.file
  have table :
    RecordTableView.Valid
      { file := relocatableBytes obj, base := (layout obj).symStart, stride := nlistSize,
        enc := fun entry : Nat × Symbol =>
          symbolBytes (layout obj).placed ((symbolNames obj).offset entry.1) entry.2,
        items := (List.range (orderedSymbols obj).length).zip (orderedSymbols obj) } :=
    ⟨fun _ => symbolBytes_length _ _ _, paddedTable (symbolNames obj),
      (relocatable_parts obj).symbols⟩
  simpa only [orderedSymbols_length] using
    table.mapM_zip_ok (read := fun f o =>
      readSymbol f (paddedTable (symbolNames obj))
        ((List.range obj.sections.length).map (objectSectionHeader obj)) o)
      (decode := fun sym =>
      { sym with
        global := machoGlobal sym, size := 0 })
      rfl fun j inRange tail hDrop => by
      rw [show
          ∀ f o,
            readSymbol f (paddedTable (symbolNames obj))
                ((List.range obj.sections.length).map (objectSectionHeader obj)) o =
              readSymbol (f.drop o) (paddedTable (symbolNames obj))
                ((List.range obj.sections.length).map (objectSectionHeader obj)) 0
          from fun _ _ => by simp only [readSymbol, readLe_drop, Nat.add_zero],
        hDrop]
      have hMem : (orderedSymbols obj)[j] ∈ obj.symbols := by
        have hIdxMem :
          (symbolOrder obj)[j]'(by simpa [orderedSymbols] using inRange) ∈ symbolOrder obj :=
          List.getElem_mem _
        have below :
          (symbolOrder obj)[j]'(by simpa [orderedSymbols] using inRange) < obj.symbols.length := by
          simp only [symbolOrder, List.mem_mergeSort, List.mem_range] at hIdxMem
          exact hIdxMem
        simp [orderedSymbols, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem below]
      have hName :=
        StringTable.build_read_at (names := (orderedSymbols obj).map Symbol.name) (index := j)
          (by simpa using inRange) (by simpa using (wellFormed.symbols _ hMem).2)
          (zeros (alignUp (symbolNames obj).bytes.length 8 - (symbolNames obj).bytes.length))
      simp only [List.getElem_map] at hName
      have hTableIn : (symbolNames obj).bytes.length ≤ (paddedTable (symbolNames obj)).length := by
        simp [paddedTable]
      exact
        readSymbol_bytes wellFormed hMem
          ⟨by
            simp only [symbolNames] at *
            omega, hName.2⟩
          tail

private theorem readReloc_bytes {obj : Object} {reloc : Reloc} (wellFormed : WellFormed obj)
    (hMem : reloc ∈ obj.relocs) (rest : List UInt8) :
    readReloc (relocBytes obj reloc ++ rest) (obj.sections.map normalSection) obj.symbols.length
        reloc.sectionIdx 0 =
      .ok (renumber obj reloc) := by
  have relocOk := wellFormed.relocs reloc hMem
  have hCount := wellFormed.count.2
  have hOff := relocOk.2.2.1
  have position : (symbolOrder obj).idxOf reloc.symbol < obj.symbols.length := by
    have hIn : reloc.symbol ∈ symbolOrder obj := by simpa [symbolOrder] using relocOk.2.1
    simpa [symbolOrder] using List.idxOf_lt_length_of_mem hIn
  have hSecBytes :
    ((obj.sections.map normalSection).getD reloc.sectionIdx default).bytes =
      (obj.sections.getD reloc.sectionIdx default).bytes := by
    simp [List.getD_eq_getElem?_getD, relocOk.1, normalSection]
  have top : relocTop reloc.kind ≤ relocBranch26Top := by cases reloc.kind <;> decide
  have info : (symbolOrder obj).idxOf reloc.symbol + relocTop reloc.kind * 2 ^ 24 < 256 ^ 4 := by
    simp only [relocBranch26Top] at top
    omega
  simp only [readReloc, relocBytes, List.append_assoc, Nat.zero_add, readLe_skip_le, Nat.le_refl,
    Nat.sub_self, readLe_here_le (by omega : reloc.offset < 256 ^ 4), readLe_here_le info,
    hSecBytes]
  have symField :
    ((symbolOrder obj).idxOf reloc.symbol + relocTop reloc.kind * 2 ^ 24) % 2 ^ 24 =
      (symbolOrder obj).idxOf reloc.symbol := by
    omega
  have topField :
    ((symbolOrder obj).idxOf reloc.symbol + relocTop reloc.kind * 2 ^ 24) / 2 ^ 24 =
      relocTop reloc.kind := by
    omega
  rw [symField, topField]
  split
  · omega
  · rcases relocOk.2.2.2 with ⟨hKind, hAdd⟩ | ⟨hKind, hRange⟩
    · simp only [hKind, hAdd, relocTop, ite_true, renumber, pure, Except.pure]
    · obtain ⟨low, high, addend⟩ := hRange
      have back : signed64 (reloc.addend % 2 ^ 64).toNat = reloc.addend :=
        (decodeSigned_mod (bits := 64) (by decide) low high).2
      simp only [hKind, relocTop, show relocUnsignedTop ≠ relocBranch26Top by decide, ite_false,
        ite_true, addend, renumber, pure, Except.pure, Except.ok.injEq, Reloc.mk.injEq, true_and]
      exact back

private theorem relocs_read {obj : Object} (wellFormed : WellFormed obj) :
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
  have table :
    RecordTableView.Valid
      { file := relocatableBytes obj, base := (layout obj).relStart, stride := relocSize,
        enc := relocBytes obj, items := Wire.groupedRelocs obj } :=
    ⟨relocBytes_length obj, symbolTable obj ++ paddedTable (symbolNames obj),
      (relocatable_parts obj).relocs⟩
  refine mapM_ok_of_mem fun k mem => ?_
  have own := List.mem_range.mp mem
  have hSec : sectionRelocs obj = Wire.sectionRelocs obj := rfl
  simp only [show
        ((List.range obj.sections.length).map (objectSectionHeader obj)).getD k default =
          objectSectionHeader obj k
        by simp [List.getD_eq_getElem?_getD, own],
    objectSectionHeader, hSec]
  exact
    table.groupedRelocs_section_ok ⟨rfl, own⟩ (read := fun off =>
      readReloc (relocatableBytes obj) (obj.sections.map normalSection) obj.symbols.length k off)
      (renum := renumber obj) fun j inside tail hDrop => by
      dsimp only at hDrop ⊢
      rw [show
          ∀ f o,
            readReloc f (obj.sections.map normalSection) obj.symbols.length k o =
              readReloc (f.drop o) (obj.sections.map normalSection) obj.symbols.length k 0
          from fun _ _ => by simp [readReloc, readLe_drop],
        hDrop]
      obtain ⟨member, same⟩ := List.mem_filter.mp (List.getElem_mem inside)
      simp only [decide_eq_true_eq] at same
      simpa only [same] using readReloc_bytes wellFormed member tail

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

private def machoNorm : RelocNorm where
  sectionOf := normalSection
  symOrder := symbolOrder
  symbolOf sym :=
    { sym with
      global := machoGlobal sym, size := 0 }
  relocOf := renumber

private theorem machoNorm_apply (obj : Object) : machoNorm.apply obj = normalize obj := by
  simp only [machoNorm, RelocNorm.apply, normalize, orderedSymbols, List.map_map, Function.comp_def,
    groupedRelocs, Wire.groupedRelocs]
  rfl

/-- Reading the Mach-O relocatable file the writer gives for a well-formed object gives the
object in the form the writer stores it. The proof instantiates `Wire.RelocRoundTrip`. -/
public theorem readRelocatable_relocatableBytes {obj : Object} (wellFormed : WellFormed obj) :
    readRelocatable (relocatableBytes obj) = .ok (normalize obj) := by
  have hFileLen := (relocatable_parts obj).length
  have hFile := wellFormed.file
  have hSymCount := wellFormed.count.2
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
  have fields := fun rest =>
    symtabCommand_reads (symoff := (layout obj).symStart) (nsyms := obj.symbols.length) (stroff :=
      (layout obj).strStart) (strsize := (paddedTable (symbolNames obj)).length)
      ⟨by
        simp only [layout] at hFileLen ⊢
        omega, by omega, by omega, by omega⟩
      rest
  have hSections :
    ((List.range obj.sections.length).map (objectSectionHeader obj)).mapM
        (readSection (relocatableBytes obj)) =
      .ok (obj.sections.map normalSection) := by
    rw [List.mapM_map]
    exact range_mapM_ok fun k own => section_read wellFormed own
  have hStrings :
    ((relocatableBytes obj).drop (layout obj).strStart).take
        (paddedTable (symbolNames obj)).length =
      paddedTable (symbolNames obj) := by
    rw [(relocatable_parts obj).strings, List.take_length]
  have hRelocs := relocs_read wellFormed
  simp only [List.getD_eq_getElem?_getD] at hRelocs
  simp only [readRelocatable, relocatableBytes] at header ⊢
  simp only [header.magic, header.cpu, header.fileType, header.ncmds, ne_eq, not_true_eq_false,
    ite_false]
  rw [← relocatableBytes, object_commands wellFormed]
  simp [objectCommands, suffixes, fun r => (segment r).isSegment, build, symtab, lcSegment64,
    lcBuildVersion, lcSymtab, fun r => (segment r).sections, fields]
  simp only [objectSegment, hSections, hStrings, List.length_map, List.length_range,
    symbols_read wellFormed, hRelocs, bind, Except.bind, Functor.map, Except.map, Except.ok.injEq]
  have hSec : sectionRelocs obj = Wire.sectionRelocs obj := rfl
  exact
    (RelocRoundTrip.ok (norm := machoNorm) (obj := obj)
          ⟨rfl, by simp [machoNorm, orderedSymbols, List.map_map, Function.comp_def], by
            simpa only [machoNorm, hSec] using groupedRelocs_flatten_map obj (renumber obj),
            wellFormed.machine.symm⟩).trans
      (machoNorm_apply obj)

end Millipede.MachO

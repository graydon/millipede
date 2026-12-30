module

public import Millipede.Object.CoffRead
import Millipede.Object.WireProofs

/-!
# Proofs about the COFF reader

The headline is `readRelocatable_relocatableBytes`: reading the COFF relocatable file the writer
gives for a well-formed object gives the object in the form the writer stores it, `normalize`.

`readSectionHeaders` reads section header tables via `RecordTableView.Valid.map_eq`,
`relocatableParts` slices the file via `Wire.PartList`, `symbols_read` reads the symbol table via
`RecordTableView.Valid.mapM_zip_ok` and `StringTable.buildFrom_read_at`, `relocs_read` reads
grouped relocations via `RecordTableView.Valid.groupedRelocs_section_ok`, and
`readRelocatable_relocatableBytes` closes via `Wire.RelocRoundTrip.ok`.
-/

namespace Millipede.Coff

open Millipede.Obj Millipede.Bytes Millipede.Wire

/-! ## Section headers -/

private theorem field8_length (bytes : List UInt8) : (field8 bytes).length = 8 := by
  simp [field8, zeros]

/-- A section header takes 40 bytes. -/
public theorem SectionHeader.bytes_length (header : SectionHeader) :
    header.bytes.length = sectionHeaderSize := by
  simp [SectionHeader.bytes, length_le, field8_length, sectionHeaderSize]

/-- The numbers of a section header fit its fields and its name takes 8 bytes. This is
proof-only evidence. -/
public structure SectionHeader.Fits (header : SectionHeader) : Prop where
  /-- the name takes 8 bytes -/
  name : header.name.length = 8
  /-- the sizes, addresses, offsets and characteristics fit in 32 bits -/
  narrow :
    header.virtualSize < 2 ^ 32 ∧
      header.virtualAddress < 2 ^ 32 ∧
      header.rawSize < 2 ^ 32 ∧
      header.rawPointer < 2 ^ 32 ∧ header.relocPointer < 2 ^ 32 ∧ header.flags < 2 ^ 32
  /-- the number of relocations fits in 16 bits -/
  count : header.relocCount < 2 ^ 16

/-- A section header reads back, whatever bytes follow it, when its numbers fit. -/
public theorem readSectionHeader_bytes {header : SectionHeader} (fits : header.Fits)
    (rest : List UInt8) : readSectionHeader (header.bytes ++ rest) 0 = header := by
  have hName := fits.name
  have narrow := fits.narrow
  have count := fits.count
  have name : (header.bytes ++ rest).take 8 = header.name := by
    simp only [SectionHeader.bytes, List.append_assoc,
      show field8 header.name = header.name by simp [field8, ← hName]]
    exact List.take_left' hName
  simp only [readSectionHeader, List.drop_zero, Nat.zero_add, name]
  simp only [SectionHeader.bytes, List.append_assoc, readLe_skip (field8_length _), readLe_skip_le,
    Nat.reduceLeDiff, Nat.reduceSub, Nat.le_refl, Nat.sub_self]
  rw [readLe_here_le (by omega), readLe_here_le (by omega), readLe_here_le (by omega),
    readLe_here_le (by omega), readLe_here_le (by omega), readLe_here_le (by omega),
    readLe_here_le (by omega)]

/-- A table of section headers that fit reads back from any offset of a file. Each header is found
with `RecordTableView.Valid.map_eq`. -/
public theorem readSectionHeaders {headers : List SectionHeader}
    (fits : ∀ header ∈ headers, header.Fits) (front rest : List UInt8) :
    (List.range headers.length).map
        (fun k =>
          readSectionHeader (front ++ ((headers.map SectionHeader.bytes).flatten ++ rest))
            (front.length + sectionHeaderSize * k)) =
      headers := by
  have table :
    RecordTableView.Valid
      { file := front ++ ((headers.map SectionHeader.bytes).flatten ++ rest), base := front.length,
        stride := sectionHeaderSize, enc := SectionHeader.bytes, items := headers } :=
    ⟨SectionHeader.bytes_length, rest, List.drop_left⟩
  simpa using
    table.map_eq (read := readSectionHeader) (decode := id) fun k hk tail hDrop => by
      rw [show ∀ f o, readSectionHeader f o = readSectionHeader (f.drop o) 0 from fun _ _ => by
          simp [readSectionHeader, readLe_drop],
        hDrop]
      exact readSectionHeader_bytes (fits _ (List.getElem_mem hk)) tail

/-! ## Layout and file slicing -/

private abbrev headerTable (obj : Object) : List SectionHeader :=
  (List.range obj.sections.length).map (objectSectionHeader obj)

private abbrev relocTable (obj : Object) : List UInt8 :=
  ((MachO.groupedRelocs obj).map relocBytes).flatten

private theorem relocBytes_length (reloc : Reloc) : (relocBytes reloc).length = relocSize := by
  simp [relocBytes, length_le, relocSize]

private theorem symbolBytes_length (nameOffset : Nat) (sym : Symbol) :
    (symbolBytes nameOffset sym).length = symbolSize := by
  unfold symbolBytes
  cases sym.def? <;> simp [length_le, symbolSize]

private theorem fileHeader_length (obj : Object) : (fileHeader obj).length = fileHeaderSize := by
  simp [fileHeader, length_le, fileHeaderSize]

private theorem symbolTable_length (obj : Object) :
    (symbolTable obj).length = symbolSize * obj.symbols.length := by
  simp [symbolTable,
    length_flatten_records
        (fun entry : Nat × Symbol => symbolBytes ((symbolNames obj).offset entry.1) entry.2)
        (fun _ => symbolBytes_length _ _),
    Nat.mul_comm]

private theorem headerTable_length (obj : Object) :
    ((headerTable obj).map SectionHeader.bytes).flatten.length =
      sectionHeaderSize * obj.sections.length := by
  rw [length_flatten_records _ SectionHeader.bytes_length]
  simp [Nat.mul_comm]

private def relocatableParts (obj : Object) : PartList :=
  [fileHeader obj, ((headerTable obj).map SectionHeader.bytes).flatten, bodies obj, relocTable obj,
    symbolTable obj, (symbolNames obj).bytes]

private theorem relocatableBytes_eq_parts (obj : Object) :
    relocatableBytes obj = PartList.bytes (relocatableParts obj) := by
  simp [relocatableBytes, relocatableParts, PartList.bytes]

/-- The slices and total length of `relocatableBytes obj`. This is proof-only evidence. -/
private structure FileParts (obj : Object) : Prop where
  /-- dropping to `dataStart` exposes section bodies and the trailing tables -/
  data :
    (relocatableBytes obj).drop (layout obj).dataStart =
      bodies obj ++ (relocTable obj ++ (symbolTable obj ++ (symbolNames obj).bytes))
  /-- dropping to `relStart` exposes the relocation table, symbol table, and string table -/
  relocs :
    (relocatableBytes obj).drop (layout obj).relStart =
      relocTable obj ++ (symbolTable obj ++ (symbolNames obj).bytes)
  /-- dropping to `symStart` exposes the symbol table and string table -/
  symbols :
    (relocatableBytes obj).drop (layout obj).symStart = symbolTable obj ++ (symbolNames obj).bytes
  /-- dropping to `strStart` exposes the string table -/
  strings : (relocatableBytes obj).drop (layout obj).strStart = (symbolNames obj).bytes
  /-- the file ends right after the string table -/
  length : (relocatableBytes obj).length = (layout obj).strStart + (symbolNames obj).bytes.length

private theorem relocatable_parts (obj : Object) : FileParts obj := by
  have hRelLen : (relocTable obj).length = relocSize * (MachO.groupedRelocs obj).length := by
    rw [relocTable, length_flatten_records _ relocBytes_length, Nat.mul_comm]
  have hDrop := fun {idx off} (h : off = PartList.offset (relocatableParts obj) idx) =>
    PartList.drop_at_eq (relocatableBytes_eq_parts obj) h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa [relocatableParts, PartList.bytes] using
      hDrop (idx := 2)
        (by
          simp only [relocatableParts, PartList.offset, fileHeader_length, headerTable_length,
            layout, Nat.add_zero])
  · simpa [relocatableParts, PartList.bytes] using
      hDrop (idx := 3)
        (by
          simp only [relocatableParts, PartList.offset, fileHeader_length, headerTable_length,
            layout]
          omega)
  · simpa [relocatableParts, PartList.bytes] using
      hDrop (idx := 4)
        (by
          simp only [relocatableParts, PartList.offset, fileHeader_length, headerTable_length,
            hRelLen, layout]
          omega)
  · simpa [relocatableParts, PartList.bytes] using
      hDrop (idx := 5)
        (by
          simp only [relocatableParts, PartList.offset, fileHeader_length, headerTable_length,
            hRelLen, symbolTable_length, layout]
          omega)
  · rw [relocatableBytes_eq_parts, PartList.bytes_length]
    simp only [relocatableParts, List.length_cons, List.length_nil, PartList.offset,
      fileHeader_length, headerTable_length, hRelLen, symbolTable_length, layout]
    omega

private theorem bodies_split {obj : Object} {k : Nat} (own : k < obj.sections.length) :
    ∃ tail,
      bodies obj =
        ((obj.sections.take k).map Section.bytes).flatten ++ (obj.sections[k].bytes ++ tail) := by
  have split :
    obj.sections = obj.sections.take k ++ obj.sections[k] :: obj.sections.drop (k + 1) := by
    rw [← List.drop_eq_getElem_cons own, List.take_append_drop]
  refine ⟨((obj.sections.drop (k + 1)).map Section.bytes).flatten, ?_⟩
  conv =>
    lhs
    rw [bodies, split]
  simp only [List.map_append, List.map_cons, List.flatten_append, List.flatten_cons]

private theorem flags_read (kind : SectionKind) :
    ∀ code,
      code < 16 →
        flagsKind (kindFlags kind + code * 2 ^ 20) = kind ∧
          (kindFlags kind + code * 2 ^ 20) / 2 ^ 20 % 16 = code ∧
          kindFlags kind + code * 2 ^ 20 < 2 ^ 32 := by
  cases kind <;> decide

private theorem objectSectionHeader_fits {obj : Object} (wellFormed : WellFormed obj) {k : Nat}
    (own : k < obj.sections.length) : (objectSectionHeader obj k).Fits := by
  have hFileLen := (relocatable_parts obj).length
  have hFile := wellFormed.file
  obtain ⟨tail, split⟩ := bodies_split own
  obtain ⟨rest, grouped⟩ := Wire.groupedRelocs_split own
  have bodies := congrArg List.length split
  have count := congrArg List.length grouped
  have filtered : (MachO.sectionRelocs obj k).length ≤ obj.relocs.length :=
    List.length_filter_le _ _
  have align := (wellFormed.sections _ (List.getElem_mem own)).1
  have log : Nat.log2 obj.sections[k].align < 14 :=
    if z : obj.sections[k].align = 0 then by simp [z] else (Nat.log2_lt z).mpr align
  have flags :=
    (flags_read obj.sections[k].kind (Nat.log2 obj.sections[k].align + 1) (by omega)).2.2
  have := wellFormed.count.2
  have hSecRel : Wire.sectionRelocs obj = MachO.sectionRelocs obj := rfl
  simp only [List.length_append, List.length_flatten, List.map_map] at bodies count
  simp only [Wire.groupedRelocs, hSecRel] at count
  refine ⟨field8_length _, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  all_goals
    simp only [objectSectionHeader, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem own,
      Option.getD_some, bodyOffset, layout, relocSize, MachO.groupedRelocs] at flags hFileLen ⊢
  all_goals
    first
    | omega
    | (split <;> simp_all <;> omega)

/-! ## Sections, symbols, and relocations read back -/

private def normalSection (sec : Section) : Section :=
  { sec with
    name := sectName sec.kind, align := 2 ^ Nat.log2 sec.align }

private theorem section_read {obj : Object} (wellFormed : WellFormed obj) {k : Nat}
    (own : k < obj.sections.length) :
    readSection (relocatableBytes obj) (objectSectionHeader obj k) =
      normalSection obj.sections[k] := by
  obtain ⟨align, zeroed⟩ := wellFormed.sections _ (List.getElem_mem own)
  have log : Nat.log2 obj.sections[k].align < 14 :=
    if z : obj.sections[k].align = 0 then by simp [z] else (Nat.log2_lt z).mpr align
  obtain ⟨kind, code, -⟩ :=
    flags_read obj.sections[k].kind (Nat.log2 obj.sections[k].align + 1) (by omega)
  have sec : obj.sections.getD k default = obj.sections[k] := by
    simp [List.getD_eq_getElem?_getD, own]
  simp only [readSection, objectSectionHeader, sec, kind, code, Nat.add_one_ne_zero, ite_false,
    Nat.add_sub_cancel, normalSection]
  by_cases bss : obj.sections[k].kind = .bss
  · simp [bss, zeros_eq_of_all_zero (zeroed bss)]
  · obtain ⟨tail, split⟩ := bodies_split own
    have contents :
      ((relocatableBytes obj).drop ((layout obj).dataStart + bodyOffset obj k)).take
          obj.sections[k].bytes.length =
        obj.sections[k].bytes := by
      rw [← List.drop_drop, (relocatable_parts obj).data, split, bodyOffset]
      simp
    simp [bss, contents]

private theorem readSymbol_bytes {obj : Object} {sym : Symbol} {nameOffset : Nat}
    (wellFormed : WellFormed obj) (hMem : sym ∈ obj.symbols)
    (hName : nameOffset < 2 ^ 32 ∧ readName (symbolNames obj).bytes nameOffset = .ok sym.name) :
    ∀ rest,
      readSymbol (symbolBytes nameOffset sym ++ rest) (symbolNames obj).bytes obj.sections.length
          0 =
        .ok
          { sym with
            global := sym.global || sym.def?.isNone, size := 0 } := by
  intro rest
  have hSym := wellFormed.symbols sym hMem
  have hCount := wellFormed.count.1
  cases sym with
  | mk name def? global size =>
    dsimp only at hName hSym ⊢
    cases def? with
    | none =>
      simp only [readSymbol, symbolBytes, List.append_assoc, Nat.zero_add, readLe_skip_le,
        Nat.reduceLeDiff, Nat.reduceSub, Nat.le_refl, Nat.sub_self,
        readLe_here_le (by decide : 0 < 256 ^ 4), readLe_here_le (by omega : nameOffset < 256 ^ 4),
        readLe_here_le (by decide : 0 < 256 ^ 2),
        readLe_here_le (by decide : classExternal < 256 ^ 1),
        readLe_here_le (by decide : 0 < 256 ^ 1)]
      simp [hName.2, classExternal, pure, Except.pure, bind, Except.bind]
    | some place =>
      obtain ⟨inRange, value⟩ := hSym.1 place rfl
      have hClass : (if global then classExternal else classStatic) < 256 ^ 1 := by
        cases global <;> decide
      simp only [readSymbol, symbolBytes, List.append_assoc, Nat.zero_add, readLe_skip_le,
        Nat.reduceLeDiff, Nat.reduceSub, Nat.le_refl, Nat.sub_self,
        readLe_here_le (by decide : 0 < 256 ^ 4), readLe_here_le (by omega : nameOffset < 256 ^ 4),
        readLe_here_le (by omega : place.2 < 256 ^ 4),
        readLe_here_le (by omega : place.1 + 1 < 256 ^ 2), readLe_here_le hClass,
        readLe_here_le (by decide : 0 < 256 ^ 1)]
      cases global <;>
        simp [hName.2, classExternal, classStatic, pure, Except.pure, bind, Except.bind] <;>
        omega

private theorem symbols_read {obj : Object} (wellFormed : WellFormed obj) :
    (List.range obj.symbols.length).mapM
        (fun i =>
          readSymbol (relocatableBytes obj) (symbolNames obj).bytes obj.sections.length
            ((layout obj).symStart + symbolSize * i)) =
      .ok
        (obj.symbols.map fun sym =>
          { sym with
            global := sym.global || sym.def?.isNone, size := 0 }) := by
  have hFileLen := (relocatable_parts obj).length
  have hFile := wellFormed.file
  have table :
    RecordTableView.Valid
      { file := relocatableBytes obj, base := (layout obj).symStart, stride := symbolSize,
        enc := fun entry : Nat × Symbol => symbolBytes ((symbolNames obj).offset entry.1) entry.2,
        items := (List.range obj.symbols.length).zip obj.symbols } :=
    ⟨fun _ => symbolBytes_length _ _, (symbolNames obj).bytes, (relocatable_parts obj).symbols⟩
  exact
    table.mapM_zip_ok (read := fun f o =>
      readSymbol f (symbolNames obj).bytes obj.sections.length o) (decode := fun sym =>
      { sym with
        global := sym.global || sym.def?.isNone, size := 0 })
      rfl fun j mem tail hDrop => by
      rw [show
          ∀ f o,
            readSymbol f (symbolNames obj).bytes obj.sections.length o =
              readSymbol (f.drop o) (symbolNames obj).bytes obj.sections.length 0
          from fun _ _ => by simp [readSymbol, readLe_drop],
        hDrop]
      have hMem := List.getElem_mem mem
      have hName :=
        StringTable.buildFrom_read_at
          (le 4 (4 + (((obj.symbols.map Symbol.name).map cString).flatten).length)) (names :=
          obj.symbols.map Symbol.name) (index := j) (by simpa using mem)
          (by simpa using (wellFormed.symbols _ hMem).2) []
      simp only [List.append_nil, List.getElem_map] at hName
      exact
        readSymbol_bytes wellFormed hMem
          ⟨by
            simp only [symbolNames] at *
            omega, hName.2⟩
          tail

private theorem readReloc_bytes {obj : Object} {reloc : Reloc} (wellFormed : WellFormed obj)
    (hMem : reloc ∈ obj.relocs) (rest : List UInt8) :
    readReloc (relocBytes reloc ++ rest) (obj.sections.map normalSection) obj.symbols.length
        reloc.sectionIdx 0 =
      .ok reloc := by
  have hFileLen := (relocatable_parts obj).length
  have hFile := wellFormed.file
  have hSymCount : obj.symbols.length < 2 ^ 32 := by
    simp only [layout, symbolSize] at hFileLen
    omega
  have hRel := wellFormed.relocs reloc hMem
  have hOff := hRel.2.2.1
  have hSymLt := hRel.2.1
  have hSecBytes :
    ((obj.sections.map normalSection).getD reloc.sectionIdx default).bytes =
      (obj.sections.getD reloc.sectionIdx default).bytes := by
    simp [List.getD_eq_getElem?_getD, hRel.1, normalSection]
  have hType :
    rel32Type reloc.addend = 4 ∨ (5 ≤ rel32Type reloc.addend ∧ rel32Type reloc.addend ≤ 9) := by
    unfold rel32Type
    split <;> omega
  have hRelType : relocType reloc < 256 ^ 2 := by
    cases hk : reloc.kind <;> simp only [relocType, hk, relAddr64] <;> omega
  simp only [readReloc, relocBytes, List.append_assoc, Nat.zero_add, readLe_skip_le,
    Nat.reduceLeDiff, Nat.reduceSub, Nat.le_refl, Nat.sub_self,
    readLe_here_le (by omega : reloc.offset < 256 ^ 4),
    readLe_here_le (by omega : reloc.symbol < 256 ^ 4), readLe_here_le hRelType, hSecBytes]
  rcases hRel.2.2.2 with ⟨hKind, hBounds⟩ | ⟨hKind, hBounds⟩
  · obtain ⟨low, high, field⟩ := hBounds
    have back := (decodeSigned_mod (bits := 32) (by decide) low high).2
    have hNe : rel32Type reloc.addend ≠ relAddr64 := by
      simp only [relAddr64]
      omega
    simp only [relocType, hKind, signed, field, Nat.not_le.mpr hSymLt, hNe,
      show 4 ≤ rel32Type reloc.addend ∧ rel32Type reloc.addend ≤ 9 by omega, and_self, ite_false,
      ite_true, pure, Except.pure, Except.ok.injEq]
    cases reloc
    dsimp only at hKind back ⊢
    rw [hKind]
    simp only [Reloc.mk.injEq, true_and]
    simp only [Nat.reduceSub, Nat.reducePow, Int.reducePow] at back ⊢
    omega
  · obtain ⟨low, high, field⟩ := hBounds
    have back := (decodeSigned_mod (bits := 64) (by decide) low high).2
    simp only [relocType, hKind, signed, field, Nat.not_le.mpr hSymLt, ite_false, ite_true, pure,
      Except.pure, Except.ok.injEq, back]
    cases reloc
    dsimp only at hKind
    simp only [hKind]

private theorem relocs_read {obj : Object} (wellFormed : WellFormed obj) :
    (List.range obj.sections.length).mapM
        (fun k =>
          (List.range ((headerTable obj).getD k default).relocCount).mapM fun j =>
            readReloc (relocatableBytes obj) (obj.sections.map normalSection) obj.symbols.length k
              (((headerTable obj).getD k default).relocPointer + relocSize * j)) =
      .ok ((List.range obj.sections.length).map (MachO.sectionRelocs obj)) := by
  have table :
    RecordTableView.Valid
      { file := relocatableBytes obj, base := (layout obj).relStart, stride := relocSize,
        enc := relocBytes, items := Wire.groupedRelocs obj } :=
    ⟨relocBytes_length, symbolTable obj ++ (symbolNames obj).bytes, (relocatable_parts obj).relocs⟩
  refine mapM_ok_of_mem fun k mem => ?_
  have own := List.mem_range.mp mem
  have hSec : MachO.sectionRelocs obj = Wire.sectionRelocs obj := rfl
  simp only [show (headerTable obj).getD k default = objectSectionHeader obj k by
        simp [List.getD_eq_getElem?_getD, own],
    objectSectionHeader, hSec]
  simpa only [List.map_id] using
    table.groupedRelocs_section_ok ⟨rfl, own⟩ (read := fun off =>
      readReloc (relocatableBytes obj) (obj.sections.map normalSection) obj.symbols.length k off)
      (renum := id) fun j inside tail hDrop => by
      dsimp only at hDrop ⊢
      rw [show
          ∀ f o,
            readReloc f (obj.sections.map normalSection) obj.symbols.length k o =
              readReloc (f.drop o) (obj.sections.map normalSection) obj.symbols.length k 0
          from fun _ _ => by simp [readReloc, readLe_drop],
        hDrop]
      obtain ⟨member, same⟩ := List.mem_filter.mp (List.getElem_mem inside)
      simp only [decide_eq_true_eq] at same
      simpa only [same, id_eq] using readReloc_bytes wellFormed member tail

private def coffNorm : RelocNorm where
  sectionOf := normalSection
  symOrder obj := List.range obj.symbols.length
  symbolOf sym :=
    { sym with
      global := sym.global || sym.def?.isNone, size := 0 }
  relocOf _ reloc := reloc

private theorem coffNorm_apply (obj : Object) : coffNorm.apply obj = normalize obj := by
  simp only [coffNorm, RelocNorm.apply, normalize, Object.mk.injEq, and_true]
  refine ⟨rfl, range_map_eq fun i hi => by simp [List.getD_eq_getElem?_getD, hi], ?_⟩
  simp only [MachO.groupedRelocs, Wire.groupedRelocs, List.map_id']
  rfl

/-- The five COFF file header fields read back from `relocatableBytes obj`. This is proof-only
evidence. -/
private structure FileHeaderReads (obj : Object) : Prop where
  /-- the COFF machine field is `machineAmd64` -/
  machine : readLe (relocatableBytes obj) 0 2 = machineAmd64
  /-- the section count field matches `obj.sections.length` -/
  sections : readLe (relocatableBytes obj) 2 2 = obj.sections.length
  /-- the symbol table offset matches `(layout obj).symStart` -/
  symStart : readLe (relocatableBytes obj) 8 4 = (layout obj).symStart
  /-- the symbol count matches `obj.symbols.length` -/
  symbols : readLe (relocatableBytes obj) 12 4 = obj.symbols.length
  /-- the optional header size is zero -/
  optSize : readLe (relocatableBytes obj) 16 2 = 0

/-- Reading the COFF relocatable file the writer gives for a well-formed object gives the object
in the form the writer stores it. The proof instantiates `Wire.RelocRoundTrip`. -/
public theorem readRelocatable_relocatableBytes {obj : Object} (wellFormed : WellFormed obj) :
    readRelocatable (relocatableBytes obj) = .ok (normalize obj) := by
  have hFileLen := (relocatable_parts obj).length
  have hFile := wellFormed.file
  have count := wellFormed.count.1
  have symbols : obj.symbols.length < 2 ^ 32 := by
    simp only [layout, symbolSize] at hFileLen
    omega
  have hdr : FileHeaderReads obj := by
    have hSymLt : (layout obj).symStart < 256 ^ 4 := by
      simp only [layout] at hFileLen ⊢
      omega
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    all_goals
      simp only [relocatableBytes, fileHeader, List.append_assoc, readLe_skip_le, Nat.reduceLeDiff,
        Nat.reduceSub, Nat.le_refl, Nat.sub_self]
    · exact readLe_here_le (by decide)
    · exact readLe_here_le (by omega)
    · exact readLe_here_le hSymLt
    · exact readLe_here_le (by omega)
    · exact readLe_here_le (by decide)
  have headers :
    (List.range obj.sections.length).map
        (fun k =>
          readSectionHeader (relocatableBytes obj) (fileHeaderSize + sectionHeaderSize * k)) =
      headerTable obj := by
    have h :=
      readSectionHeaders (headers := headerTable obj)
        (by
          simp only [headerTable, List.mem_map, List.mem_range]
          rintro _ ⟨k, own, rfl⟩
          exact objectSectionHeader_fits wellFormed own)
        (fileHeader obj)
        (bodies obj ++ (relocTable obj ++ (symbolTable obj ++ (symbolNames obj).bytes)))
    rw [fileHeader_length] at h
    simpa [relocatableBytes] using h
  have sections :
    (headerTable obj).map (readSection (relocatableBytes obj)) =
      obj.sections.map normalSection := by
    rw [headerTable, List.map_map]
    exact range_map_eq fun k own => section_read wellFormed own
  have hDropStr :
    (relocatableBytes obj).drop ((layout obj).symStart + symbolSize * obj.symbols.length) =
      (symbolNames obj).bytes :=
    (relocatable_parts obj).strings
  simp only [readRelocatable, hdr.machine, hdr.sections, hdr.symStart, hdr.symbols, hdr.optSize,
    ne_eq, not_true_eq_false, ite_false, headers, sections, hDropStr, symbols_read wellFormed,
    relocs_read wellFormed, bind, Except.bind, pure, Except.pure, Except.ok.injEq]
  have hSec : MachO.sectionRelocs obj = Wire.sectionRelocs obj := rfl
  exact
    (RelocRoundTrip.ok (norm := coffNorm) (obj := obj)
          ⟨rfl, by
            simpa [coffNorm] using
              (range_map_eq (g := coffNorm.symbolOf) fun i hi => by simp [hi, coffNorm]).symm,
            by
            simpa only [coffNorm, hSec, List.map_id, List.map_id', id_eq] using
              groupedRelocs_flatten_map obj id,
            wellFormed.machine.symm⟩).trans
      (coffNorm_apply obj)

end Millipede.Coff

module

public import Millipede.Object.CoffReadProofs
public import Millipede.Object.PeLoad
import Millipede.Object.WireProofs

/-!
# Proofs about the PE loader model

The headline is `load_executableBytes`: when the loader model loads the file the writer gives for
an image that `imageFits` accepts, the state it gives is `Loaded.ofImage`. `ObjectFormat.pe_verified`
proves `ObjectFormat.Verified` for PE, and `load_mappings`, `load_bias_aligned`, `load_stdHandles`,
and `load_stackPlaced` record the disjointness, bounds, base alignment, standard handles, and stack
placement of the loader.

Theorem map:
- `Header.wire` and `header_reads` decode the DOS, PE, and optional header fields via `Wire.Record`.
- `mappings_image` and `sections_split` map image segments via `Wire.placed_segments_map_eq` and
  `Wire.segmentBodies_at_offset`, and separate the import section.
- `descriptor_read` and `imports_read` decode the import section via `Wire.PartList`,
  `RecordTableView`, and `countRecords_flatten`.
- `load_parts` unpacks `Pe.load` once, feeding `load_executableBytes`, `load_stackPlaced`,
  `load_bias_aligned`, `load_stdHandles`, and `load_mappings` using `Wire.LoaderMappingChecks`.
-/

namespace Millipede.Pe

open Millipede.Obj Millipede.Bytes Millipede.Coff Millipede.Loader Millipede.Wire

/-! ## Images that fit -/

/-- An image fits the executable written for it, as `imageFits` checks, with its code in `code`
and its imports' words at the start of `data`. This is proof-only evidence. -/
private structure ImageFits (image : Image) (code data : Segment) : Prop where
  /-- the first segment holds the code -/
  first : ∃ rest, image.segments = code :: rest
  /-- the first segment of data -/
  found : image.segments.find? (·.kind = .data) = some data
  /-- the image is position independent -/
  pie : image.positionIndependent = true
  /-- each segment lies before the import section and holds its bytes in the file -/
  each :
    ∀ segment ∈ image.segments,
      segment.vaddr < importRva image ∧
        (segment.kind = .bss → segment.bytes = []) ∧
        (segment.kind ≠ .bss → segment.bytes.length = segment.memSize)
  /-- the headers' numbers fit their fields -/
  header : (header image).fits = true
  /-- the section headers' numbers fit their fields -/
  sections : ∀ entry ∈ sectionHeaders image, sectionFits entry = true
  /-- the image's end fits in 32 bits -/
  size : importRva image + (importBytes image).length < 2 ^ 32
  /-- the headers fit in the first page -/
  table : sectionTable + sectionHeaderSize * (image.segments.length + 1) ≤ pageSize
  /-- there are imports -/
  some : image.imports ≠ []
  /-- each import's thunk, word and names -/
  imports :
    ∀ i (inRange : i < image.imports.length),
      image.imports[i].thunk = code.vaddr + thunkSize * i ∧
        image.imports[i].slot = data.vaddr + 8 * i ∧
        image.imports[i].slot < 2 ^ 32 ∧
        0 ∉ image.imports[i].symbol.toUTF8.toList ∧ 0 ∉ image.imports[i].library.toUTF8.toList

private theorem imageFits_fits {image : Image} (fits : imageFits image = true) :
    ∃ code data, ImageFits image code data := by
  cases segs : image.segments with
  | nil => simp [imageFits, segs] at fits
  | cons code
    rest =>
    simp only [imageFits, segs, importsFit, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
      List.all_eq_true, and_assoc] at fits
    split at fits
    · rename_i _ _ data same found
      cases same
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, decide_eq_true_eq,
        List.all_eq_true, List.contains_eq_mem, and_assoc] at fits
      refine
        ⟨code, data, ⟨rest, segs⟩, by rwa [segs], by grind, fun seg mem => by grind, by grind, by
          grind, by grind, by
          simp only [segs]
          grind, by grind, fun i _ => ?_⟩
      have h : (image.imports[i], i) ∈ image.imports.zipIdx :=
        List.mem_zipIdx_iff_getElem?.mpr (by simp)
      grind
    · simp at fits

/-! ## The headers -/

/-- The fields of the PE headers the loader reads back. This is proof-only evidence. -/
private structure HeaderReads (file : List UInt8) (header : Header) : Prop where
  /-- `e_lfanew` -/
  pe : readLe file 0x3C 4 = peOffset
  /-- the number of sections -/
  sections : readLe file (peOffset + 6) 2 = header.sections
  /-- the size of the optional header -/
  optional : readLe file (peOffset + 20) 2 = optionalSize
  /-- the entry -/
  entry : readLe file (peOffset + 24 + 16) 4 = header.entry
  /-- `BaseOfCode` -/
  codeBase : readLe file (peOffset + 24 + 20) 4 = header.codeBase
  /-- the address of the import directory -/
  importRva : readLe file (peOffset + 24 + 120) 4 = header.importRva
  /-- the address of the import address table -/
  iat : readLe file (peOffset + 24 + 208) 4 = header.iatRva

private def Header.wire (header : Header) : Record :=
  [.le 2 0x5A4D, .le 58 0, .le 4 peOffset, .le 4 0x4550, .le 2 machineAmd64, .le 2 header.sections,
    .le 4 0, .le 4 0, .le 4 0, .le 2 optionalSize, .le 2 0x22, .le 2 0x20B, .le 1 14, .le 1 0,
    .le 4 header.codeSize, .le 4 header.dataSize, .le 4 header.bssSize, .le 4 header.entry,
    .le 4 header.codeBase, .le 8 imageBase, .le 4 pageSize, .le 4 pageSize, .le 2 6, .le 2 0,
    .le 2 0, .le 2 0, .le 2 6, .le 2 0, .le 4 0, .le 4 header.imageSize, .le 4 pageSize, .le 4 0,
    .le 2 3, .le 2 dllCharacteristics, .le 8 stackSize, .le 8 stackSize, .le 8 0x100000,
    .le 8 0x1000, .le 4 0, .le 4 16, .le 8 0, .le 4 header.importRva, .le 4 header.importSize,
    .le 80 0, .le 4 header.iatRva, .le 4 header.iatSize, .le 24 0]

private theorem Header.bytes_eq_wire (header : Header) :
    header.bytes = Record.bytes header.wire := by
  unfold Header.bytes Header.wire
  simp only [Record.bytes, Field.bytes, List.append_nil]
  repeat rw [List.append_assoc]

private theorem Header.bytes_length (header : Header) : header.bytes.length = sectionTable := by
  rw [header.bytes_eq_wire, Record.bytes_length]
  simp only [Header.wire, Record.size, Field.size, sectionTable, peOffset, optionalSize]

private theorem header_reads {header : Header} (fits : header.fits = true) (rest : List UInt8) :
    HeaderReads (header.bytes ++ rest) header := by
  simp only [Header.fits, Bool.and_eq_true, decide_eq_true_eq, List.all_cons, List.all_nil,
    Bool.and_true, Nat.reducePow] at fits
  rw [header.bytes_eq_wire]
  have atOff :
    ∀ {idx off w v},
      header.wire[idx]? = some (.le w v) →
        off = Record.offset header.wire idx →
        v < 256 ^ w → readLe (Record.bytes header.wire ++ rest) off w = v :=
    fun a o hv => Record.readLe_at_eq a o hv
  refine
      ⟨atOff (idx := 2) rfl ?_ (by decide), atOff (idx := 5) rfl ?_ (by omega),
        atOff (idx := 9) rfl ?_ (by decide), atOff (idx := 17) rfl ?_ (by omega),
        atOff (idx := 18) rfl ?_ (by omega), atOff (idx := 41) rfl ?_ (by omega),
        atOff (idx := 44) rfl ?_ (by omega)⟩ <;>
    simp only [Header.wire, Record.offset, Field.size, peOffset]

private theorem sectionFits_fits {header : SectionHeader} (fits : sectionFits header = true) :
    header.Fits := by
  simp only [sectionFits, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_cons,
    List.all_nil, Bool.and_true] at fits
  exact ⟨fits.1.1, fits.2, fits.1.2⟩

private theorem headerPage_length {image : Image}
    (table : sectionTable + sectionHeaderSize * (image.segments.length + 1) ≤ pageSize) :
    (headerPage image).length = pageSize := by
  simp only [headerPage, List.length_append, List.length_map, List.length_nil, Header.bytes_length,
    zeros, List.length_replicate, length_flatten_records _ SectionHeader.bytes_length,
    sectionHeaders, placedImage, placeSegments_length, List.length_cons,
    sectionHeaderSize] at table ⊢
  omega

/-! ## The segments' sections -/

private abbrev importPad (image : Image) : List UInt8 :=
  zeros (alignUp (importBytes image).length pageSize - (importBytes image).length)

private abbrev importFile (image : Image) : List UInt8 :=
  importBytes image ++ importPad image

private theorem mappings_image {image : Image} {code data : Segment}
    (fits : ImageFits image code data) (base : Nat) :
    ((placedImage image).map segmentHeader).map (sectionMapping (executableBytes image) base) =
      image.segments.map (imageMapping base) := by
  rw [List.map_map]
  refine placed_segments_map_eq fun placed mem => ?_
  obtain ⟨-, bss, sized⟩ := fits.each _ (placed_segment_mem mem)
  have hLen := headerPage_length fits.table
  obtain ⟨before, tail, hSplit⟩ :=
    segmentBodies_at_offset (page := pageSize) (pfx := headerPage image) (trailer :=
      zeros
          (importOffset image - (pageSize + (segmentBodies pageSize (placedImage image)).length)) ++
        importFile image)
      (by decide) (by rwa [hLen])
  rw [hLen] at hSplit
  have bytes :
    ((executableBytes image).drop (if placed.segment.kind = .bss then 0 else placed.offset)).take
        (min placed.segment.memSize
          (if placed.segment.kind = .bss then 0
          else alignUp placed.segment.bytes.length pageSize)) =
      placed.segment.bytes := by
    rw [show executableBytes image = before ++ placed.segment.bytes ++ tail
        by
        rw [← hSplit.1]
        simp [executableBytes, placedImage, importFile, importPad, List.append_assoc]]
    by_cases zero : placed.segment.kind = .bss
    · simp [zero, bss zero]
    · simp [zero, ← sized zero, Nat.min_eq_left (le_alignUp _ pageSize), ← hSplit.2]
  simp only [Function.comp_apply, sectionMapping, segmentHeader, imageMapping, bytes,
    Mapping.mk.injEq, Region.mk.injEq, true_and, and_true]
  have hPerms (k : SectionKind) :
    decide (kindFlags k / 2 ^ 31 % 2 = 1) = (k == .data || k == .bss) ∧
      decide (kindFlags k / 2 ^ 29 % 2 = 1) = (k == .text) := by
    cases k <;> decide
  exact hPerms placed.segment.kind

private theorem sections_split {image : Image} {code data : Segment}
    (fits : ImageFits image code data) :
    (sectionHeaders image).filter (fun header => decide (header.virtualAddress ≠ importRva image)) =
        (placedImage image).map segmentHeader ∧
      (sectionHeaders image).find?
          (fun header => decide (header.virtualAddress = importRva image)) =
        some (importHeader image) := by
  have before :
    ∀ header ∈ (placedImage image).map segmentHeader, header.virtualAddress < importRva image := by
    rintro _ h
    obtain ⟨placed, mem, rfl⟩ := List.mem_map.mp h
    exact (fits.each _ (placed_segment_mem mem)).1
  simp only [sectionHeaders, List.filter_append, List.find?_append, importHeader]
  rw [List.filter_eq_self.mpr fun h m => by grind [before h m],
    List.find?_eq_none.mpr fun h m => by grind [before h m]]
  simp

/-! ## The import section -/

private theorem getElem?_nameList_at {items : List ImageImport} {i k : Nat} (hi : i < items.length)
    (hk : k < 3) :
    (items.flatMap fun imp => [imp.symbol, imp.library, ""])[3 * i + k]? =
      [items[i].symbol, items[i].library, ""][k]? := by
  cases items with
  | nil => simp at hi
  | cons item items =>
    cases i with
    | zero =>
      rw [Nat.mul_zero, Nat.zero_add, List.flatMap_cons,
        List.getElem?_append_left (show k < [item.symbol, item.library, ""].length from hk)]
      rfl
    | succ
      i =>
      rw [List.flatMap_cons,
        List.getElem?_append_right
          (by
            simp
            omega),
        show [item.symbol, item.library, ""].length = 3 from rfl,
        show 3 * (i + 1) + k - 3 = 3 * i + k by omega]
      simpa using getElem?_nameList_at (items := items) (by simpa using hi) hk

private theorem import_drop {image : Image}
    (table : sectionTable + sectionHeaderSize * (image.segments.length + 1) ≤ pageSize) :
    (executableBytes image).drop (importOffset image) = importFile image := by
  have aligned :=
    le_alignUp (pageSize + (segmentBodies pageSize (placedImage image)).length) pageSize
  let parts : PartList :=
    [headerPage image, segmentBodies pageSize (placedImage image),
      zeros (importOffset image - (pageSize + (segmentBodies pageSize (placedImage image)).length)),
      importFile image]
  simpa [parts, PartList.bytes] using
    PartList.drop_at_eq (file := executableBytes image) (off := importOffset image) (parts := parts)
      (index := 3) (by simp [executableBytes, parts, PartList.bytes, importFile, importPad])
      (by
        simp [parts, headerPage_length table, zeros, importOffset] at aligned ⊢
        omega)

private def descriptorWire (image : Image) (entry : ImageImport × Nat) : Record :=
  [.le 4 (importRva image + lookupStart image + 16 * entry.2), .le 4 0, .le 4 0,
    .le 4 (importRva image + namesStart image + (importNames image).offset (3 * entry.2 + 1)),
    .le 4 entry.1.slot]

private theorem descriptorBytes_eq_wire (image : Image) (entry : ImageImport × Nat) :
    descriptorBytes image entry = Record.bytes (descriptorWire image entry) := by
  simp [descriptorBytes, descriptorWire, Record.bytes, Field.bytes]

private theorem descriptor_lengths (image : Image) :
    (∀ entry, (descriptorBytes image entry).length = 20) ∧
      ∀ index, (lookupBytes image index).length = 16 :=
  ⟨fun entry => by
    rw [descriptorBytes_eq_wire, Record.bytes_length]
    rfl, fun _ => by simp [lookupBytes, length_le]⟩

private def importParts (image : Image) : PartList :=
  [(image.imports.zipIdx.map (descriptorBytes image)).flatten, le 20 0,
    ((List.range image.imports.length).map (lookupBytes image)).flatten, (importNames image).bytes,
    importPad image]

private theorem importFile_drops (image : Image) :
    (importFile image).drop (lookupStart image) =
        ((List.range image.imports.length).map (lookupBytes image)).flatten ++
          ((importNames image).bytes ++ importPad image) ∧
      (importFile image).drop (namesStart image) =
        (importNames image).bytes ++ importPad image := by
  have hParts : importFile image = PartList.bytes (importParts image) := by
    simp [importFile, importBytes, importParts, PartList.bytes]
  have hDLen := length_flatten_records _ (descriptor_lengths image).1 image.imports.zipIdx
  have hLLen :=
    length_flatten_records _ (descriptor_lengths image).2 (List.range image.imports.length)
  exact
    ⟨by
      simpa [importParts, PartList.bytes] using
        PartList.drop_at_eq hParts (index := 2) (off := lookupStart image)
          (by
            simp [importParts, hDLen, length_le, lookupStart]
            omega),
      by
      simpa [importParts, PartList.bytes] using
        PartList.drop_at_eq hParts (index := 3) (off := namesStart image)
          (by
            simp [importParts, hDLen, hLLen, length_le, namesStart, lookupStart]
            omega)⟩

private abbrev nameList (image : Image) : List String :=
  image.imports.flatMap fun imp => [imp.symbol, imp.library, ""]

private theorem importBytes_length (image : Image) :
    (importBytes image).length = namesStart image + (importNames image).bytes.length ∧
      ∀ j < (nameList image).length,
        (importNames image).offset j < (importNames image).bytes.length :=
  ⟨by
    have hD :=
      length_flatten_records (descriptorBytes image) (descriptor_lengths image).1
        image.imports.zipIdx
    have hL :=
      length_flatten_records (lookupBytes image) (descriptor_lengths image).2
        (List.range image.imports.length)
    simp [importBytes, hD, hL, length_le, namesStart, lookupStart]
    omega, StringTable.offset_lt (StringTable.buildFrom_holds _ _)⟩

private theorem name_read (image : Image) {j : Nat} (inRange : j < (nameList image).length)
    {name : String} (named : (nameList image)[j]? = some name) (noZero : 0 ∉ name.toUTF8.toList) :
    readName (importFile image) (namesStart image + (importNames image).offset j) = .ok name := by
  have same : (nameList image)[j] = name := by simpa [List.getElem?_eq_getElem inRange] using named
  rw [readName, ← List.drop_drop, (importFile_drops image).2, ← readName, ← same]
  exact (StringTable.buildFrom_read_at [0, 0] inRange (by rwa [same]) (importPad image)).2

/-- Positions of import `i`'s symbol and library strings in `nameList image`. This is proof-only
evidence. -/
private structure NameListAt (image : Image) (i : Nat) (inRange : i < image.imports.length) :
    Prop where
  /-- entry `3 * i` holds the import's symbol name -/
  symbol : (nameList image)[3 * i]? = some image.imports[i].symbol
  /-- entry `3 * i + 1` holds the import's library name -/
  library : (nameList image)[3 * i + 1]? = some image.imports[i].library
  /-- both entries lie within `nameList image` -/
  inRange : 3 * i + 1 < (nameList image).length

private theorem nameList_getElem? {image : Image} {i : Nat} (inRange : i < image.imports.length) :
    NameListAt image i inRange := by
  have sized : ∀ imp : ImageImport, [imp.symbol, imp.library, ""].length = 3 := fun _ => rfl
  have len : (nameList image).length = 3 * image.imports.length := by
    simp [nameList, List.length_flatMap, sized, List.map_const', List.sum_replicate_nat,
      Nat.mul_comm]
  exact
    { symbol := by simpa [nameList] using getElem?_nameList_at (k := 0) inRange (by decide)
      library := by simpa [nameList] using getElem?_nameList_at (k := 1) inRange (by decide)
      inRange := by omega }

/-- 32-bit RVA bounds for import `i`'s lookup entry, library name, and hint/name entry. This is
proof-only evidence. -/
private structure ImportRvaBounds (image : Image) (i : Nat) : Prop where
  /-- the lookup-table entry RVA fits in 32 bits -/
  lookupRva : importRva image + lookupStart image + 16 * i < 2 ^ 32
  /-- the library-name RVA fits in 32 bits -/
  nameRva : importRva image + namesStart image + (importNames image).offset (3 * i + 1) < 2 ^ 32
  /-- the hint/name entry RVA fits in 32 bits -/
  hintRva : hintName image i < 2 ^ 32

private theorem import_rva_bounds {image : Image} {code data : Segment}
    (fits : ImageFits image code data) {i : Nat} (inRange : i < image.imports.length) :
    ImportRvaBounds image i := by
  obtain ⟨length, offsets⟩ := importBytes_length image
  have size := fits.size
  have nameRange := (nameList_getElem? (image := image) inRange).inRange
  have hSym := offsets (3 * i) (by omega)
  have hLib := offsets (3 * i + 1) nameRange
  refine ⟨?_, ?_, ?_⟩ <;>
    ( simp only [hintName, namesStart, lookupStart] at length size ⊢
      omega)

private def importView (image : Image) (code data : Segment) : ImportView :=
  { bytes := importFile image, base := importRva image, codeBase := code.vaddr, iat := data.vaddr }

private theorem descriptor_lookup {image : Image} {code data : Segment}
    (fits : ImageFits image code data) {i : Nat} (inRange : i < image.imports.length) :
    countRecords lookupShape (importFile image) (importFile image).length
          (lookupStart image + 16 * i) =
        1 ∧
      readLe (importFile image) (lookupStart image + 16 * i) 8 = hintName image i := by
  have smallHint : hintName image i < 256 ^ 8 := by
    have := (import_rva_bounds fits inRange).hintRva
    omega
  have lookTable :
    RecordTableView.Valid
      { file := importFile image, base := lookupStart image, stride := 16, enc := lookupBytes image,
        items := List.range image.imports.length } :=
    ⟨(descriptor_lengths image).2, _, (importFile_drops image).1⟩
  obtain ⟨_, lookup⟩ := lookTable.drop_at (index := i) (by simpa using inRange)
  simp only [List.getElem_range, lookupBytes, List.append_assoc] at lookup
  refine
    ⟨countRecords_flatten (shape := lookupShape) (records := [le 8 (hintName image i)])
        { each := fun r m => by
            cases List.mem_singleton.mp m
            refine ⟨length_le 8 _, fun _ => ?_⟩
            rw [show lookupShape.key = 0 from rfl, show lookupShape.width = 8 from rfl,
              readLe_here_le smallHint]
            simp only [hintName, namesStart, lookupStart]
            omega
          ends := readLe_here_le (by decide)
          enough := by
            have := (importBytes_length image).1
            simp [importFile, importBytes, namesStart, lookupStart, length_le] at this ⊢
            omega
          table := lookup },
      (readLe_at_drop lookup).trans (readLe_here_le smallHint)⟩

private theorem descriptor_read {image : Image} {code data : Segment}
    (fits : ImageFits image code data) {i : Nat} (inRange : i < image.imports.length) :
    (importView image code data).descriptor (20 * i) = .ok [image.imports[i]] := by
  have impFit := fits.imports i inRange
  have hNameAt := nameList_getElem? (image := image) inRange
  have hBounds := import_rva_bounds fits inRange
  have descTable :
    RecordTableView.Valid
      { file := importFile image, base := 0, stride := 20, enc := descriptorBytes image,
        items := image.imports.zipIdx } :=
    ⟨(descriptor_lengths image).1, _, by
      simp only [importFile, importBytes, List.drop_zero, List.append_assoc]
      rfl⟩
  obtain ⟨_, record⟩ := descTable.drop_at (index := i) (by simpa using inRange)
  simp only [Nat.zero_add, List.getElem_zipIdx, descriptorBytes_eq_wire] at record
  obtain ⟨hCount, hEntry⟩ := descriptor_lookup fits inRange
  have hLookupRva :
    readLe (importFile image) (20 * i) 4 = importRva image + lookupStart image + 16 * i :=
    (readLe_at_drop record).trans
      (Record.readLe_at_eq (index := 0) rfl rfl
        (by
          have := hBounds.lookupRva
          omega))
  have hNameRva :
    readLe (importFile image) (20 * i + 12) 4 =
      importRva image + namesStart image + (importNames image).offset (3 * i + 1) := by
    rw [← readLe_drop, record]
    exact
      Record.readLe_at_eq (index := 3) rfl rfl
        (by
          have := hBounds.nameRva
          omega)
  have hSlotRva : readLe (importFile image) (20 * i + 16) 4 = image.imports[i].slot := by
    rw [← readLe_drop, record]
    exact Record.readLe_at_eq (index := 4) rfl rfl (by grind)
  have hHintOff :
    hintName image i + 2 - importRva image =
      namesStart image + (importNames image).offset (3 * i) := by
    simp only [hintName, namesStart, lookupStart]
    omega
  have hThunk : code.vaddr + (image.imports[i].slot - data.vaddr) = image.imports[i].thunk := by
    simp only [impFit.1, impFit.2.1, thunkSize]
    omega
  have hHintLt : ¬2 ^ 63 ≤ hintName image i := by
    have := hBounds.hintRva
    omega
  simp only [ImportView.descriptor, importView, hLookupRva, hNameRva, hSlotRva, Nat.add_assoc,
    Nat.add_sub_cancel_left, name_read image hNameAt.inRange hNameAt.library (by grind), hCount,
    List.range_one, List.mapM_cons, List.mapM_nil, Nat.mul_zero, Nat.add_zero, hEntry, hHintOff,
    name_read image
        (by
          have := hNameAt.inRange
          omega)
        hNameAt.symbol (by grind),
    hHintLt, ↓reduceIte, hThunk, pure, Except.pure, bind, Except.bind]

private theorem imports_read {image : Image} {code data : Segment}
    (fits : ImageFits image code data) :
    (importView image code data).imports = .ok image.imports := by
  have count :
    countRecords descriptorShape (importFile image) (importFile image).length 0 =
      image.imports.length := by
    simpa using
      countRecords_flatten (shape := descriptorShape) (rest :=
        le 20 0 ++
          (((List.range image.imports.length).map (lookupBytes image)).flatten ++
            ((importNames image).bytes ++ importPad image)))
        (records := image.imports.zipIdx.map (descriptorBytes image)) (fuel :=
        (importFile image).length) (pos := 0)
        { each := fun record mem => by
            obtain ⟨entry, entryMem, rfl⟩ := List.mem_map.mp mem
            have hIn : entry.2 < image.imports.length := by
              simpa using (List.mem_zipIdx entryMem).2.1
            have hBound := (import_rva_bounds fits hIn).nameRva
            refine ⟨(descriptor_lengths image).1 entry, fun tail => ?_⟩
            rw [descriptorBytes_eq_wire]
            have hRead :=
              Record.readLe_at_eq (record := descriptorWire image entry) (rest := tail) (index := 3)
                (off := 12) rfl rfl (by omega)
            simp only [descriptorShape, hRead, namesStart, lookupStart]
            omega
          ends := by
            simp only [descriptorShape]
            rw [readLe_append_left (by simp [length_le])]
            decide
          enough := by
            have hD :=
              length_flatten_records (descriptorBytes image) (descriptor_lengths image).1
                image.imports.zipIdx
            simp [importFile, importBytes, length_le, hD]
            omega
          table := by simp [importFile, importBytes] }
  simp only [ImportView.imports, count,
    show (importView image code data).bytes = importFile image from rfl]
  rw [range_mapM_ok (g := fun imp => [imp]) fun i hi => descriptor_read fits hi]
  simp only [pure, Except.pure, bind, Except.bind, Except.ok.injEq]
  induction image.imports <;> simp_all

/-! ## A successful load -/

private abbrev peHeaders (file : List UInt8) : List SectionHeader :=
  let pe : Nat := readLe file 0x3C 4
  (List.range (readLe file (pe + 6) 2)).map fun k =>
    readSectionHeader file (pe + 24 + readLe file (pe + 20) 2 + sectionHeaderSize * k)

private abbrev peImportDir (file : List UInt8) : Nat :=
  readLe file (readLe file 0x3C 4 + 24 + 120) 4

private abbrev peMapped (file : List UInt8) : List SectionHeader :=
  (peHeaders file).filter (·.virtualAddress ≠ peImportDir file)

/-- The base alignment, standard handles, section checks, stack placement, disjointness, import
decoding, and resulting `Loaded` state established by a successful `Pe.load`. This is proof-only
evidence. -/
private structure LoadParts (config : LoadConfig) (file : List UInt8) (loaded : Loaded)
    (idata : SectionHeader) (imports : List ImageImport) : Prop where
  /-- the load bias is 64 KiB aligned -/
  biasAligned : config.loadBias % 0x10000 = 0
  /-- the configuration provides three distinct standard stream handles -/
  stdHandlesOk : config.stdHandles.length = 3 ∧ config.stdHandles.Nodup
  /-- every mapped section header passes `sectionProblem` -/
  sectionsOk : ∀ header ∈ peMapped file, sectionProblem file config.loadBias header = none
  /-- the stack is placed with residue 8 -/
  stackPlaced : StackPlaced 8 config loaded
  /-- the mapped regions are pairwise disjoint -/
  disjoint : disjointRegions (loaded.mappings.map Mapping.region) = true
  /-- the import section header was found at `importDir` -/
  idataFound : (peHeaders file).find? (·.virtualAddress = peImportDir file) = some idata
  /-- decoding the import section produced `imports` -/
  importsOk :
    ImportView.imports
        { bytes := file.drop idata.rawPointer, base := idata.virtualAddress,
          codeBase := readLe file (readLe file 0x3C 4 + 24 + 20) 4,
          iat := readLe file (readLe file 0x3C 4 + 24 + 208) 4 } =
      .ok imports
  /-- `loaded` equals `Loaded.ofSegments` extended with the decoded import slots and entries -/
  loadedEq :
    let base :=
      Loaded.ofSegments config ((peMapped file).map (sectionMapping file config.loadBias))
        (config.loadBias + readLe file (readLe file 0x3C 4 + 24 + 16) 4)
    loaded =
      { base with
        memory :=
          { base.memory with bytes := slotBytes config config.loadBias imports base.memory.bytes },
        imports :=
          imports.map fun imp => { symbol := imp.symbol, entry := config.loadBias + imp.thunk } }

private theorem load_parts {config : LoadConfig} {file : List UInt8} {loaded : Loaded}
    (loads : load config file = .ok loaded) :
    ∃ idata imports, LoadParts config file loaded idata imports := by
  unfold load at loads
  simp only [guard_eq_ok] at loads
  obtain ⟨_, _, r1⟩ := loads
  obtain ⟨_, _, r2⟩ := r1
  obtain ⟨_, _, r3⟩ := r2
  obtain ⟨_, aligned, r4⟩ := r3
  obtain ⟨handles, loads⟩ := r4
  split at loads <;>
    try
      simp [bind_eq_ok, throw_eq_ok] at loads
      done
  rename_i noProblem
  simp only [bind_eq_ok, guard_eq_ok] at loads
  obtain ⟨⟨⟩, checked, r5⟩ := loads
  obtain ⟨disjoint, loads⟩ := r5
  split at loads <;>
    try
      simp [throw_eq_ok] at loads
      done
  rename_i idata idataFound
  simp only [bind_eq_ok, pure, Except.pure, Except.ok.injEq] at loads
  obtain ⟨imports, importsOk, rfl⟩ := loads
  simp only [not_or, Bool.not_eq_true', decide_eq_false_iff_not, Decidable.not_not] at handles
  exact
    ⟨idata, imports, by omega, handles, filterMap_head?_none (eq_none_of noProblem),
      stackPlaced_ofSegments checked _ 0, by simpa using disjoint, idataFound, importsOk, rfl⟩

/-- Loading the file the writer gives for an image that `imageFits` accepts gives the state
`Loaded.ofImage`. The proof reads every header and table `load` looks at back from the file. -/
public theorem load_executableBytes {config : LoadConfig} {image : Image}
    (fits : imageFits image = true) :
    ∀ loaded,
      load config (executableBytes image) = .ok loaded → loaded = Loaded.ofImage config image := by
  intro loaded loads
  obtain ⟨code, data, fit⟩ := imageFits_fits fits
  obtain ⟨_, segments⟩ := fit.first
  obtain ⟨idata, imports, parts⟩ := load_parts loads
  let tail : List UInt8 :=
    zeros
        (pageSize - sectionTable -
          ((sectionHeaders image).map SectionHeader.bytes).flatten.length) ++
      (segmentBodies pageSize (placedImage image) ++
        (zeros
            (importOffset image -
              (pageSize + (segmentBodies pageSize (placedImage image)).length)) ++
          importFile image))
  have hSplit :
    executableBytes image =
      (header image).bytes ++
        (((sectionHeaders image).map SectionHeader.bytes).flatten ++ tail) := by
    simp [executableBytes, headerPage, tail]
  have reads : HeaderReads (executableBytes image) (header image) := by
    rw [hSplit]
    exact header_reads fit.header _
  have table :=
    readSectionHeaders (headers := sectionHeaders image)
      (fun entry mem => sectionFits_fits (fit.sections entry mem)) (header image).bytes tail
  rw [← hSplit, Header.bytes_length,
    show (sectionHeaders image).length = image.segments.length + 1 by
      simp [sectionHeaders, placedImage, placeSegments_length]] at table
  obtain ⟨mapped, found⟩ := sections_split fit
  have firstSlot : (image.imports.headD default).slot = data.vaddr :=
    match h : image.imports with
    | [] => absurd h fit.some
    | _ :: _ => by simpa [h] using (fit.imports 0 (by simp [h])).2.1
  have hId := parts.idataFound
  have hImps := parts.importsOk
  have hLoaded := parts.loadedEq
  simp only [peHeaders, peImportDir, peMapped, reads.pe, reads.sections, reads.optional,
    reads.entry, reads.codeBase, reads.importRva, reads.iat, header, firstSlot,
    show (image.segments.headD default).vaddr = code.vaddr by simp [segments],
    show peOffset + 24 + optionalSize = sectionTable from rfl, table, mapped, found,
    mappings_image fit, Option.some.injEq] at hId hImps hLoaded
  rw [← hId, importHeader, import_drop fit.table] at hImps
  have hEq : imports = image.imports := by
    have hRead := imports_read fit
    simp only [importView] at hRead
    rw [hRead, Except.ok.injEq] at hImps
    exact hImps.symm
  rw [hLoaded, hEq]
  simp [Loaded.ofImage, fit.pie, List.isEmpty_eq_false_iff.mpr fit.some]

/-- Every state the PE loader gives places the stack. -/
public theorem load_stackPlaced {config : LoadConfig} {file : List UInt8} {loaded : Loaded}
    (loads : load config file = .ok loaded) : StackPlaced 8 config loaded := by
  obtain ⟨_, _, parts⟩ := load_parts loads
  exact parts.stackPlaced

/-- The PE loader refuses a base that is not a multiple of 64 KiB, so every successful load has
a load bias divisible by `0x10000` and therefore by `pageSize`. -/
public theorem load_bias_aligned {config : LoadConfig} {file : List UInt8} {loaded : Loaded}
    (loads : load config file = .ok loaded) :
    config.loadBias % 0x10000 = 0 ∧ pageSize ∣ config.loadBias := by
  obtain ⟨_, _, parts⟩ := load_parts loads
  exact
    ⟨parts.biasAligned,
      Nat.dvd_trans (by decide : pageSize ∣ 0x10000) (Nat.dvd_of_mod_eq_zero parts.biasAligned)⟩

/-- Every state the PE loader produces holds three distinct standard stream handles. -/
public theorem load_stdHandles {config : LoadConfig} {file : List UInt8} {loaded : Loaded}
    (loads : load config file = .ok loaded) :
    loaded.stdHandles.length = 3 ∧ loaded.stdHandles.Nodup := by
  obtain ⟨_, _, parts⟩ := load_parts loads
  rw [parts.loadedEq]
  exact parts.stdHandlesOk

/-- What the loader of Windows checks of the mappings it gives: no two overlap, and each covers
its file bytes and ends at or below `2^47`. -/
public theorem load_mappings {config : LoadConfig} {file : List UInt8} {loaded : Loaded}
    (loads : load config file = .ok loaded) :
    disjointRegions (loaded.mappings.map Mapping.region) = true ∧
      ∀ mapping ∈ loaded.mappings,
        mapping.bytes.length ≤ mapping.region.size ∧
          mapping.region.base + mapping.region.size ≤ 2 ^ 47 := by
  obtain ⟨_, _, parts⟩ := load_parts loads
  refine
    LoaderMappingChecks.mappings_ok
      { disjoint := parts.disjoint
        mappingsEq := by
          rw [parts.loadedEq]
          rfl
        stack := parts.stackPlaced
        segSize := fun mapping mem => by
          obtain ⟨header, headerMem, rfl⟩ := List.mem_map.mp mem
          have noProb := parts.sectionsOk header headerMem
          dsimp only [sectionProblem] at noProb
          repeat'
            split at noProb
            · cases noProb
          simp only [sectionMapping, List.length_take, List.length_drop]
          omega
        segBound := fun mapping mem => by
          obtain ⟨header, headerMem, rfl⟩ := List.mem_map.mp mem
          have noProb := parts.sectionsOk header headerMem
          dsimp only [sectionProblem] at noProb
          repeat'
            split at noProb
            · cases noProb
          simp only [sectionMapping]
          omega }

end Millipede.Pe

namespace Millipede

/-- The PE format proves what an object format must, whatever the runtime's objects: reading back
an object's COFF file gives it in the writer's form by `readRelocatable_relocatableBytes`, the
loader starts a linked image's executable in its state by `load_executableBytes`, and the loader
places the stack by `load_stackPlaced`. -/
theorem ObjectFormat.pe_verified (prelude : List Obj.Object) : (ObjectFormat.pe prelude).Verified
    where
  readWrite _ wellFormed := by
    simp only [ObjectFormat.pe]
    exact Coff.readRelocatable_relocatableBytes wellFormed
  loadLinked _ _ _ links _ loaded loads := by
    simp only [ObjectFormat.pe] at links loads
    exact Pe.load_executableBytes (Wire.link_guard_ok links).2 loaded loads
  loadStack _ _ _ loads := by
    simp only [ObjectFormat.pe] at loads
    exact Pe.load_stackPlaced loads

end Millipede

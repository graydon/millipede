module

public import Millipede.Object.PeLoad
public import Millipede.Object.CoffReadProofs

/-!
# Proofs about the PE loader model

The headline is `load_executableBytes`: when the loader model loads the file the writer gives for
an image that `imageFits` accepts, the state it gives is `Loaded.ofImage`, in which each segment
of the image is mapped at its address plus the base, execution starts at the image's entry plus
the base, each import is at its thunk plus the base and the word Windows writes for it comes from
the background. `ObjectFormat.pe_verified` then proves `ObjectFormat.Verified` for PE.

The proof follows the loader through the file. `header_reads` reads the fields of the headers it
uses, `readSectionHeaders` the section table, `mapping_image` each segment's mapping, and
`imports_read` the import section, whose descriptors and lookup tables `countRecords_flatten`
counts and whose names `name_read` reads.
-/

@[expose] public section

namespace Millipede.Pe

open Millipede.Obj Millipede.Bytes Millipede.Coff Millipede.Loader

/-! ## Images that fit -/

/-- An image fits the executable written for it, as `imageFits` checks, with its code in the
segment `code` and its imports' words at the start of the segment `data`. This is proof-only
evidence. -/
structure ImageFits (image : Image) (code data : Segment) : Prop where
  /-- the first segment holds the code -/
  first : ∃ rest, image.segments = code :: rest
  /-- the first segment of data -/
  found : image.segments.find? (·.kind = .data) = some data
  /-- the image is position independent -/
  pie : image.positionIndependent = true
  /-- each segment lies before the import section and holds its bytes in the file -/
  each : ∀ segment ∈ image.segments, segment.vaddr < importRva image ∧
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
  imports : ∀ i (inRange : i < image.imports.length),
    image.imports[i].thunk = code.vaddr + thunkSize * i ∧ image.imports[i].slot = data.vaddr + 8 * i ∧
      image.imports[i].slot < 2 ^ 32 ∧ 0 ∉ image.imports[i].symbol.toUTF8.toList ∧
      0 ∉ image.imports[i].library.toUTF8.toList

/-- An image `imageFits` accepts fits. -/
theorem imageFits_fits {image : Image} (fits : imageFits image = true) :
    ∃ code data, ImageFits image code data := by
  cases segments : image.segments with
  | nil => simp [imageFits, segments] at fits
  | cons code rest =>
    simp only [imageFits, segments, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
      List.all_eq_true] at fits
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨pie, -⟩, -⟩, each⟩, header⟩, sections⟩, size⟩, table⟩, -⟩, imports⟩ := fits
    unfold importsFit at imports
    rw [segments] at imports
    split at imports
    · rename_i first tail data same found
      simp only [List.cons.injEq] at same
      obtain ⟨rfl, -⟩ := same
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, decide_eq_true_eq,
        List.all_eq_true] at imports
      obtain ⟨⟨⟨some, each'⟩, -⟩, -⟩ := imports
      refine ⟨code, data, ⟨rest, segments⟩, segments ▸ found, pie, fun segment mem => ?_, header,
        sections, size, by simpa [segments] using table, some, fun i inRange => ?_⟩
      · obtain ⟨⟨-, below⟩, bytes⟩ := each segment (segments ▸ mem)
        refine ⟨below, fun bss => ?_, fun notBss => ?_⟩ <;> simp_all
      · have := each' (image.imports[i], i) (List.mem_zipIdx_iff_getElem?.mpr (by simp))
        simp at this
        obtain ⟨⟨⟨⟨thunk, slot⟩, small⟩, symbol⟩, library⟩ := this
        exact ⟨thunk, slot, small, by simpa using symbol, by simpa using library⟩
    · simp at imports

/-! ## The headers -/

/-- The fields of the headers the loader reads back. This is proof-only evidence. -/
structure HeaderReads (file : List UInt8) (header : Header) : Prop where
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

/-- The headers take the bytes before the section table. -/
theorem Header.bytes_length (header : Header) : header.bytes.length = sectionTable := by
  unfold Header.bytes
  simp only [List.length_append, length_le, sectionTable, peOffset, optionalSize]

/-- The fields of headers whose numbers fit read back, whatever bytes follow them. -/
theorem header_reads {header : Header} (fits : header.fits = true) (rest : List UInt8) :
    HeaderReads (header.bytes ++ rest) header := by
  simp only [Header.fits, Bool.and_eq_true, decide_eq_true_eq, List.all_cons, List.all_nil,
    Bool.and_true] at fits
  obtain ⟨sections, entry, codeBase, importRva, iat⟩ := fits
  simp only [Nat.reducePow] at sections entry codeBase importRva iat
  -- each field is found by dropping the fields before it
  constructor <;> unfold Header.bytes <;>
    simp only [List.append_assoc, readLe_eq, peOffset, optionalSize] <;>
    simp only [drop_le_append, take_le_append, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLeDiff,
      List.drop_zero, leValue_le] <;>
    simp [Nat.mod_eq_of_lt, sections, entry, codeBase, importRva, iat]

/-- A section header whose numbers `sectionFits` accepts fits its fields. -/
theorem sectionFits_fits {header : SectionHeader} (fits : sectionFits header = true) : header.Fits := by
  simp only [sectionFits, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_cons,
    List.all_nil, Bool.and_true] at fits
  obtain ⟨⟨name, count⟩, vsize, vaddr, rsize, rptr, relptr, flags⟩ := fits
  exact ⟨name, ⟨vsize, vaddr, rsize, rptr, relptr, flags⟩, count⟩

/-- An executable's first page holds its headers and section table. -/
theorem headerPage_length {image : Image} (table : sectionTable + sectionHeaderSize *
    (image.segments.length + 1) ≤ pageSize) : (headerPage image).length = pageSize := by
  have count : (sectionHeaders image).length = image.segments.length + 1 := by
    simp [sectionHeaders, placedImage, placeSegments_length]
  simp only [headerPage, List.length_append, Header.bytes_length, zeros, List.length_replicate,
    length_flatten_records _ SectionHeader.bytes_length, count]
  simp only [sectionHeaderSize] at table ⊢
  omega

/-! ## The segments' sections -/

/-- The permissions the characteristics of a kind give are those of the kind. -/
theorem kindFlags_perms (kind : SectionKind) :
    decide (kindFlags kind / 2 ^ 31 % 2 = 1) = (kind == .data || kind == .bss) ∧
      decide (kindFlags kind / 2 ^ 29 % 2 = 1) = (kind == .text) := by
  cases kind <;> decide

/-- The loader maps the section of a segment that fits as `imageMapping` maps the segment, when
the file holds the segment's bytes at its offset. -/
theorem mapping_placed {placed : PlacedSegment} {file : List UInt8}
    (bss : placed.segment.kind = .bss → placed.segment.bytes = [])
    (sized : placed.segment.kind ≠ .bss → placed.segment.bytes.length = placed.segment.memSize)
    (split : ∃ before tail, file = before ++ placed.segment.bytes ++ tail ∧
      before.length = placed.offset) (base : Nat) :
    sectionMapping file base (segmentHeader placed) = imageMapping base placed.segment := by
  obtain ⟨before, tail, split, length⟩ := split
  have bytes : (file.drop (if placed.segment.kind = .bss then 0 else placed.offset)).take
      (min placed.segment.memSize (if placed.segment.kind = .bss then 0
        else alignUp placed.segment.bytes.length pageSize)) = placed.segment.bytes := by
    by_cases zero : placed.segment.kind = .bss
    · simp [zero, bss zero]
    · have := le_alignUp placed.segment.bytes.length pageSize
      simp only [zero, ite_false, ← sized zero, Nat.min_eq_left this, split, ← length]
      simp
  obtain ⟨writable, executable⟩ := kindFlags_perms placed.segment.kind
  simp only [sectionMapping, segmentHeader, imageMapping, bytes, Mapping.mk.injEq, Region.mk.injEq,
    true_and, and_true]
  exact ⟨writable, executable⟩

/-- The loader maps the sections of the segments of an image that fits as `imageMapping` maps the
segments. -/
theorem mappings_image {image : Image} {code data : Segment} (fits : ImageFits image code data)
    (base : Nat) :
    ((placedImage image).map segmentHeader).map (sectionMapping (executableBytes image) base) =
      image.segments.map (imageMapping base) := by
  conv => rhs; rw [← placeSegments_segments pageSize pageSize image.segments]
  simp only [List.map_map]
  apply List.map_congr_left
  intro placed mem
  have inImage : placed.segment ∈ image.segments := by
    rw [← placeSegments_segments pageSize pageSize image.segments]; exact List.mem_map_of_mem mem
  obtain ⟨-, bss, sized⟩ := fits.each _ inImage
  obtain ⟨before, tail, split, length⟩ := segmentBodies_split (by decide : 0 < pageSize) mem
  apply mapping_placed bss sized
  refine ⟨headerPage image ++ before, tail ++ (zeros (importOffset image - (pageSize +
    (segmentBodies pageSize (placedImage image)).length)) ++ (importBytes image ++
      zeros (alignUp (importBytes image).length pageSize - (importBytes image).length))), ?_, ?_⟩
  · simp [executableBytes, placedImage, split]
  · simp [headerPage_length fits.table]; omega

/-- The segments' sections lie before the import section, which the loader finds by its
address. -/
theorem sections_split {image : Image} {code data : Segment} (fits : ImageFits image code data) :
    (sectionHeaders image).filter (fun header => decide (header.virtualAddress ≠ importRva image)) =
        (placedImage image).map segmentHeader ∧
      (sectionHeaders image).find? (fun header => decide (header.virtualAddress = importRva image)) =
        some (importHeader image) := by
  have before : ∀ header ∈ (placedImage image).map segmentHeader,
      header.virtualAddress < importRva image := by
    simp only [List.mem_map]
    rintro _ ⟨placed, mem, rfl⟩
    have inImage : placed.segment ∈ image.segments := by
      rw [← placeSegments_segments pageSize pageSize image.segments]; exact List.mem_map_of_mem mem
    exact (fits.each _ inImage).1
  constructor
  · rw [sectionHeaders, List.filter_append, List.filter_eq_self.mpr (fun header mem => by
      have := before header mem; simp; omega)]
    simp [importHeader]
  · rw [sectionHeaders, List.find?_append, List.find?_eq_none.mpr (fun header mem => by
      have := before header mem; simp; omega)]
    simp [importHeader]

/-! ## The import section -/

/-- The `(3 i + k)`-th element of lists of three elements each is the `k`-th of the `i`-th. -/
theorem getElem?_flatMap_three {α β : Type} (f : α → List β) (sized : ∀ item, (f item).length = 3)
    {items : List α} {i k : Nat} (inRange : i < items.length) (small : k < 3) :
    (items.flatMap f)[3 * i + k]? = (f items[i])[k]? := by
  induction items generalizing i with
  | nil => simp at inRange
  | cons item items ih =>
    cases i with
    | zero => simp [List.getElem?_append_left (show k < (f item).length by rw [sized]; exact small)]
    | succ i =>
      rw [List.flatMap_cons, List.getElem?_append_right (by rw [sized]; omega), sized,
        show 3 * (i + 1) + k - 3 = 3 * i + k by omega, ih (by simpa using inRange)]
      simp


/-- The zeros that pad an import section to a whole page in the file. -/
abbrev importPad (image : Image) : List UInt8 :=
  zeros (alignUp (importBytes image).length pageSize - (importBytes image).length)

/-- The import section's bytes in the file, from its start to the file's end. -/
abbrev importFile (image : Image) : List UInt8 := importBytes image ++ importPad image

/-- An executable holds its import section from its offset to its end. -/
theorem import_drop {image : Image} (table : sectionTable + sectionHeaderSize *
    (image.segments.length + 1) ≤ pageSize) :
    (executableBytes image).drop (importOffset image) = importFile image := by
  have aligned := le_alignUp (pageSize + (segmentBodies pageSize (placedImage image)).length) pageSize
  have shape : executableBytes image = (headerPage image ++ segmentBodies pageSize (placedImage image) ++
      zeros (importOffset image - (pageSize + (segmentBodies pageSize (placedImage image)).length))) ++
        importFile image := by
    simp [executableBytes]
  rw [shape]
  apply List.drop_left'
  simp [headerPage_length table, zeros, importOffset] at aligned ⊢
  omega

/-- The parts of an import section: the descriptors and the null one, the lookup tables and the
names, which take 20 and 16 bytes per import. This is proof-only evidence. -/
structure ImportParts (image : Image) (bytes : List UInt8) : Prop where
  /-- the descriptors start the section -/
  descriptors : bytes = (image.imports.zipIdx.map (descriptorBytes image)).flatten ++ (le 20 0 ++
    (((List.range image.imports.length).map (lookupBytes image)).flatten ++
      ((importNames image).bytes ++ importPad image)))
  /-- the lookup tables start at `lookupStart` -/
  lookups : bytes.drop (lookupStart image) =
    ((List.range image.imports.length).map (lookupBytes image)).flatten ++
      ((importNames image).bytes ++ importPad image)
  /-- the names start at `namesStart` -/
  names : bytes.drop (namesStart image) = (importNames image).bytes ++ importPad image

/-- A descriptor takes 20 bytes and a lookup table 16. -/
theorem descriptor_lengths (image : Image) :
    (∀ entry, (descriptorBytes image entry).length = 20) ∧ ∀ index, (lookupBytes image index).length = 16 :=
  ⟨fun _ => by simp [descriptorBytes, length_le], fun _ => by simp [lookupBytes, length_le]⟩

/-- An import section holds its parts where the writer puts them. -/
theorem import_parts (image : Image) : ImportParts image (importFile image) := by
  have descriptors := length_flatten_records _ (descriptor_lengths image).1 image.imports.zipIdx
  have lookups := length_flatten_records _ (descriptor_lengths image).2 (List.range image.imports.length)
  simp only [List.length_zipIdx, List.length_range] at descriptors lookups
  refine ⟨by simp [importFile, importBytes], ?_, ?_⟩
  · have shape : importFile image = ((image.imports.zipIdx.map (descriptorBytes image)).flatten ++
        le 20 0) ++ (((List.range image.imports.length).map (lookupBytes image)).flatten ++
          ((importNames image).bytes ++ importPad image)) := by
      simp [importFile, importBytes]
    rw [shape, show lookupStart image = ((image.imports.zipIdx.map (descriptorBytes image)).flatten ++
      le 20 0).length by simp [descriptors, length_le, lookupStart]; omega, List.drop_left]
  · have shape : importFile image = ((image.imports.zipIdx.map (descriptorBytes image)).flatten ++
        le 20 0 ++ ((List.range image.imports.length).map (lookupBytes image)).flatten) ++
          ((importNames image).bytes ++ importPad image) := by
      simp [importFile, importBytes]
    rw [shape, show namesStart image = ((image.imports.zipIdx.map (descriptorBytes image)).flatten ++
      le 20 0 ++ ((List.range image.imports.length).map (lookupBytes image)).flatten).length by
        simp [descriptors, lookups, length_le, namesStart, lookupStart]; omega, List.drop_left]

/-- The names of an image's import section. -/
abbrev nameList (image : Image) : List String :=
  image.imports.flatMap fun imp => [imp.symbol, imp.library, ""]

/-- An import section ends with its names, each of which starts inside it. -/
theorem importBytes_length (image : Image) :
    (importBytes image).length = namesStart image + (importNames image).bytes.length ∧
      ∀ j < (nameList image).length, (importNames image).offset j < (importNames image).bytes.length := by
  have descriptors := length_flatten_records _ (descriptor_lengths image).1 image.imports.zipIdx
  have lookups := length_flatten_records _ (descriptor_lengths image).2 (List.range image.imports.length)
  simp only [List.length_zipIdx, List.length_range] at descriptors lookups
  refine ⟨?_, StringTable.offset_lt (StringTable.buildFrom_holds _ _)⟩
  simp [importBytes, descriptors, lookups, length_le, namesStart, lookupStart]; omega

/-- Each name of an import section reads back from its offset. -/
theorem name_read (image : Image) {j : Nat} (inRange : j < (nameList image).length) {name : String}
    (named : (nameList image)[j]? = some name) (noZero : 0 ∉ name.toUTF8.toList) :
    readName (importFile image) (namesStart image + (importNames image).offset j) = .ok name := by
  obtain ⟨rest, found⟩ := (StringTable.buildFrom_holds [0, 0] (nameList image)).2 j inRange
  have inside := (importBytes_length image).2 j inRange
  have same : (nameList image)[j] = name := by simpa [List.getElem?_eq_getElem inRange] using named
  apply readName_of_drop _ noZero
  refine ⟨rest ++ importPad image, ?_⟩
  rw [← List.drop_drop, (import_parts image).names, List.drop_append_of_le_length (by omega)]
  simp only [importNames] at found ⊢
  rw [found, same, List.append_assoc]

/-- The function and the library of the `i`-th import are the names `3 i` and `3 i + 1`. -/
theorem nameList_getElem? {image : Image} {i : Nat} (inRange : i < image.imports.length) :
    (nameList image)[3 * i]? = some image.imports[i].symbol ∧
      (nameList image)[3 * i + 1]? = some image.imports[i].library ∧
      3 * i + 1 < (nameList image).length := by
  have sized : ∀ imp : ImageImport, [imp.symbol, imp.library, ""].length = 3 := fun _ => rfl
  have first := getElem?_flatMap_three _ sized inRange (k := 0) (by decide)
  have second := getElem?_flatMap_three _ sized inRange (k := 1) (by decide)
  have length : (nameList image).length = 3 * image.imports.length := by
    simp [nameList, List.length_flatMap, sized, List.map_const', List.sum_replicate_nat, Nat.mul_comm]
  exact ⟨by simpa using first, by simpa using second, by omega⟩

/-- What the loader reads the imports of an image with: its import section and the addresses of
its code and of its imports' words. -/
def importView (image : Image) (code data : Segment) : ImportView :=
  { bytes := importFile image, base := importRva image, codeBase := code.vaddr, iat := data.vaddr }

/-- The descriptor of the `i`-th import of an image that fits reads back as that import. -/
theorem descriptor_read {image : Image} {code data : Segment} (fits : ImageFits image code data)
    {i : Nat} (inRange : i < image.imports.length) :
    (importView image code data).descriptor (20 * i) = .ok [image.imports[i]] := by
  obtain ⟨thunk, slot, small, symbolZero, libraryZero⟩ := fits.imports i inRange
  obtain ⟨symbolAt, libraryAt, nameRange⟩ := nameList_getElem? (image := image) inRange
  obtain ⟨length, offsets⟩ := importBytes_length image
  have size := fits.size
  have below := offsets (3 * i + 1) nameRange
  have belowSymbol := offsets (3 * i) (by omega)
  simp only [namesStart, lookupStart, Nat.reducePow] at length size small
  -- the descriptor's record and the lookup table's
  have record : (importFile image).drop (20 * i) =
      descriptorBytes image (image.imports[i], i) ++ (((image.imports.zipIdx.drop (i + 1)).map
        (descriptorBytes image)).flatten ++ (le 20 0 ++
          (((List.range image.imports.length).map (lookupBytes image)).flatten ++
            ((importNames image).bytes ++ importPad image)))) := by
    rw [(import_parts image).descriptors, Nat.mul_comm,
      drop_flatten_records _ (descriptor_lengths image).1 _ _ (by simpa using inRange)]
    simp
  have lookup : (importFile image).drop (lookupStart image + 16 * i) =
      le 8 (hintName image i) ++ (le 8 0 ++ ((((List.range image.imports.length).drop (i + 1)).map
        (lookupBytes image)).flatten ++ ((importNames image).bytes ++ importPad image))) := by
    rw [← List.drop_drop, (import_parts image).lookups, Nat.mul_comm,
      drop_flatten_records _ (descriptor_lengths image).2 _ _ (by simpa using inRange)]
    simp [lookupBytes]
  have readAt : ∀ {pos : Nat} {rest : List UInt8}, (importFile image).drop pos = rest →
      ∀ offset count, readLe (importFile image) (pos + offset) count = readLe rest offset count := by
    intro pos rest found offset count; rw [← readLe_drop, found]
  have fields : readLe (importFile image) (20 * i) 4 = importRva image + lookupStart image + 16 * i ∧
      readLe (importFile image) (20 * i + 12) 4 = importRva image + namesStart image +
        (importNames image).offset (3 * i + 1) ∧
      readLe (importFile image) (20 * i + 16) 4 = image.imports[i].slot := by
    have first := readAt record 0 4
    simp only [Nat.add_zero] at first
    simp only [first, readAt record, descriptorBytes, namesStart, lookupStart]
    refine ⟨?_, ?_, ?_⟩ <;>
      simp [readLe_eq, drop_le_append, take_le_append, leValue_le, Nat.mod_eq_of_lt, small] <;> omega
  have hint : readLe (importFile image) (lookupStart image + 16 * i) 8 = hintName image i := by
    have first := readAt lookup 0 8
    simp only [Nat.add_zero] at first
    rw [first]
    simp only [readLe_eq, take_le_append, List.drop_zero, leValue_le, hintName, namesStart,
      lookupStart]
    omega
  have count : countRecords lookupShape (importFile image) (importFile image).length
      (lookupStart image + 16 * i) = 1 := by
    have := countRecords_flatten (shape := lookupShape) (records := [le 8 (hintName image i)])
      (rest := le 8 0 ++ ((((List.range image.imports.length).drop (i + 1)).map
        (lookupBytes image)).flatten ++ ((importNames image).bytes ++ importPad image)))
      (fun record mem => by
        simp only [List.mem_singleton] at mem; subst mem
        refine ⟨length_le 8 _, fun tail => ?_⟩
        simp only [lookupShape, readLe_eq, List.drop_zero, take_le_append, leValue_le, hintName,
          namesStart, lookupStart]
        omega)
      (by simp [lookupShape, readLe_eq, take_le_append, leValue_le]) (fuel := (importFile image).length)
      (by simp [importFile, importBytes, length_le]; omega) (by simpa using lookup)
    simpa using this
  simp only [ImportView.descriptor, importView, fields]
  rw [show importRva image + lookupStart image + 16 * i - importRva image = lookupStart image + 16 * i
      by omega,
    show importRva image + namesStart image + (importNames image).offset (3 * i + 1) - importRva image =
      namesStart image + (importNames image).offset (3 * i + 1) by omega,
    name_read image nameRange libraryAt libraryZero]
  simp only [count, List.range_one, List.mapM_cons, List.mapM_nil, Nat.mul_zero, Nat.add_zero, hint]
  rw [show hintName image i + 2 - importRva image = namesStart image + (importNames image).offset (3 * i) by
      simp only [hintName, namesStart, lookupStart]; omega,
    name_read image (by omega) symbolAt symbolZero]
  simp only [hintName, namesStart, lookupStart] at size ⊢
  have notOrdinal : ¬ 2 ^ 63 ≤ importRva image + (20 * (image.imports.length + 1) +
      16 * image.imports.length) + (importNames image).offset (3 * i) - 2 := by omega
  have thunkAt : code.vaddr + (image.imports[i].slot - data.vaddr) = image.imports[i].thunk := by
    rw [thunk, slot]; simp only [thunkSize]; omega
  simp [notOrdinal, thunkAt, pure, Except.pure, bind, Except.bind]

/-- The imports the loader reads from the import section of an image that fits are the image's. -/
theorem imports_read {image : Image} {code data : Segment} (fits : ImageFits image code data) :
    (importView image code data).imports = .ok image.imports := by
  obtain ⟨length, offsets⟩ := importBytes_length image
  have size := fits.size
  have count : countRecords descriptorShape (importFile image) (importFile image).length 0 =
      image.imports.length := by
    have := countRecords_flatten (shape := descriptorShape) (rest := le 20 0 ++
      (((List.range image.imports.length).map (lookupBytes image)).flatten ++
        ((importNames image).bytes ++ importPad image)))
      (records := image.imports.zipIdx.map (descriptorBytes image))
      (fun record mem => by
        simp only [List.mem_map] at mem
        obtain ⟨entry, mem, rfl⟩ := mem
        have index := (List.mem_zipIdx mem).2.1
        have range := (nameList_getElem? (image := image) (i := entry.2) (by simpa using index)).2.2
        have below := offsets (3 * entry.2 + 1) range
        refine ⟨(descriptor_lengths image).1 entry, fun tail => ?_⟩
        simp only [namesStart, lookupStart] at below size length
        simp [descriptorShape, descriptorBytes, readLe_eq, drop_le_append, take_le_append, leValue_le,
          namesStart, lookupStart]
        omega)
      (by simp only [descriptorShape]; rw [readLe_append_left (by simp [length_le])]; decide)
      (fuel := (importFile image).length)
      (by simp [importFile, importBytes, length_le, length_flatten_records _ (descriptor_lengths image).1]; omega)
      (pos := 0) (by simpa using (import_parts image).descriptors)
    simpa using this
  simp only [ImportView.imports, importView, count]
  rw [mapM_ok_of_mem (g := fun i => [image.imports.getD i default]) (fun i mem => by
    rw [List.mem_range] at mem
    show (importView image code data).descriptor (20 * i) = _
    rw [descriptor_read fits mem]; simp [List.getD_eq_getElem?_getD, mem])]
  conv => rhs; rw [← map_range_getD image.imports]
  simp only [pure, Except.pure, bind, Except.bind]
  congr 1
  rw [List.map_eq_flatMap (l := List.range image.imports.length)
    (f := fun k => image.imports.getD k default)]
  rfl

/-! ## A successful load -/

/-- What follows the section table in an image's executable. -/
abbrev afterTable (image : Image) : List UInt8 :=
  zeros (pageSize - sectionTable - ((sectionHeaders image).map SectionHeader.bytes).flatten.length) ++
    (segmentBodies pageSize (placedImage image) ++ (zeros (importOffset image -
      (pageSize + (segmentBodies pageSize (placedImage image)).length)) ++ importFile image))

/-- An executable is its headers, its section table and what follows them. -/
theorem executable_split (image : Image) :
    executableBytes image = (header image).bytes ++
      (((sectionHeaders image).map SectionHeader.bytes).flatten ++ afterTable image) := by
  simp [executableBytes, headerPage]

/-- Loading the file the writer gives for an image that `imageFits` accepts gives the state
`Loaded.ofImage`. The proof reads every header and table `load` looks at back from the file. -/
theorem load_executableBytes {config : LoadConfig} {image : Image} (fits : imageFits image = true) :
    ∀ loaded, load config (executableBytes image) = .ok loaded →
      loaded = Loaded.ofImage config image := by
  intro loaded loads
  obtain ⟨code, data, fit⟩ := imageFits_fits fits
  obtain ⟨rest, segments⟩ := fit.first
  -- the headers, the section table and the import section read back
  have reads := header_reads fit.header
    (((sectionHeaders image).map SectionHeader.bytes).flatten ++ afterTable image)
  rw [← executable_split] at reads
  have count : (sectionHeaders image).length = image.segments.length + 1 := by
    simp [sectionHeaders, placedImage, placeSegments_length]
  have table := readSectionHeaders (headers := sectionHeaders image)
    (fun entry mem => sectionFits_fits (fit.sections entry mem)) (header image).bytes (afterTable image)
  rw [← executable_split, Header.bytes_length, count] at table
  obtain ⟨mapped, found⟩ := sections_split fit
  have firstSlot : (image.imports.headD default).slot = data.vaddr := by
    cases imports : image.imports with
    | nil => exact absurd imports fit.some
    | cons first others =>
      have := (fit.imports 0 (by simp [imports])).2.1
      simpa [imports] using this
  have imports : ImportView.imports (ImportView.mk ((executableBytes image).drop (importOffset image))
      (importRva image) code.vaddr data.vaddr) = .ok image.imports := by
    rw [import_drop fit.table]; exact imports_read fit
  have codeBase : (image.segments.headD default).vaddr = code.vaddr := by simp [segments]
  simp only [sectionTable] at table
  unfold load at loads
  simp only [reads.pe, reads.sections, reads.optional, reads.entry, reads.codeBase, reads.importRva,
    reads.iat, header, firstSlot, codeBase, table, mapped, found, mappings_image fit] at loads
  simp only [importHeader, imports] at loads
  -- each check that throws is passed
  simp only [ite_eq_ok, bind_eq_ok, throw_eq_ok, false_and, exists_false, and_false, false_or] at loads
  obtain ⟨-, -, -, -, -, -, -, -, -, loads⟩ := loads
  split at loads
  · simp [bind_eq_ok, throw_eq_ok] at loads
  simp only [ite_eq_ok, bind_eq_ok, throw_eq_ok, false_and, exists_false, and_false, false_or] at loads
  obtain ⟨-, -, -, read, same, loads⟩ := loads
  cases Except.ok.inj same
  simp only [pure, Except.pure, Except.ok.injEq] at loads
  subst loads
  -- what the loader gives is the state of the image, which imports something
  have nonempty : image.imports.isEmpty = false := List.isEmpty_eq_false_iff.mpr fit.some
  simp only [Loaded.ofImage, fit.pie, nonempty, ite_true, Bool.false_eq_true, ite_false]

/-- Every state the PE loader gives places the stack: it checks the stack and gives the state of
its sections, with only the bytes of the imports' words and the imports changed. -/
theorem load_stackPlaced {config : LoadConfig} {file : List UInt8} {loaded : Loaded}
    (loads : load config file = .ok loaded) : StackPlaced 8 config loaded := by
  unfold load at loads
  simp only [ite_eq_ok, bind_eq_ok, throw_eq_ok, false_and, exists_false, and_false, false_or] at loads
  obtain ⟨-, -, -, -, -, -, -, -, -, loads⟩ := loads
  split at loads
  · simp [bind_eq_ok, throw_eq_ok] at loads
  simp only [ite_eq_ok, bind_eq_ok, throw_eq_ok, false_and, exists_false, and_false, false_or] at loads
  obtain ⟨⟨⟩, checked, -, loads⟩ := loads
  split at loads <;> try (simp [throw_eq_ok] at loads; done)
  obtain ⟨imports, -, loads⟩ := bind_eq_ok.mp loads
  simp only [pure, Except.pure, Except.ok.injEq] at loads
  subst loads
  have placed := stackPlaced_ofSegments checked
  simp only [StackPlaced, Loaded.ofSegments, Memory.writable] at placed ⊢
  exact placed _ 0

end Millipede.Pe

namespace Millipede

/-- The PE format proves what an object format must, whatever the runtime's objects: reading back
an object's COFF file gives it in the writer's form by `readRelocatable_relocatableBytes`, the
loader starts a linked image's executable in its state by `load_executableBytes`, since the link
checks that the image fits, and the loader places the stack by `load_stackPlaced`. -/
theorem ObjectFormat.pe_verified (prelude : List Obj.Object) : (ObjectFormat.pe prelude).Verified where
  readWrite _ wellFormed := by
    simp only [ObjectFormat.pe]
    exact Coff.readRelocatable_relocatableBytes wellFormed
  loadLinked objects opts image links config loaded loads := by
    -- the link gives an image that fits the fields of its executable
    simp only [ObjectFormat.pe, Bytes.bind_eq_ok] at links
    obtain ⟨linked, -, links⟩ := links
    by_cases fits : Pe.imageFits linked = true
    rotate_left
    · simp [fits, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at links
    simp only [fits, Bool.not_true, Bool.false_eq_true, ite_false, pure, Except.pure,
      Except.ok.injEq] at links
    subst links
    simp only [ObjectFormat.pe] at loads
    exact Pe.load_executableBytes fits loaded loads
  loadStack _ _ _ loads := by
    simp only [ObjectFormat.pe] at loads ⊢
    exact Pe.load_stackPlaced loads

end Millipede

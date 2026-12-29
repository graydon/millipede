module

public import Millipede.Object.CoffReadProofs
public import Millipede.Object.PeLoad

/-!
# Proofs about the PE loader model

The headline is `load_executableBytes`: when the loader model loads the file the writer gives for
an image that `imageFits` accepts, the state it gives is `Loaded.ofImage`, in which each segment
of the image is mapped at its address plus the base, execution starts at the image's entry plus
the base, each import is at its thunk plus the base and the word Windows writes for it comes from
the background. `ObjectFormat.pe_verified` then proves `ObjectFormat.Verified` for PE.
`load_mappings`, `load_bias_aligned`, `load_stdHandles` and `slotBytes_outside` record the
disjointness, size and address bounds, base alignment, standard handles and non-slot byte
preservation of the loader.

The proof follows the loader through the file. `header_reads` reads the fields of the headers it
uses, `readSectionHeaders` the section table, `mapping_image` each segment's mapping, and
`imports_read` the import section, whose descriptors and lookup tables `countRecords_flatten`
counts and whose names `name_read` reads.
-/

namespace Millipede.Pe

open Millipede.Obj Millipede.Bytes Millipede.Coff Millipede.Loader

/-! ## Images that fit -/

/-- An image fits the executable written for it, as `imageFits` checks, with its code in the
segment `code` and its imports' words at the start of the segment `data`. This is proof-only
evidence. -/
public structure ImageFits (image : Image) (code data : Segment) : Prop where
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

/-- An image `imageFits` accepts fits. -/
public theorem imageFits_fits {image : Image} (fits : imageFits image = true) :
    ∃ code data, ImageFits image code data := by
  cases segments : image.segments with
  | nil => simp [imageFits, segments] at fits
  | cons code
    rest =>
    simp only [imageFits, segments, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
      List.all_eq_true] at fits
    have pie := fits.1.1.1.1.1.1.1.1.1
    have each := fits.1.1.1.1.1.1.2
    have header := fits.1.1.1.1.1.2
    have sections := fits.1.1.1.1.2
    have size := fits.1.1.1.2
    have table := fits.1.1.2
    have imports := fits.2
    unfold importsFit at imports
    rw [segments] at imports
    split at imports
    · rename_i first tail data same found
      cases same
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, decide_eq_true_eq,
        List.all_eq_true, List.contains_eq_mem] at imports
      have foundIn : image.segments.find? (·.kind = .data) = some data := by
        rw [segments]
        exact found
      refine
        ⟨code, data, ⟨rest, segments⟩, foundIn, pie, fun segment mem => ?_, header, sections, size,
          by simpa only [segments] using table, imports.1.1.1, fun i _ =>
          let h := imports.1.1.2 (image.imports[i], i) (List.mem_zipIdx_iff_getElem?.mpr (by simp))
          ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, by simpa using h.1.2, by simpa using h.2⟩⟩
      rw [segments] at mem
      have h := each segment mem
      exact ⟨h.1.2, fun b => by simpa [b] using h.2, fun nb => by simpa [nb] using h.2⟩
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
public theorem Header.bytes_length (header : Header) : header.bytes.length = sectionTable := by
  unfold Header.bytes
  simp only [List.length_append, length_le, sectionTable, peOffset, optionalSize]

/-- The fields of headers whose numbers fit read back, whatever bytes follow them. -/
theorem header_reads {header : Header} (fits : header.fits = true) (rest : List UInt8) :
    HeaderReads (header.bytes ++ rest) header := by
  simp only [Header.fits, Bool.and_eq_true, decide_eq_true_eq, List.all_cons, List.all_nil,
    Bool.and_true, Nat.reducePow] at fits
  unfold Header.bytes
  simp only [List.append_assoc]
  constructor <;>
    · simp only [peOffset, optionalSize, Nat.reduceAdd, readLe_skip_le, Nat.reduceSub,
        Nat.reduceLeDiff, Nat.le_refl, Nat.sub_self]
      rw [readLe_here_le]
      simp only [Nat.reducePow]
      omega

/-- A section header whose numbers `sectionFits` accepts fits its fields. -/
theorem sectionFits_fits {header : SectionHeader} (fits : sectionFits header = true) :
    header.Fits := by
  simp only [sectionFits, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_cons,
    List.all_nil, Bool.and_true] at fits
  exact ⟨fits.1.1, fits.2, fits.1.2⟩

/-- An executable's first page holds its headers and section table. -/
theorem headerPage_length {image : Image}
    (table : sectionTable + sectionHeaderSize * (image.segments.length + 1) ≤ pageSize) :
    (headerPage image).length = pageSize := by
  simp only [headerPage, List.length_append, List.length_map, List.length_nil, Header.bytes_length,
    zeros, List.length_replicate, length_flatten_records _ SectionHeader.bytes_length,
    sectionHeaders, placedImage, placeSegments_length, List.length_cons,
    sectionHeaderSize] at table ⊢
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
    (split :
      ∃ before tail, file = before ++ placed.segment.bytes ++ tail ∧ before.length = placed.offset)
    (base : Nat) :
    sectionMapping file base (segmentHeader placed) = imageMapping base placed.segment := by
  obtain ⟨before, tail, hSplit⟩ := split
  have hFile := hSplit.1
  have length := hSplit.2
  subst hFile
  have bytes :
    ((before ++ placed.segment.bytes ++ tail).drop
            (if placed.segment.kind = .bss then 0 else placed.offset)).take
        (min placed.segment.memSize
          (if placed.segment.kind = .bss then 0
          else alignUp placed.segment.bytes.length pageSize)) =
      placed.segment.bytes := by
    by_cases zero : placed.segment.kind = .bss
    · simp [zero, bss zero]
    · have := le_alignUp placed.segment.bytes.length pageSize
      simp [zero, ← sized zero, Nat.min_eq_left this, ← length]
  simp only [sectionMapping, segmentHeader, imageMapping, bytes, Mapping.mk.injEq, Region.mk.injEq,
    true_and, and_true]
  exact kindFlags_perms placed.segment.kind

/-- The loader maps the sections of the segments of an image that fits as `imageMapping` maps the
segments. -/
public theorem mappings_image {image : Image} {code data : Segment}
    (fits : ImageFits image code data) (base : Nat) :
    ((placedImage image).map segmentHeader).map (sectionMapping (executableBytes image) base) =
      image.segments.map (imageMapping base) := by
  conv =>
    rhs
    rw [← placeSegments_segments pageSize pageSize image.segments]
  simp only [List.map_map]
  apply List.map_congr_left
  intro placed mem
  have inImage : placed.segment ∈ image.segments := by
    rw [← placeSegments_segments pageSize pageSize image.segments]
    exact List.mem_map_of_mem mem
  obtain ⟨-, bss, sized⟩ := fits.each _ inImage
  obtain ⟨before, tail, hSplit⟩ := segmentBodies_split (by decide : 0 < pageSize) mem
  have length := hSplit.2
  refine
    mapping_placed bss sized
      ⟨headerPage image ++ before, _, by
        rw [executableBytes, placedImage, hSplit.1]
        simp only [List.append_assoc]
        rfl, by
        simp [headerPage_length fits.table]
        omega⟩
      base

/-- The segments' sections lie before the import section, which the loader finds by its
address. -/
theorem sections_split {image : Image} {code data : Segment} (fits : ImageFits image code data) :
    (sectionHeaders image).filter (fun header => decide (header.virtualAddress ≠ importRva image)) =
        (placedImage image).map segmentHeader ∧
      (sectionHeaders image).find?
          (fun header => decide (header.virtualAddress = importRva image)) =
        some (importHeader image) := by
  have before :
    ∀ header ∈ (placedImage image).map segmentHeader, header.virtualAddress < importRva image := by
    simp only [List.mem_map]
    rintro _ ⟨placed, mem, rfl⟩
    have inImage : placed.segment ∈ image.segments := by
      rw [← placeSegments_segments pageSize pageSize image.segments]
      exact List.mem_map_of_mem mem
    exact (fits.each _ inImage).1
  simp only [sectionHeaders, List.filter_append, List.find?_append, importHeader]
  rw [List.filter_eq_self.mpr
      (fun h m => by
        have := before h m
        simp
        omega),
    List.find?_eq_none.mpr
      (fun h m => by
        have := before h m
        simp
        omega)]
  simp

/-! ## The import section -/

/-- The `(3 i + k)`-th element of lists of three elements each is the `k`-th of the `i`-th. -/
theorem getElem?_flatMap_three {α β : Type} {f : α → List β} {items : List α} {i k : Nat}
    (sized : ∀ item, (f item).length = 3) (bounds : i < items.length ∧ k < 3) :
    (items.flatMap f)[3 * i + k]? = (f (items[i]'(bounds.1)))[k]? := by
  cases items with
  | nil => simp at bounds
  | cons item items =>
    cases i with
    | zero => simp [List.getElem?_append_left (show k < (f item).length by simp [sized, bounds.2])]
    | succ
      i =>
      rw [List.flatMap_cons,
        List.getElem?_append_right
          (by
            rw [sized]
            omega),
        sized, show 3 * (i + 1) + k - 3 = 3 * i + k by omega]
      simpa using getElem?_flatMap_three sized ⟨by simpa using bounds.1, bounds.2⟩

/-- The zeros that pad an import section to a whole page in the file. -/
abbrev importPad (image : Image) : List UInt8 :=
  zeros (alignUp (importBytes image).length pageSize - (importBytes image).length)

/-- The import section's bytes in the file, from its start to the file's end. -/
abbrev importFile (image : Image) : List UInt8 :=
  importBytes image ++ importPad image

/-- An executable holds its import section from its offset to its end. -/
theorem import_drop {image : Image}
    (table : sectionTable + sectionHeaderSize * (image.segments.length + 1) ≤ pageSize) :
    (executableBytes image).drop (importOffset image) = importFile image := by
  have aligned :=
    le_alignUp (pageSize + (segmentBodies pageSize (placedImage image)).length) pageSize
  rw [show
      executableBytes image =
        (headerPage image ++ segmentBodies pageSize (placedImage image) ++
            zeros
              (importOffset image -
                (pageSize + (segmentBodies pageSize (placedImage image)).length))) ++
          importFile image
      by simp [executableBytes]]
  exact
    List.drop_left'
      (by
        simp [headerPage_length table, zeros, importOffset] at aligned ⊢
        omega)

/-- The parts of an import section: the descriptors and the null one, the lookup tables and the
names, which take 20 and 16 bytes per import. This is proof-only evidence. -/
structure ImportParts (image : Image) (bytes : List UInt8) : Prop where
  /-- the descriptors start the section -/
  descriptors :
    bytes =
      (image.imports.zipIdx.map (descriptorBytes image)).flatten ++
        (le 20 0 ++
          (((List.range image.imports.length).map (lookupBytes image)).flatten ++
            ((importNames image).bytes ++ importPad image)))
  /-- the lookup tables start at `lookupStart` -/
  lookups :
    bytes.drop (lookupStart image) =
      ((List.range image.imports.length).map (lookupBytes image)).flatten ++
        ((importNames image).bytes ++ importPad image)
  /-- the names start at `namesStart` -/
  names : bytes.drop (namesStart image) = (importNames image).bytes ++ importPad image

/-- A descriptor takes 20 bytes and a lookup table 16. -/
theorem descriptor_lengths (image : Image) :
    (∀ entry, (descriptorBytes image entry).length = 20) ∧
      ∀ index, (lookupBytes image index).length = 16 :=
  ⟨fun _ => by simp [descriptorBytes, length_le], fun _ => by simp [lookupBytes, length_le]⟩

private theorem descriptors_len (image : Image) :
    (image.imports.zipIdx.map (descriptorBytes image)).flatten.length =
      20 * image.imports.length := by
  rw [length_flatten_records _ (descriptor_lengths image).1]
  simp [Nat.mul_comm]

private theorem lookups_len (image : Image) :
    ((List.range image.imports.length).map (lookupBytes image)).flatten.length =
      16 * image.imports.length := by
  rw [length_flatten_records _ (descriptor_lengths image).2]
  simp [Nat.mul_comm]

/-- An import section holds its parts where the writer puts them. -/
theorem import_parts (image : Image) : ImportParts image (importFile image) := by
  have base :
    importFile image =
      (image.imports.zipIdx.map (descriptorBytes image)).flatten ++
        (le 20 0 ++
          (((List.range image.imports.length).map (lookupBytes image)).flatten ++
            ((importNames image).bytes ++ importPad image))) := by
    simp [importFile, importBytes]
  refine ⟨base, ?_, ?_⟩
  · rw [base, ← List.append_assoc _ (le 20 0)]
    exact
      List.drop_left'
        (by
          simp [descriptors_len image, length_le, lookupStart]
          omega)
  · rw [base, ← List.append_assoc _ (le 20 0), ← List.append_assoc _ ((List.range _).map _).flatten]
    exact
      List.drop_left'
        (by
          simp [descriptors_len image, lookups_len image, length_le, namesStart, lookupStart]
          omega)

/-- The names of an image's import section. -/
abbrev nameList (image : Image) : List String :=
  image.imports.flatMap fun imp => [imp.symbol, imp.library, ""]

/-- An import section ends with its names, each of which starts inside it. -/
theorem importBytes_length (image : Image) :
    (importBytes image).length = namesStart image + (importNames image).bytes.length ∧
      ∀ j < (nameList image).length,
        (importNames image).offset j < (importNames image).bytes.length :=
  ⟨by
    simp [importBytes, descriptors_len image, lookups_len image, length_le, namesStart, lookupStart]
    omega, StringTable.offset_lt (StringTable.buildFrom_holds _ _)⟩

/-- Each name of an import section reads back from its offset. -/
theorem name_read (image : Image) {j : Nat} (inRange : j < (nameList image).length) {name : String}
    (named : (nameList image)[j]? = some name) (noZero : 0 ∉ name.toUTF8.toList) :
    readName (importFile image) (namesStart image + (importNames image).offset j) = .ok name := by
  obtain ⟨rest, found⟩ := (StringTable.buildFrom_holds [0, 0] (nameList image)).2 j inRange
  have inside := (importBytes_length image).2 j inRange
  have same : (nameList image)[j] = name := by simpa [List.getElem?_eq_getElem inRange] using named
  exact
    readName_of_drop
      ⟨rest ++ importPad image, by
        rw [← List.drop_drop, (import_parts image).names, List.drop_append_of_le_length (by omega)]
        simp only [importNames] at found ⊢
        rw [found, same, List.append_assoc]⟩
      noZero

/-- The function and the library of the `i`-th import are the names `3 i` and `3 i + 1`. -/
theorem nameList_getElem? {image : Image} {i : Nat} (inRange : i < image.imports.length) :
    (nameList image)[3 * i]? = some image.imports[i].symbol ∧
      (nameList image)[3 * i + 1]? = some image.imports[i].library ∧
      3 * i + 1 < (nameList image).length := by
  have sized : ∀ imp : ImageImport, [imp.symbol, imp.library, ""].length = 3 := fun _ => rfl
  have length : (nameList image).length = 3 * image.imports.length := by
    simp [nameList, List.length_flatMap, sized, List.map_const', List.sum_replicate_nat,
      Nat.mul_comm]
  exact
    ⟨by simpa [nameList] using getElem?_flatMap_three (k := 0) sized ⟨inRange, by decide⟩, by
      simpa [nameList] using getElem?_flatMap_three (k := 1) sized ⟨inRange, by decide⟩, by omega⟩

/-- What the loader reads the imports of an image with: its import section and the addresses of
its code and of its imports' words. -/
def importView (image : Image) (code data : Segment) : ImportView :=
  { bytes := importFile image, base := importRva image, codeBase := code.vaddr, iat := data.vaddr }

private theorem readLe_at {f p : List UInt8} {off count : Nat} (h : f.drop off = p) :
    readLe f off count = readLe p 0 count := by rw [← Nat.add_zero off, ← readLe_drop, h]

/-- The fields read from the `i`-th import descriptor and its one-entry lookup table. This is
proof-only evidence. -/
private structure DescriptorFields (image : Image) (i : Nat) : Prop where
  /-- the original-first-thunk field points at the `i`-th lookup table -/
  lookupRva : readLe (importFile image) (20 * i) 4 = importRva image + lookupStart image + 16 * i
  /-- the DLL-name field points at the library name in the import string table -/
  nameRva :
    readLe (importFile image) (20 * i + 12) 4 =
      importRva image + namesStart image + (importNames image).offset (3 * i + 1)
  /-- the first-thunk field holds the import's IAT slot address -/
  slotRva : readLe (importFile image) (20 * i + 16) 4 = (image.imports.getD i default).slot
  /-- the `i`-th lookup table holds one entry followed by a zero terminator -/
  lookupCount :
    countRecords lookupShape (importFile image) (importFile image).length
        (lookupStart image + 16 * i) =
      1
  /-- the single lookup entry holds `hintName image i` -/
  lookupEntry : readLe (importFile image) (lookupStart image + 16 * i) 8 = hintName image i

/-- The `i`-th lookup table holds one entry with value `hintName image i`, followed by a zero
terminator. -/
private theorem descriptor_lookup_fields {image : Image} {code data : Segment}
    (fits : ImageFits image code data) {i : Nat} (inRange : i < image.imports.length) :
    countRecords lookupShape (importFile image) (importFile image).length
          (lookupStart image + 16 * i) =
        1 ∧
      readLe (importFile image) (lookupStart image + 16 * i) 8 = hintName image i := by
  have nameRange := (nameList_getElem? (image := image) inRange).2.2
  obtain ⟨length, offsets⟩ := importBytes_length image
  have size := fits.size
  have belowSymbol := offsets (3 * i) (by omega)
  simp only [namesStart, lookupStart, Nat.reducePow] at length size
  obtain ⟨_, lookup⟩ :
    ∃ tail,
      (importFile image).drop (lookupStart image + 16 * i) =
        le 8 (hintName image i) ++ (le 8 0 ++ tail) :=
    by
    rw [← List.drop_drop, (import_parts image).lookups, Nat.mul_comm,
      drop_flatten_records (descriptor_lengths image).2 (by simpa using inRange)]
    exact
      ⟨_, by
        simp only [List.getElem_range, lookupBytes, List.append_assoc]
        rfl⟩
  have smallHint : hintName image i < 256 ^ 8 := by
    simp only [hintName, namesStart, lookupStart]
    omega
  refine ⟨?_, (readLe_at lookup).trans (readLe_here_le smallHint)⟩
  exact
    countRecords_flatten (shape := lookupShape) (records := [le 8 (hintName image i)])
      { each := fun r m => by
          cases List.mem_singleton.mp m
          refine ⟨length_le 8 _, fun _ => ?_⟩
          simp only [lookupShape]
          rw [readLe_here_le smallHint]
          simp only [hintName, namesStart, lookupStart]
          omega
        ends := by
          simp only [lookupShape]
          rw [readLe_here_le (by decide)]
        enough := by
          simp [importFile, importBytes, length_le]
          omega
        table := lookup }

/-- The `i`-th import descriptor and its lookup table read back their RVA fields and entry. -/
private theorem descriptor_fields {image : Image} {code data : Segment}
    (fits : ImageFits image code data) {i : Nat} (inRange : i < image.imports.length) :
    DescriptorFields image i := by
  have small := (fits.imports i inRange).2.2.1
  have nameRange := (nameList_getElem? (image := image) inRange).2.2
  obtain ⟨length, offsets⟩ := importBytes_length image
  have size := fits.size
  have below := offsets (3 * i + 1) nameRange
  simp only [namesStart, lookupStart, Nat.reducePow] at length size small
  obtain ⟨_, record⟩ :
    ∃ tail,
      (importFile image).drop (20 * i) = descriptorBytes image (image.imports[i], i) ++ tail :=
    by
    rw [(import_parts image).descriptors, Nat.mul_comm,
      drop_flatten_records (descriptor_lengths image).1 (by simpa using inRange)]
    exact
      ⟨_, by
        simp only [List.getElem_zipIdx, Nat.zero_add]
        rfl⟩
  have hLookup := descriptor_lookup_fields fits inRange
  refine ⟨?_, ?_, ?_, hLookup.1, hLookup.2⟩
  · rw [readLe_at record]
    simp only [descriptorBytes, List.append_assoc, namesStart, lookupStart]
    rw [readLe_here_le]
    omega
  · rw [← readLe_drop, record]
    simp only [descriptorBytes, List.append_assoc, namesStart, lookupStart, readLe_skip_le,
      Nat.reduceLeDiff, Nat.reduceSub]
    rw [readLe_here_le]
    omega
  · rw [← readLe_drop, record]
    simp only [descriptorBytes, List.append_assoc, readLe_skip_le, Nat.reduceLeDiff, Nat.reduceSub,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inRange, Option.getD_some]
    rw [readLe_here_le]
    omega

/-- The descriptor of the `i`-th import of an image that fits reads back as that import. -/
theorem descriptor_read {image : Image} {code data : Segment} (fits : ImageFits image code data)
    {i : Nat} (inRange : i < image.imports.length) :
    (importView image code data).descriptor (20 * i) = .ok [image.imports[i]] := by
  have impFit := fits.imports i inRange
  have thunk := impFit.1
  have slot := impFit.2.1
  have symbolZero := impFit.2.2.2.1
  have libraryZero := impFit.2.2.2.2
  obtain ⟨symbolAt, libraryAt, nameRange⟩ := nameList_getElem? (image := image) inRange
  obtain ⟨length, offsets⟩ := importBytes_length image
  have size := fits.size
  have belowSymbol := offsets (3 * i) (by omega)
  have fields := descriptor_fields fits inRange
  have slotRva := fields.slotRva
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inRange,
    Option.getD_some] at slotRva
  simp only [ImportView.descriptor, importView, fields.lookupRva, fields.nameRva, slotRva,
    Nat.add_assoc, Nat.add_sub_cancel_left, name_read image nameRange libraryAt libraryZero,
    fields.lookupCount, List.range_one, List.mapM_cons, List.mapM_nil, Nat.mul_zero, Nat.add_zero,
    fields.lookupEntry,
    show
        hintName image i + 2 - importRva image =
          namesStart image + (importNames image).offset (3 * i)
        by
        simp only [hintName, namesStart, lookupStart]
        omega,
    name_read image (by omega) symbolAt symbolZero]
  simp only [hintName, namesStart, lookupStart] at length size ⊢
  simp only [show
        ¬2 ^ 63 ≤
            importRva image + (20 * (image.imports.length + 1) + 16 * image.imports.length) +
                (importNames image).offset (3 * i) -
              2
        by omega,
    ↓reduceIte,
    show code.vaddr + (image.imports[i].slot - data.vaddr) = image.imports[i].thunk
        by
        rw [thunk, slot]
        simp only [thunkSize]
        omega,
    pure, Except.pure, bind, Except.bind]

/-- The imports the loader reads from the import section of an image that fits are the image's. -/
theorem imports_read {image : Image} {code data : Segment} (fits : ImageFits image code data) :
    (importView image code data).imports = .ok image.imports := by
  obtain ⟨length, offsets⟩ := importBytes_length image
  have size := fits.size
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
            have below :=
              offsets (3 * entry.2 + 1)
                (nameList_getElem? (image := image) (i := entry.2)
                    (by simpa using (List.mem_zipIdx entryMem).2.1)).2.2
            refine ⟨(descriptor_lengths image).1 entry, fun tail => ?_⟩
            simp only [namesStart, lookupStart] at below size length
            simp only [descriptorShape, descriptorBytes, List.append_assoc, readLe_skip_le,
              Nat.reduceLeDiff, Nat.reduceSub]
            rw [readLe_here_le] <;>
              · simp only [namesStart, lookupStart]
                omega
          ends := by
            simp only [descriptorShape]
            rw [readLe_append_left (by simp [length_le])]
            decide
          enough := by
            simp [importFile, importBytes, length_le, descriptors_len image]
            omega
          table := by simpa using (import_parts image).descriptors }
  simp only [ImportView.imports, importView, count]
  rw [mapM_ok_of_mem (g := fun i => [image.imports.getD i default]) fun i mem => by
      simpa [importView, List.getD_eq_getElem?_getD, List.mem_range.mp mem] using
        descriptor_read fits (List.mem_range.mp mem)]
  conv =>
    rhs
    rw [← map_range_getD image.imports]
  simp only [pure, Except.pure, bind, Except.bind]
  rw [List.map_eq_flatMap (l := List.range image.imports.length) (f := fun k =>
      image.imports.getD k default)]
  rfl

/-! ## A successful load -/

/-- What follows the section table in an image's executable. -/
abbrev afterTable (image : Image) : List UInt8 :=
  zeros
      (pageSize - sectionTable - ((sectionHeaders image).map SectionHeader.bytes).flatten.length) ++
    (segmentBodies pageSize (placedImage image) ++
      (zeros
          (importOffset image - (pageSize + (segmentBodies pageSize (placedImage image)).length)) ++
        importFile image))

/-- An executable is its headers, its section table and what follows them. -/
theorem executable_split (image : Image) :
    executableBytes image =
      (header image).bytes ++
        (((sectionHeaders image).map SectionHeader.bytes).flatten ++ afterTable image) := by
  simp [executableBytes, headerPage]

/-- Loading the file the writer gives for an image that `imageFits` accepts gives the state
`Loaded.ofImage`. The proof reads every header and table `load` looks at back from the file. -/
public theorem load_executableBytes {config : LoadConfig} {image : Image}
    (fits : imageFits image = true) :
    ∀ loaded,
      load config (executableBytes image) = .ok loaded → loaded = Loaded.ofImage config image := by
  intro loaded loads
  obtain ⟨code, data, fit⟩ := imageFits_fits fits
  obtain ⟨rest, segments⟩ := fit.first
  have reads : HeaderReads (executableBytes image) (header image) := by
    rw [executable_split image]
    exact
      header_reads fit.header
        (((sectionHeaders image).map SectionHeader.bytes).flatten ++ afterTable image)
  have table :=
    readSectionHeaders (headers := sectionHeaders image)
      (fun entry mem => sectionFits_fits (fit.sections entry mem)) (header image).bytes
      (afterTable image)
  rw [← executable_split, Header.bytes_length,
    show (sectionHeaders image).length = image.segments.length + 1 by
      simp [sectionHeaders, placedImage, placeSegments_length]] at table
  obtain ⟨mapped, found⟩ := sections_split fit
  have firstSlot : (image.imports.headD default).slot = data.vaddr :=
    match h : image.imports with
    | [] => absurd h fit.some
    | _ :: _ => by simpa [h] using (fit.imports 0 (by simp [h])).2.1
  have imports :
    ImportView.imports
        (ImportView.mk ((executableBytes image).drop (importOffset image)) (importRva image)
          code.vaddr data.vaddr) =
      .ok image.imports := by
    rw [import_drop fit.table]
    exact imports_read fit
  simp only [sectionTable] at table
  unfold load at loads
  simp only [reads.pe, reads.sections, reads.optional, reads.entry, reads.codeBase, reads.importRva,
    reads.iat, header, firstSlot,
    show (image.segments.headD default).vaddr = code.vaddr by simp [segments], table, mapped, found,
    mappings_image fit, importHeader, imports, guard_eq_ok] at loads
  have loads := loads.2.2.2.2.2.2.2.2.2
  split at loads <;>
    try
      simp [bind_eq_ok, throw_eq_ok] at loads
      done
  simp only [bind_eq_ok, guard_eq_ok, pure, Except.pure, Except.ok.injEq] at loads
  obtain ⟨⟨⟩, checked, afterStack⟩ := loads
  obtain ⟨_, imps, restOk⟩ := afterStack
  obtain ⟨rfl, rfl⟩ := restOk
  simp [Loaded.ofImage, fit.pie, List.isEmpty_eq_false_iff.mpr fit.some]

/-- The base alignment, standard handles, section checks, stack placement, disjointness, and
mappings established by a successful `Pe.load`. This is proof-only evidence. -/
private structure LoadParts (config : LoadConfig) (file : List UInt8) (loaded : Loaded) : Prop where
  /-- the load bias is 64 KiB aligned -/
  biasAligned : config.loadBias % 0x10000 = 0
  /-- the configuration provides three distinct standard stream handles -/
  stdHandlesOk : config.stdHandles.length = 3 ∧ config.stdHandles.Nodup
  /-- every mapped section header passes `sectionProblem` -/
  sectionsOk :
    let pe : Nat := readLe file 0x3C 4
    let mapped :=
      ((List.range (readLe file (pe + 6) 2)).map fun k =>
            readSectionHeader file
              (pe + 24 + readLe file (pe + 20) 2 + sectionHeaderSize * k)).filter
        (·.virtualAddress ≠ readLe file (pe + 24 + 120) 4)
    ∀ header ∈ mapped, sectionProblem file config.loadBias header = none
  /-- the stack is placed with residue 8 -/
  stackPlaced : StackPlaced 8 config loaded
  /-- the mapped regions are pairwise disjoint -/
  disjoint : disjointRegions (loaded.mappings.map Mapping.region) = true
  /-- the mappings are the mapped sections followed by the stack -/
  mappingsEq :
    let pe : Nat := readLe file 0x3C 4
    let mapped :=
      ((List.range (readLe file (pe + 6) 2)).map fun k =>
            readSectionHeader file
              (pe + 24 + readLe file (pe + 20) 2 + sectionHeaderSize * k)).filter
        (·.virtualAddress ≠ readLe file (pe + 24 + 120) 4)
    loaded.mappings = mapped.map (sectionMapping file config.loadBias) ++ [stackMapping config]
  /-- the loaded state carries the configuration's standard handles -/
  stdHandlesEq : loaded.stdHandles = config.stdHandles

/-- A successful `load config file = .ok loaded` establishes base alignment, distinct stream
handles, section checks, stack placement, disjointness, and the expected mappings. -/
private theorem load_parts {config : LoadConfig} {file : List UInt8} {loaded : Loaded}
    (loads : load config file = .ok loaded) : LoadParts config file loaded := by
  unfold load at loads
  simp only [guard_eq_ok] at loads
  have aligned := loads.2.2.2.2.2.2.2.1
  have handles := loads.2.2.2.2.2.2.2.2.1
  have loads := loads.2.2.2.2.2.2.2.2.2
  split at loads <;>
    try
      simp [bind_eq_ok, throw_eq_ok] at loads
      done
  rename_i noProblem
  simp only [bind_eq_ok, guard_eq_ok] at loads
  obtain ⟨⟨⟩, checked, restOk⟩ := loads
  obtain ⟨disjoint, loads⟩ := restOk
  split at loads <;>
    try
      simp [throw_eq_ok] at loads
      done
  simp only [bind_eq_ok, pure, Except.pure, Except.ok.injEq] at loads
  obtain ⟨imports, -, rfl⟩ := loads
  simp only [not_or, Bool.not_eq_true', decide_eq_false_iff_not, Decidable.not_not] at handles
  refine
    { biasAligned := by omega
      stdHandlesOk := handles
      sectionsOk := fun header mem => by
        cases filtered : _root_.List.filterMap (sectionProblem file config.loadBias) _ with
        | nil => exact List.filterMap_eq_nil_iff.mp filtered header mem
        | cons first _ =>
          exact
            absurd
              (by
                rw [filtered]
                rfl)
              (noProblem first)
      stackPlaced := stackPlaced_ofSegments checked _ 0
      disjoint := by simpa using disjoint
      mappingsEq := by simp [Loaded.ofSegments]
      stdHandlesEq := by simp [Loaded.ofSegments] }

/-- Every state the PE loader gives places the stack: it checks the stack and gives the state of
its sections, with only the bytes of the imports' words and the imports changed. -/
public theorem load_stackPlaced {config : LoadConfig} {file : List UInt8} {loaded : Loaded}
    (loads : load config file = .ok loaded) : StackPlaced 8 config loaded :=
  (load_parts loads).stackPlaced

/-- At any address outside every `bias + imp.slot .. bias + imp.slot + 8` interval, `slotBytes`
returns the original byte. -/
theorem slotBytes_outside {config : LoadConfig} {bias : Nat} {imports : List ImageImport}
    {bytes : Nat → UInt8} {addr : Nat}
    (outside : ∀ imp ∈ imports, addr < bias + imp.slot ∨ bias + imp.slot + 8 ≤ addr) :
    slotBytes config bias imports bytes addr = bytes addr := by
  have notIn : (imports.any fun imp => inSlot bias imp addr) = false := by
    simp only [List.any_eq_false, inSlot, Bool.and_eq_true, decide_eq_true_eq, not_and]
    intro imp mem
    have := outside imp mem
    omega
  simp [slotBytes, notIn]

/-- The PE loader refuses a base that is not a multiple of 64 KiB, so every successful load has
a load bias divisible by `0x10000` and therefore by `pageSize`. -/
public theorem load_bias_aligned {config : LoadConfig} {file : List UInt8} {loaded : Loaded}
    (loads : load config file = .ok loaded) :
    config.loadBias % 0x10000 = 0 ∧ pageSize ∣ config.loadBias :=
  let mod64k := (load_parts loads).biasAligned
  ⟨mod64k, Nat.dvd_trans (by decide : pageSize ∣ 0x10000) (Nat.dvd_of_mod_eq_zero mod64k)⟩

/-- Every state the PE loader produces holds three distinct standard stream handles. -/
public theorem load_stdHandles {config : LoadConfig} {file : List UInt8} {loaded : Loaded}
    (loads : load config file = .ok loaded) :
    loaded.stdHandles.length = 3 ∧ loaded.stdHandles.Nodup := by
  have parts := load_parts loads
  rw [parts.stdHandlesEq]
  exact parts.stdHandlesOk

/-- **What the loader of Windows checks of the mappings it gives**: no two overlap, and each covers
its file bytes and ends at or below `2^47`. The proof reads `disjointRegions`, `sectionProblem` on
each mapped section, and `stackPlaced_ofSegments` for the stack from `load_parts`. -/
public theorem load_mappings {config : LoadConfig} {file : List UInt8} {loaded : Loaded}
    (loads : load config file = .ok loaded) :
    disjointRegions (loaded.mappings.map Mapping.region) = true ∧
      ∀ mapping ∈ loaded.mappings,
        mapping.bytes.length ≤ mapping.region.size ∧
          mapping.region.base + mapping.region.size ≤ 2 ^ 47 := by
  have parts := load_parts loads
  refine ⟨parts.disjoint, fun mapping member => ?_⟩
  rw [parts.mappingsEq, List.mem_append, List.mem_map, List.mem_singleton] at member
  rcases member with ⟨header, headerMem, rfl⟩ | rfl
  · have noProb := parts.sectionsOk header headerMem
    dsimp only [sectionProblem] at noProb
    repeat'
      split at noProb
      · cases noProb
    simp only [sectionMapping, List.length_take, List.length_drop]
    omega
  · have stack := parts.stackPlaced
    have := stack.2.1
    have := stack.2.2.1.2
    simp only [stackMapping, List.length_nil]
    omega

end Millipede.Pe

namespace Millipede

/-- The PE format proves what an object format must, whatever the runtime's objects: reading back
an object's COFF file gives it in the writer's form by `readRelocatable_relocatableBytes`, the
loader starts a linked image's executable in its state by `load_executableBytes`, since the link
checks that the image fits, and the loader places the stack by `load_stackPlaced`. -/
theorem ObjectFormat.pe_verified (prelude : List Obj.Object) : (ObjectFormat.pe prelude).Verified
    where
  readWrite _ wellFormed := by
    simp only [ObjectFormat.pe]
    exact Coff.readRelocatable_relocatableBytes wellFormed
  loadLinked objects opts image links config loaded loads := by
    simp only [ObjectFormat.pe, Bytes.bind_eq_ok] at links
    obtain ⟨linked, -, links⟩ := links
    by_cases fits : Pe.imageFits linked = true
    · simp only [fits, Bool.not_true, Bool.false_eq_true, ite_false, pure, Except.pure,
        Except.ok.injEq] at links
      subst links
      simp only [ObjectFormat.pe] at loads
      exact Pe.load_executableBytes fits loaded loads
    · simp [fits, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at links
  loadStack _ _ _ loads := by
    simp only [ObjectFormat.pe] at loads
    exact Pe.load_stackPlaced loads

end Millipede

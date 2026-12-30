module

public import Millipede.Object.ElfLoad
import Millipede.Object.WireProofs

/-!
# Proofs about the ELF loader

The headlines are `nonAllocAppend_load_eq` and `load_executableBytes`: when the loader model loads
an ELF executable for an image whose numbers fit the file's fields, even with trailing
non-`SHF_ALLOC` sections and updated section-table header fields appended, the state it gives is
`Loaded.ofImage`.

Theorem map:
- `FileHeader.wire`, `FileHeader.bytes_length`, and `FileHeader.reads_back` prove ELF file header
  size and field readback via `Wire.Record`.
- `loadHeaderWire`, `readProgramHeader_load`, `readProgramHeader_stack`, and
  `programHeaders_withTail` read back program headers past any trailing non-`SHF_ALLOC` bytes.
- `load_checks` unpacks `Elf.load` into `LoadChecks`, feeding `nonAllocAppend_load_eq`,
  `load_executableBytes`, `load_stackPlaced`, `load_bias_aligned`, and `load_mappings`.
- `Loader.regions_eq` and `Loader.placeBytes_at` prove disjoint-region uniqueness and byte lookup.
-/

namespace Millipede.Elf

open Millipede.Obj Millipede.Bytes Millipede.Loader Millipede.Wire

/-! ## File header wire layout -/

private theorem ident_length (w : WordWidth) : (ident w).length = 16 := by cases w <;> decide

private def FileHeader.wire (header : FileHeader) (w : WordWidth) : Record :=
  let wb := wordBytes w
  [.raw (ident w), .le 2 header.fileType, .le 2 header.machine.number, .le 4 1, .le wb header.entry,
    .le wb header.phoff, .le wb header.shoff, .le 4 0, .le 2 (fileHeaderSize w),
    .le 2 (if header.phnum = 0 then 0 else programHeaderSize w), .le 2 header.phnum,
    .le 2 (if header.shnum = 0 then 0 else sectionHeaderSize w), .le 2 header.shnum,
    .le 2 header.shstrndx]

private theorem FileHeader.bytes_eq_wire (header : FileHeader) (w : WordWidth) :
    header.bytes w = Record.bytes (header.wire w) := by
  simp [FileHeader.bytes, FileHeader.wire, Record.bytes, Field.bytes]

/-- A file header for `w` takes `fileHeaderSize w` bytes. -/
public theorem _root_.Millipede.Elf.FileHeader.bytes_length (header : FileHeader) (w : WordWidth) :
    (header.bytes w).length = fileHeaderSize w := by
  rw [header.bytes_eq_wire w, Record.bytes_length]
  cases w <;> simp [FileHeader.wire, ident_length, wordBytes, fileHeaderSize]

/-- Bounds ensuring every field of an ELF file header fits its wire width for `w`. This is
proof-only evidence. -/
public structure _root_.Millipede.Elf.FileHeader.Fits (w : WordWidth) (header : FileHeader) :
    Prop where
  /-- `e_type` fits in 16 bits -/
  fileType : header.fileType < 2 ^ 16
  /-- `e_entry` fits in `wordBytes w` bytes -/
  entry : header.entry < 256 ^ wordBytes w
  /-- `e_phoff` fits in `wordBytes w` bytes -/
  phoff : header.phoff < 256 ^ wordBytes w
  /-- `e_shoff` fits in `wordBytes w` bytes -/
  shoff : header.shoff < 256 ^ wordBytes w
  /-- `e_phnum` fits in 16 bits -/
  phnum : header.phnum < 2 ^ 16
  /-- `e_shnum` fits in 16 bits -/
  shnum : header.shnum < 2 ^ 16
  /-- `e_shstrndx` fits in 16 bits -/
  shstrndx : header.shstrndx < 2 ^ 16

/-- Fields read back from an encoded ELF file header in `file`. This is proof-only evidence. -/
public structure _root_.Millipede.Elf.FileHeader.Reads (w : WordWidth) (header : FileHeader)
    (file : List UInt8) : Prop where
  /-- the 8-byte identification prefix matches `ident w` -/
  magic : file.take 8 = (ident w).take 8
  /-- `e_type` reads back `header.fileType` -/
  fileType : readLe file 16 2 = header.fileType
  /-- `e_machine` reads back `header.machine.number` -/
  machine : readLe file 18 2 = header.machine.number
  /-- `e_entry` reads back `header.entry` -/
  entry : readLe file 24 (wordBytes w) = header.entry
  /-- `e_phoff` reads back `header.phoff` -/
  phoff : readLe file (phoffOffset w) (wordBytes w) = header.phoff
  /-- `e_shoff` reads back `header.shoff` -/
  shoff : readLe file (shoffOffset w) (wordBytes w) = header.shoff
  /-- `e_phnum` reads back `header.phnum` -/
  phnum : readLe file (phnumOffset w) 2 = header.phnum
  /-- `e_shnum` reads back `header.shnum` -/
  shnum : readLe file (shnumOffset w) 2 = header.shnum
  /-- `e_shstrndx` reads back `header.shstrndx` -/
  shstrndx : readLe file (shstrndxOffset w) 2 = header.shstrndx

/-- Every field of a fitting ELF file header reads back, whatever bytes follow it. -/
public theorem _root_.Millipede.Elf.FileHeader.reads_back {w : WordWidth} {header : FileHeader}
    (fits : header.Fits w) (rest : List UInt8) : header.Reads w (header.bytes w ++ rest) := by
  cases fits
  rw [header.bytes_eq_wire w]
  have hId := ident_length w
  have atOff :
    ∀ {idx off wb v},
      (header.wire w)[idx]? = some (.le wb v) →
        off = Record.offset (header.wire w) idx →
        v < 256 ^ wb → readLe (Record.bytes (header.wire w) ++ rest) off wb = v :=
    fun a o hv => Record.readLe_at_eq a o hv
  refine
    { magic := Record.take_head_prefix rfl (by omega)
      fileType := atOff (idx := 1) rfl (by simp [FileHeader.wire, hId]) (by omega)
      machine :=
        atOff (idx := 2) rfl (by simp [FileHeader.wire, hId]) (by cases header.machine <;> decide)
      entry := atOff (idx := 4) rfl (by simp [FileHeader.wire, hId]) ‹_›
      phoff :=
        atOff (idx := 5) rfl (by cases w <;> simp [FileHeader.wire, hId, phoffOffset, wordBytes])
          ‹_›
      shoff :=
        atOff (idx := 6) rfl (by cases w <;> simp [FileHeader.wire, hId, shoffOffset, wordBytes])
          ‹_›
      phnum :=
        atOff (idx := 10) rfl (by cases w <;> simp [FileHeader.wire, hId, phnumOffset, wordBytes])
          (by omega)
      shnum :=
        atOff (idx := 12) rfl (by cases w <;> simp [FileHeader.wire, hId, shnumOffset, wordBytes])
          (by omega)
      shstrndx :=
        atOff (idx := 13) rfl
          (by cases w <;> simp [FileHeader.wire, hId, shstrndxOffset, wordBytes]) (by omega) }

/-! ## Program headers -/

private def placedHeader (placed : PlacedSegment) : ProgramHeader :=
  { type := ptLoad, flags := segmentFlags placed.segment.kind, offset := placed.offset,
    vaddr := placed.segment.vaddr, fileSize := placed.segment.bytes.length,
    memSize := placed.segment.memSize }

private def stackHeader : ProgramHeader :=
  { type := ptGnuStack, flags := 6, offset := 0, vaddr := 0, fileSize := 0, memSize := 0 }

private theorem wordBound_eq (m : Machine) : wordBound m = 256 ^ wordBytes m.width := by
  cases m <;> decide

/-- Bounds ensuring a placed segment's program header fits `wordBytes w` bytes. This is proof-only
evidence. -/
private structure HeaderFits (w : WordWidth) (placed : PlacedSegment) : Prop where
  /-- the segment's offset in the file -/
  offset : placed.offset < 256 ^ wordBytes w
  /-- the segment's address -/
  vaddr : placed.segment.vaddr < 256 ^ wordBytes w
  /-- the number of the segment's bytes in the file -/
  fileSize : placed.segment.bytes.length < 256 ^ wordBytes w
  /-- the segment's size in memory -/
  memSize : placed.segment.memSize < 256 ^ wordBytes w

private def loadHeaderWire (w : WordWidth) (placed : PlacedSegment) : Record :=
  let seg := placed.segment
  match w with
  | .w32 =>
    [.le 4 ptLoad, .le 4 placed.offset, .le 4 seg.vaddr, .le 4 seg.vaddr, .le 4 seg.bytes.length,
      .le 4 seg.memSize, .le 4 (segmentFlags seg.kind), .le 4 pageSize]
  | .w64 =>
    [.le 4 ptLoad, .le 4 (segmentFlags seg.kind), .le 8 placed.offset, .le 8 seg.vaddr,
      .le 8 seg.vaddr, .le 8 seg.bytes.length, .le 8 seg.memSize, .le 8 pageSize]

private theorem loadHeaderBytes_eq_wire (w : WordWidth) (placed : PlacedSegment) :
    loadHeaderBytes w placed = Record.bytes (loadHeaderWire w placed) := by
  cases w <;> simp [loadHeaderBytes, loadHeaderWire, Record.bytes, Field.bytes]

private theorem loadHeaderBytes_length (w : WordWidth) (placed : PlacedSegment) :
    (loadHeaderBytes w placed).length = programHeaderSize w := by
  rw [loadHeaderBytes_eq_wire, Record.bytes_length]
  cases w <;> rfl

private theorem readProgramHeader_load (w : WordWidth) (placed : PlacedSegment)
    (fits : HeaderFits w placed) (rest : List UInt8) :
    readProgramHeader w (loadHeaderBytes w placed ++ rest) 0 = placedHeader placed := by
  cases fits
  have hFlags : segmentFlags placed.segment.kind < 256 ^ 4 := by
    cases placed.segment.kind <;> decide
  rw [loadHeaderBytes_eq_wire]
  cases w <;>
    simp only [wordBytes, Nat.reducePow, readProgramHeader, placedHeader, Nat.zero_add,
      ProgramHeader.mk.injEq] at *
  · exact
      ⟨Record.readLe_at_eq (index := 0) rfl rfl (by decide),
        Record.readLe_at_eq (index := 6) rfl rfl hFlags,
        Record.readLe_at_eq (index := 1) rfl rfl ‹_›, Record.readLe_at_eq (index := 2) rfl rfl ‹_›,
        Record.readLe_at_eq (index := 4) rfl rfl ‹_›, Record.readLe_at_eq (index := 5) rfl rfl ‹_›⟩
  · exact
      ⟨Record.readLe_at_eq (index := 0) rfl rfl (by decide),
        Record.readLe_at_eq (index := 1) rfl rfl hFlags,
        Record.readLe_at_eq (index := 2) rfl rfl ‹_›, Record.readLe_at_eq (index := 3) rfl rfl ‹_›,
        Record.readLe_at_eq (index := 5) rfl rfl ‹_›, Record.readLe_at_eq (index := 6) rfl rfl ‹_›⟩

private theorem readProgramHeader_stack (w : WordWidth) (rest : List UInt8) :
    readProgramHeader w (stackHeaderBytes w ++ rest) 0 = stackHeader := by
  cases w <;>
    simp [readProgramHeader, readLe_eq, stackHeaderBytes, drop_le_append, take_le_append,
      leValue_le, stackHeader, ptGnuStack, zeros, Core.Layout.bytesToNat]

private theorem readProgramHeader_drop (w : WordWidth) (file : List UInt8) (offset : Nat) :
    readProgramHeader w file offset = readProgramHeader w (file.drop offset) 0 := by
  cases w <;> simp [readProgramHeader, readLe_eq, List.drop_drop]

/-! ## Segments and trailing non-`SHF_ALLOC` data -/

/-- The program headers and segment bodies of an ELF executable, following the file header. -/
@[expose]
public def executableBody (w : WordWidth) (image : Image) : List UInt8 :=
  ((placedSegments w image).map (loadHeaderBytes w)).flatten ++ stackHeaderBytes w ++
    segmentBodies (segmentsStart w image) (placedSegments w image)

/-- Trailing non-`SHF_ALLOC` section-table header fields and bytes appended after an ELF
executable's `PT_LOAD` segments. This is data. -/
public structure NonAllocTail where
  /-- section header table offset written into `e_shoff` -/
  shoff : Nat
  /-- section header count written into `e_shnum` -/
  shnum : Nat
  /-- section-names string table index written into `e_shstrndx` -/
  shstrndx : Nat
  /-- trailing bytes appended after the `PT_LOAD` segments -/
  trailer : List UInt8

private def NonAllocTail.header (tail : NonAllocTail) (w : WordWidth) (image : Image) :
    FileHeader :=
  { executableHeader w image with
    shoff := tail.shoff, shnum := tail.shnum, shstrndx := tail.shstrndx }

private def NonAllocTail.bytes (tail : NonAllocTail) (image : Image) : List UInt8 :=
  (tail.header image.machine.width image).bytes image.machine.width ++
    executableBody image.machine.width image ++
    tail.trailer

private def headerAndPhdrs (tail : NonAllocTail) (w : WordWidth) (image : Image) : List UInt8 :=
  (tail.header w image).bytes w ++ ((placedSegments w image).map (loadHeaderBytes w)).flatten ++
    stackHeaderBytes w

private theorem headerAndPhdrs_length (tail : NonAllocTail) (w : WordWidth) (image : Image) :
    (headerAndPhdrs tail w image).length = segmentsStart w image := by
  cases w <;>
    ( simp [headerAndPhdrs, FileHeader.bytes_length, stackHeaderBytes, length_le, zeros,
        length_flatten_records _ (loadHeaderBytes_length _), placedSegments, segmentsStart,
        placeSegments_length, fileHeaderSize, programHeaderSize]
      omega)

private theorem NonAllocTail.bytes_segment (tail : NonAllocTail) {image : Image}
    {placed : PlacedSegment} (mem : placed ∈ placedSegments image.machine.width image) :
    ∃ before rest : List UInt8,
      tail.bytes image = before ++ placed.segment.bytes ++ rest ∧
        before.length = placed.offset := by
  have hLen := headerAndPhdrs_length tail image.machine.width image
  obtain ⟨before, rest, hSplit⟩ :=
    segmentBodies_at_offset (page := pageSize) (pfx :=
      headerAndPhdrs tail image.machine.width image) (trailer := tail.trailer) (by decide)
      (by rwa [hLen])
  rw [hLen] at hSplit
  exact
    ⟨before, rest, by
      rw [← hSplit.1]
      simp [NonAllocTail.bytes, headerAndPhdrs, executableBody, placedSegments, List.append_assoc],
      hSplit.2⟩

private theorem segmentBodies_length_le_sum {page : Nat} (positive : 0 < page) (pos : Nat)
    (segments : List Segment) :
    (segmentBodies pos (placeSegments page pos segments)).length ≤
      (segments.map fun segment => segment.bytes.length + page).sum := by
  induction segments generalizing pos with
  | nil => simp [placeSegments, segmentBodies]
  | cons segment rest ih =>
    have := congruentOffset_le positive pos segment.vaddr
    have := ih (congruentOffset page pos segment.vaddr + segment.bytes.length)
    simp [placeSegments, segmentBodies, zeros]
    omega

/-- The numbers of an image fit the fields of the ELF executable written for it. This is
proof-only evidence. -/
public structure ImageFits (image : Image) : Prop where
  /-- the image imports nothing, which a static ELF executable cannot -/
  imports : image.imports = []
  /-- the entry address fits in a word -/
  entry : image.entry < wordBound image.machine
  /-- the program headers, one per segment and one for the stack, number fewer than `2^16` -/
  count : image.segments.length + 1 < 2 ^ 16
  /-- each segment's address and memory size fit in a word -/
  segments :
    ∀ segment ∈ image.segments,
      segment.vaddr < wordBound image.machine ∧ segment.memSize < wordBound image.machine
  /-- the segment sizes keep every file offset and file size within range -/
  bytes :
    match image.machine.width with
    | .w32 =>
      (image.segments.map fun segment => segment.bytes.length + pageSize).sum +
          fileHeaderSize .w32 +
          (image.segments.length + 1) * programHeaderSize .w32 <
        2 ^ 32
    | .w64 => ∀ segment ∈ image.segments, segment.bytes.length < 2 ^ 47

/-- The file the writer gives for an image that fits is shorter than `2^32` (32-bit) or `2^64`
(64-bit) bytes. -/
public theorem ImageFits.file {image : Image} (fits : ImageFits image) :
    (executableBytes image).length < wordBound image.machine := by
  have hBytes := fits.bytes
  have hExec :
    executableBytes image =
      headerAndPhdrs ⟨0, 0, 0, []⟩ image.machine.width image ++
        segmentBodies (segmentsStart image.machine.width image)
          (placedSegments image.machine.width image) := by
    simp [executableBytes, headerAndPhdrs, NonAllocTail.header, executableHeader, List.append_assoc]
  rw [hExec, List.length_append, headerAndPhdrs_length]
  cases h : image.machine.width
  · have :=
      segmentBodies_length_le_sum (by decide : 0 < pageSize) (segmentsStart .w32 image)
        image.segments
    simp only [h, wordBound, placedSegments, segmentsStart] at hBytes this ⊢
    omega
  · simp only [h] at hBytes
    have hSegs :=
      segmentBodies_length_le (by decide : 0 < pageSize) (segmentsStart .w64 image) image.segments
        fun seg mem => Nat.le_of_lt (hBytes seg mem)
    have hMul := Nat.mul_le_mul_right (2 ^ 47 + pageSize) (Nat.le_of_lt fits.count)
    simp only [wordBound, h, placedSegments, segmentsStart, fileHeaderSize, programHeaderSize,
      pageSize] at hSegs hMul ⊢
    omega

private theorem programHeaders_withTail {image : Image} (fits : ImageFits image)
    (tail : NonAllocTail) :
    (List.range (image.segments.length + 1)).map
        (fun i =>
          readProgramHeader image.machine.width (tail.bytes image)
            (fileHeaderSize image.machine.width + i * programHeaderSize image.machine.width)) =
      (placedSegments image.machine.width image).map placedHeader ++ [stackHeader] := by
  let w := image.machine.width
  change
    (List.range (image.segments.length + 1)).map
        (fun i =>
          readProgramHeader w (tail.bytes image) (fileHeaderSize w + i * programHeaderSize w)) =
      (placedSegments w image).map placedHeader ++ [stackHeader]
  have count : (placedSegments w image).length = image.segments.length := placeSegments_length _ _ _
  apply List.ext_getElem (by simp [count])
  intro i inRange _
  simp only [List.length_map, List.length_range] at inRange
  simp only [List.getElem_map, List.getElem_range]
  rw [readProgramHeader_drop, NonAllocTail.bytes, List.append_assoc, ←
    FileHeader.bytes_length (tail.header w image) w, List.drop_length_add_append]
  simp only [executableBody, List.append_assoc]
  by_cases last : i = image.segments.length
  · subst last
    rw [List.drop_left' (by rw [length_flatten_records _ (loadHeaderBytes_length w), count]),
      readProgramHeader_stack, List.getElem_append_right (by simp [count])]
    simp [count]
  · have before : i < (placedSegments w image).length := by omega
    rw [drop_flatten_records (loadHeaderBytes_length w) before,
      List.getElem_append_left (by simpa using before)]
    simp only [List.getElem_map]
    obtain ⟨_, _, hSplit⟩ := NonAllocTail.bytes_segment ⟨0, 0, 0, []⟩ (List.getElem_mem before)
    have short := fits.file
    have hPlain : (⟨0, 0, 0, []⟩ : NonAllocTail).bytes image = executableBytes image := by
      simp [NonAllocTail.bytes, NonAllocTail.header, executableBytes, executableBody,
        executableHeader, List.append_assoc]
    rw [← hPlain, hSplit.1] at short
    have seg := fits.segments _ (placed_segment_mem (List.getElem_mem before))
    rw [wordBound_eq] at short seg
    exact readProgramHeader_load _ _ ⟨by grind, seg.1, by grind, seg.2⟩ _

private theorem segmentMappings_withTail (image : Image) (tail : NonAllocTail) (bias : Nat) :
    ((placedSegments image.machine.width image).map placedHeader).map
        (segmentMapping (tail.bytes image) bias) =
      image.segments.map (imageMapping bias) := by
  rw [List.map_map]
  refine placed_segments_map_eq fun placed mem => ?_
  obtain ⟨_, _, hSplit⟩ := tail.bytes_segment mem
  cases kind : placed.segment.kind <;>
    simp [segmentMapping, imageMapping, placedHeader, hSplit.1, ← hSplit.2, segmentFlags, kind]

/-! ## A successful load -/

private abbrev elfBias (config : LoadConfig) (file : List UInt8) : Nat :=
  if readLe file 16 2 = 3 then config.loadBias else 0

private abbrev elfHeaders (w : WordWidth) (file : List UInt8) : List ProgramHeader :=
  (List.range (readLe file (phnumOffset w) 2)).map fun i =>
    readProgramHeader w file (readLe file (phoffOffset w) (wordBytes w) + i * programHeaderSize w)

/-- The bias alignment, program-header bounds, stack check, region disjointness, and resulting
`Loaded` state established by a successful `Elf.load`. This is proof-only evidence. -/
private structure LoadChecks (machine : Machine) (config : LoadConfig) (file : List UInt8)
    (loaded : Loaded) : Prop where
  /-- a PIE file has a page-aligned load bias -/
  biasAligned : ¬elfBias config file % pageSize ≠ 0
  /-- every loadable program header satisfies the loader's bounds checks -/
  headersOk :
    ∀ header ∈ (elfHeaders machine.width file).filter fun h => h.type = ptLoad,
      header.fileSize ≤ header.memSize ∧
        header.offset + header.fileSize ≤ file.length ∧
        elfBias config file + header.vaddr + header.memSize ≤ addrMax machine.width
  /-- the stack check succeeded -/
  stackChecked : checkStack 0 config (addrMax machine.width) = .ok ()
  /-- all mapped regions are pairwise disjoint -/
  disjoint : disjointRegions (loaded.mappings.map Mapping.region) = true
  /-- the loaded state equals `Loaded.ofSegments` on the mapped loadable headers -/
  loadedEq :
    loaded =
      Loaded.ofSegments config
        (((elfHeaders machine.width file).filter fun header => header.type = ptLoad).map
          (segmentMapping file (elfBias config file)))
        (elfBias config file + readLe file 24 (wordBytes machine.width))

private theorem load_checks {machine : Machine} {config : LoadConfig} {file : List UInt8}
    {loaded : Loaded} (loads : load machine config file = .ok loaded) :
    LoadChecks machine config file loaded := by
  unfold load checkElfIdent at loads
  simp only [ite_eq_ok, bind_eq_ok, throw_eq_ok, false_and, exists_false, and_false,
    false_or] at loads
  obtain ⟨_, _, r1⟩ := loads
  obtain ⟨_, _, r2⟩ := r1
  obtain ⟨_, hBias, r3⟩ := r2
  obtain ⟨_, loop, r4⟩ := r3
  obtain ⟨_, _, checked⟩ := r4
  obtain ⟨checked, disjoint, final⟩ := checked
  simp only [pure, Except.pure, Except.ok.injEq] at final
  have each :=
    forIn_each_ok
      (fun _ _ ok => by
        simp only [ite_eq_ok, bind_eq_ok, throw_eq_ok, false_and, exists_false, and_false, false_or,
          pure, Except.pure, Except.ok.injEq] at ok
        exact ok.2.2.2.symm)
      loop
  refine
    ⟨hBias, fun header headerMem => ?_, checked, by
      rw [← final]
      simpa using disjoint, final.symm⟩
  obtain ⟨_, ok⟩ := each header headerMem
  simp only [ite_eq_ok, bind_eq_ok, throw_eq_ok, false_and, exists_false, and_false, false_or, pure,
    Except.pure, Except.ok.injEq] at ok
  dsimp only [elfBias]
  omega

/-- Every state the ELF loader gives places the stack. -/
public theorem load_stackPlaced {machine : Machine} {config : LoadConfig} {file : List UInt8}
    {loaded : Loaded} (loads : load machine config file = .ok loaded) :
    StackPlaced 0 config loaded (addrMax machine.width) := by
  have checks := load_checks loads
  rw [checks.loadedEq]
  exact stackPlaced_ofSegments checks.stackChecked _ _

/-- Appending trailing non-`SHF_ALLOC` section bytes and updating only `e_shoff`, `e_shnum`, and
`e_shstrndx` in the ELF file header leaves `Elf.load` unchanged: loading the extended executable
produces `Loaded.ofImage config image`. -/
public theorem nonAllocAppend_load_eq {config : LoadConfig} {image : Image} {loaded : Loaded}
    (fits : ImageFits image) (tail : NonAllocTail)
    (loads :
      load image.machine config
          (({ executableHeader image.machine.width image with
                  shoff := tail.shoff, shnum := tail.shnum, shstrndx := tail.shstrndx }).bytes
              image.machine.width ++
            executableBody image.machine.width image ++
            tail.trailer) =
        .ok loaded) :
    loaded = Loaded.ofImage config image := by
  have hLoads : load image.machine config (tail.bytes image) = .ok loaded := loads
  have hEntry : image.entry < 256 ^ wordBytes image.machine.width := by
    rw [← wordBound_eq]
    exact fits.entry
  have hCount := fits.count
  have atOff :
    ∀ {idx off wb v},
      ((tail.header image.machine.width image).wire image.machine.width)[idx]? = some (.le wb v) →
        off = Record.offset ((tail.header image.machine.width image).wire image.machine.width) idx →
        v < 256 ^ wb → readLe (tail.bytes image) off wb = v := by
    intro idx off wb v hAt hOff hV
    rw [show
        tail.bytes image =
          Record.bytes ((tail.header image.machine.width image).wire image.machine.width) ++
            (executableBody image.machine.width image ++ tail.trailer)
        by simp [NonAllocTail.bytes, FileHeader.bytes_eq_wire, List.append_assoc]]
    exact Record.readLe_at_eq hAt hOff hV
  have hFt : readLe (tail.bytes image) 16 2 = if image.positionIndependent then 3 else 2 :=
    atOff (idx := 1) rfl (by simp [FileHeader.wire, ident_length]) (by split <;> decide)
  have hPhoff :
    readLe (tail.bytes image) (phoffOffset image.machine.width) (wordBytes image.machine.width) =
      fileHeaderSize image.machine.width :=
    atOff (idx := 5) rfl
      (by
        cases image.machine.width <;> simp [FileHeader.wire, ident_length, phoffOffset, wordBytes])
      (by cases image.machine.width <;> simp [fileHeaderSize, wordBytes])
  have hPhnum :
    readLe (tail.bytes image) (phnumOffset image.machine.width) 2 = image.segments.length + 1 :=
    atOff (idx := 10) rfl
      (by
        cases image.machine.width <;> simp [FileHeader.wire, ident_length, phnumOffset, wordBytes])
      (by omega)
  have hEnt : readLe (tail.bytes image) 24 (wordBytes image.machine.width) = image.entry :=
    atOff (idx := 4) rfl (by simp [FileHeader.wire, ident_length]) hEntry
  have hLoadsOnly :
    ((placedSegments image.machine.width image).map placedHeader ++ [stackHeader]).filter
        (fun header => header.type = ptLoad) =
      (placedSegments image.machine.width image).map placedHeader := by
    simp [List.filter_append, stackHeader, ptLoad, ptGnuStack, placedHeader]
  have shape := (load_checks hLoads).loadedEq
  simp only [elfBias, elfHeaders, hFt, hPhoff, hPhnum, hEnt, programHeaders_withTail fits tail,
    hLoadsOnly, segmentMappings_withTail] at shape
  rw [Loaded.ofImage_of_imports fits.imports]
  cases hPie : image.positionIndependent <;> simpa [hPie] using shape

/-- Loading the file the writer gives for an image whose numbers fit the file's fields gives the
state `Loaded.ofImage`. -/
public theorem load_executableBytes {config : LoadConfig} {image : Image} (fits : ImageFits image) :
    ∀ loaded,
      load image.machine config (executableBytes image) = .ok loaded →
        loaded = Loaded.ofImage config image :=
  fun loaded loads =>
  nonAllocAppend_load_eq fits ⟨0, 0, 0, []⟩
    (by simpa [executableBytes, executableBody, executableHeader, List.append_assoc] using loads)

/-- The loader refuses a load bias that is not page aligned, so the bias of a position independent
executable that loads is a multiple of the page size. -/
public theorem load_bias_aligned {machine : Machine} {config : LoadConfig} {image : Image}
    {loaded : Loaded}
    (loads : (ObjectFormat.elf machine).load config (executableBytes image) = .ok loaded)
    (independent : image.positionIndependent = true) : config.loadBias % pageSize = 0 := by
  have ft : readLe (executableBytes image) 16 2 = 3 := by
    rw [show
        executableBytes image =
          Record.bytes ((executableHeader image.machine.width image).wire image.machine.width) ++
            executableBody image.machine.width image
        by simp [executableBytes, executableBody, FileHeader.bytes_eq_wire, List.append_assoc],
      Record.readLe_at_eq (index := 1) rfl (by simp [FileHeader.wire, ident_length])
        (by simp [executableHeader, independent])]
    simp [executableHeader, independent]
  have hBias := (load_checks (by simpa [ObjectFormat.elf] using loads)).biasAligned
  simp only [elfBias, ft, ite_true, ne_eq, Classical.not_not] at hBias
  exact hBias

/-- An image `imageFits` accepts fits the fields of its ELF executable. -/
public theorem imageFits_fits {image : Image} (fits : imageFits image = true) :
    ImageFits image := by
  cases h : image.machine.width <;>
    simp only [imageFits, h, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.isEmpty_iff, wordBound, and_assoc] at fits <;>
    exact
      ⟨by grind, by
        simp only [wordBound, h]
        grind, by grind, fun seg mem => by
        simp only [wordBound, h]
        grind, by
        simp only [h]
        grind⟩

/-- What the loader of Linux checks of the mappings it gives: no two overlap, and each covers its
file bytes and ends at or below `addrMax machine.width`. -/
public theorem load_mappings {machine : Machine} {config : LoadConfig} {file : List UInt8}
    {loaded : Loaded} (loads : (ObjectFormat.elf machine).load config file = .ok loaded) :
    disjointRegions (loaded.mappings.map Mapping.region) = true ∧
      ∀ mapping ∈ loaded.mappings,
        mapping.bytes.length ≤ mapping.region.size ∧
          mapping.region.base + mapping.region.size ≤ addrMax machine.width := by
  unfold ObjectFormat.elf at loads
  have checks := load_checks loads
  refine
    LoaderMappingChecks.mappings_ok
      { disjoint := checks.disjoint
        mappingsEq := by
          rw [checks.loadedEq]
          rfl
        stack := load_stackPlaced loads
        segSize := fun mapping mem => by
          obtain ⟨header, headerMem, rfl⟩ := List.mem_map.mp mem
          have := checks.headersOk header headerMem
          simp only [segmentMapping, List.length_take, List.length_drop]
          omega
        segBound := fun mapping mem => by
          obtain ⟨header, headerMem, rfl⟩ := List.mem_map.mp mem
          have := checks.headersOk header headerMem
          simp only [segmentMapping]
          omega }

end Millipede.Elf

namespace Millipede.Loader

private theorem overlap_of_contains {region other : Region} {addr : Nat}
    (inRegion : region.contains addr = true) (inOther : other.contains addr = true) :
    regionsOverlap region other = true := by
  simp only [Region.contains, regionsOverlap, Bool.and_eq_true, decide_eq_true_eq, ne_eq] at *
  omega

/-- In regions no two of which overlap, two that hold one address are the same. -/
public theorem regions_eq {addr : Nat} :
    ∀ {regions : List Region},
      disjointRegions regions = true →
        ∀ {region other : Region},
          region ∈ regions →
            other ∈ regions →
            region.contains addr = true → other.contains addr = true → region = other
  | [], _, _, _, member, _, _, _ => by cases member
  | _ :: _, disjoint, region, other, regionIn, otherIn, inRegion, inOther => by
    simp only [disjointRegions, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at disjoint
    rcases List.mem_cons.mp regionIn with rfl | rRest <;>
      rcases List.mem_cons.mp otherIn with rfl | oRest
    · rfl
    · exact absurd (overlap_of_contains inRegion inOther) (by simp [disjoint.1 other oRest])
    · exact absurd (overlap_of_contains inOther inRegion) (by simp [disjoint.1 region rRest])
    · exact regions_eq disjoint.2 rRest oRest inRegion inOther

/-- The bytes `placeBytes` places at an address that a mapping holds are the mapping's, when no two
mappings, with those after them, overlap. -/
public theorem placeBytes_at {background : Nat → UInt8} {after : List Mapping} {addr : Nat} :
    ∀ {mappings : List Mapping},
      disjointRegions ((mappings ++ after).map Mapping.region) = true →
        ∀ {mapping : Mapping},
          mapping ∈ mappings →
            mapping.region.contains addr = true →
            placeBytes background mappings addr = mapping.bytes.getD (addr - mapping.region.base) 0
  | [], _, _, member, _ => by cases member
  | first :: _, disjoint, mapping, member, inside => by
    simp only [List.cons_append, List.map_cons, disjointRegions, Bool.and_eq_true, List.all_eq_true,
      Bool.not_eq_true', placeBytes] at disjoint ⊢
    rcases List.mem_cons.mp member with rfl | inRest
    · simp [inside]
    · have apart :=
        disjoint.1 mapping.region (List.mem_map.mpr ⟨mapping, List.mem_append_left _ inRest, rfl⟩)
      have notFirst : first.region.contains addr = false := by
        cases h : first.region.contains addr
        · rfl
        · simp [overlap_of_contains h inside] at apart
      simp only [notFirst, Bool.false_eq_true, ite_false]
      exact placeBytes_at disjoint.2 inRest inside

end Millipede.Loader

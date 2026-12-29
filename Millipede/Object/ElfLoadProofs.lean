module

public import Millipede.Object.ElfLoad

/-!
# Proofs about the loader

The headline is `load_executableBytes`: when the loader model loads the file the writer gives for
an image whose numbers fit the file's fields, the state it gives is `Loaded.ofImage`, in which each
segment of the image is mapped at its address plus the load bias with its bytes, its memory size
and the permissions of its kind, and execution starts at the image's entry plus the bias.

Three groups of lemmas feed it. `readLe_eq` says that reading a little-endian field is Core's
`bytesToNat` of a window of the file, and the lemmas on `FileHeader.bytes` read each field of the
file header back with it. `programHeaders_executableBytes` reads the program headers back, using
`drop_flatten_records` to find each fixed-size header in the table, and
`executableBytes_segment` finds each segment's bytes at the file offset its header names. Last,
`load_ok` says what state a successful load gives in terms of the fields it reads, so the headline
follows by rewriting those fields.
-/

namespace Millipede.Elf

open Millipede.Obj Millipede.Bytes Millipede.Loader

/-! ## Little-endian fields -/

private theorem ident_length (w : WordWidth) : (ident w).length = 16 := by cases w <;> decide

/-- A file header for `w` takes `fileHeaderSize w` bytes. -/
public theorem _root_.Millipede.Elf.FileHeader.bytes_length (header : FileHeader) (w : WordWidth) :
    (header.bytes w).length = fileHeaderSize w := by
  cases w <;>
    simp [FileHeader.bytes, List.length_append, ident_length, length_le, wordBytes, fileHeaderSize]

/-- What follows a file header for `w` starts at `fileHeaderSize w`. -/
theorem drop_fileHeader (header : FileHeader) (w : WordWidth) (rest : List UInt8) (k : Nat) :
    (header.bytes w ++ rest).drop (fileHeaderSize w + k) = rest.drop k := by
  rw [← header.bytes_length w, List.drop_length_add_append]

/-- A file header for `w` starts with its magic, class and byte order. -/
public theorem _root_.Millipede.Elf.FileHeader.read_magic (header : FileHeader) (w : WordWidth)
    (rest : List UInt8) : (header.bytes w ++ rest).take 8 = (ident w).take 8 := by
  simp only [FileHeader.bytes, List.append_assoc]
  rw [List.take_append_of_le_length
      (by
        rw [ident_length]
        decide)]

/-- The file type of a file header reads back, when it fits in 16 bits. -/
public theorem _root_.Millipede.Elf.FileHeader.read_fileType (header : FileHeader) (w : WordWidth)
    (rest : List UInt8) (fits : header.fileType < 2 ^ 16) :
    readLe (header.bytes w ++ rest) 16 2 = header.fileType := by
  simp only [FileHeader.bytes, List.append_assoc, readLe_skip (ident_length w), Nat.le_refl,
    Nat.sub_self]
  exact readLe_here_le (by omega)

/-- The machine of a file header reads back as its number. -/
public theorem _root_.Millipede.Elf.FileHeader.read_machine (header : FileHeader) (w : WordWidth)
    (rest : List UInt8) : readLe (header.bytes w ++ rest) 18 2 = header.machine.number := by
  simp only [FileHeader.bytes, List.append_assoc, readLe_skip (ident_length w),
    readLe_skip (length_le _ _), Nat.reduceLeDiff, Nat.reduceSub]
  exact readLe_here_le (by cases header.machine <;> decide)

/-- The entry of a file header reads back, when it fits in `wordBytes w` bytes. -/
public theorem _root_.Millipede.Elf.FileHeader.read_entry (header : FileHeader) (w : WordWidth)
    (rest : List UInt8) (fits : header.entry < 256 ^ wordBytes w) :
    readLe (header.bytes w ++ rest) 24 (wordBytes w) = header.entry := by
  cases w <;>
    ( simp only [FileHeader.bytes, List.append_assoc, wordBytes, readLe_skip (ident_length _),
        readLe_skip (length_le _ _), Nat.reduceLeDiff, Nat.reduceSub]
      exact readLe_here_le fits)

/-- The program header offset of a file header reads back, when it fits in `wordBytes w` bytes. -/
public theorem _root_.Millipede.Elf.FileHeader.read_phoff (header : FileHeader) (w : WordWidth)
    (rest : List UInt8) (fits : header.phoff < 256 ^ wordBytes w) :
    readLe (header.bytes w ++ rest) (phoffOffset w) (wordBytes w) = header.phoff := by
  cases w <;>
    ( simp only [FileHeader.bytes, List.append_assoc, phoffOffset, wordBytes,
        readLe_skip (ident_length _), readLe_skip (length_le _ _), Nat.reduceLeDiff, Nat.reduceSub]
      exact readLe_here_le fits)

/-- The section header offset of a file header reads back, when it fits in `wordBytes w` bytes. -/
public theorem _root_.Millipede.Elf.FileHeader.read_shoff (header : FileHeader) (w : WordWidth)
    (rest : List UInt8) (fits : header.shoff < 256 ^ wordBytes w) :
    readLe (header.bytes w ++ rest) (shoffOffset w) (wordBytes w) = header.shoff := by
  cases w <;>
    ( simp only [FileHeader.bytes, List.append_assoc, shoffOffset, wordBytes,
        readLe_skip (ident_length _), readLe_skip (length_le _ _), Nat.reduceLeDiff, Nat.reduceSub]
      exact readLe_here_le fits)

/-- The number of program headers of a file header reads back, when it fits in 16 bits. -/
public theorem _root_.Millipede.Elf.FileHeader.read_phnum (header : FileHeader) (w : WordWidth)
    (rest : List UInt8) (fits : header.phnum < 2 ^ 16) :
    readLe (header.bytes w ++ rest) (phnumOffset w) 2 = header.phnum := by
  cases w <;>
    ( simp only [FileHeader.bytes, List.append_assoc, phnumOffset, wordBytes,
        readLe_skip (ident_length _), readLe_skip (length_le _ _), Nat.reduceLeDiff, Nat.reduceSub]
      exact readLe_here_le (by omega))

/-- The number of section headers of a file header reads back, when it fits in 16 bits. -/
public theorem _root_.Millipede.Elf.FileHeader.read_shnum (header : FileHeader) (w : WordWidth)
    (rest : List UInt8) (fits : header.shnum < 2 ^ 16) :
    readLe (header.bytes w ++ rest) (shnumOffset w) 2 = header.shnum := by
  cases w <;>
    ( simp only [FileHeader.bytes, List.append_assoc, shnumOffset, wordBytes,
        readLe_skip (ident_length _), readLe_skip (length_le _ _), Nat.reduceLeDiff, Nat.reduceSub]
      exact readLe_here_le (by omega))

/-- The index of the section names' table of a file header reads back, when it fits in 16
bits. -/
public theorem _root_.Millipede.Elf.FileHeader.read_shstrndx (header : FileHeader) (w : WordWidth)
    (rest : List UInt8) (fits : header.shstrndx < 2 ^ 16) :
    readLe (header.bytes w ++ rest) (shstrndxOffset w) 2 = header.shstrndx := by
  cases w <;>
    ( simp only [FileHeader.bytes, List.append_assoc, shstrndxOffset, wordBytes,
        readLe_skip (ident_length _), readLe_skip (length_le _ _), Nat.reduceLeDiff, Nat.reduceSub]
      exact readLe_here_le (by omega))

/-! ## Program headers -/

/-- The program header the writer gives a placed segment, as the loader reads it. -/
@[expose]
public def _root_.Millipede.Obj.PlacedSegment.header (placed : PlacedSegment) : ProgramHeader :=
  { type := ptLoad, flags := segmentFlags placed.segment.kind, offset := placed.offset,
    vaddr := placed.segment.vaddr, fileSize := placed.segment.bytes.length,
    memSize := placed.segment.memSize }

/-- The program header of the stack, as the loader reads it. -/
@[expose]
public def stackHeader : ProgramHeader :=
  { type := ptGnuStack, flags := 6, offset := 0, vaddr := 0, fileSize := 0, memSize := 0 }

/-- The numbers of a placed segment's program header fit in `wordBytes w` bytes. This is
proof-only evidence. -/
structure HeaderFits (w : WordWidth) (placed : PlacedSegment) : Prop where
  /-- the segment's offset in the file -/
  offset : placed.offset < 256 ^ wordBytes w
  /-- the segment's address -/
  vaddr : placed.segment.vaddr < 256 ^ wordBytes w
  /-- the number of the segment's bytes in the file -/
  fileSize : placed.segment.bytes.length < 256 ^ wordBytes w
  /-- the segment's size in memory -/
  memSize : placed.segment.memSize < 256 ^ wordBytes w

/-- The program header of a segment reads back, whatever bytes follow it, when its numbers fit in
`wordBytes w` bytes. -/
theorem readProgramHeader_load (w : WordWidth) (placed : PlacedSegment) (fits : HeaderFits w placed)
    (rest : List UInt8) :
    readProgramHeader w (loadHeaderBytes w placed ++ rest) 0 = placed.header := by
  have offset := fits.offset
  have vaddr := fits.vaddr
  have fileSize := fits.fileSize
  have memSize := fits.memSize
  have flags : segmentFlags placed.segment.kind < 2 ^ 32 := by cases placed.segment.kind <;> decide
  have pt : ptLoad < 2 ^ 32 := by decide
  cases w <;>
    ( simp only [wordBytes, Nat.reducePow] at offset vaddr fileSize memSize
      simp only [readProgramHeader, loadHeaderBytes, List.append_assoc, PlacedSegment.header,
        Nat.zero_add, readLe_skip (length_le _ _), Nat.reduceLeDiff, Nat.reduceSub, Nat.le_refl,
        Nat.sub_self]
      rw [readLe_here_le (by omega), readLe_here_le (by omega), readLe_here_le (by omega),
        readLe_here_le (by omega), readLe_here_le (by omega), readLe_here_le (by omega)])

/-- The program header of the stack reads back. -/
theorem readProgramHeader_stack (w : WordWidth) (rest : List UInt8) :
    readProgramHeader w (stackHeaderBytes w ++ rest) 0 = stackHeader := by
  cases w <;>
    simp [readProgramHeader, readLe_eq, stackHeaderBytes, drop_le_append, take_le_append,
      leValue_le, stackHeader, ptGnuStack, zeros, Core.Layout.bytesToNat]

/-! ## Where the writer puts the segments -/

/-- The bytes the writer puts before the first segment: the file header and the program headers. -/
@[expose]
public def executablePrefix (w : WordWidth) (image : Image) : List UInt8 :=
  (executableHeader w image).bytes w ++
    ((placedSegments w image).map (loadHeaderBytes w)).flatten ++
    stackHeaderBytes w

/-- An executable is its headers followed by its segments. -/
theorem executableBytes_eq (image : Image) :
    executableBytes image =
      executablePrefix image.machine.width image ++
        segmentBodies (segmentsStart image.machine.width image)
          (placedSegments image.machine.width image) :=
  (rfl)

/-- An executable starts with its file header. -/
public theorem executableBytes_header (image : Image) :
    let w := image.machine.width
    executableBytes image =
      (executableHeader w image).bytes w ++
        (((placedSegments w image).map (loadHeaderBytes w)).flatten ++ stackHeaderBytes w ++
          segmentBodies (segmentsStart w image) (placedSegments w image)) := by
  simp [executableBytes_eq, executablePrefix]

/-- A program header for `w` takes `programHeaderSize w` bytes. -/
public theorem loadHeaderBytes_length (w : WordWidth) (placed : PlacedSegment) :
    (loadHeaderBytes w placed).length = programHeaderSize w := by
  cases w <;> simp [loadHeaderBytes, length_le, programHeaderSize]

/-- The headers of an executable end where its segments start. -/
public theorem executablePrefix_length (w : WordWidth) (image : Image) :
    (executablePrefix w image).length = segmentsStart w image := by
  cases w <;>
    ( simp [executablePrefix, FileHeader.bytes_length, stackHeaderBytes, length_le, zeros,
        length_flatten_records _ (loadHeaderBytes_length _), placedSegments, segmentsStart,
        placeSegments_length, fileHeaderSize, programHeaderSize]
      omega)

/-- The bytes of each placed segment lie in the ELF file at the segment's offset. -/
public theorem executableBytes_segment {image : Image} {placed : PlacedSegment}
    (mem : placed ∈ placedSegments image.machine.width image) :
    ∃ before tail : List UInt8,
      executableBytes image = before ++ placed.segment.bytes ++ tail ∧
        before.length = placed.offset := by
  obtain ⟨before, tail, hSplit⟩ := segmentBodies_split (by decide) mem
  have length := hSplit.2
  refine ⟨executablePrefix image.machine.width image ++ before, tail, ?_, ?_⟩
  · rw [executableBytes_eq, placedSegments, hSplit.1]
    simp
  · simp [executablePrefix_length]
    omega

/-- The segments' part of the file is at most `segment.bytes.length + page` per segment. -/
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

/-- The numbers of an image fit the fields of the ELF executable written for it: the entry and
each segment's address and memory size fit in a word (`2^32` for 32-bit, `2^64` for 64-bit), the
number of program headers fits in 16 bits, and the segments fit in the file size bound. This is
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
  cases h : image.machine.width
  · have bodies :=
      segmentBodies_length_le_sum (by decide : 0 < pageSize) (segmentsStart .w32 image)
        image.segments
    have hBytes := fits.bytes
    simp only [h] at hBytes
    rw [executableBytes_eq, h, List.length_append, executablePrefix_length]
    simp only [wordBound, h, placedSegments, segmentsStart] at bodies ⊢
    omega
  · have hBytes := fits.bytes
    simp only [h] at hBytes
    have bodies :=
      segmentBodies_length_le (by decide : 0 < pageSize) (segmentsStart .w64 image) image.segments
        (fun segment mem => Nat.le_of_lt (hBytes segment mem))
    have count := fits.count
    rw [executableBytes_eq, h, List.length_append, executablePrefix_length]
    simp only [wordBound, h, placedSegments, segmentsStart, fileHeaderSize, programHeaderSize,
      pageSize] at bodies ⊢
    have := Nat.mul_le_mul_right (2 ^ 47 + 4096) (Nat.le_of_lt count)
    omega

/-- A program header reads the same from the bytes after its offset. -/
public theorem readProgramHeader_drop (w : WordWidth) (file : List UInt8) (offset : Nat) :
    readProgramHeader w file offset = readProgramHeader w (file.drop offset) 0 := by
  cases w <;> simp [readProgramHeader, readLe_eq, List.drop_drop]

/-- The program header of a segment of an image that fits reads back. -/
theorem readProgramHeader_placed {image : Image} (fits : ImageFits image) {placed : PlacedSegment}
    (mem : placed ∈ placedSegments image.machine.width image) :
    ∀ rest,
      readProgramHeader image.machine.width (loadHeaderBytes image.machine.width placed ++ rest) 0 =
        placed.header :=
  fun rest => by
  obtain ⟨before, tail, hSplit⟩ := executableBytes_segment mem
  have short := fits.file
  have length := hSplit.2
  rw [hSplit.1] at short
  simp at short
  have inImage : placed.segment ∈ image.segments := by
    rw [← placeSegments_segments pageSize (segmentsStart image.machine.width image) image.segments]
    exact List.mem_map_of_mem mem
  have seg := fits.segments _ inImage
  have hFits : HeaderFits image.machine.width placed := by
    cases h : image.machine.width <;>
      ( simp only [wordBound, h] at short seg
        refine ⟨?_, seg.1, ?_, seg.2⟩
        · simp [wordBytes]
          omega
        · simp [wordBytes]
          omega)
  exact readProgramHeader_load _ placed hFits rest

/-- The program headers of the file the writer gives read back as one per segment and the stack's.
Each header is found in the table with `drop_flatten_records`. -/
public theorem programHeaders_executableBytes {image : Image} (fits : ImageFits image) :
    let w := image.machine.width
    (List.range (image.segments.length + 1)).map
        (fun i =>
          readProgramHeader w (executableBytes image)
            (fileHeaderSize w + i * programHeaderSize w)) =
      (placedSegments w image).map PlacedSegment.header ++ [stackHeader] := by
  intro w
  have count : (placedSegments w image).length = image.segments.length := placeSegments_length _ _ _
  apply List.ext_getElem (by simp [count])
  intro i inRange _
  simp only [List.getElem_map, List.getElem_range]
  rw [readProgramHeader_drop, executableBytes_header, drop_fileHeader, List.append_assoc]
  simp only [List.length_map, List.length_range] at inRange
  by_cases last : i = image.segments.length
  · subst last
    rw [List.drop_left' (by rw [length_flatten_records _ (loadHeaderBytes_length w), count]),
      readProgramHeader_stack, List.getElem_append_right (by simp [count])]
    simp [count]
  · have before : i < (placedSegments w image).length := by omega
    rw [drop_flatten_records (loadHeaderBytes_length w) before,
      readProgramHeader_placed fits (List.getElem_mem before),
      List.getElem_append_left (by simpa using before)]
    simp

/-! ## A successful load -/

/-- The bias alignment, program-header bounds, stack check, region disjointness, and resulting
`Loaded` state established by a successful `Elf.load`. This is proof-only evidence. -/
private structure LoadChecks (machine : Machine) (config : LoadConfig) (file : List UInt8)
    (loaded : Loaded) : Prop where
  /-- a PIE file has a page-aligned load bias -/
  biasAligned : ¬(if readLe file 16 2 = 3 then config.loadBias else 0) % pageSize ≠ 0
  /-- every loadable program header satisfies the loader's bounds checks -/
  headersOk :
    let w := machine.width
    let bias : Nat := if readLe file 16 2 = 3 then config.loadBias else 0
    let headers :=
      (List.range (readLe file (phnumOffset w) 2)).map fun i =>
        readProgramHeader w file
          (readLe file (phoffOffset w) (wordBytes w) + i * programHeaderSize w)
    ∀ header ∈ headers.filter fun h => h.type = ptLoad,
      header.fileSize ≤ header.memSize ∧
        header.offset + header.fileSize ≤ file.length ∧
        bias + header.vaddr + header.memSize ≤ addrMax w
  /-- the stack check succeeded -/
  stackChecked : checkStack 0 config (addrMax machine.width) = .ok ()
  /-- all mapped regions are pairwise disjoint -/
  disjoint : disjointRegions (loaded.mappings.map Mapping.region) = true
  /-- the loaded state equals `Loaded.ofSegments` on the mapped loadable headers -/
  loadedEq :
    let w := machine.width
    let bias : Nat := if readLe file 16 2 = 3 then config.loadBias else 0
    let headers :=
      (List.range (readLe file (phnumOffset w) 2)).map fun i =>
        readProgramHeader w file
          (readLe file (phoffOffset w) (wordBytes w) + i * programHeaderSize w)
    loaded =
      Loaded.ofSegments config
        ((headers.filter fun header => header.type = ptLoad).map (segmentMapping file bias))
        (bias + readLe file 24 (wordBytes w))

/-- A successful `Elf.load` satisfies all `LoadChecks` invariants. -/
private theorem load_checks {machine : Machine} {config : LoadConfig} {file : List UInt8}
    {loaded : Loaded} (loads : load machine config file = .ok loaded) :
    LoadChecks machine config file loaded := by
  unfold load checkElfIdent at loads
  simp only [ite_eq_ok, bind_eq_ok, throw_eq_ok, false_and, exists_false, and_false,
    false_or] at loads
  -- skip ELF header checks before the load-bias alignment check
  obtain ⟨_, loads⟩ := loads
  have hBias := loads.2.2.2.2.1
  have afterBias := loads.2.2.2.2.2
  obtain ⟨_, loop, afterLoop⟩ := afterBias
  obtain ⟨_, checked, afterStack⟩ := afterLoop.2
  obtain ⟨disjoint, final⟩ := afterStack
  simp only [pure, Except.pure, Except.ok.injEq] at final
  have each :=
    forIn_each_ok
      (fun header result ok => by
        simp only [ite_eq_ok, bind_eq_ok, throw_eq_ok, false_and, exists_false, and_false, false_or,
          pure, Except.pure, Except.ok.injEq] at ok
        exact ok.2.2.2.symm)
      loop
  refine ⟨hBias, fun header headerMem => ?_, checked, ?_, final.symm⟩
  · obtain ⟨result, ok⟩ := each header headerMem
    simp only [ite_eq_ok, bind_eq_ok, throw_eq_ok, false_and, exists_false, and_false, false_or,
      pure, Except.pure, Except.ok.injEq] at ok
    omega
  · rw [← final]
    simpa using disjoint

/-- When the loader succeeds on a file, the stack passes `checkStack`, and the state it gives maps
each loadable program header and starts at the entry plus the bias. -/
theorem load_ok {machine : Machine} {config : LoadConfig} {file : List UInt8} {loaded : Loaded}
    (loads : load machine config file = .ok loaded) :
    let w := machine.width
    let bias : Nat := if readLe file 16 2 = 3 then config.loadBias else 0
    let headers : List ProgramHeader :=
      (List.range (readLe file (phnumOffset w) 2)).map fun i =>
        readProgramHeader w file
          (readLe file (phoffOffset w) (wordBytes w) + i * programHeaderSize w)
    checkStack 0 config (addrMax w) = .ok () ∧
      loaded =
        Loaded.ofSegments config
          ((headers.filter fun header => header.type = ptLoad).map (segmentMapping file bias))
          (bias + readLe file 24 (wordBytes w)) :=
  let checks := load_checks loads
  ⟨checks.stackChecked, checks.loadedEq⟩

/-- Every state the ELF loader gives places the stack. -/
public theorem load_stackPlaced {machine : Machine} {config : LoadConfig} {file : List UInt8}
    {loaded : Loaded} (loads : load machine config file = .ok loaded) :
    StackPlaced 0 config loaded (addrMax machine.width) := by
  have checks := load_checks loads
  rw [checks.loadedEq]
  exact stackPlaced_ofSegments checks.stackChecked _ _

/-- The loader maps the segments the program headers of the file name as `imageMapping` does. -/
theorem segmentMappings_executableBytes (image : Image) (bias : Nat) :
    ((placedSegments image.machine.width image).map PlacedSegment.header).map
        (segmentMapping (executableBytes image) bias) =
      image.segments.map (imageMapping bias) := by
  conv =>
    rhs
    rw [← placeSegments_segments pageSize (segmentsStart image.machine.width image) image.segments]
  simp only [List.map_map]
  apply List.map_congr_left
  intro placed mem
  obtain ⟨before, tail, hSplit⟩ := executableBytes_segment mem
  cases kind : placed.segment.kind <;>
    simp [segmentMapping, imageMapping, PlacedSegment.header, hSplit.1, ← hSplit.2, segmentFlags,
      kind]

/-- The file type the writer gives an executable is `ET_DYN` when the image is position independent
and `ET_EXEC` otherwise. -/
theorem executableBytes_fileType (image : Image) :
    readLe (executableBytes image) 16 2 = if image.positionIndependent then 3 else 2 := by
  rw [executableBytes_header,
    FileHeader.read_fileType _ _ _
      (by
        simp only [executableHeader]
        split <;> decide)]
  rfl

/-- Loading the file the writer gives for an image whose numbers fit the file's fields gives the
state `Loaded.ofImage`: each segment of the image is mapped at its address plus the bias, with its
bytes, its memory size and its kind's permissions, after it the stack, and execution starts at
the image's entry plus the bias. The bias is the configuration's when the image is position
independent and zero otherwise. -/
public theorem load_executableBytes {config : LoadConfig} {image : Image} (fits : ImageFits image) :
    ∀ loaded,
      load image.machine config (executableBytes image) = .ok loaded →
        loaded = Loaded.ofImage config image := by
  intro loaded loads
  have bias :
    (if (if image.positionIndependent then 3 else 2) = 3 then config.loadBias else 0) =
      if image.positionIndependent then config.loadBias else 0 := by
    cases image.positionIndependent <;> rfl
  have hFileSize : fileHeaderSize image.machine.width < 256 ^ wordBytes image.machine.width := by
    cases image.machine.width <;> simp [fileHeaderSize, wordBytes]
  have phoff :
    readLe (executableBytes image) (phoffOffset image.machine.width)
        (wordBytes image.machine.width) =
      fileHeaderSize image.machine.width := by
    rw [executableBytes_header image]
    exact FileHeader.read_phoff _ _ _ hFileSize
  have phnum :
    readLe (executableBytes image) (phnumOffset image.machine.width) 2 =
      image.segments.length + 1 := by
    rw [executableBytes_header image]
    exact FileHeader.read_phnum _ _ _ fits.count
  have hEntry : image.entry < 256 ^ wordBytes image.machine.width := by
    have := fits.entry
    cases h : image.machine.width <;> simp_all [wordBound, wordBytes]
  have entry : readLe (executableBytes image) 24 (wordBytes image.machine.width) = image.entry := by
    rw [executableBytes_header image]
    exact FileHeader.read_entry _ _ _ hEntry
  have loadsOnly :
    ((placedSegments image.machine.width image).map PlacedSegment.header ++ [stackHeader]).filter
        (fun header => header.type = ptLoad) =
      (placedSegments image.machine.width image).map PlacedSegment.header := by
    simp [List.filter_append, stackHeader, ptLoad, ptGnuStack, PlacedSegment.header]
  have shape := (load_ok loads).2
  simp only [executableBytes_fileType, phoff, phnum, entry, programHeaders_executableBytes fits,
    loadsOnly, bias, segmentMappings_executableBytes] at shape
  rw [Loaded.ofImage_of_imports fits.imports]
  exact shape

/-- **The loader refuses a load bias that is not page aligned**, so the bias of a position
independent executable that loads is a multiple of the page size. -/
public theorem load_bias_aligned {machine : Machine} {config : LoadConfig} {image : Image}
    {loaded : Loaded}
    (loads : (ObjectFormat.elf machine).load config (executableBytes image) = .ok loaded)
    (independent : image.positionIndependent = true) : config.loadBias % pageSize = 0 := by
  have ft : readLe (executableBytes image) 16 2 = 3 := by
    rw [executableBytes_fileType, independent]
    rfl
  unfold ObjectFormat.elf at loads
  have aligned := (load_checks loads).biasAligned
  simpa [ft] using aligned

/-- An image `imageFits` accepts fits the fields of its ELF executable. -/
public theorem imageFits_fits {image : Image} (fits : imageFits image = true) :
    ImageFits image := by
  cases h : image.machine.width
  · simp only [imageFits, h, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.isEmpty_iff] at fits
    exact
      ⟨fits.1.1.1.1, by simpa [wordBound, h] using fits.1.1.1.2, fits.1.1.2, fun segment mem => by
        simpa [wordBound, h] using fits.2 segment mem, by
        simp only [h]
        exact fits.1.2⟩
  · simp only [imageFits, h, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.isEmpty_iff, wordBound] at fits
    exact
      ⟨fits.1.1.1.1, by simpa [wordBound, h] using fits.1.1.1.2, fits.1.1.2, fun segment mem => by
        simpa [wordBound, h] using ⟨(fits.2 segment mem).1.1, (fits.2 segment mem).1.2⟩, by
        simp only [h]
        exact fun segment mem => (fits.2 segment mem).2⟩

/-- **What the loader of Linux checks of the mappings it gives**: no two of them overlap, and each
ends below `2^32` (for 32-bit) or at or below `2^47` (for 64-bit) and holds no more bytes than it
covers. The proof reads the checks of `load` back, each segment's from the loop over the program
headers. -/
public theorem load_mappings {machine : Machine} {config : LoadConfig} {file : List UInt8}
    {loaded : Loaded} (loads : (ObjectFormat.elf machine).load config file = .ok loaded) :
    disjointRegions (loaded.mappings.map Mapping.region) = true ∧
      ∀ mapping ∈ loaded.mappings,
        mapping.bytes.length ≤ mapping.region.size ∧
          mapping.region.base + mapping.region.size ≤ addrMax machine.width := by
  unfold ObjectFormat.elf at loads
  have checks := load_checks loads
  refine ⟨checks.disjoint, ?_⟩
  have stack := stackPlaced_ofSegments checks.stackChecked [] 0
  intro mapping member
  rw [checks.loadedEq] at member
  simp only [Loaded.ofSegments, List.mem_append, List.mem_map, List.mem_singleton] at member
  rcases member with ⟨header, headerMem, rfl⟩ | rfl
  · have hBounds := checks.headersOk header headerMem
    simp only [segmentMapping, List.length_take, List.length_drop]
    omega
  · simp only [stackMapping, List.length_nil]
    have := stack.2.1
    have := stack.2.2.1.2
    omega

end Millipede.Elf

namespace Millipede.Loader

/-- Two regions that hold one address overlap. -/
theorem overlap_of_contains {region other : Region} {addr : Nat}
    (inRegion : region.contains addr = true) (inOther : other.contains addr = true) :
    regionsOverlap region other = true := by
  simp only [Region.contains, Bool.and_eq_true, decide_eq_true_eq] at inRegion inOther
  simp only [regionsOverlap, Bool.and_eq_true, decide_eq_true_eq, ne_eq]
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
  | first :: rest, disjoint, region, other, regionIn, otherIn, inRegion, inOther => by
    simp only [disjointRegions, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at disjoint
    rcases List.mem_cons.mp regionIn with rfl | regionRest <;>
      rcases List.mem_cons.mp otherIn with rfl | otherRest
    · rfl
    · have := disjoint.1 other otherRest
      simp [overlap_of_contains inRegion inOther] at this
    · have := disjoint.1 region regionRest
      simp [overlap_of_contains inOther inRegion] at this
    · exact regions_eq disjoint.2 regionRest otherRest inRegion inOther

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
  | first :: rest, disjoint, mapping, member, inside => by
    simp only [List.cons_append, List.map_cons, disjointRegions, Bool.and_eq_true, List.all_eq_true,
      Bool.not_eq_true'] at disjoint
    simp only [placeBytes]
    rcases List.mem_cons.mp member with rfl | inRest
    · simp [inside]
    · have apart :=
        disjoint.1 mapping.region
          (by
            simp only [List.mem_map, List.mem_append]
            exact ⟨mapping, Or.inl inRest, rfl⟩)
      have notFirst : first.region.contains addr = false := by
        cases holds : first.region.contains addr
        · rfl
        · simp [overlap_of_contains holds inside] at apart
      simp only [notFirst, Bool.false_eq_true, ite_false]
      exact placeBytes_at disjoint.2 inRest inside

end Millipede.Loader

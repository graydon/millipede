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

private theorem ident_length : ident.length = 16 := by decide

private theorem ident32_length : ident32.length = 16 := by decide

private theorem readLe_skip {pre rest : List UInt8} {k off n : Nat} (len : pre.length = k)
    (past : k ≤ off) : readLe (pre ++ rest) off n = readLe rest (off - k) n := by
  rw [readLe_eq, List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, len,
    readLe_eq]

private theorem readLe_here_le {c v : Nat} {rest : List UInt8} (fits : v < 256 ^ c) :
    readLe (le c v ++ rest) 0 c = v := by
  rw [readLe_eq, List.drop_zero, take_le_append]
  exact (leValue_le c v).trans (Nat.mod_eq_of_lt fits)

/-- A file header takes `fileHeaderSize` bytes. -/
public theorem _root_.Millipede.Elf.FileHeader.bytes_length (header : FileHeader) :
    header.bytes.length = fileHeaderSize := by
  simp only [FileHeader.bytes, List.length_append, ident_length, length_le, fileHeaderSize]

/-- What follows a file header starts at `fileHeaderSize`. -/
theorem drop_fileHeader (header : FileHeader) (rest : List UInt8) (k : Nat) :
    (header.bytes ++ rest).drop (fileHeaderSize + k) = rest.drop k := by
  rw [← header.bytes_length, List.drop_length_add_append]

/-- A file header starts with the ELF magic, class and byte order. -/
public theorem _root_.Millipede.Elf.FileHeader.read_magic (header : FileHeader) (rest : List UInt8) :
    (header.bytes ++ rest).take 8 = ident.take 8 := by
  simp only [FileHeader.bytes, List.append_assoc]
  rw [List.take_append_of_le_length
      (by
        rw [ident_length]; decide)]

/-- The file type of a file header reads back, when it fits in 16 bits. -/
public theorem _root_.Millipede.Elf.FileHeader.read_fileType (header : FileHeader) (rest : List UInt8)
    (fits : header.fileType < 2 ^ 16) : readLe (header.bytes ++ rest) 16 2 = header.fileType := by
  simp only [FileHeader.bytes, List.append_assoc, readLe_skip ident_length, Nat.le_refl,
    Nat.sub_self]
  exact readLe_here_le (by omega)

/-- The machine of a file header reads back as its number. -/
public theorem _root_.Millipede.Elf.FileHeader.read_machine (header : FileHeader) (rest : List UInt8) :
    readLe (header.bytes ++ rest) 18 2 = header.machine.number := by
  simp only [FileHeader.bytes, List.append_assoc, readLe_skip ident_length,
    readLe_skip (length_le _ _), Nat.reduceLeDiff, Nat.reduceSub]
  exact readLe_here_le (by cases header.machine <;> decide)

/-- The entry of a file header reads back, when it fits in 64 bits. -/
public theorem _root_.Millipede.Elf.FileHeader.read_entry (header : FileHeader) (rest : List UInt8)
    (fits : header.entry < 2 ^ 64) : readLe (header.bytes ++ rest) 24 8 = header.entry := by
  simp only [FileHeader.bytes, List.append_assoc, readLe_skip ident_length,
    readLe_skip (length_le _ _), Nat.reduceLeDiff, Nat.reduceSub]
  exact readLe_here_le (by omega)

/-- The program header offset of a file header reads back, when it fits in 64 bits. -/
public theorem _root_.Millipede.Elf.FileHeader.read_phoff (header : FileHeader) (rest : List UInt8)
    (fits : header.phoff < 2 ^ 64) : readLe (header.bytes ++ rest) 32 8 = header.phoff := by
  simp only [FileHeader.bytes, List.append_assoc, readLe_skip ident_length,
    readLe_skip (length_le _ _), Nat.reduceLeDiff, Nat.reduceSub]
  exact readLe_here_le (by omega)

/-- The section header offset of a file header reads back, when it fits in 64 bits. -/
public theorem _root_.Millipede.Elf.FileHeader.read_shoff (header : FileHeader) (rest : List UInt8)
    (fits : header.shoff < 2 ^ 64) : readLe (header.bytes ++ rest) 40 8 = header.shoff := by
  simp only [FileHeader.bytes, List.append_assoc, readLe_skip ident_length,
    readLe_skip (length_le _ _), Nat.reduceLeDiff, Nat.reduceSub]
  exact readLe_here_le (by omega)

/-- The number of program headers of a file header reads back, when it fits in 16 bits. -/
public theorem _root_.Millipede.Elf.FileHeader.read_phnum (header : FileHeader) (rest : List UInt8)
    (fits : header.phnum < 2 ^ 16) : readLe (header.bytes ++ rest) 56 2 = header.phnum := by
  simp only [FileHeader.bytes, List.append_assoc, readLe_skip ident_length,
    readLe_skip (length_le _ _), Nat.reduceLeDiff, Nat.reduceSub]
  exact readLe_here_le (by omega)

/-- The number of section headers of a file header reads back, when it fits in 16 bits. -/
public theorem _root_.Millipede.Elf.FileHeader.read_shnum (header : FileHeader) (rest : List UInt8)
    (fits : header.shnum < 2 ^ 16) : readLe (header.bytes ++ rest) 60 2 = header.shnum := by
  simp only [FileHeader.bytes, List.append_assoc, readLe_skip ident_length,
    readLe_skip (length_le _ _), Nat.reduceLeDiff, Nat.reduceSub]
  exact readLe_here_le (by omega)

/-- The index of the section names' table of a file header reads back, when it fits in 16
bits. -/
public theorem _root_.Millipede.Elf.FileHeader.read_shstrndx (header : FileHeader) (rest : List UInt8)
    (fits : header.shstrndx < 2 ^ 16) : readLe (header.bytes ++ rest) 62 2 = header.shstrndx := by
  simp only [FileHeader.bytes, List.append_assoc, readLe_skip ident_length,
    readLe_skip (length_le _ _), Nat.reduceLeDiff, Nat.reduceSub]
  exact readLe_here_le (by omega)

/-- An ELF32 file header takes `fileHeaderSize32` bytes. -/
public theorem _root_.Millipede.Elf.FileHeader.bytes32_length (header : FileHeader) :
    header.bytes32.length = fileHeaderSize32 := by
  simp only [FileHeader.bytes32, List.length_append, ident32_length, length_le, fileHeaderSize32]

/-- What follows an ELF32 file header starts at `fileHeaderSize32`. -/
theorem drop_fileHeader32 (header : FileHeader) (rest : List UInt8) (k : Nat) :
    (header.bytes32 ++ rest).drop (fileHeaderSize32 + k) = rest.drop k := by
  rw [← header.bytes32_length, List.drop_length_add_append]

/-- An ELF32 file header starts with the ELF32 magic, class and byte order. -/
public theorem _root_.Millipede.Elf.FileHeader.read_magic32 (header : FileHeader)
    (rest : List UInt8) : (header.bytes32 ++ rest).take 8 = ident32.take 8 := by
  simp only [FileHeader.bytes32, List.append_assoc]
  rw [List.take_append_of_le_length
      (by
        rw [ident32_length]; decide)]

/-- The file type of an ELF32 file header reads back, when it fits in 16 bits. -/
public theorem _root_.Millipede.Elf.FileHeader.read_fileType32 (header : FileHeader)
    (rest : List UInt8) (fits : header.fileType < 2 ^ 16) :
    readLe (header.bytes32 ++ rest) 16 2 = header.fileType := by
  simp only [FileHeader.bytes32, List.append_assoc, readLe_skip ident32_length, Nat.le_refl,
    Nat.sub_self]
  exact readLe_here_le (by omega)

/-- The machine of an ELF32 file header reads back as its number. -/
public theorem _root_.Millipede.Elf.FileHeader.read_machine32 (header : FileHeader)
    (rest : List UInt8) : readLe (header.bytes32 ++ rest) 18 2 = header.machine.number := by
  simp only [FileHeader.bytes32, List.append_assoc, readLe_skip ident32_length,
    readLe_skip (length_le _ _), Nat.reduceLeDiff, Nat.reduceSub]
  exact readLe_here_le (by cases header.machine <;> decide)

/-- The entry of an ELF32 file header reads back, when it fits in 32 bits. -/
public theorem _root_.Millipede.Elf.FileHeader.read_entry32 (header : FileHeader)
    (rest : List UInt8) (fits : header.entry < 2 ^ 32) :
    readLe (header.bytes32 ++ rest) 24 4 = header.entry := by
  simp only [FileHeader.bytes32, List.append_assoc, readLe_skip ident32_length,
    readLe_skip (length_le _ _), Nat.reduceLeDiff, Nat.reduceSub]
  exact readLe_here_le (by omega)

/-- The program header offset of an ELF32 file header reads back, when it fits in 32 bits. -/
public theorem _root_.Millipede.Elf.FileHeader.read_phoff32 (header : FileHeader)
    (rest : List UInt8) (fits : header.phoff < 2 ^ 32) :
    readLe (header.bytes32 ++ rest) 28 4 = header.phoff := by
  simp only [FileHeader.bytes32, List.append_assoc, readLe_skip ident32_length,
    readLe_skip (length_le _ _), Nat.reduceLeDiff, Nat.reduceSub]
  exact readLe_here_le (by omega)

/-- The section header offset of an ELF32 file header reads back, when it fits in 32 bits. -/
public theorem _root_.Millipede.Elf.FileHeader.read_shoff32 (header : FileHeader)
    (rest : List UInt8) (fits : header.shoff < 2 ^ 32) :
    readLe (header.bytes32 ++ rest) 32 4 = header.shoff := by
  simp only [FileHeader.bytes32, List.append_assoc, readLe_skip ident32_length,
    readLe_skip (length_le _ _), Nat.reduceLeDiff, Nat.reduceSub]
  exact readLe_here_le (by omega)

/-- The number of program headers of an ELF32 file header reads back, when it fits in 16 bits. -/
public theorem _root_.Millipede.Elf.FileHeader.read_phnum32 (header : FileHeader)
    (rest : List UInt8) (fits : header.phnum < 2 ^ 16) :
    readLe (header.bytes32 ++ rest) 44 2 = header.phnum := by
  simp only [FileHeader.bytes32, List.append_assoc, readLe_skip ident32_length,
    readLe_skip (length_le _ _), Nat.reduceLeDiff, Nat.reduceSub]
  exact readLe_here_le (by omega)

/-- The number of section headers of an ELF32 file header reads back, when it fits in 16 bits. -/
public theorem _root_.Millipede.Elf.FileHeader.read_shnum32 (header : FileHeader)
    (rest : List UInt8) (fits : header.shnum < 2 ^ 16) :
    readLe (header.bytes32 ++ rest) 48 2 = header.shnum := by
  simp only [FileHeader.bytes32, List.append_assoc, readLe_skip ident32_length,
    readLe_skip (length_le _ _), Nat.reduceLeDiff, Nat.reduceSub]
  exact readLe_here_le (by omega)

/-- The index of the section names' table of an ELF32 file header reads back, when it fits in
16 bits. -/
public theorem _root_.Millipede.Elf.FileHeader.read_shstrndx32 (header : FileHeader)
    (rest : List UInt8) (fits : header.shstrndx < 2 ^ 16) :
    readLe (header.bytes32 ++ rest) 50 2 = header.shstrndx := by
  simp only [FileHeader.bytes32, List.append_assoc, readLe_skip ident32_length,
    readLe_skip (length_le _ _), Nat.reduceLeDiff, Nat.reduceSub]
  exact readLe_here_le (by omega)

/-! ## Program headers -/

/-- The program header the writer gives a placed segment, as the loader reads it. -/
@[expose] public def _root_.Millipede.Obj.PlacedSegment.header (placed : PlacedSegment) : ProgramHeader :=
  { type := ptLoad, flags := segmentFlags placed.segment.kind, offset := placed.offset,
    vaddr := placed.segment.vaddr, fileSize := placed.segment.bytes.length,
    memSize := placed.segment.memSize }

/-- The program header of the stack, as the loader reads it. -/
@[expose] public def stackHeader : ProgramHeader :=
  { type := ptGnuStack, flags := 6, offset := 0, vaddr := 0, fileSize := 0, memSize := 0 }

/-- The numbers of a placed segment's program header fit in 64 bits. This is proof-only
evidence. -/
structure HeaderFits (placed : PlacedSegment) : Prop where
  /-- the segment's offset in the file -/
  offset : placed.offset < 2 ^ 64
  /-- the segment's address -/
  vaddr : placed.segment.vaddr < 2 ^ 64
  /-- the number of the segment's bytes in the file -/
  fileSize : placed.segment.bytes.length < 2 ^ 64
  /-- the segment's size in memory -/
  memSize : placed.segment.memSize < 2 ^ 64

/-- The program header of a segment reads back, whatever bytes follow it, when its numbers fit in
64 bits. -/
theorem readProgramHeader_load (placed : PlacedSegment) (fits : HeaderFits placed)
    (rest : List UInt8) : readProgramHeader (loadHeaderBytes placed ++ rest) 0 = placed.header := by
  obtain ⟨offset, vaddr, fileSize, memSize⟩ := fits
  have flags : segmentFlags placed.segment.kind < 2 ^ 32 := by cases placed.segment.kind <;> decide
  have pt : ptLoad < 2 ^ 32 := by decide
  simp only [readProgramHeader, loadHeaderBytes, List.append_assoc, PlacedSegment.header,
    Nat.zero_add, readLe_skip (length_le _ _), Nat.reduceLeDiff, Nat.reduceSub, Nat.le_refl,
    Nat.sub_self]
  rw [readLe_here_le (by omega), readLe_here_le (by omega), readLe_here_le (by omega),
    readLe_here_le (by omega), readLe_here_le (by omega), readLe_here_le (by omega)]

/-- The program header of the stack reads back. -/
theorem readProgramHeader_stack (rest : List UInt8) :
    readProgramHeader (stackHeaderBytes ++ rest) 0 = stackHeader := by
  simp [readProgramHeader, readLe_eq, stackHeaderBytes, drop_le_append, take_le_append, leValue_le,
    stackHeader, ptGnuStack, zeros, Core.Layout.bytesToNat]

/-- The numbers of a placed segment's ELF32 program header fit in 32 bits. This is proof-only
evidence. -/
structure HeaderFits32 (placed : PlacedSegment) : Prop where
  /-- the segment's offset in the file -/
  offset : placed.offset < 2 ^ 32
  /-- the segment's address -/
  vaddr : placed.segment.vaddr < 2 ^ 32
  /-- the number of the segment's bytes in the file -/
  fileSize : placed.segment.bytes.length < 2 ^ 32
  /-- the segment's size in memory -/
  memSize : placed.segment.memSize < 2 ^ 32

/-- The ELF32 program header of a segment reads back, whatever bytes follow it, when its numbers
fit in 32 bits. -/
theorem readProgramHeader32_load (placed : PlacedSegment) (fits : HeaderFits32 placed)
    (rest : List UInt8) :
    readProgramHeader32 (loadHeaderBytes32 placed ++ rest) 0 = placed.header := by
  obtain ⟨offset, vaddr, fileSize, memSize⟩ := fits
  have flags : segmentFlags placed.segment.kind < 2 ^ 32 := by cases placed.segment.kind <;> decide
  have pt : ptLoad < 2 ^ 32 := by decide
  simp only [readProgramHeader32, loadHeaderBytes32, List.append_assoc, PlacedSegment.header,
    Nat.zero_add, readLe_skip (length_le _ _), Nat.reduceLeDiff, Nat.reduceSub, Nat.le_refl,
    Nat.sub_self]
  rw [readLe_here_le (by omega), readLe_here_le (by omega), readLe_here_le (by omega),
    readLe_here_le (by omega), readLe_here_le (by omega), readLe_here_le (by omega)]

/-- The ELF32 program header of the stack reads back. -/
theorem readProgramHeader32_stack (rest : List UInt8) :
    readProgramHeader32 (stackHeaderBytes32 ++ rest) 0 = stackHeader := by
  simp [readProgramHeader32, readLe_eq, stackHeaderBytes32, drop_le_append, take_le_append,
    leValue_le, stackHeader, ptGnuStack, zeros, Core.Layout.bytesToNat]

/-! ## Where the writer puts the segments -/

/-- The file offset of the first segment's bytes, after the file header and the program
headers. -/
@[expose] public def segmentsStart (image : Image) : Nat :=
  fileHeaderSize + (image.segments.length + 1) * programHeaderSize

/-- The segments of an image as the writer places them in the file. -/
@[expose] public def placedSegments (image : Image) : List PlacedSegment :=
  placeSegments pageSize (segmentsStart image) image.segments

/-- The file header the writer gives an image. -/
@[expose] public def executableHeader (image : Image) : FileHeader :=
  { fileType := if image.positionIndependent then 3 else 2, machine := image.machine,
    entry := image.entry, phoff := fileHeaderSize, phnum := image.segments.length + 1, shoff := 0,
    shnum := 0, shstrndx := 0 }

/-- The bytes the writer puts before the first segment: the file header and the program
headers. -/
@[expose] public def executablePrefix (image : Image) : List UInt8 :=
  (executableHeader image).bytes ++ ((placedSegments image).map loadHeaderBytes).flatten ++
    stackHeaderBytes

/-- An executable is its headers followed by its segments. -/
theorem executableBytes_eq (image : Image) :
    executableBytes64 image =
      executablePrefix image ++ segmentBodies (segmentsStart image) (placedSegments image) :=
  (rfl)

/-- An executable starts with its file header. -/
public theorem executableBytes_header (image : Image) :
    executableBytes64 image =
      (executableHeader image).bytes ++
        (((placedSegments image).map loadHeaderBytes).flatten ++ stackHeaderBytes ++
          segmentBodies (segmentsStart image) (placedSegments image)) := by
  simp [executableBytes_eq, executablePrefix]

/-- A program header takes `programHeaderSize` bytes. -/
public theorem loadHeaderBytes_length (placed : PlacedSegment) :
    (loadHeaderBytes placed).length = programHeaderSize := by
  simp [loadHeaderBytes, length_le, programHeaderSize]

/-- The headers of an executable end where its segments start. -/
public theorem executablePrefix_length (image : Image) :
    (executablePrefix image).length = segmentsStart image := by
  simp [executablePrefix, FileHeader.bytes_length, stackHeaderBytes, length_le, zeros,
    length_flatten_records _ loadHeaderBytes_length, placedSegments, segmentsStart,
    placeSegments_length, fileHeaderSize, programHeaderSize]
  omega

/-- The bytes of each placed segment lie in the file at the segment's offset. -/
public theorem executableBytes_segment {image : Image} {placed : PlacedSegment}
    (mem : placed ∈ placedSegments image) :
    ∃ before tail : List UInt8,
      executableBytes64 image = before ++ placed.segment.bytes ++ tail ∧
        before.length = placed.offset := by
  obtain ⟨before, tail, split, length⟩ := segmentBodies_split (by decide) mem
  refine ⟨executablePrefix image ++ before, tail, ?_, ?_⟩
  · rw [executableBytes_eq, placedSegments, split]; simp
  · simp [executablePrefix_length]; omega

/-- The file offset of the first segment's bytes in an ELF32 executable. -/
@[expose] public def segmentsStart32 (image : Image) : Nat :=
  fileHeaderSize32 + (image.segments.length + 1) * programHeaderSize32

/-- The segments of an image as the ELF32 writer places them in the file. -/
@[expose] public def placedSegments32 (image : Image) : List PlacedSegment :=
  placeSegments pageSize (segmentsStart32 image) image.segments

/-- The file header the ELF32 writer gives an image. -/
@[expose] public def executableHeader32 (image : Image) : FileHeader :=
  { fileType := if image.positionIndependent then 3 else 2, machine := image.machine,
    entry := image.entry, phoff := fileHeaderSize32, phnum := image.segments.length + 1,
    shoff := 0, shnum := 0, shstrndx := 0 }

/-- The bytes the ELF32 writer puts before the first segment. -/
@[expose] public def executablePrefix32 (image : Image) : List UInt8 :=
  (executableHeader32 image).bytes32 ++
    ((placedSegments32 image).map loadHeaderBytes32).flatten ++
    stackHeaderBytes32

/-- An ELF32 executable is its headers followed by its segments. -/
theorem executableBytes32_eq (image : Image) :
    executableBytes32 image =
      executablePrefix32 image ++ segmentBodies (segmentsStart32 image) (placedSegments32 image) :=
  (rfl)

/-- An ELF32 executable starts with its file header. -/
public theorem executableBytes32_header (image : Image) :
    executableBytes32 image =
      (executableHeader32 image).bytes32 ++
        (((placedSegments32 image).map loadHeaderBytes32).flatten ++ stackHeaderBytes32 ++
          segmentBodies (segmentsStart32 image) (placedSegments32 image)) := by
  simp [executableBytes32_eq, executablePrefix32]

/-- An ELF32 program header takes `programHeaderSize32` bytes. -/
public theorem loadHeaderBytes32_length (placed : PlacedSegment) :
    (loadHeaderBytes32 placed).length = programHeaderSize32 := by
  simp [loadHeaderBytes32, length_le, programHeaderSize32]

/-- The headers of an ELF32 executable end where its segments start. -/
public theorem executablePrefix32_length (image : Image) :
    (executablePrefix32 image).length = segmentsStart32 image := by
  simp [executablePrefix32, FileHeader.bytes32_length, stackHeaderBytes32, length_le, zeros,
    length_flatten_records _ loadHeaderBytes32_length, placedSegments32, segmentsStart32,
    placeSegments_length, fileHeaderSize32, programHeaderSize32]
  omega

/-- The bytes of each placed segment lie in the ELF32 file at the segment's offset. -/
public theorem executableBytes32_segment {image : Image} {placed : PlacedSegment}
    (mem : placed ∈ placedSegments32 image) :
    ∃ before tail : List UInt8,
      executableBytes32 image = before ++ placed.segment.bytes ++ tail ∧
        before.length = placed.offset := by
  obtain ⟨before, tail, split, length⟩ := segmentBodies_split (by decide) mem
  refine ⟨executablePrefix32 image ++ before, tail, ?_, ?_⟩
  · rw [executableBytes32_eq, placedSegments32, split]; simp
  · simp [executablePrefix32_length]; omega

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
  entry : image.entry < if image.machine.is32Bit then 2 ^ 32 else 2 ^ 64
  /-- the program headers, one per segment and one for the stack, number fewer than `2^16` -/
  count : image.segments.length + 1 < 2 ^ 16
  /-- each segment's address and memory size fit in a word -/
  segments :
    ∀ segment ∈ image.segments,
      segment.vaddr < (if image.machine.is32Bit then 2 ^ 32 else 2 ^ 64) ∧
        segment.memSize < (if image.machine.is32Bit then 2 ^ 32 else 2 ^ 64)
  /-- the segment sizes keep every file offset and file size within range -/
  bytes :
    if image.machine.is32Bit then
      (image.segments.map fun segment => segment.bytes.length + pageSize).sum +
          fileHeaderSize32 + (image.segments.length + 1) * programHeaderSize32 <
        2 ^ 32
    else ∀ segment ∈ image.segments, segment.bytes.length < 2 ^ 47

/-- The file the writer gives for an image that fits is shorter than `2^32` (32-bit) or `2^64`
(64-bit) bytes. -/
public theorem ImageFits.file {image : Image} (fits : ImageFits image) :
    (executableBytes image).length < if image.machine.is32Bit then 2 ^ 32 else 2 ^ 64 := by
  by_cases h32 : image.machine.is32Bit
  · simp only [executableBytes, h32, ite_true]
    have bodies := segmentBodies_length_le_sum (by decide : 0 < pageSize) (segmentsStart32 image)
      image.segments
    have hBytes := fits.bytes
    simp only [h32, ite_true] at hBytes
    rw [executableBytes32_eq, List.length_append, executablePrefix32_length]
    simp only [placedSegments32, segmentsStart32] at bodies ⊢
    omega
  · simp only [executableBytes, h32, Bool.false_eq_true, ite_false]
    have hBytes := fits.bytes
    simp only [h32, Bool.false_eq_true, ite_false] at hBytes
    have bodies :=
      segmentBodies_length_le (by decide : 0 < pageSize) (segmentsStart image) image.segments
        (fun segment mem => Nat.le_of_lt (hBytes segment mem))
    have count := fits.count
    rw [executableBytes_eq, List.length_append, executablePrefix_length]
    simp only [placedSegments, segmentsStart, fileHeaderSize, programHeaderSize, pageSize] at bodies ⊢
    have := Nat.mul_le_mul_right (2 ^ 47 + 4096) (Nat.le_of_lt count); omega

/-- A program header reads the same from the bytes after its offset. -/
public theorem readProgramHeader_drop (file : List UInt8) (offset : Nat) :
    readProgramHeader file offset = readProgramHeader (file.drop offset) 0 := by
  simp [readProgramHeader, readLe_eq, List.drop_drop]

/-- The program header of a segment of a 64-bit image that fits reads back. -/
theorem readProgramHeader_placed {image : Image} (h64 : image.machine.is32Bit = false)
    (fits : ImageFits image) {placed : PlacedSegment} (mem : placed ∈ placedSegments image) :
    ∀ rest, readProgramHeader (loadHeaderBytes placed ++ rest) 0 = placed.header := fun rest => by
  obtain ⟨before, tail, split, length⟩ := executableBytes_segment mem
  have short := fits.file; rw [executableBytes, h64] at short
  simp only [Bool.false_eq_true, ite_false] at short
  rw [split] at short; simp at short
  have inImage : placed.segment ∈ image.segments := by
    rw [← placeSegments_segments pageSize (segmentsStart image) image.segments]
    exact List.mem_map_of_mem mem
  have seg := fits.segments _ inImage
  simp only [h64, Bool.false_eq_true, ite_false] at seg
  exact readProgramHeader_load placed ⟨by omega, seg.1, by omega, seg.2⟩ rest

/-- The program headers of the file the 64-bit writer gives read back as one per segment and the
stack's. Each header is found in the table with `drop_flatten_records`. -/
public theorem programHeaders_executableBytes {image : Image} (h64 : image.machine.is32Bit = false)
    (fits : ImageFits image) :
    (List.range (image.segments.length + 1)).map
        (fun i =>
          readProgramHeader (executableBytes64 image) (fileHeaderSize + i * programHeaderSize)) =
      (placedSegments image).map PlacedSegment.header ++ [stackHeader] := by
  have count : (placedSegments image).length = image.segments.length := placeSegments_length _ _ _
  apply List.ext_getElem (by simp [count])
  intro i inRange _
  simp only [List.getElem_map, List.getElem_range]
  rw [readProgramHeader_drop, executableBytes_header, drop_fileHeader, List.append_assoc]
  simp only [List.length_map, List.length_range] at inRange
  by_cases last : i = image.segments.length
  · subst last
    rw [List.drop_left' (by rw [length_flatten_records _ loadHeaderBytes_length, count]),
      readProgramHeader_stack, List.getElem_append_right (by simp [count])]
    simp [count]
  · have before : i < (placedSegments image).length := by omega
    rw [drop_flatten_records _ loadHeaderBytes_length _ _ before,
      readProgramHeader_placed h64 fits (List.getElem_mem before),
      List.getElem_append_left (by simpa using before)]
    simp

/-- An ELF32 program header reads the same from the bytes after its offset. -/
public theorem readProgramHeader32_drop (file : List UInt8) (offset : Nat) :
    readProgramHeader32 file offset = readProgramHeader32 (file.drop offset) 0 := by
  simp [readProgramHeader32, readLe_eq, List.drop_drop]

/-- The ELF32 program header of a segment of a 32-bit image that fits reads back. -/
theorem readProgramHeader32_placed {image : Image} (h32 : image.machine.is32Bit = true)
    (fits : ImageFits image) {placed : PlacedSegment} (mem : placed ∈ placedSegments32 image) :
    ∀ rest, readProgramHeader32 (loadHeaderBytes32 placed ++ rest) 0 = placed.header :=
  fun rest => by
  obtain ⟨before, tail, split, length⟩ := executableBytes32_segment mem
  have short := fits.file; rw [executableBytes, h32] at short; simp only [ite_true] at short
  rw [split] at short; simp at short
  have inImage : placed.segment ∈ image.segments := by
    rw [← placeSegments_segments pageSize (segmentsStart32 image) image.segments]
    exact List.mem_map_of_mem mem
  have seg := fits.segments _ inImage
  simp only [h32, ite_true] at seg
  exact readProgramHeader32_load placed ⟨by omega, seg.1, by omega, seg.2⟩ rest

/-- The program headers of the file the ELF32 writer gives read back as one per segment and the
stack's. -/
public theorem programHeaders_executableBytes32 {image : Image} (h32 : image.machine.is32Bit = true)
    (fits : ImageFits image) :
    (List.range (image.segments.length + 1)).map
        (fun i =>
          readProgramHeader32 (executableBytes32 image)
            (fileHeaderSize32 + i * programHeaderSize32)) =
      (placedSegments32 image).map PlacedSegment.header ++ [stackHeader] := by
  have count : (placedSegments32 image).length = image.segments.length :=
    placeSegments_length _ _ _
  apply List.ext_getElem (by simp [count])
  intro i inRange _
  simp only [List.getElem_map, List.getElem_range]
  rw [readProgramHeader32_drop, executableBytes32_header, drop_fileHeader32, List.append_assoc]
  simp only [List.length_map, List.length_range] at inRange
  by_cases last : i = image.segments.length
  · subst last
    rw [List.drop_left' (by rw [length_flatten_records _ loadHeaderBytes32_length, count]),
      readProgramHeader32_stack, List.getElem_append_right (by simp [count])]
    simp [count]
  · have before : i < (placedSegments32 image).length := by omega
    rw [drop_flatten_records _ loadHeaderBytes32_length _ _ before,
      readProgramHeader32_placed h32 fits (List.getElem_mem before),
      List.getElem_append_left (by simpa using before)]
    simp

/-! ## A successful load -/

/-- When the ELF64 loader succeeds on a file, the stack passes `checkStack`, and the state it gives
maps each loadable program header and starts at the entry plus the bias. -/
theorem load64_ok {machine : Machine} {config : LoadConfig} {file : List UInt8} {loaded : Loaded}
    (loads : load64 machine config file = .ok loaded) :
    let bias : Nat := if readLe file 16 2 = 3 then config.loadBias else 0
    let headers : List ProgramHeader :=
      (List.range (readLe file 56 2)).map fun i =>
        readProgramHeader file (readLe file 32 8 + i * programHeaderSize)
    checkStack 0 config = .ok () ∧
      loaded =
        Loaded.ofSegments config
          ((headers.filter fun header => header.type = ptLoad).map (segmentMapping file bias))
          (bias + readLe file 24 8) := by
  unfold load64 at loads
  simp only [ite_eq_ok, bind_eq_ok, throw_eq_ok, false_and, exists_false, and_false,
    false_or] at loads
  obtain ⟨-, -, -, -, -, -, -, -, _, checked, -, final⟩ := loads
  simp only [pure, Except.pure, Except.ok.injEq] at final
  exact ⟨checked, final.symm⟩

/-- When the ELF32 loader succeeds on a file, the stack passes `checkStack`, and the state it gives
maps each loadable program header and starts at the entry plus the bias. -/
theorem load32_ok {machine : Machine} {config : LoadConfig} {file : List UInt8} {loaded : Loaded}
    (loads : load32 machine config file = .ok loaded) :
    let bias : Nat := if readLe file 16 2 = 3 then config.loadBias else 0
    let headers : List ProgramHeader :=
      (List.range (readLe file 44 2)).map fun i =>
        readProgramHeader32 file (readLe file 28 4 + i * programHeaderSize32)
    checkStack 0 config (2 ^ 32 - 1) = .ok () ∧
      loaded =
        Loaded.ofSegments config
          ((headers.filter fun header => header.type = ptLoad).map (segmentMapping file bias))
          (bias + readLe file 24 4) := by
  unfold load32 at loads
  simp only [ite_eq_ok, bind_eq_ok, throw_eq_ok, false_and, exists_false, and_false,
    false_or] at loads
  obtain ⟨-, -, -, -, -, -, -, -, _, checked, -, final⟩ := loads
  simp only [pure, Except.pure, Except.ok.injEq] at final
  exact ⟨checked, final.symm⟩

/-- Every state the ELF loader gives places the stack. -/
public theorem load_stackPlaced {machine : Machine} {config : LoadConfig} {file : List UInt8}
    {loaded : Loaded} (loads : load machine config file = .ok loaded) :
    StackPlaced 0 config loaded (if machine.is32Bit then 2 ^ 32 - 1 else 2 ^ 47) := by
  by_cases h32 : machine.is32Bit
  · simp only [load, h32, ite_true] at loads ⊢
    exact (load32_ok loads).2 ▸ stackPlaced_ofSegments (load32_ok loads).1 _ _
  · simp only [load, h32, Bool.false_eq_true, ite_false] at loads ⊢
    exact (load64_ok loads).2 ▸ stackPlaced_ofSegments (load64_ok loads).1 _ _

/-- The ELF64 loader maps the segments the program headers of the file name as `imageMapping`
does. -/
theorem segmentMappings_executableBytes (image : Image) (bias : Nat) :
    ((placedSegments image).map PlacedSegment.header).map
        (segmentMapping (executableBytes64 image) bias) =
      image.segments.map (imageMapping bias) := by
  conv =>
    rhs; rw [← placeSegments_segments pageSize (segmentsStart image) image.segments]
  simp only [List.map_map]
  apply List.map_congr_left
  intro placed mem
  obtain ⟨before, tail, split, length⟩ := executableBytes_segment mem
  cases kind : placed.segment.kind <;>
    simp [segmentMapping, imageMapping, PlacedSegment.header, split, ← length, segmentFlags, kind]

/-- The ELF32 loader maps the segments the program headers of the file name as `imageMapping`
does. -/
theorem segmentMappings_executableBytes32 (image : Image) (bias : Nat) :
    ((placedSegments32 image).map PlacedSegment.header).map
        (segmentMapping (executableBytes32 image) bias) =
      image.segments.map (imageMapping bias) := by
  conv =>
    rhs; rw [← placeSegments_segments pageSize (segmentsStart32 image) image.segments]
  simp only [List.map_map]
  apply List.map_congr_left
  intro placed mem
  obtain ⟨before, tail, split, length⟩ := executableBytes32_segment mem
  cases kind : placed.segment.kind <;>
    simp [segmentMapping, imageMapping, PlacedSegment.header, split, ← length, segmentFlags, kind]

/-- The file type the writer gives an executable is `ET_DYN` when the image is position independent
and `ET_EXEC` otherwise. -/
theorem executableBytes_fileType (image : Image) :
    readLe (executableBytes image) 16 2 = if image.positionIndependent then 3 else 2 := by
  by_cases h32 : image.machine.is32Bit
  · simp only [executableBytes, h32, ite_true]
    rw [executableBytes32_header,
      FileHeader.read_fileType32 _ _
        (by
          simp only [executableHeader32]; split <;> decide)]
    rfl
  · simp only [executableBytes, h32, Bool.false_eq_true, ite_false]
    rw [executableBytes_header,
      FileHeader.read_fileType _ _
        (by
          simp only [executableHeader]; split <;> decide)]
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
  have loadsOnly :
      ((placedSegments image).map PlacedSegment.header ++ [stackHeader]).filter
          (fun header => header.type = ptLoad) =
        (placedSegments image).map PlacedSegment.header := by
      simp [List.filter_append, stackHeader, ptLoad, ptGnuStack, PlacedSegment.header]
  have bias :
      (if (if image.positionIndependent then 3 else 2) = 3 then config.loadBias else 0) =
        if image.positionIndependent then config.loadBias else 0 := by
      cases image.positionIndependent <;> rfl
  by_cases h32 : image.machine.is32Bit
  · simp only [load, executableBytes, h32, ite_true] at loads
    have phoff : readLe (executableBytes32 image) 28 4 = fileHeaderSize32 :=
      executableBytes32_header image ▸
        FileHeader.read_phoff32 _ _ (by simp [executableHeader32, fileHeaderSize32])
    have phnum : readLe (executableBytes32 image) 44 2 = image.segments.length + 1 :=
      executableBytes32_header image ▸ FileHeader.read_phnum32 _ _ fits.count
    have hEntry := fits.entry; simp only [h32, ite_true] at hEntry
    have entry : readLe (executableBytes32 image) 24 4 = image.entry :=
      executableBytes32_header image ▸ FileHeader.read_entry32 _ _ hEntry
    have loadsOnly32 :
      ((placedSegments32 image).map PlacedSegment.header ++ [stackHeader]).filter
          (fun header => header.type = ptLoad) =
        (placedSegments32 image).map PlacedSegment.header := by
      simp [List.filter_append, stackHeader, ptLoad, ptGnuStack, PlacedSegment.header]
    have shape := (load32_ok loads).2
    have ft : readLe (executableBytes32 image) 16 2 = if image.positionIndependent then 3 else 2 := by
      have := executableBytes_fileType image
      simp only [executableBytes, h32, ite_true] at this
      exact this
    simp only [ft, phoff, phnum, entry, programHeaders_executableBytes32 h32 fits, loadsOnly32,
      bias, segmentMappings_executableBytes32] at shape
    rw [Loaded.ofImage_of_imports fits.imports]; exact shape
  · simp only [load, executableBytes, h32, Bool.false_eq_true, ite_false] at loads
    have phoff : readLe (executableBytes64 image) 32 8 = fileHeaderSize :=
      executableBytes_header image ▸
        FileHeader.read_phoff _ _ (by simp [executableHeader, fileHeaderSize])
    have phnum : readLe (executableBytes64 image) 56 2 = image.segments.length + 1 :=
      executableBytes_header image ▸ FileHeader.read_phnum _ _ fits.count
    have hEntry := fits.entry; simp only [h32, Bool.false_eq_true, ite_false] at hEntry
    have entry : readLe (executableBytes64 image) 24 8 = image.entry :=
      executableBytes_header image ▸ FileHeader.read_entry _ _ hEntry
    have shape := (load64_ok loads).2
    have ft : readLe (executableBytes64 image) 16 2 = if image.positionIndependent then 3 else 2 := by
      have := executableBytes_fileType image
      simp only [executableBytes, h32, Bool.false_eq_true, ite_false] at this
      exact this
    simp only [ft, phoff, phnum, entry,
      programHeaders_executableBytes (Bool.eq_false_iff.mpr h32) fits, loadsOnly, bias,
      segmentMappings_executableBytes] at shape
    rw [Loaded.ofImage_of_imports fits.imports]; exact shape

/-- **The loader refuses a load bias that is not page aligned**, so the bias of a position
independent executable that loads is a multiple of the page size. -/
public theorem load_bias_aligned {machine : Machine} {config : LoadConfig} {image : Image}
    {loaded : Loaded}
    (loads : (ObjectFormat.elf machine).load config (executableBytes image) = .ok loaded)
    (independent : image.positionIndependent = true) : config.loadBias % pageSize = 0 := by
  have ft : readLe (executableBytes image) 16 2 = 3 := by
    rw [executableBytes_fileType, independent]; rfl
  by_cases h32 : machine.is32Bit
  · unfold ObjectFormat.elf load load32 at loads
    simp only [h32, ite_true, ite_eq_ok, bind_eq_ok, throw_eq_ok, false_and, exists_false,
      and_false, false_or] at loads
    obtain ⟨-, -, -, -, aligned, -⟩ := loads
    simpa [ft] using aligned
  · unfold ObjectFormat.elf load load64 at loads
    simp only [h32, Bool.false_eq_true, ite_false, ite_eq_ok, bind_eq_ok, throw_eq_ok, false_and,
      exists_false, and_false, false_or] at loads
    obtain ⟨-, -, -, -, aligned, -⟩ := loads
    simpa [ft] using aligned

/-- An image `imageFits` accepts fits the fields of its ELF executable. -/
public theorem imageFits_fits {image : Image} (fits : imageFits image = true) : ImageFits image := by
  by_cases h32 : image.machine.is32Bit
  · simp only [imageFits, h32, ite_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.isEmpty_iff] at fits
    exact
      ⟨fits.1.1.1.1, by simp only [h32, ite_true]; exact fits.1.1.1.2, fits.1.1.2,
        fun segment mem => by
          simp only [h32, ite_true]
          exact ⟨(fits.2 segment mem).1, (fits.2 segment mem).2⟩,
        by simp only [h32, ite_true]; exact fits.1.2⟩
  · simp only [imageFits, h32, Bool.false_eq_true, ite_false, Bool.and_eq_true,
      decide_eq_true_eq, List.all_eq_true, List.isEmpty_iff] at fits
    exact
      ⟨fits.1.1.1, by simp only [h32, Bool.false_eq_true, ite_false]; exact fits.1.1.2, fits.1.2,
        fun segment mem => by
          simp only [h32, Bool.false_eq_true, ite_false]
          exact ⟨(fits.2 segment mem).1.1, (fits.2 segment mem).1.2⟩,
        by
          simp only [h32, Bool.false_eq_true, ite_false]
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
          mapping.region.base + mapping.region.size ≤
            (if machine.is32Bit then 2 ^ 32 - 1 else 2 ^ 47) := by
  by_cases h32 : machine.is32Bit
  · unfold ObjectFormat.elf load load32 at loads
    simp only [h32, ite_true, ite_eq_ok, bind_eq_ok, throw_eq_ok, false_and, exists_false,
      and_false, false_or] at loads
    simp only [h32, ite_true]
    obtain ⟨-, -, -, -, -, _, loop, -, _, checked, disjoint, final⟩ := loads
    simp only [pure, Except.pure, Except.ok.injEq] at final
    subst final
    refine ⟨by simpa using disjoint, ?_⟩
    have each :=
      forIn_each_ok
        (fun header result ok => by
          simp only [ite_eq_ok, bind_eq_ok, throw_eq_ok, false_and, exists_false, and_false,
            false_or, pure, Except.pure, Except.ok.injEq] at ok
          exact ok.2.2.2.symm)
        loop
    have stack := stackPlaced_ofSegments checked [] 0
    intro mapping member
    simp only [Loaded.ofSegments, List.mem_append, List.mem_map, List.mem_singleton] at member
    rcases member with ⟨header, headerMem, rfl⟩ | rfl
    · obtain ⟨result, ok⟩ := each header headerMem
      simp only [ite_eq_ok, bind_eq_ok, throw_eq_ok, false_and, exists_false, and_false, false_or,
        pure, Except.pure, Except.ok.injEq] at ok
      simp only [segmentMapping, List.length_take, List.length_drop]
      omega
    · simp only [stackMapping, List.length_nil]
      have := stack.2.1; have := stack.2.2.1.2
      omega
  · unfold ObjectFormat.elf load load64 at loads
    simp only [h32, Bool.false_eq_true, ite_false, ite_eq_ok, bind_eq_ok, throw_eq_ok, false_and,
      exists_false, and_false, false_or] at loads
    simp only [h32, Bool.false_eq_true, ite_false]
    obtain ⟨-, -, -, -, -, _, loop, -, _, checked, disjoint, final⟩ := loads
    simp only [pure, Except.pure, Except.ok.injEq] at final
    subst final
    refine ⟨by simpa using disjoint, ?_⟩
    have each :=
      forIn_each_ok
        (fun header result ok => by
          simp only [ite_eq_ok, bind_eq_ok, throw_eq_ok, false_and, exists_false, and_false,
            false_or, pure, Except.pure, Except.ok.injEq] at ok
          exact ok.2.2.2.symm)
        loop
    have stack := stackPlaced_ofSegments checked [] 0
    intro mapping member
    simp only [Loaded.ofSegments, List.mem_append, List.mem_map, List.mem_singleton] at member
    rcases member with ⟨header, headerMem, rfl⟩ | rfl
    · obtain ⟨result, ok⟩ := each header headerMem
      simp only [ite_eq_ok, bind_eq_ok, throw_eq_ok, false_and, exists_false, and_false, false_or,
        pure, Except.pure, Except.ok.injEq] at ok
      simp only [segmentMapping, List.length_take, List.length_drop]
      omega
    · simp only [stackMapping, List.length_nil]
      have := stack.2.1; have := stack.2.2.1.2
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
    · have := disjoint.1 other otherRest; simp [overlap_of_contains inRegion inOther] at this
    · have := disjoint.1 region regionRest; simp [overlap_of_contains inOther inRegion] at this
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
            simp only [List.mem_map, List.mem_append]; exact ⟨mapping, Or.inl inRest, rfl⟩)
      have notFirst : first.region.contains addr = false := by
        cases holds : first.region.contains addr
        · rfl
        · simp [overlap_of_contains holds inside] at apart
      simp only [notFirst, Bool.false_eq_true, ite_false];
      exact placeBytes_at disjoint.2 inRest inside

end Millipede.Loader

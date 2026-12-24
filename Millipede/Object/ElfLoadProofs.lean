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
    executableBytes image =
      executablePrefix image ++ segmentBodies (segmentsStart image) (placedSegments image) :=
  (rfl)

/-- An executable starts with its file header. -/
public theorem executableBytes_header (image : Image) :
    executableBytes image =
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
      executableBytes image = before ++ placed.segment.bytes ++ tail ∧
        before.length = placed.offset := by
  obtain ⟨before, tail, split, length⟩ := segmentBodies_split (by decide) mem
  refine ⟨executablePrefix image ++ before, tail, ?_, ?_⟩
  · rw [executableBytes_eq, placedSegments, split]; simp
  · simp [executablePrefix_length]; omega

/-- The numbers of an image fit the fields of the file the writer gives for it: the entry and
each segment's address and memory size fit in 64 bits, the number of program headers fits in 16
bits, and each segment holds fewer than `2^47` bytes in the file, which keeps every file offset
and file size below `2^64`. This is proof-only evidence. -/
public structure ImageFits (image : Image) : Prop where
  /-- the image imports nothing, which a static ELF executable cannot -/
  imports : image.imports = []
  /-- the entry address fits in 64 bits -/
  entry : image.entry < 2 ^ 64
  /-- the program headers, one per segment and one for the stack, number fewer than `2^16` -/
  count : image.segments.length + 1 < 2 ^ 16
  /-- each segment's address and memory size fit in 64 bits -/
  segments : ∀ segment ∈ image.segments, segment.vaddr < 2 ^ 64 ∧ segment.memSize < 2 ^ 64
  /-- each segment holds fewer than `2^47` bytes in the file -/
  bytes : ∀ segment ∈ image.segments, segment.bytes.length < 2 ^ 47

/-- The file the writer gives for an image that fits is shorter than `2^64` bytes. -/
public theorem ImageFits.file {image : Image} (fits : ImageFits image) :
    (executableBytes image).length < 2 ^ 64 := by
  have bodies :=
    segmentBodies_length_le (by decide : 0 < pageSize) (segmentsStart image) image.segments
      (fun segment mem => Nat.le_of_lt (fits.bytes segment mem))
  have count := fits.count
  rw [executableBytes_eq, List.length_append, executablePrefix_length]
  simp only [placedSegments, segmentsStart, fileHeaderSize, programHeaderSize, pageSize] at bodies ⊢
  have := Nat.mul_le_mul_right (2 ^ 47 + 4096) (Nat.le_of_lt count); omega

/-- A program header reads the same from the bytes after its offset. -/
public theorem readProgramHeader_drop (file : List UInt8) (offset : Nat) :
    readProgramHeader file offset = readProgramHeader (file.drop offset) 0 := by
  simp [readProgramHeader, readLe_eq, List.drop_drop]

/-- The program header of a segment of an image that fits reads back. -/
theorem readProgramHeader_placed {image : Image} (fits : ImageFits image) {placed : PlacedSegment}
    (mem : placed ∈ placedSegments image) :
    ∀ rest, readProgramHeader (loadHeaderBytes placed ++ rest) 0 = placed.header := fun rest => by
  obtain ⟨before, tail, split, length⟩ := executableBytes_segment mem
  have short := fits.file; rw [split] at short; simp at short
  have inImage : placed.segment ∈ image.segments := by
    rw [← placeSegments_segments pageSize (segmentsStart image) image.segments]
    exact List.mem_map_of_mem mem
  exact
    readProgramHeader_load placed
      ⟨by omega, (fits.segments _ inImage).1, by omega, (fits.segments _ inImage).2⟩ rest

/-- The program headers of the file the writer gives read back as one per segment and the
stack's. Each header is found in the table with `drop_flatten_records`. -/
public theorem programHeaders_executableBytes {image : Image} (fits : ImageFits image) :
    (List.range (image.segments.length + 1)).map
        (fun i =>
          readProgramHeader (executableBytes image) (fileHeaderSize + i * programHeaderSize)) =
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
      readProgramHeader_placed fits (List.getElem_mem before),
      List.getElem_append_left (by simpa using before)]
    simp

/-! ## A successful load -/

/-- When the loader succeeds on a file, the stack passes `checkStack`, and the state it gives maps
each loadable program header the file holds and starts at the entry the file header holds plus
the bias. The proof splits each check of `load` and keeps the branch that does not throw. -/
theorem load_ok {machine : Machine} {config : LoadConfig} {file : List UInt8} {loaded : Loaded}
    (loads : load machine config file = .ok loaded) :
    let bias : Nat := if readLe file 16 2 = 3 then config.loadBias else 0
    let headers : List ProgramHeader :=
      (List.range (readLe file 56 2)).map fun i =>
        readProgramHeader file (readLe file 32 8 + i * programHeaderSize)
    checkStack 0 config = .ok () ∧
      loaded =
        Loaded.ofSegments config
          ((headers.filter fun header => header.type = ptLoad).map (segmentMapping file bias))
          (bias + readLe file 24 8) := by
  unfold load at loads
  simp only [ite_eq_ok, bind_eq_ok, throw_eq_ok, false_and, exists_false, and_false,
    false_or] at loads
  obtain ⟨-, -, -, -, -, -, -, -, _, checked, -, final⟩ := loads
  simp only [pure, Except.pure, Except.ok.injEq] at final
  exact ⟨checked, final.symm⟩

/-- Every state the ELF loader gives places the stack. -/
public theorem load_stackPlaced {machine : Machine} {config : LoadConfig} {file : List UInt8}
    {loaded : Loaded} (loads : load machine config file = .ok loaded) :
    StackPlaced 0 config loaded :=
  (load_ok loads).2 ▸ stackPlaced_ofSegments (load_ok loads).1 _ _

/-- The loader maps the segments the program headers of the file name as `imageMapping` does. -/
theorem segmentMappings_executableBytes (image : Image) (bias : Nat) :
    ((placedSegments image).map PlacedSegment.header).map
        (segmentMapping (executableBytes image) bias) =
      image.segments.map (imageMapping bias) := by
  conv =>
    rhs; rw [← placeSegments_segments pageSize (segmentsStart image) image.segments]
  simp only [List.map_map]
  apply List.map_congr_left
  intro placed mem
  obtain ⟨before, tail, split, length⟩ := executableBytes_segment mem
  cases kind : placed.segment.kind <;>
    simp [segmentMapping, imageMapping, PlacedSegment.header, split, ← length, segmentFlags, kind]

/-- The file type the writer gives an executable is `ET_DYN` when the image is position independent
and `ET_EXEC` otherwise. -/
theorem executableBytes_fileType (image : Image) :
    readLe (executableBytes image) 16 2 = if image.positionIndependent then 3 else 2 := by
  rw [executableBytes_header,
    FileHeader.read_fileType _ _
      (by
        simp only [executableHeader]; split <;> decide)];
  rfl

/-- Loading the file the writer gives for an image whose numbers fit the file's fields gives the
state `Loaded.ofImage`: each segment of the image is mapped at its address plus the bias, with its
bytes, its memory size and its kind's permissions, after it the stack, and execution starts at
the image's entry plus the bias. The bias is the configuration's when the image is position
independent and zero otherwise. The proof reads every field `load_ok` names back from the file. -/
public theorem load_executableBytes {config : LoadConfig} {image : Image} (fits : ImageFits image) :
    ∀ loaded,
      load image.machine config (executableBytes image) = .ok loaded →
        loaded = Loaded.ofImage config image := by
  intro loaded loads
  have phoff : readLe (executableBytes image) 32 8 = fileHeaderSize :=
    executableBytes_header image ▸
      FileHeader.read_phoff _ _ (by simp [executableHeader, fileHeaderSize])
  have phnum : readLe (executableBytes image) 56 2 = image.segments.length + 1 :=
    executableBytes_header image ▸ FileHeader.read_phnum _ _ fits.count
  have entry : readLe (executableBytes image) 24 8 = image.entry :=
    executableBytes_header image ▸ FileHeader.read_entry _ _ fits.entry
  have loadsOnly :
    ((placedSegments image).map PlacedSegment.header ++ [stackHeader]).filter
        (fun header => header.type = ptLoad) =
      (placedSegments image).map PlacedSegment.header := by
    simp [List.filter_append, stackHeader, ptLoad, ptGnuStack, PlacedSegment.header]
  have bias :
    (if (if image.positionIndependent then 3 else 2) = 3 then config.loadBias else 0) =
      if image.positionIndependent then config.loadBias else 0 := by
    cases image.positionIndependent <;> rfl
  have shape := (load_ok loads).2
  simp only [executableBytes_fileType image, phoff, phnum, entry,
    programHeaders_executableBytes fits, loadsOnly, bias, segmentMappings_executableBytes] at shape
  rw [Loaded.ofImage_of_imports fits.imports]; exact shape

/-- **The loader refuses a load bias that is not page aligned**, so the bias of a position
independent executable that loads is a multiple of the page size. -/
public theorem load_bias_aligned {machine : Machine} {config : LoadConfig} {image : Image}
    {loaded : Loaded}
    (loads : (ObjectFormat.elf machine).load config (executableBytes image) = .ok loaded)
    (independent : image.positionIndependent = true) : config.loadBias % pageSize = 0 := by
  unfold ObjectFormat.elf load at loads
  simp only [ite_eq_ok, bind_eq_ok, throw_eq_ok, false_and, exists_false, and_false, false_or,
    executableBytes_fileType, independent] at loads
  obtain ⟨-, -, -, -, aligned, -⟩ := loads
  simpa using aligned

/-- An image `imageFits` accepts fits the fields of its ELF executable. -/
public theorem imageFits_fits {image : Image} (fits : imageFits image = true) : ImageFits image := by
  simp only [imageFits, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.isEmpty_iff] at fits
  exact
    ⟨fits.1.1.1, fits.1.1.2, fits.1.2, fun segment mem =>
      ⟨(fits.2 segment mem).1.1, (fits.2 segment mem).1.2⟩, fun segment mem =>
      (fits.2 segment mem).2⟩

/-- **What the loader of Linux checks of the mappings it gives**: no two of them overlap, and each
ends at or below `2^47` and holds no more bytes than it covers. The proof reads the checks of
`load` back, each segment's from the loop over the program headers. -/
public theorem load_mappings {machine : Machine} {config : LoadConfig} {file : List UInt8}
    {loaded : Loaded} (loads : (ObjectFormat.elf machine).load config file = .ok loaded) :
    disjointRegions (loaded.mappings.map Mapping.region) = true ∧
      ∀ mapping ∈ loaded.mappings,
        mapping.bytes.length ≤ mapping.region.size ∧
          mapping.region.base + mapping.region.size ≤ 2 ^ 47 := by
  unfold ObjectFormat.elf load at loads
  simp only [ite_eq_ok, bind_eq_ok, throw_eq_ok, false_and, exists_false, and_false,
    false_or] at loads
  obtain ⟨-, -, -, -, -, _, loop, -, _, checked, disjoint, final⟩ := loads
  simp only [pure, Except.pure, Except.ok.injEq] at final
  subst final
  refine ⟨by simpa using disjoint, ?_⟩
  have each :=
    forIn_each_ok
      (fun header result ok => by
        simp only [ite_eq_ok, bind_eq_ok, throw_eq_ok, false_and, exists_false, and_false, false_or,
          pure, Except.pure, Except.ok.injEq] at ok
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

module

public import Millipede.Object.Loader
public import Millipede.Object.LinkProofs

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

@[expose] public section

namespace Millipede.Loader

open Millipede.Obj Millipede.Elf

/-! ## Little-endian fields -/

/-- Reading `count` bytes little-endian from `offset` is Core's `bytesToNat` of the bytes there,
with bytes past the end of the file missing. -/
theorem readLe_eq (file : List UInt8) (offset count : Nat) :
    readLe file offset count = Core.Layout.bytesToNat ((file.drop offset).take count) := by
  induction count generalizing offset with
  | zero => simp [readLe, Core.Layout.bytesToNat]
  | succ count ih =>
    have shift : readLe file offset (count + 1) =
        (file.getD offset 0).toNat + 256 * readLe file (offset + 1) count := by
      have reorder : ∀ i : Nat, offset + 1 + i = offset + (i + 1) := by omega
      simp only [readLe, List.range_succ_eq_map, List.foldr_cons, List.foldr_map,
        Nat.succ_eq_add_one, reorder, Nat.add_zero]
      omega
    rw [shift, ih]
    rcases h : file.drop offset with _ | ⟨byte, rest⟩
    · simp at h
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : file.length ≤ offset),
        List.drop_eq_nil_of_le (by omega : file.length ≤ offset + 1), Core.Layout.bytesToNat]
    · have next : file.drop (offset + 1) = rest := by rw [← List.drop_drop, h]; rfl
      have first : file[offset]? = some byte := by rw [← List.head?_drop, h]; rfl
      simp [next, first, Core.Layout.bytesToNat]

/-- Dropping `n` bytes from a field of `count` bytes and what follows it, when `count ≤ n`. -/
theorem drop_le_append {count n : Nat} (value : Nat) (rest : List UInt8) (h : count ≤ n) :
    (le count value ++ rest).drop n = rest.drop (n - count) := by
  simp [List.drop_append, Linker.length_le, List.drop_eq_nil_of_le, h]

/-- The first `count` bytes of a field of `count` bytes and what follows it are the field. -/
theorem take_le_append (count value : Nat) (rest : List UInt8) :
    (le count value ++ rest).take count = le count value :=
  List.take_left' (Linker.length_le count value)

/-- A file header takes `fileHeaderSize` bytes. -/
theorem _root_.Millipede.Elf.FileHeader.bytes_length (header : FileHeader) :
    header.bytes.length = fileHeaderSize := by
  simp [FileHeader.bytes, Linker.length_le, ident, zeros, fileHeaderSize]

/-- What follows a file header starts at `fileHeaderSize`. -/
theorem drop_fileHeader (header : FileHeader) (rest : List UInt8) (k : Nat) :
    (header.bytes ++ rest).drop (fileHeaderSize + k) = rest.drop k := by
  rw [← header.bytes_length, List.drop_length_add_append]

/-- A file header starts with the ELF magic, class and byte order. -/
theorem _root_.Millipede.Elf.FileHeader.read_magic (header : FileHeader) (rest : List UInt8) :
    (header.bytes ++ rest).take 8 = ident.take 8 := by
  simp [FileHeader.bytes, ident, zeros]

/-- The file type of a file header reads back, when it fits in 16 bits. -/
theorem _root_.Millipede.Elf.FileHeader.read_fileType (header : FileHeader) (rest : List UInt8)
    (fits : header.fileType < 2 ^ 16) : readLe (header.bytes ++ rest) 16 2 = header.fileType := by
  simp_all [readLe_eq, FileHeader.bytes, ident, zeros, take_le_append, Linker.leValue_le]

/-- The machine of a file header reads back as its number. -/
theorem _root_.Millipede.Elf.FileHeader.read_machine (header : FileHeader) (rest : List UInt8) :
    readLe (header.bytes ++ rest) 18 2 = header.machine.number := by
  have fits : header.machine.number < 2 ^ 16 := by cases header.machine <;> decide
  simp [readLe_eq, FileHeader.bytes, ident, zeros, drop_le_append, take_le_append,
    Linker.leValue_le, fits]

/-- The entry of a file header reads back, when it fits in 64 bits. -/
theorem _root_.Millipede.Elf.FileHeader.read_entry (header : FileHeader) (rest : List UInt8)
    (fits : header.entry < 2 ^ 64) : readLe (header.bytes ++ rest) 24 8 = header.entry := by
  simp_all [readLe_eq, FileHeader.bytes, ident, zeros, drop_le_append, take_le_append,
    Linker.leValue_le]

/-- The program header offset of a file header reads back, when it fits in 64 bits. -/
theorem _root_.Millipede.Elf.FileHeader.read_phoff (header : FileHeader) (rest : List UInt8)
    (fits : header.phoff < 2 ^ 64) : readLe (header.bytes ++ rest) 32 8 = header.phoff := by
  simp_all [readLe_eq, FileHeader.bytes, ident, zeros, drop_le_append, take_le_append,
    Linker.leValue_le]

/-- The section header offset of a file header reads back, when it fits in 64 bits. -/
theorem _root_.Millipede.Elf.FileHeader.read_shoff (header : FileHeader) (rest : List UInt8)
    (fits : header.shoff < 2 ^ 64) : readLe (header.bytes ++ rest) 40 8 = header.shoff := by
  simp_all [readLe_eq, FileHeader.bytes, ident, zeros, drop_le_append, take_le_append,
    Linker.leValue_le]

/-- The number of program headers of a file header reads back, when it fits in 16 bits. -/
theorem _root_.Millipede.Elf.FileHeader.read_phnum (header : FileHeader) (rest : List UInt8)
    (fits : header.phnum < 2 ^ 16) : readLe (header.bytes ++ rest) 56 2 = header.phnum := by
  simp_all [readLe_eq, FileHeader.bytes, ident, zeros, drop_le_append, take_le_append,
    Linker.leValue_le]

/-- The number of section headers of a file header reads back, when it fits in 16 bits. -/
theorem _root_.Millipede.Elf.FileHeader.read_shnum (header : FileHeader) (rest : List UInt8)
    (fits : header.shnum < 2 ^ 16) : readLe (header.bytes ++ rest) 60 2 = header.shnum := by
  simp_all [readLe_eq, FileHeader.bytes, ident, zeros, drop_le_append, take_le_append,
    Linker.leValue_le]

/-- The index of the section names' table of a file header reads back, when it fits in 16
bits. -/
theorem _root_.Millipede.Elf.FileHeader.read_shstrndx (header : FileHeader) (rest : List UInt8)
    (fits : header.shstrndx < 2 ^ 16) : readLe (header.bytes ++ rest) 62 2 = header.shstrndx := by
  simp_all [readLe_eq, FileHeader.bytes, ident, zeros, drop_le_append, take_le_append,
    Linker.leValue_le]

/-! ## Tables of fixed-size records -/

/-- A table of records of `size` bytes each takes `size` bytes per record. -/
theorem length_flatten_records {α : Type} {size : Nat} (enc : α → List UInt8)
    (sized : ∀ item, (enc item).length = size) (items : List α) :
    (items.map enc).flatten.length = items.length * size := by
  induction items with
  | nil => simp
  | cons item items ih => simp_all [Nat.succ_mul, Nat.add_comm]

/-- The `i`-th record of a table starts `i * size` bytes into it. -/
theorem drop_flatten_records {α : Type} {size : Nat} (enc : α → List UInt8)
    (sized : ∀ item, (enc item).length = size) (items : List α) (rest : List UInt8) {i : Nat}
    (hi : i < items.length) :
    ((items.map enc).flatten ++ rest).drop (i * size) =
      enc items[i] ++ (((items.drop (i + 1)).map enc).flatten ++ rest) := by
  induction items generalizing i with
  | nil => simp at hi
  | cons item items ih =>
    cases i with
    | zero => simp
    | succ i =>
      rw [List.map_cons, List.flatten_cons, List.append_assoc,
        show (i + 1) * size = (enc item).length + i * size by
          rw [sized, Nat.succ_mul, Nat.add_comm],
        List.drop_length_add_append, ih (by simpa using hi)]
      simp

/-! ## Program headers -/

/-- The program header the writer gives a placed segment, as the loader reads it. -/
def _root_.Millipede.Elf.PlacedSegment.header (placed : PlacedSegment) : ProgramHeader :=
  { type := ptLoad, flags := segmentFlags placed.segment.kind, offset := placed.offset,
    vaddr := placed.segment.vaddr, fileSize := placed.segment.bytes.length,
    memSize := placed.segment.memSize }

/-- The program header of the stack, as the loader reads it. -/
def stackHeader : ProgramHeader :=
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
  cases kind : placed.segment.kind <;>
    simp_all [readProgramHeader, readLe_eq, loadHeaderBytes, drop_le_append, take_le_append,
      Linker.leValue_le, PlacedSegment.header, ptLoad, segmentFlags]

/-- The program header of the stack reads back. -/
theorem readProgramHeader_stack (rest : List UInt8) :
    readProgramHeader (stackHeaderBytes ++ rest) 0 = stackHeader := by
  simp [readProgramHeader, readLe_eq, stackHeaderBytes, drop_le_append, take_le_append,
    Linker.leValue_le, stackHeader, ptGnuStack, zeros, Core.Layout.bytesToNat]

/-! ## Where the writer puts the segments -/

/-- A segment is placed at or after where the previous one ends. -/
theorem congruentOffset_ge (pos vaddr : Nat) : pos ≤ congruentOffset pos vaddr := by
  simp only [congruentOffset, pageSize]; grind

/-- Placing segments keeps them in order. -/
theorem placeSegments_segments (pos : Nat) (segments : List Segment) :
    (placeSegments pos segments).map PlacedSegment.segment = segments := by
  induction segments generalizing pos <;> simp_all [placeSegments]

/-- Placing segments keeps their number. -/
theorem placeSegments_length (pos : Nat) (segments : List Segment) :
    (placeSegments pos segments).length = segments.length := by
  induction segments generalizing pos <;> simp_all [placeSegments]

/-- The bytes of each placed segment lie in the segments' part of the file at its offset. -/
theorem segmentBodies_split {pos : Nat} {segments : List Segment} {placed : PlacedSegment}
    (mem : placed ∈ placeSegments pos segments) :
    ∃ before tail : List UInt8,
      segmentBodies pos (placeSegments pos segments) = before ++ placed.segment.bytes ++ tail ∧
        pos + before.length = placed.offset := by
  induction segments generalizing pos with
  | nil => simp [placeSegments] at mem
  | cons segment rest ih =>
    have above := congruentOffset_ge pos segment.vaddr
    simp only [placeSegments, List.mem_cons] at mem
    rcases mem with rfl | mem
    · exact ⟨zeros (congruentOffset pos segment.vaddr - pos),
        segmentBodies (congruentOffset pos segment.vaddr + segment.bytes.length)
          (placeSegments (congruentOffset pos segment.vaddr + segment.bytes.length) rest),
        by simp only [placeSegments, segmentBodies], by simp [zeros]; omega⟩
    · obtain ⟨before, tail, split, length⟩ := ih mem
      refine ⟨zeros (congruentOffset pos segment.vaddr - pos) ++ segment.bytes ++ before, tail,
        by simp only [placeSegments, segmentBodies, split, List.append_assoc], ?_⟩
      simp [zeros]; omega

/-- The file offset of the first segment's bytes, after the file header and the program
headers. -/
def segmentsStart (image : Image) : Nat :=
  fileHeaderSize + (image.segments.length + 1) * programHeaderSize

/-- The segments of an image as the writer places them in the file. -/
def placedSegments (image : Image) : List PlacedSegment :=
  placeSegments (segmentsStart image) image.segments

/-- The file header the writer gives an image. -/
def executableHeader (image : Image) : FileHeader :=
  { fileType := if image.positionIndependent then 3 else 2, machine := image.machine,
    entry := image.entry, phoff := fileHeaderSize, phnum := image.segments.length + 1, shoff := 0, shnum := 0,
    shstrndx := 0 }

/-- The bytes the writer puts before the first segment: the file header and the program
headers. -/
def executablePrefix (image : Image) : List UInt8 :=
  (executableHeader image).bytes ++ ((placedSegments image).map loadHeaderBytes).flatten ++
    stackHeaderBytes

/-- An executable is its headers followed by its segments. -/
theorem executableBytes_eq (image : Image) :
    executableBytes image =
      executablePrefix image ++ segmentBodies (segmentsStart image) (placedSegments image) :=
  (rfl)

/-- An executable starts with its file header. -/
theorem executableBytes_header (image : Image) :
    executableBytes image = (executableHeader image).bytes ++
      (((placedSegments image).map loadHeaderBytes).flatten ++ stackHeaderBytes ++
        segmentBodies (segmentsStart image) (placedSegments image)) := by
  simp [executableBytes_eq, executablePrefix]

/-- A program header takes `programHeaderSize` bytes. -/
theorem loadHeaderBytes_length (placed : PlacedSegment) :
    (loadHeaderBytes placed).length = programHeaderSize := by
  simp [loadHeaderBytes, Linker.length_le, programHeaderSize]

/-- The headers of an executable end where its segments start. -/
theorem executablePrefix_length (image : Image) :
    (executablePrefix image).length = segmentsStart image := by
  simp [executablePrefix, FileHeader.bytes_length, stackHeaderBytes, Linker.length_le, zeros,
    length_flatten_records _ loadHeaderBytes_length, placedSegments, segmentsStart,
    placeSegments_length, fileHeaderSize, programHeaderSize]
  omega

/-- The bytes of each placed segment lie in the file at the segment's offset. -/
theorem executableBytes_segment {image : Image} {placed : PlacedSegment}
    (mem : placed ∈ placedSegments image) :
    ∃ before tail : List UInt8,
      executableBytes image = before ++ placed.segment.bytes ++ tail ∧
        before.length = placed.offset := by
  obtain ⟨before, tail, split, length⟩ := segmentBodies_split mem
  refine ⟨executablePrefix image ++ before, tail, ?_, ?_⟩
  · rw [executableBytes_eq, placedSegments, split]; simp
  · simp [executablePrefix_length]; omega

/-- The numbers of an image fit the fields of the file the writer gives for it: the entry and
each segment's address and memory size fit in 64 bits, the number of program headers fits in 16
bits, and each segment holds fewer than `2^47` bytes in the file, which keeps every file offset
and file size below `2^64`. This is proof-only evidence. -/
structure _root_.Millipede.Obj.Image.Fits (image : Image) : Prop where
  /-- the entry address fits in 64 bits -/
  entry : image.entry < 2 ^ 64
  /-- the program headers, one per segment and one for the stack, number fewer than `2^16` -/
  count : image.segments.length + 1 < 2 ^ 16
  /-- each segment's address and memory size fit in 64 bits -/
  segments : ∀ segment ∈ image.segments, segment.vaddr < 2 ^ 64 ∧ segment.memSize < 2 ^ 64
  /-- each segment holds fewer than `2^47` bytes in the file -/
  bytes : ∀ segment ∈ image.segments, segment.bytes.length < 2 ^ 47

/-- A segment is placed less than a page after where the previous one ends. -/
theorem congruentOffset_le (pos vaddr : Nat) : congruentOffset pos vaddr ≤ pos + pageSize := by
  simp only [congruentOffset, pageSize]; grind

/-- The segments' part of the file is at most a page longer per segment than their bytes. -/
theorem segmentBodies_length_le {bound : Nat} (pos : Nat) (segments : List Segment)
    (short : ∀ segment ∈ segments, segment.bytes.length ≤ bound) :
    (segmentBodies pos (placeSegments pos segments)).length ≤
      segments.length * (bound + pageSize) := by
  induction segments generalizing pos with
  | nil => simp [placeSegments, segmentBodies]
  | cons segment rest ih =>
    have := congruentOffset_le pos segment.vaddr
    have := ih (congruentOffset pos segment.vaddr + segment.bytes.length)
      (fun other mem => short other (List.mem_cons_of_mem _ mem))
    have := short segment List.mem_cons_self
    simp [placeSegments, segmentBodies, zeros, Nat.succ_mul]
    omega

/-- The file the writer gives for an image that fits is shorter than `2^64` bytes. -/
theorem _root_.Millipede.Obj.Image.Fits.file {image : Image} (fits : image.Fits) :
    (executableBytes image).length < 2 ^ 64 := by
  have bodies := segmentBodies_length_le (segmentsStart image) image.segments
    (fun segment mem => Nat.le_of_lt (fits.bytes segment mem))
  have count := fits.count
  rw [executableBytes_eq, List.length_append, executablePrefix_length]
  simp only [placedSegments, segmentsStart, fileHeaderSize, programHeaderSize,
    pageSize] at bodies ⊢
  have := Nat.mul_le_mul_right (2 ^ 47 + 4096) (Nat.le_of_lt count)
  omega

/-- A program header reads the same from the bytes after its offset. -/
theorem readProgramHeader_drop (file : List UInt8) (offset : Nat) :
    readProgramHeader file offset = readProgramHeader (file.drop offset) 0 := by
  simp [readProgramHeader, readLe_eq, List.drop_drop]

/-- The program header of a segment of an image that fits reads back. -/
theorem readProgramHeader_placed {image : Image} (fits : image.Fits) {placed : PlacedSegment}
    (mem : placed ∈ placedSegments image) :
    ∀ rest, readProgramHeader (loadHeaderBytes placed ++ rest) 0 = placed.header := by
  intro rest
  obtain ⟨before, tail, split, length⟩ := executableBytes_segment mem
  have short := fits.file
  rw [split] at short
  simp at short
  have inImage : placed.segment ∈ image.segments := by
    rw [← placeSegments_segments (segmentsStart image) image.segments]
    exact List.mem_map_of_mem mem
  exact readProgramHeader_load placed
    ⟨by omega, (fits.segments _ inImage).1, by omega, (fits.segments _ inImage).2⟩ rest

/-- The program headers of the file the writer gives read back as one per segment and the
stack's. Each header is found in the table with `drop_flatten_records`. -/
theorem programHeaders_executableBytes {image : Image} (fits : image.Fits) :
    (List.range (image.segments.length + 1)).map
        (fun i =>
          readProgramHeader (executableBytes image) (fileHeaderSize + i * programHeaderSize)) =
      (placedSegments image).map PlacedSegment.header ++ [stackHeader] := by
  have count : (placedSegments image).length = image.segments.length :=
    placeSegments_length _ _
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

/-- A bind succeeds when both its steps do. -/
theorem bind_eq_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {y : β} :
    x >>= f = .ok y ↔ ∃ a, x = .ok a ∧ f a = .ok y := by
  cases x <;> simp [bind, Except.bind]

/-- A conditional succeeds when the branch taken does. -/
theorem ite_eq_ok {ε α : Type} {c : Prop} [Decidable c] {a b : Except ε α} {y : α} :
    (if c then a else b) = .ok y ↔ (c ∧ a = .ok y) ∨ (¬c ∧ b = .ok y) := by
  split <;> simp_all

/-- A throw never succeeds. -/
theorem throw_eq_ok {ε α : Type} {e : ε} {y : α} :
    (throw e : Except ε α) = .ok y ↔ False := by
  simp [throw, throwThe, MonadExceptOf.throw]

/-- When the loader succeeds on a file, the state it gives maps each loadable program header the
file holds and the stack, and starts at the entry the file header holds plus the bias. The proof
splits each check of `load` and keeps the branch that does not throw. -/
theorem load_ok {machine : Machine} {config : LoadConfig} {file : List UInt8} {loaded : Loaded}
    (loads : load machine config file = .ok loaded) :
    let bias : Nat := if readLe file 16 2 = 3 then config.loadBias else 0
    let headers : List ProgramHeader := (List.range (readLe file 56 2)).map fun i =>
      readProgramHeader file (readLe file 32 8 + i * programHeaderSize)
    let segments : List Mapping :=
      (headers.filter fun header => header.type = ptLoad).map (segmentMapping file bias)
    let stack : Mapping :=
      { region := { base := config.stackTop - config.stackSize, size := config.stackSize,
                    writable := true },
        executable := false, bytes := [] }
    loaded = { mappings := segments ++ [stack],
               memory := { bytes := placeBytes config.background segments,
                           regions := (segments ++ [stack]).map Mapping.region },
               entry := bias + readLe file 24 8, stackPointer := config.stackTop } := by
  unfold load at loads
  simp only [ite_eq_ok, bind_eq_ok, throw_eq_ok, false_and, exists_false, and_false,
    false_or] at loads
  obtain ⟨-, -, -, -, -, _, -, -, -, -, -, -, -, final⟩ := loads
  simp only [pure, Except.pure, Except.ok.injEq] at final
  exact final.symm

/-- The mapping a segment of an image gets when the image is loaded at `bias`: its region starts
at its address plus the bias and covers its memory size, it is writable when it holds data and
executable when it holds code, and it holds the segment's bytes. -/
def imageMapping (bias : Nat) (segment : Segment) : Mapping :=
  { region := { base := bias + segment.vaddr, size := segment.memSize,
                writable := segment.kind == .data || segment.kind == .bss },
    executable := segment.kind == .text, bytes := segment.bytes }

/-- The state an image starts in when it is loaded with a configuration: each segment mapped by
`imageMapping` at the bias, which is zero unless the image is position independent, the stack
region below the stack top, the stack pointer at the stack top and the program counter at the
entry plus the bias. This is the specification `load_executableBytes` proves the loader meets. -/
def Loaded.ofImage (config : LoadConfig) (image : Image) : Loaded :=
  let bias : Nat := if image.positionIndependent then config.loadBias else 0
  let segments : List Mapping := image.segments.map (imageMapping bias)
  let stack : Mapping :=
    { region := { base := config.stackTop - config.stackSize, size := config.stackSize,
                  writable := true },
      executable := false, bytes := [] }
  { mappings := segments ++ [stack],
    memory := { bytes := placeBytes config.background segments,
                regions := (segments ++ [stack]).map Mapping.region },
    entry := bias + image.entry,
    stackPointer := config.stackTop }

/-- The loader maps the segments the program headers of the file name as `imageMapping` does. -/
theorem segmentMappings_executableBytes (image : Image) (bias : Nat) :
    ((placedSegments image).map PlacedSegment.header).map
        (segmentMapping (executableBytes image) bias) =
      image.segments.map (imageMapping bias) := by
  conv => rhs; rw [← placeSegments_segments (segmentsStart image) image.segments]
  simp only [List.map_map]
  apply List.map_congr_left
  intro placed mem
  obtain ⟨before, tail, split, length⟩ := executableBytes_segment mem
  cases kind : placed.segment.kind <;>
    simp [segmentMapping, imageMapping, PlacedSegment.header, split, ← length, segmentFlags,
      kind]

/-- Loading the file the writer gives for an image whose numbers fit the file's fields gives the
state `Loaded.ofImage`: each segment of the image is mapped at its address plus the bias, with its
bytes, its memory size and its kind's permissions, after it the stack, and execution starts at
the image's entry plus the bias. The bias is the configuration's when the image is position
independent and zero otherwise. The proof reads every field `load_ok` names back from the file. -/
theorem load_executableBytes {config : LoadConfig} {image : Image} (fits : image.Fits) :
    ∀ loaded, load image.machine config (executableBytes image) = .ok loaded →
      loaded = Loaded.ofImage config image := by
  intro loaded loads
  -- every field of the file header that the load reads holds what the writer put there
  have fileType : readLe (executableBytes image) 16 2 =
      if image.positionIndependent then 3 else 2 := by
    rw [executableBytes_header,
      FileHeader.read_fileType _ _ (by simp only [executableHeader]; split <;> decide)]
    rfl
  have phoff : readLe (executableBytes image) 32 8 = fileHeaderSize := by
    rw [executableBytes_header,
      FileHeader.read_phoff _ _ (by simp [executableHeader, fileHeaderSize])]; rfl
  have phnum : readLe (executableBytes image) 56 2 = image.segments.length + 1 := by
    rw [executableBytes_header, FileHeader.read_phnum _ _ fits.count]; rfl
  have entry : readLe (executableBytes image) 24 8 = image.entry := by
    rw [executableBytes_header, FileHeader.read_entry _ _ fits.entry]; rfl
  -- only the segments' headers are loadable, and the file type names the bias
  have loadsOnly : ((placedSegments image).map PlacedSegment.header ++ [stackHeader]).filter
      (fun header => header.type = ptLoad) = (placedSegments image).map PlacedSegment.header := by
    simp [List.filter_append, stackHeader, ptLoad, ptGnuStack, PlacedSegment.header]
  have bias : (if (if image.positionIndependent then 3 else 2) = 3 then config.loadBias else 0) =
      if image.positionIndependent then config.loadBias else 0 := by
    cases image.positionIndependent <;> rfl
  have shape := load_ok loads
  simp only [fileType, phoff, phnum, entry, programHeaders_executableBytes fits, loadsOnly, bias,
    segmentMappings_executableBytes] at shape
  exact shape

end Millipede.Loader

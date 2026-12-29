module

public import Millipede.Object.MachOLoad
public import Millipede.Object.MachOProofs
import Millipede.Object.MachOReadProofs

/-!
# Proofs about the Mach-O loader model

The headline is `load_executableBytes`: when the loader model loads the file the writer gives for
an image that `imageFits` accepts, the state it gives is `Loaded.ofImage`, in which each segment
of the image is mapped at its address plus the slide, execution starts at the image's entry plus
the slide, each import is at its stub plus the slide and the word dyld writes for it comes from
the background. `ObjectFormat.macho_verified` then proves `ObjectFormat.Verified` for Mach-O.
`load_disjoint`, `load_bias_aligned`, `load_mappings` and `slotOverlay_outside` record the
disjointness, alignment, size and address bounds, and non-slot byte preservation of the loader.

The proof follows the loader through the file. `executable_commands` walks the load commands,
`mapped_commands` finds the image's segment commands among them, `segmentMapping_image` reads
each one's mapping back, `stubs_image` and `slots_image` find the section of stubs and the
section of words, and `importName_image` names each import through the indirect symbol table,
the symbol table and the string table.
-/

namespace Millipede.MachO

open Millipede.Obj Millipede.Bytes Millipede.Loader

/-! ## Images that fit -/

/-- The imports of an image lie where the writer puts its stubs and words: the `i`-th thunk
`stubSize * i` bytes into the code's segment and the `i`-th word `8 * i` bytes into the one data
segment, both inside the segments' bytes. This is proof-only evidence. -/
public structure ImportsFit (image : Image) (code data : Segment) : Prop where
  /-- the one data segment -/
  unique : image.segments.filter (·.kind = .data) = [data]
  /-- each thunk, word and name -/
  each :
    ∀ i (inRange : i < image.imports.length),
      image.imports[i].thunk = code.vaddr + stubSize * i ∧
        image.imports[i].slot = data.vaddr + 8 * i ∧ 0 ∉ image.imports[i].symbol.toUTF8.toList
  /-- the stubs and the words lie in the segments' bytes -/
  room :
    stubSize * image.imports.length ≤ code.bytes.length ∧
      8 * image.imports.length ≤ data.bytes.length

/-- An image fits the executable written for it, as `imageFits` checks. This is proof-only
evidence. -/
public structure ImageFits (image : Image) (code : Segment) (rest : List Segment) : Prop where
  /-- the first segment holds code and no other does -/
  segments : image.segments = code :: rest ∧ code.kind = .text ∧ ∀ other ∈ rest, other.kind ≠ .text
  /-- the image is position independent -/
  pie : image.positionIndependent = true
  /-- each segment's numbers fit, its file bytes lie in its memory, and zero-initialised data
  has no file bytes -/
  each :
    ∀ segment ∈ image.segments,
      segment.vaddr + segment.memSize < 2 ^ 64 ∧
        segment.bytes.length ≤ segment.memSize ∧ (segment.kind = .bss → segment.bytes = [])
  /-- the entry lies after the header and fits in 64 bits -/
  entry : textBase image ≤ image.entry ∧ image.entry < 2 ^ 64
  /-- the header and the commands fit in the first page -/
  commands : headerSize + (executableCommands image).flatten.length ≤ pageSize
  /-- the file is shorter than `2^32` bytes -/
  file : (executableBytes image).length < 2 ^ 32
  /-- the imports lie where the writer puts them -/
  imports : image.imports = [] ∨ ∃ data, ImportsFit image code data

/-- An image `imageFits` accepts fits. -/
public theorem imageFits_fits {image : Image} (fits : imageFits image = true) :
    ∃ code rest, ImageFits image code rest := by
  cases segments : image.segments with
  | nil => simp [imageFits, segments] at fits
  | cons code
    rest =>
    simp only [imageFits, segments, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
      List.all_eq_true, bne_iff_ne, ne_eq, Bool.or_eq_true, List.isEmpty_iff] at fits
    have pie := fits.1.1.1.1.1.1.1.1.1.1
    have text := fits.1.1.1.1.1.1.1.1.2
    have others := fits.1.1.1.1.1.1.1.2
    have each := fits.1.1.1.1.1.2
    have base := fits.1.1.1.1.2
    have entry := fits.1.1.1.2
    have commands := fits.1.1.2
    have file := fits.1.2
    have imports := fits.2
    refine
      ⟨code, rest, ⟨segments, text, others⟩, pie, fun seg mem => ?_, ⟨base, entry⟩, commands, file,
        ?_⟩
    · rw [segments] at mem
      have hSeg := each seg mem
      exact ⟨hSeg.1.1, hSeg.1.2, fun k => by simpa [k] using hSeg.2⟩
    · unfold importsFit at imports
      rw [segments] at imports
      split at imports
      · rename_i first data same filtered
        cases same
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
          List.contains_eq_mem] at imports
        have uniqueData : image.segments.filter (·.kind = .data) = [data] := by
          rw [segments]
          exact filtered
        exact
          .inr
            ⟨data,
              ⟨uniqueData, fun i _ =>
                let h :=
                  imports.1.1 (image.imports[i], i) (List.mem_zipIdx_iff_getElem?.mpr (by simp))
                ⟨h.1.1, h.1.2, by simpa using h.2⟩,
                imports.1.2, imports.2⟩⟩
      · exact .inl (by simpa using imports)

/-! ## The segments' commands -/

/-- What a segment needs for its command to fit: its numbers fit, its bytes lie in the file,
which is shorter than `2^32` bytes, and its stubs or words lie in its bytes. This is proof-only
evidence. -/
structure PlacedFits (count : Nat) (placed : PlacedSegment) : Prop where
  /-- its address and size in memory fit in 64 bits -/
  wide : placed.segment.vaddr + placed.segment.memSize < 2 ^ 64
  /-- its bytes lie in its memory and in the file's first `2^32` bytes -/
  inside :
    placed.segment.bytes.length ≤ placed.segment.memSize ∧
      placed.offset + placed.segment.bytes.length < 2 ^ 32
  /-- its stubs lie in its bytes, when it holds code -/
  stubs : count ≠ 0 → placed.segment.kind = .text → stubSize * count ≤ placed.segment.bytes.length
  /-- its words lie in its bytes, when it holds data -/
  words : count ≠ 0 → placed.segment.kind = .data → 8 * count ≤ placed.segment.bytes.length

/-- A section header fits when each of its numbers does. -/
theorem SectionHeader.fits_iff (header : SectionHeader) :
    header.Fits ↔
      (header.sectname.length = 16 ∧ header.segname.length = 16) ∧
        (header.addr < 2 ^ 64 ∧ header.size < 2 ^ 64) ∧
        (header.offset < 2 ^ 32 ∧
          header.align < 2 ^ 32 ∧
          header.reloff < 2 ^ 32 ∧
          header.nreloc < 2 ^ 32 ∧
          header.flags < 2 ^ 32 ∧ header.reserved1 < 2 ^ 32 ∧ header.reserved2 < 2 ^ 32) :=
  ⟨fun fits => ⟨fits.1, fits.2, fits.3⟩, fun fits => ⟨fits.1, fits.2.1, fits.2.2⟩⟩

/-- Each section header of a segment that fits fits. -/
theorem segmentSections_fits {count : Nat} {placed : PlacedSegment}
    (fits : PlacedFits count placed) : ∀ header ∈ segmentSections count placed, header.Fits := by
  have wide := fits.wide
  have inside := fits.inside.1
  have file := fits.inside.2
  have stubs := fits.stubs
  have words := fits.words
  simp only [Nat.reducePow] at wide file
  intro header mem
  unfold segmentSections at mem
  split at mem
  · simp only [List.mem_singleton] at mem
    subst mem
    simp only [executableSection, SectionHeader.fits_iff, field16_length]
    split <;> cases placed.segment.kind <;> simp [sectionFlags, codeAttributes, sZerofill] <;> omega
  · rename_i nz
    have := fun h => stubs nz h
    have := fun h => words nz h
    cases k : placed.segment.kind <;>
      simp only [k, List.mem_cons, List.not_mem_nil, or_false] at mem
    all_goals
      (first
          | subst mem
          | rcases mem with rfl | rfl) <;>
        simp [executableSection, stubsHeader, gotHeader, restSection, SectionHeader.fits_iff,
          field16_length, codeAttributes, sSymbolStubs, sNonLazyPointers, sectionFlags, sZerofill,
          stubSize, k] at * <;>
        omega

/-- How the sections of a segment span it: there is one, the first starts at the segment's
address and at its bytes in the file, and they cover its memory size. This is proof-only
evidence. -/
public structure Spans (headers : List SectionHeader) (placed : PlacedSegment) : Prop where
  /-- there is a section -/
  nonempty : headers ≠ []
  /-- the first starts at the segment's address -/
  first : (headers.headD default).addr = placed.segment.vaddr
  /-- the sections cover the segment's memory size -/
  size :
    (headers.getLastD default).addr + (headers.getLastD default).size -
        (headers.headD default).addr =
      placed.segment.memSize
  /-- the first's contents start at the segment's bytes, unless it is zero-filled -/
  offset : (headers.headD default).offset = if placed.segment.kind = .bss then 0 else placed.offset

/-- The sections of a segment that fits span it. -/
theorem segmentSections_spans {count : Nat} {placed : PlacedSegment}
    (fits : PlacedFits count placed) : Spans (segmentSections count placed) placed := by
  have inside := fits.inside.1
  have stubs := fits.stubs
  have words := fits.words
  unfold segmentSections
  split
  · constructor <;> simp [executableSection]
  · rename_i nz
    cases k : placed.segment.kind <;> constructor <;>
      simp [executableSection, stubsHeader, gotHeader, restSection, k, stubSize]
    · have := stubs nz k
      rw [stubSize] at this
      omega
    · have := words nz k
      omega

/-- The command of a segment that fits fits. -/
theorem imageSegmentCommand_fits {image : Image} {index : Nat} {placed : PlacedSegment}
    (fits : PlacedFits image.imports.length placed) :
    (imageSegmentCommand image index placed).Fits := by
  have := fits.wide
  have := fits.inside
  refine
    ⟨by
      simp only [imageSegmentCommand]
      split <;> split <;> omega, by
      simp only [imageSegmentCommand]
      cases placed.segment.kind <;> decide, ?_, segmentSections_fits fits⟩
  simp only [imageSegmentCommand]
  unfold segmentSections
  split
  · simp
  · cases k : placed.segment.kind <;> simp [k]

/-- Preconditions for reading back one placed segment's `LC_SEGMENT_64` command as `imageMapping`.
This is proof-only evidence. -/
private structure SegmentMappingSpec (image : Image) (placed : PlacedSegment) (file : List UInt8) :
    Prop where
  /-- the segment's section headers and sizes fit Mach-O fields -/
  fits : PlacedFits image.imports.length placed
  /-- a zero-initialised segment carries no file bytes -/
  bss : placed.segment.kind = .bss → placed.segment.bytes = []
  /-- the segment's bytes appear in `file` at `placed.offset` -/
  split :
    ∃ before tail, file = before ++ placed.segment.bytes ++ tail ∧ before.length = placed.offset

/-- The loader maps the command of a segment that fits as `imageMapping` maps the segment, when
the file holds the segment's bytes at its offset and zero-initialised data has no bytes. -/
theorem segmentMapping_image {image : Image} {index : Nat} {placed : PlacedSegment}
    {file : List UInt8} (spec : SegmentMappingSpec image placed file) :
    ∀ (slide : Nat) (rest : List UInt8),
      segmentMapping file slide ((imageSegmentCommand image index placed).bytes ++ rest) =
        imageMapping slide placed.segment := by
  intro slide rest
  have read := SegmentCommand.readsBack (imageSegmentCommand_fits (index := index) spec.fits) rest
  have spans := segmentSections_spans spec.fits
  obtain ⟨before, tail, hSplit⟩ := spec.split
  have hFile := hSplit.1
  have length := hSplit.2
  subst hFile
  simp only [segmentMapping, read.sections, read.prot, read.fileoff, read.filesize]
  simp only [imageSegmentCommand]
  rw [spans.size, spans.first, spans.offset]
  have bytes :
    (((before ++ placed.segment.bytes ++ tail).drop
            (if placed.segment.kind = .bss then 0 else placed.offset)).take
        ((if placed.segment.kind = .bss then 0
            else placed.offset - if index = 0 then placed.offset else 0) +
            (if placed.segment.kind = .bss then 0
            else (if index = 0 then placed.offset else 0) + placed.segment.bytes.length) -
          (if placed.segment.kind = .bss then 0 else placed.offset))) =
      placed.segment.bytes := by
    by_cases zero : placed.segment.kind = .bss <;> by_cases z : index = 0 <;>
      simp [zero, z, spec.bss, ← length]
  simp only [imageMapping, bytes, Mapping.mk.injEq, Region.mk.injEq, and_true, true_and]
  have perms :
    ∀ k : SectionKind,
      decide (segmentProt k / 2 % 2 = 1) = (k == .data || k == .bss) ∧
        decide (segmentProt k / 4 % 2 = 1) = (k == .text) := by
    intro k
    cases k <;> decide
  exact perms placed.segment.kind

/-! ## The load commands -/

/-- A segment has at most two sections. -/
theorem segmentSections_length (count : Nat) (placed : PlacedSegment) :
    (segmentSections count placed).length ≤ 2 := by
  unfold segmentSections
  split
  · simp
  · cases kind : placed.segment.kind <;> simp [kind]

/-- What follows an executable's load commands: the rest of the first page, the segments and
`__LINKEDIT`. -/
@[expose]
public def executableTail (image : Image) : List UInt8 :=
  zeros (pageSize - headerSize - (executableCommands image).flatten.length) ++
    (segmentBodies pageSize (placedImage image) ++
      (zeros
          (linkEditOffset image -
            (pageSize + (segmentBodies pageSize (placedImage image)).length)) ++
        ((linkEdit image).bind ++ (linkEdit image).symbols ++ (linkEdit image).strings ++
          (linkEdit image).indirect)))

/-- An executable is its header, its load commands and what follows them. -/
theorem executableBytes_split (image : Image) :
    executableBytes image =
      headerBytes mhExecute (executableCommands image).length
          (executableCommands image).flatten.length executableFlags ++
        ((executableCommands image).flatten ++ executableTail image) := by
  simp [executableBytes, executablePrefix, executableTail]

/-- Each load command of an executable has its length in its size field. -/
theorem executableCommands_sized (image : Image) :
    ∀ cmd ∈ executableCommands image, readLe cmd 4 4 = cmd.length ∧ 8 ≤ cmd.length := by
  simp only [executableCommands, linkEditCommands, imageCommands, List.mem_cons, List.mem_append,
    List.mem_map, List.not_mem_nil, or_false]
  rintro cmd (rfl | ⟨⟨index, placed⟩, -, rfl⟩ | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  · exact SegmentCommand.sized (by simp [pageZeroCommand])
  · exact
      SegmentCommand.sized
        (by
          have := segmentSections_length image.imports.length placed
          simp only [imageSegmentCommand]
          omega)
  · exact SegmentCommand.sized (by simp [linkEditCommand])
  all_goals
    exact
      command_sized _ _
        (by
          simp [length_le, zeros, (by decide : dyldPath.length = 14),
            (by decide : libSystemPath.length = 27), alignUp])

/-- A list of nonempty lists has no more lists than its flattening has elements. -/
theorem length_le_flatten {α : Type} {lists : List (List α)}
    (nonempty : ∀ list ∈ lists, 0 < list.length) : lists.length ≤ lists.flatten.length := by
  induction lists with
  | nil => simp
  | cons list rest ih =>
    have := nonempty list List.mem_cons_self
    have := ih (fun other mem => nonempty other (List.mem_cons_of_mem _ mem))
    simp only [List.flatten_cons, List.length_append, List.length_cons]
    omega

/-- Walking the load commands of an executable finds each command the writer wrote. -/
theorem executable_commands (image : Image) :
    commands (executableBytes image) (executableCommands image).length headerSize =
      suffixes (executableCommands image) (executableTail image) := by
  have walk :=
    commands_flatten
      (headerBytes mhExecute (executableCommands image).length
        (executableCommands image).flatten.length executableFlags)
      (executableCommands image) (executableTail image) (executableCommands_sized image)
  rw [headerBytes_length] at walk
  rw [executableBytes_split]
  exact walk

/-- A command's type reads back modulo `2^32`. -/
theorem read_command_mod (cmd : Nat) (fields rest : List UInt8) :
    readLe (command cmd fields ++ rest) 0 4 = cmd % 2 ^ 32 := by
  simp [command, readLe_eq, take_le_append, leValue_le]

/-- A field of a command's fields reads the same from the command, 8 bytes further in. -/
theorem read_command_field (cmd : Nat) (fields rest : List UInt8) {offset count : Nat}
    (inside : offset + count ≤ fields.length) :
    readLe (command cmd fields ++ rest) (8 + offset) count = readLe fields offset count := by
  rw [← readLe_drop, command_drop, readLe_append_left inside]

/-- Finding a command a predicate holds of none of. -/
theorem find?_suffixes_none {found : List UInt8 → Bool} {cmds : List (List UInt8)}
    (none : ∀ cmd ∈ cmds, ∀ tail, found (cmd ++ tail) = false) (rest : List UInt8) :
    (suffixes cmds rest).find? found = Option.none := by induction cmds <;> simp_all [suffixes]

/-- A segment has a section. -/
theorem segmentSections_ne_nil (count : Nat) (placed : PlacedSegment) :
    segmentSections count placed ≠ [] := by
  unfold segmentSections
  split
  · simp
  · cases kind : placed.segment.kind <;> simp [kind]

/-- Each command of an image's segments is a segment command with sections, whatever follows
it. -/
theorem imageCommands_shape {image : Image} {cmd : List UInt8} (mem : cmd ∈ imageCommands image)
    (tail : List UInt8) :
    readLe (cmd ++ tail) 0 4 = lcSegment64 ∧ readLe (cmd ++ tail) 64 4 ≠ 0 := by
  simp only [imageCommands, List.mem_map] at mem
  obtain ⟨entry, -, rfl⟩ := mem
  have count := segmentSections_length image.imports.length entry.2
  have shape :=
    SegmentCommand.read_shape (seg := imageSegmentCommand image entry.1 entry.2)
      (by
        simp only [imageSegmentCommand]
        omega)
      tail
  refine ⟨shape.1, ?_⟩
  rw [shape.2.2]
  simpa [imageSegmentCommand] using segmentSections_ne_nil image.imports.length entry.2

/-- The suffixes of the commands of an executable after the image's segment commands. -/
abbrev editSuffixes (image : Image) : List (List UInt8) :=
  suffixes (linkEditCommands image) (executableTail image)

/-- The suffixes of the image's segment commands. -/
public abbrev imageSuffixes (image : Image) : List (List UInt8) :=
  suffixes (imageCommands image) ((linkEditCommands image).flatten ++ executableTail image)

/-- The load commands of an executable: `__PAGEZERO`, the image's segments and the rest. -/
theorem executable_suffixes (image : Image) :
    suffixes (executableCommands image) (executableTail image) =
      ((pageZeroCommand image).bytes ++
          ((imageCommands image ++ linkEditCommands image).flatten ++ executableTail image)) ::
        (imageSuffixes image ++ editSuffixes image) := by
  simp only [executableCommands, suffixes, suffixes_append]

/-- Among the commands after the image's segments, only `__LINKEDIT` is a segment, and it has no
sections. -/
theorem editSuffixes_segments (image : Image) :
    ∃ edit,
      (editSuffixes image).filter (readLe · 0 4 = lcSegment64) = [edit] ∧ readLe edit 64 4 = 0 := by
  have shape := SegmentCommand.read_shape (seg := linkEditCommand image) (by simp [linkEditCommand])
  refine
    ⟨(linkEditCommand image).bytes ++
        (((linkEditCommands image).drop 1).flatten ++ executableTail image),
      ?_, by
      rw [(shape _).2.2]
      simp [linkEditCommand]⟩
  simp only [editSuffixes, linkEditCommands, suffixes, List.filter_cons, List.filter_nil,
    List.drop_succ_cons, List.drop_zero, fun r => (shape r).1, symtabCommand, Dysymtab.bytes,
    buildVersionCommand, read_command_mod, lcSegment64, lcDyldInfoOnly, lcSymtab, lcDysymtab,
    lcLoadDylinker, lcUuid, lcBuildVersion, lcMain, lcLoadDylib]
  rfl

/-- The segment commands of an executable are `__PAGEZERO`, the image's segments and
`__LINKEDIT`, and those with sections are the image's. -/
theorem executable_mapped (image : Image) :
    ((suffixes (executableCommands image) (executableTail image)).filter
              (readLe · 0 4 = lcSegment64)).filter
          (readLe · 64 4 ≠ 0) =
        imageSuffixes image ∧
      ∃ zero edit,
        (suffixes (executableCommands image) (executableTail image)).filter
              (readLe · 0 4 = lcSegment64) =
            zero :: (imageSuffixes image ++ [edit]) ∧
          (zero.drop 8).take 16 = field16 pageZeroSegment := by
  obtain ⟨edit, editSegments, editEmpty⟩ := editSuffixes_segments image
  have zero := SegmentCommand.read_shape (seg := pageZeroCommand image) (by simp [pageZeroCommand])
  have segments :
    (suffixes (executableCommands image) (executableTail image)).filter
        (readLe · 0 4 = lcSegment64) =
      ((pageZeroCommand image).bytes ++
          ((imageCommands image ++ linkEditCommands image).flatten ++ executableTail image)) ::
        (imageSuffixes image ++ [edit]) := by
    rw [executable_suffixes, List.filter_cons, List.filter_append,
      filter_suffixes_all (keep := (readLe · 0 4 = lcSegment64)) (cmds := imageCommands image)
        (fun cmd mem tail => by simp [(imageCommands_shape mem tail).1]) _]
    simp only [editSuffixes] at editSegments
    simp [fun rest => (zero rest).1, editSegments]
  refine
    ⟨?_, _, edit, segments, by
      rw [(zero _).2.1]
      simp [pageZeroCommand, field16_of_length, field16_length]⟩
  rw [segments, List.filter_cons, List.filter_append,
    filter_suffixes_all (keep := (readLe · 64 4 ≠ 0)) (cmds := imageCommands image)
      (fun cmd mem tail => by simp [(imageCommands_shape mem tail).2]) _]
  rw [(zero _).2.2]
  simp [pageZeroCommand, editEmpty]

/-! ## The segments' mappings -/

private theorem executablePrefix_length {image : Image}
    (commands : headerSize + (executableCommands image).flatten.length ≤ pageSize) :
    (executablePrefix image).length = pageSize := by
  simp only [executablePrefix, List.length_append, headerBytes_length, zeros, List.length_replicate,
    headerSize] at commands ⊢
  omega

/-- The bytes of each placed segment lie in the executable at the segment's offset, when the
header and the commands fit in the first page. -/
public theorem executableBytes_segment {image : Image} {placed : PlacedSegment}
    (commands : headerSize + (executableCommands image).flatten.length ≤ pageSize)
    (mem : placed ∈ placedImage image) :
    ∃ before tail : List UInt8,
      executableBytes image = before ++ placed.segment.bytes ++ tail ∧
        before.length = placed.offset := by
  obtain ⟨before, tail, hSplit⟩ := segmentBodies_split (by decide : 0 < pageSize) mem
  have length := hSplit.2
  exact
    ⟨executablePrefix image ++ before, _, by
      rw [executableBytes, placedImage, hSplit.1]
      simp only [List.append_assoc]
      rfl, by
      rw [List.length_append, executablePrefix_length commands]
      omega⟩

/-- Each placed segment of an image that fits fits. -/
theorem placedFits {image : Image} {code : Segment} {rest : List Segment}
    (fits : ImageFits image code rest) {placed : PlacedSegment} (mem : placed ∈ placedImage image) :
    PlacedFits image.imports.length placed := by
  have inImage : placed.segment ∈ image.segments := by
    rw [← placeSegments_segments pageSize pageSize image.segments]
    exact List.mem_map_of_mem mem
  obtain ⟨before, tail, hSplit⟩ := executableBytes_segment fits.commands mem
  have length := hSplit.2
  have file := fits.file
  rw [hSplit.1] at file
  simp only [List.length_append] at file
  refine
    ⟨(fits.each _ inImage).1, ⟨(fits.each _ inImage).2.1, by omega⟩, fun nonzero text => ?_,
      fun nonzero data => ?_⟩
  all_goals
    rcases fits.imports with none | ⟨dataSegment, importsFit⟩ <;>
      try
        simp [none] at nonzero
        done
  · have hCons : placed.segment ∈ code :: rest := by
      rw [← fits.segments.1]
      exact inImage
    rcases List.mem_cons.mp hCons with rfl | other
    · exact importsFit.room.1
    · exact absurd text (fits.segments.2.2 _ other)
  · have hFiltered : placed.segment ∈ image.segments.filter (·.kind = .data) := by
      simp [inImage, data]
    rw [importsFit.unique, List.mem_singleton] at hFiltered
    rw [hFiltered]
    exact importsFit.room.2

/-- Mapping over the image's segment commands is mapping over its placed segments, when what
is mapped does not depend on the command's index. -/
theorem imageCommands_map {β : Type} {image : Image} {view : List UInt8 → β}
    {each : PlacedSegment → β}
    (same :
      ∀ index,
        ∀ placed ∈ placedImage image,
          view (imageSegmentCommand image index placed).bytes = each placed) :
    (imageCommands image).map view = (placedImage image).map each := by
  have length : (placedImage image).length ≤ (List.range image.segments.length).length := by
    simp [placedImage, placeSegments_length]
  rw [imageCommands, List.map_map]
  conv =>
    rhs
    rw [← List.map_snd_zip length, List.map_map]
  apply List.map_congr_left
  rintro ⟨index, placed⟩ zipped
  exact same index placed (List.of_mem_zip zipped).2

private theorem imageSuffixes_map {β : Type} {image : Image} {read : List UInt8 → β}
    {each : PlacedSegment → β}
    (same :
      ∀ index,
        ∀ placed ∈ placedImage image,
          ∀ tail, read ((imageSegmentCommand image index placed).bytes ++ tail) = each placed) :
    (imageSuffixes image).map read = (placedImage image).map each := by
  rw [map_suffixes (cmds := imageCommands image) (view := fun c => read (c ++ []))]
  · exact imageCommands_map fun index placed mem => by simpa using same index placed mem []
  · intro cmd mem tail
    obtain ⟨entry, zipped, rfl⟩ := List.mem_map.mp mem
    have inPlaced := (List.of_mem_zip zipped).2
    rw [same entry.1 entry.2 inPlaced tail, same entry.1 entry.2 inPlaced []]

/-- The loader maps the image's segment commands as `imageMapping` maps the image's segments. -/
public theorem mappings_image {image : Image} {code : Segment} {rest : List Segment}
    (fits : ImageFits image code rest) (slide : Nat) :
    (imageSuffixes image).map (segmentMapping (executableBytes image) slide) =
      image.segments.map (imageMapping slide) := by
  rw [imageSuffixes_map (each := fun placed => imageMapping slide placed.segment)]
  · conv =>
      rhs
      rw [← placeSegments_segments pageSize pageSize image.segments]
    simp [placedImage]
  · intro index placed mem tail
    have inImage : placed.segment ∈ image.segments := by
      rw [← placeSegments_segments pageSize pageSize image.segments]
      exact List.mem_map_of_mem mem
    exact
      segmentMapping_image
        { fits := placedFits fits mem
          bss := (fits.each _ inImage).2.2
          split := executableBytes_segment fits.commands mem } slide tail

/-! ## The stubs and the words of the imports -/

/-- A segment has a section of a type, stubs or words, only when it holds code or data
respectively and the image imports something. -/
theorem segmentSections_filter (count : Nat) (placed : PlacedSegment) :
    (segmentSections count placed).filter (·.flags % 256 = sSymbolStubs) =
        (if count ≠ 0 ∧ placed.segment.kind = .text then [stubsHeader count placed] else []) ∧
      (segmentSections count placed).filter (·.flags % 256 = sNonLazyPointers) =
        (if count ≠ 0 ∧ placed.segment.kind = .data then [gotHeader count placed] else []) := by
  have hStub : ∀ c p, (stubsHeader c p).flags % 256 = sSymbolStubs := fun c p => by
    simp [stubsHeader, executableSection]
    decide
  have hGot : ∀ c p, (gotHeader c p).flags % 256 = sNonLazyPointers := fun c p => by
    simp [gotHeader, executableSection]
    decide
  have hRest : ∀ k part p f, (restSection k part p f).flags % 256 = f % 256 := fun k part p f => rfl
  have hExec : ∀ k n s f, (executableSection k n s f).flags % 256 = f % 256 := fun k n s f => rfl
  have hSec : ∀ k, sectionFlags k % 256 = if k = .bss then sZerofill else 0 := by
    intro k
    cases k <;> decide
  have hCode : codeAttributes % 256 = 0 := by decide
  unfold segmentSections
  split
  all_goals
    rename_i nonzero
    cases kind : placed.segment.kind <;>
      simp only [kind, nonzero, List.filter_cons, List.filter_nil, hStub, hGot, hRest, hExec, hSec,
        hCode]
  all_goals simp [sSymbolStubs, sNonLazyPointers, sZerofill, nonzero]

/-- The section headers of the image's segment commands are those of its placed segments. -/
theorem headers_image {image : Image} {code : Segment} {rest : List Segment}
    (fits : ImageFits image code rest) :
    (imageSuffixes image).flatMap sectionHeaders =
      (placedImage image).flatMap (segmentSections image.imports.length) := by
  rw [List.flatMap_def, imageSuffixes_map (each := segmentSections image.imports.length), ←
    List.flatMap_def]
  exact fun _ _ mem tail =>
    (SegmentCommand.readsBack (imageSegmentCommand_fits (placedFits fits mem)) tail).sections

/-- Keeping the images of the elements a predicate holds of. -/
theorem flatMap_singletons {α β : Type} (items : List α) (keep : α → Prop) [DecidablePred keep]
    (image : α → β) :
    items.flatMap (fun item => if keep item then [image item] else []) =
      (items.filter keep).map image := by
  induction items with
  | nil => rfl
  | cons item rest ih => by_cases kept : keep item <;> simp [kept, ih]

/-- Decomposition of `placedImage image` into its leading code segment and remaining placed
segments. This is proof-only evidence. -/
private structure PlacedFirst (image : Image) (code : Segment) (rest : List Segment)
    (first : PlacedSegment) (others : List PlacedSegment) : Prop where
  /-- the placed segments list begins with `first :: others` -/
  placed : placedImage image = first :: others
  /-- the leading placed segment holds `code` -/
  isCode : first.segment = code
  /-- the remaining placed segments hold `rest` in order -/
  restSegments : others.map PlacedSegment.segment = rest

/-- The image's first placed segment holds its code. -/
theorem placedImage_first {image : Image} {code : Segment} {rest : List Segment}
    (fits : ImageFits image code rest) :
    ∃ first others, PlacedFirst image code rest first others := by
  have placed := placeSegments_segments pageSize pageSize image.segments
  cases shape : placedImage image with
  | nil => simp [placedImage, fits.segments.1, placeSegments] at shape
  | cons first others =>
    rw [placedImage] at shape
    rw [shape, fits.segments.1, List.map_cons, List.cons.injEq] at placed
    exact
      ⟨first, others,
        ⟨by
          rw [placedImage]
          exact shape, placed.1, placed.2⟩⟩

/-- Description of the symbol-stubs section found in an image's placed segments. This is proof-only
evidence. -/
private structure StubsSection (image : Image) (code : Segment) (first : PlacedSegment) : Prop where
  /-- `first` is the head of `placedImage image` -/
  head : (placedImage image).head? = some first
  /-- `first` holds the code segment -/
  isCode : first.segment = code
  /-- filtering all section headers for `sSymbolStubs` yields the stubs section when imports are
  present and is empty otherwise -/
  filtered :
    ((placedImage image).flatMap (segmentSections image.imports.length)).filter
        (·.flags % 256 = sSymbolStubs) =
      if image.imports.length ≠ 0 then [stubsHeader image.imports.length first] else []

/-- An image's executable has one section of stubs, at the start of its code, when the image
imports something, and none otherwise. -/
theorem stubs_image {image : Image} {code : Segment} {rest : List Segment}
    (fits : ImageFits image code rest) : ∃ first, StubsSection image code first := by
  obtain ⟨first, others, hFirst⟩ := placedImage_first fits
  refine ⟨first, ⟨by simp [hFirst.placed], hFirst.isCode, ?_⟩⟩
  rw [hFirst.placed, List.filter_flatMap, List.flatMap_cons, (segmentSections_filter _ _).1,
    List.flatMap_eq_nil_iff.2 fun other mem => by
      rw [(segmentSections_filter _ _).1]
      have inRest : other.segment ∈ rest := by
        rw [← hFirst.restSegments]
        exact List.mem_map_of_mem mem
      simp [fits.segments.2.2 _ inRest],
    hFirst.isCode, fits.segments.2.1]
  by_cases zero : image.imports.length = 0 <;> simp [zero]

/-- An image's executable has one section of words, at the start of its data, when the image
imports something. -/
theorem got_image {image : Image} {code data : Segment} (importsFit : ImportsFit image code data)
    (nonzero : image.imports.length ≠ 0) :
    ∃ placed,
      placed.segment = data ∧
        ((placedImage image).flatMap (segmentSections image.imports.length)).filter
            (·.flags % 256 = sNonLazyPointers) =
          [gotHeader image.imports.length placed] := by
  have unique := importsFit.unique
  rw [← placeSegments_segments pageSize pageSize image.segments, List.filter_map] at unique
  obtain ⟨placed, others, hCons⟩ := List.map_eq_cons_iff.mp unique
  have kept := hCons.1
  have isData := hCons.2.1
  have none := hCons.2.2
  refine ⟨placed, isData, ?_⟩
  simp only [Function.comp_def] at kept
  rw [List.filter_flatMap]
  simp only [(segmentSections_filter _ _).2, nonzero, ne_eq, not_false_eq_true, true_and]
  simp [flatMap_singletons, placedImage, kept, List.map_eq_nil_iff.mp none]

/-! ## The imports' names -/

/-- The tables the loader names an image's imports with, where the writer puts them. -/
@[expose]
public def importTables (image : Image) : ImportTables :=
  let symoff : Nat := linkEditOffset image + (linkEdit image).bind.length
  let stroff : Nat := symoff + (linkEdit image).symbols.length
  { file := executableBytes image,
    strings := ((executableBytes image).drop stroff).take (linkEdit image).strings.length, symoff,
    indirectOff := stroff + (linkEdit image).strings.length }

/-- An image's executable holds `__LINKEDIT` from its offset to its end. -/
theorem executable_linkEdit {image : Image}
    (commands : headerSize + (executableCommands image).flatten.length ≤ pageSize) :
    ∃ front,
      executableBytes image =
          front ++
            ((linkEdit image).bind ++
              ((linkEdit image).symbols ++
                ((linkEdit image).strings ++ (linkEdit image).indirect))) ∧
        front.length = linkEditOffset image := by
  have aligned :=
    le_alignUp (pageSize + (segmentBodies pageSize (placedImage image)).length) pageSize
  refine
    ⟨executablePrefix image ++ segmentBodies pageSize (placedImage image) ++
        zeros
          (linkEditOffset image - (pageSize + (segmentBodies pageSize (placedImage image)).length)),
      by simp [executableBytes], ?_⟩
  simp only [List.length_append, executablePrefix_length commands, zeros, List.length_replicate,
    linkEditOffset] at aligned ⊢
  omega

/-- An image's executable holds `__LINKEDIT` from its offset to its end. -/
theorem linkEdit_drop {image : Image}
    (commands : headerSize + (executableCommands image).flatten.length ≤ pageSize) :
    (executableBytes image).drop (linkEditOffset image) =
      (linkEdit image).bind ++
        ((linkEdit image).symbols ++ ((linkEdit image).strings ++ (linkEdit image).indirect)) := by
  obtain ⟨front, shape, length⟩ := executable_linkEdit commands
  rw [shape, ← length, List.drop_left]

/-- Combined fit evidence for an image and its dynamic imports. This is proof-only evidence. -/
private structure FittedImports (image : Image) (code data : Segment) (rest : List Segment) :
    Prop where
  /-- the image itself fits Mach-O executable bounds -/
  imageFits : ImageFits image code rest
  /-- the image's imports fit its code stubs and data slots -/
  importsFit : ImportsFit image code data

/-- The loader names each import of an image that fits by its indirect symbol, its symbol and
its name. -/
theorem importName_image {image : Image} {code data : Segment} {rest : List Segment}
    (fitted : FittedImports image code data rest) {i : Nat} (inRange : i < image.imports.length) :
    (importTables image).name i = .ok image.imports[i].symbol := by
  have edit := linkEdit_drop fitted.imageFits.commands
  have file := fitted.imageFits.file
  have editLen := congrArg List.length edit
  simp only [List.length_drop, List.length_append, linkEdit, paddedTable, zeros,
    List.length_replicate, List.length_range, length_flatten_records (le 4) (length_le 4),
    importNames] at editLen
  have names := StringTable.build_holds (image.imports.map ImageImport.symbol)
  have nameIn := StringTable.offset_lt names i (by simpa using inRange)
  obtain ⟨tail, named⟩ := names.2 i (by simpa using inRange)
  have symbols :
    (executableBytes image).drop (importTables image).symoff =
      (linkEdit image).symbols ++ ((linkEdit image).strings ++ (linkEdit image).indirect) := by
    simp only [importTables]
    rw [← List.drop_drop, edit, List.drop_left]
  have stringsAt :
    (executableBytes image).drop ((importTables image).symoff + (linkEdit image).symbols.length) =
      (linkEdit image).strings ++ (linkEdit image).indirect := by
    rw [← List.drop_drop, symbols, List.drop_left]
  have indirect :
    readLe (executableBytes image) ((importTables image).indirectOff + 4 * i) 4 = i := by
    rw [← readLe_drop,
      show
        (importTables image).indirectOff =
          (importTables image).symoff + (linkEdit image).symbols.length +
            (linkEdit image).strings.length
        from rfl,
      ← List.drop_drop, stringsAt, List.drop_left, linkEdit, List.map_append, List.flatten_append,
      readLe_eq, Nat.mul_comm,
      drop_flatten_records (enc := le 4) (length_le 4) (by simpa using inRange)]
    simp [take_le_append, leValue_le]
    omega
  have symbol :
    readLe (executableBytes image)
        ((importTables image).symoff +
          nlistSize * readLe (executableBytes image) ((importTables image).indirectOff + 4 * i) 4)
        4 =
      (importNames image).offset i := by
    rw [indirect, ← readLe_drop, symbols, Nat.mul_comm, linkEdit, readLe_eq,
      drop_flatten_records (enc := fun k => importSymbolBytes ((importNames image).offset k))
        (fun _ => by simp [importSymbolBytes, length_le, nlistSize]) (by simpa using inRange)]
    simp [importSymbolBytes, take_le_append, leValue_le, importNames] at *
    omega
  simp only [ImportTables.name, show (importTables image).file = executableBytes image from rfl,
    symbol,
    show (importTables image).strings = (linkEdit image).strings
        by
        simp only [importTables] at stringsAt ⊢
        rw [stringsAt]
        simp]
  exact
    readName_of_drop
      ⟨tail ++
          zeros (alignUp (importNames image).bytes.length 8 - (importNames image).bytes.length),
        by
        simp only [linkEdit, paddedTable, importNames] at named nameIn ⊢
        rw [List.drop_append_of_le_length (Nat.le_of_lt nameIn), named]
        simp⟩
      (fitted.importsFit.each i inRange).2.2

/-- Where a section of stubs lies and how its stubs are counted. -/
theorem stubsHeader_fields (count : Nat) (placed : PlacedSegment) :
    (stubsHeader count placed).addr = placed.segment.vaddr ∧
      (stubsHeader count placed).size = stubSize * count ∧
      (stubsHeader count placed).reserved1 = 0 ∧ (stubsHeader count placed).reserved2 = stubSize :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Where a section of words lies and how large it is. -/
theorem gotHeader_fields (count : Nat) (placed : PlacedSegment) :
    (gotHeader count placed).addr = placed.segment.vaddr ∧
      (gotHeader count placed).size = 8 * count :=
  ⟨rfl, rfl⟩

/-- The loader finds each import of an image that fits at its stub plus the slide. -/
theorem stubImports_image {image : Image} {code data : Segment} {rest : List Segment}
    (fitted : FittedImports image code data rest) {first : PlacedSegment}
    (isCode : first.segment = code) :
    ∀ slide : Nat,
      stubImports (importTables image) slide (stubsHeader image.imports.length first) =
        .ok
          (image.imports.map fun imp => { symbol := imp.symbol, entry := slide + imp.thunk }) := by
  intro slide
  have hStub := stubsHeader_fields image.imports.length first
  rw [stubImports, hStub.2.1, hStub.2.2.1, hStub.2.2.2, hStub.1, isCode,
    Nat.mul_div_cancel_left _ (by decide : 0 < stubSize)]
  conv =>
    rhs
    rw [← map_range_getD image.imports, List.map_map]
  exact
    mapM_ok_of_mem fun i mem => by
      have inRange := List.mem_range.mp mem
      rw [Nat.zero_add, importName_image fitted inRange]
      simp [List.getD_eq_getElem?_getD, inRange, (fitted.importsFit.each i inRange).1, pure,
        Except.pure, bind, Except.bind, Nat.add_assoc]

/-- The words dyld writes for an image that fits are those of its imports at the slide. -/
theorem pointerSlots_image {image : Image} {code data : Segment}
    (importsFit : ImportsFit image code data) {placed : PlacedSegment}
    (isData : placed.segment = data) (slide : Nat) :
    pointerSlots slide (gotHeader image.imports.length placed) =
      image.imports.map fun imp => slide + imp.slot := by
  obtain ⟨addr, size⟩ := gotHeader_fields image.imports.length placed
  rw [pointerSlots, size, addr, isData, Nat.mul_div_cancel_left _ (by decide : 0 < 8)]
  conv =>
    rhs
    rw [← map_range_getD image.imports, List.map_map]
  exact
    List.map_congr_left fun i mem => by
      have inRange := List.mem_range.mp mem
      simp [List.getD_eq_getElem?_getD, inRange, (importsFit.each i inRange).2.1, Nat.add_assoc]

/-! ## The commands found by type -/

/-- The commands of an executable `load` finds by type, with the fields it reads. This is
proof-only evidence. -/
public structure Found (image : Image) (cmds : List (List UInt8)) : Prop where
  /-- the entry's command holds the entry's offset from the header -/
  main :
    ∃ main,
      cmds.find? (fun x => decide (readLe x 0 4 = lcMain)) = some main ∧
        readLe main 8 8 = image.entry - textBase image
  /-- the symbol table's command holds where the symbols and the strings lie -/
  symtab :
    ∃ symtab,
      cmds.find? (fun x => decide (readLe x 0 4 = lcSymtab)) = some symtab ∧
        readLe symtab 8 4 = (importTables image).symoff ∧
        readLe symtab 16 4 = (importTables image).symoff + (linkEdit image).symbols.length ∧
        readLe symtab 20 4 = (linkEdit image).strings.length
  /-- the index's command holds where the indirect symbol table lies -/
  dysymtab :
    ∃ dysymtab,
      cmds.find? (fun x => decide (readLe x 0 4 = lcDysymtab)) = some dysymtab ∧
        readLe dysymtab 56 4 = (importTables image).indirectOff

private theorem find?_cmd_ne {c cmd : Nat} (ne : cmd % 2 ^ 32 ≠ c) {fields : List UInt8}
    {ks : List (List UInt8)} {r : List UInt8} :
    (suffixes (command cmd fields :: ks) r).find? (fun x => decide (readLe x 0 4 = c)) =
      (suffixes ks r).find? (fun x => decide (readLe x 0 4 = c)) := by
  simp only [suffixes, List.find?_cons, read_command_mod, decide_eq_false ne]

private theorem find?_cmd_eq {c cmd : Nat} (eq : cmd % 2 ^ 32 = c) {fields : List UInt8}
    {ks : List (List UInt8)} {r : List UInt8} :
    (suffixes (command cmd fields :: ks) r).find? (fun x => decide (readLe x 0 4 = c)) =
      some (command cmd fields ++ (ks.flatten ++ r)) := by
  simp only [suffixes, List.find?_cons, read_command_mod, eq, decide_true]

/-- Reading a little-endian integer field inside a Mach-O load command payload recovers the encoded
value. -/
private theorem read_cmd_here {cmd offset count val : Nat} {fields pre tail rest : List UInt8}
    (atOff : offset = 8 + pre.length) (shape : fields = pre ++ le count val ++ tail)
    (small : val < 256 ^ count) : readLe (command cmd fields ++ rest) offset count = val := by
  rw [atOff, shape, read_command_field _ _ _ (by simp [length_le]), List.append_assoc, ←
    Nat.add_zero pre.length, ← readLe_drop, List.drop_left, readLe_here_le small]

/-- Searching an executable's load commands for a command type other than `LC_SEGMENT_64` and
`LC_DYLD_INFO_ONLY` skips past `__PAGEZERO`, the image segments, `__LINKEDIT`, and the dyld info
command. -/
private theorem executable_find_skip2 (image : Image) {c : Nat} (h1 : c ≠ lcSegment64)
    (h2 : c ≠ lcDyldInfoOnly) :
    (suffixes (executableCommands image) (executableTail image)).find?
        (fun x => decide (readLe x 0 4 = c)) =
      (suffixes ((linkEditCommands image).drop 2) (executableTail image)).find?
        (fun x => decide (readLe x 0 4 = c)) := by
  have zeroType := fun t =>
    (SegmentCommand.read_shape (seg := pageZeroCommand image) (by simp [pageZeroCommand]) t).1
  have editType := fun t =>
    (SegmentCommand.read_shape (seg := linkEditCommand image) (by simp [linkEditCommand]) t).1
  have images : (imageSuffixes image).find? (readLe · 0 4 = c) = none :=
    find?_suffixes_none (fun cmd mem tail => by simp [(imageCommands_shape mem tail).1, h1.symm]) _
  rw [executable_suffixes, List.find?_cons, zeroType, decide_eq_false h1.symm, List.find?_append,
    images, Option.none_or, editSuffixes, linkEditCommands, suffixes, List.find?_cons, editType,
    decide_eq_false h1.symm, find?_cmd_ne (by simpa [lcDyldInfoOnly] using Ne.symm h2)]
  rfl

/-- `load` finds the entry, the symbol table and its index among the commands of an executable
that fits. -/
theorem executable_found {image : Image} {code : Segment} {rest : List Segment}
    (fits : ImageFits image code rest) :
    Found image (suffixes (executableCommands image) (executableTail image)) := by
  obtain ⟨front, shape, length⟩ := executable_linkEdit fits.commands
  have edit := congrArg List.length shape
  have file := fits.file
  have entry := fits.entry.2
  simp only [List.length_append] at edit
  simp only [Nat.reducePow] at file entry
  refine ⟨?_, ?_, ?_⟩
  · constructor
    constructor
    · rw [executable_find_skip2 image (by decide) (by decide), linkEditCommands,
        List.drop_succ_cons, List.drop_succ_cons, List.drop_zero]
      dsimp only [symtabCommand, Dysymtab.bytes, buildVersionCommand]
      iterate 5 rw [find?_cmd_ne (by decide)]
      exact find?_cmd_eq (by decide)
    · exact read_cmd_here (pre := []) rfl rfl (by omega)
  · constructor
    constructor
    · rw [executable_find_skip2 image (by decide) (by decide), linkEditCommands,
        List.drop_succ_cons, List.drop_succ_cons, List.drop_zero, symtabCommand,
        find?_cmd_eq (by decide)]
    · exact
        ⟨read_cmd_here (pre := []) rfl rfl
            (by
              simp only [importTables, Nat.reducePow]
              omega),
          read_cmd_here (pre := le 4 (importTables image).symoff ++ le 4 image.imports.length)
            (tail := le 4 (linkEdit image).strings.length) (by simp [length_le])
            (by simp [importTables, List.append_assoc])
            (by
              simp only [importTables, Nat.reducePow]
              omega),
          read_cmd_here (pre :=
            le 4 (importTables image).symoff ++ le 4 image.imports.length ++
              le 4 ((importTables image).symoff + (linkEdit image).symbols.length))
            (tail := []) (by simp [length_le]) (by simp [importTables, List.append_assoc])
            (by
              simp only [Nat.reducePow]
              omega)⟩
  · constructor
    constructor
    · rw [executable_find_skip2 image (by decide) (by decide), linkEditCommands,
        List.drop_succ_cons, List.drop_succ_cons, List.drop_zero]
      dsimp only [symtabCommand, Dysymtab.bytes]
      rw [find?_cmd_ne (by decide), find?_cmd_eq (by decide)]
    · exact
        read_cmd_here (pre :=
          le 4 0 ++ le 4 0 ++ le 4 0 ++ le 4 0 ++ le 4 0 ++ le 4 image.imports.length ++ zeros 24)
          (tail := le 4 (2 * image.imports.length) ++ zeros 16) (by simp [length_le, zeros])
          (by simp [importTables, List.append_assoc])
          (by
            simp only [importTables, Nat.reducePow]
            omega)

/-- The first of an executable's segment commands named `__TEXT` is the code's, whose address is
that of the header. -/
theorem text_found {image : Image} {code : Segment} {rest : List Segment}
    (fits : ImageFits image code rest) (zero edit : List UInt8)
    (zeroName : (zero.drop 8).take 16 = field16 pageZeroSegment) :
    ∃ text,
      (zero :: (imageSuffixes image ++ [edit])).find?
            (fun cmd => decide ((cmd.drop 8).take 16 = field16 textSegment)) =
          some text ∧
        readLe text 24 8 = textBase image := by
  obtain ⟨first, others, hFirst⟩ := placedImage_first fits
  have count : image.segments.length = others.length + 1 := by
    have := placeSegments_length pageSize pageSize image.segments
    rw [← placedImage, hFirst.placed] at this
    simp at this
    omega
  have commands :
    imageCommands image =
      (imageSegmentCommand image 0 first).bytes ::
        ((List.range others.length).zip others).map
          (fun (index, placed) => (imageSegmentCommand image (index + 1) placed).bytes) := by
    rw [imageCommands, hFirst.placed, count, List.range_succ_eq_map]
    simp [List.zip_map_left]
  have read :=
    SegmentCommand.readsBack
      (imageSegmentCommand_fits (index := 0)
        (placedFits fits (by simp [hFirst.placed] : first ∈ placedImage image)))
  have zeroNot : ¬field16 pageZeroSegment = field16 textSegment := by decide
  refine
    ⟨(imageSegmentCommand image 0 first).bytes ++
        ((((List.range others.length).zip others).map
              (fun (index, placed) =>
                (imageSegmentCommand image (index + 1) placed).bytes)).flatten ++
          ((linkEditCommands image).flatten ++ executableTail image)),
      ?_, (read _).vmaddr.trans (by simp [imageSegmentCommand, textBase, hFirst.placed])⟩
  rw [imageSuffixes, commands, suffixes, List.find?_cons, zeroName, List.cons_append,
    List.find?_cons, (read _).segname]
  simp only [imageSegmentCommand, hFirst.isCode, fits.segments.2.1, executableSegName,
    field16_of_length (field16_length _), zeroNot, decide_false, decide_true]

/-! ## A successful load -/

/-- The load commands and stub imports extracted by a successful `MachO.load`. This is data. -/
private structure LoadCmds where
  /-- the `__TEXT` segment command -/
  text : List UInt8
  /-- the `LC_MAIN` command -/
  main : List UInt8
  /-- the `LC_SYMTAB` command -/
  symtab : List UInt8
  /-- the `LC_DYSYMTAB` command -/
  dysymtab : List UInt8
  /-- the stub imports decoded per stub section -/
  imports : List (List LoadedImport)

/-- The slide alignment, segment validation, found commands, stack check, disjointness, imports,
and resulting `Loaded` state established by a successful `MachO.load`. This is proof-only
evidence. -/
private structure LoadParts (config : LoadConfig) (file : List UInt8) (loaded : Loaded)
    (lc : LoadCmds) : Prop where
  /-- the slide is page-aligned -/
  biasAligned : config.loadBias % pageSize = 0
  /-- every mapped segment command passes `segmentProblem` -/
  noProblem :
    let cmds := commands file (readLe file 16 4) headerSize
    let mapped := (cmds.filter (readLe · 0 4 = lcSegment64)).filter (readLe · 64 4 ≠ 0)
    (mapped.filterMap (segmentProblem file config.loadBias)).head? = none
  /-- the `__TEXT` segment command was found -/
  textFound :
    let segments :=
      (commands file (readLe file 16 4) headerSize).filter (readLe · 0 4 = lcSegment64)
    segments.find? (fun cmd => (cmd.drop 8).take 16 = field16 textSegment) = some lc.text
  /-- the `LC_MAIN` command was found -/
  mainFound :
    (commands file (readLe file 16 4) headerSize).find? (readLe · 0 4 = lcMain) = some lc.main
  /-- the `LC_SYMTAB` command was found -/
  symtabFound :
    (commands file (readLe file 16 4) headerSize).find? (readLe · 0 4 = lcSymtab) = some lc.symtab
  /-- the `LC_DYSYMTAB` command was found -/
  dysymtabFound :
    (commands file (readLe file 16 4) headerSize).find? (readLe · 0 4 = lcDysymtab) =
      some lc.dysymtab
  /-- the stack check succeeded -/
  stackChecked : checkStack 0 config = .ok ()
  /-- the base mappings' regions are pairwise disjoint -/
  disjoint :
    let cmds := commands file (readLe file 16 4) headerSize
    let mapped := (cmds.filter (readLe · 0 4 = lcSegment64)).filter (readLe · 64 4 ≠ 0)
    let base :=
      Loaded.ofSegments config (mapped.map (segmentMapping file config.loadBias))
        (config.loadBias + readLe lc.text 24 8 + readLe lc.main 8 8)
    disjointRegions (base.mappings.map Mapping.region) = true
  /-- decoding the symbol-stubs sections yielded `lc.imports` -/
  importsOk :
    let cmds := commands file (readLe file 16 4) headerSize
    let mapped := (cmds.filter (readLe · 0 4 = lcSegment64)).filter (readLe · 64 4 ≠ 0)
    ((mapped.flatMap sectionHeaders).filter (·.flags % 256 = sSymbolStubs)).mapM
        (stubImports
          (ImportTables.mk file ((file.drop (readLe lc.symtab 16 4)).take (readLe lc.symtab 20 4))
            (readLe lc.symtab 8 4) (readLe lc.dysymtab 56 4))
          config.loadBias) =
      .ok lc.imports
  /-- `loaded` equals the base state, extended with slot overlays and imports when nonempty -/
  loadedEq :
    let cmds := commands file (readLe file 16 4) headerSize
    let mapped := (cmds.filter (readLe · 0 4 = lcSegment64)).filter (readLe · 64 4 ≠ 0)
    let base :=
      Loaded.ofSegments config (mapped.map (segmentMapping file config.loadBias))
        (config.loadBias + readLe lc.text 24 8 + readLe lc.main 8 8)
    loaded =
      if lc.imports.flatten.isEmpty then base
      else
        { base with
          memory :=
            { base.memory with
              bytes :=
                slotOverlay config.background
                  ((mapped.flatMap sectionHeaders).filter
                      (·.flags % 256 = sNonLazyPointers) |>.flatMap
                    (pointerSlots config.loadBias))
                  base.memory.bytes },
          imports := lc.imports.flatten }

/-- A successful `MachO.load` yields the extracted load commands and satisfies `LoadParts`. -/
private theorem load_parts {config : LoadConfig} {file : List UInt8} {loaded : Loaded}
    (loads : load config file = .ok loaded) : ∃ lc : LoadCmds, LoadParts config file loaded lc := by
  unfold load at loads
  simp only [guard_eq_ok, ne_eq, Classical.not_not] at loads
  have aligned := loads.2.2.2.2.1
  have loads := loads.2.2.2.2.2
  iterate 5
    split at loads <;>
      try
        simp only [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at loads
        cases loads
        done
  simp only [bind_eq_ok, guard_eq_ok, Bool.not_eq_true, pure, Except.pure] at loads
  obtain ⟨⟨⟩, checked, afterStack⟩ := loads
  obtain ⟨disjoint, afterDisjoint⟩ := afterStack
  obtain ⟨imports, importsOk, hLoaded⟩ := afterDisjoint
  refine
    ⟨⟨_, _, _, _, imports⟩,
      { biasAligned := aligned
        noProblem := eq_none_of ‹_›
        textFound := ‹_›
        mainFound := ‹_›
        symtabFound := ‹_›
        dysymtabFound := ‹_›
        stackChecked := checked
        disjoint := by simpa using disjoint
        importsOk
        loadedEq := by
          by_cases emp : imports.flatten.isEmpty <;> simp [emp] at hLoaded ⊢ <;>
            exact hLoaded.symm }⟩

/-- Shape of the Mach-O load commands of an executable written for `image`. This is proof-only
evidence. -/
private structure ImageCmdsShape (image : Image) (zero edit : List UInt8) : Prop where
  /-- the header `ncmds` field equals the number of load commands -/
  ncmds : readLe (executableBytes image) 16 4 = (executableCommands image).length
  /-- filtering load commands for `LC_SEGMENT_64` yields `__PAGEZERO`, image segments, and
  `__LINKEDIT` -/
  segments :
    (suffixes (executableCommands image) (executableTail image)).filter
        (readLe · 0 4 = lcSegment64) =
      zero :: (imageSuffixes image ++ [edit])
  /-- the leading segment command is named `__PAGEZERO` -/
  zeroName : (zero.drop 8).take 16 = field16 pageZeroSegment
  /-- filtering segment commands for nonzero section count keeps only `imageSuffixes image` -/
  mapped :
    (zero :: (imageSuffixes image ++ [edit])).filter (fun x => decide ¬readLe x 64 4 = 0) =
      imageSuffixes image

/-- A fitting Mach-O executable has the expected load command count and segment command layout. -/
private theorem image_cmds_shape {image : Image} {code : Segment} {rest : List Segment}
    (fits : ImageFits image code rest) : ∃ zero edit, ImageCmdsShape image zero edit := by
  have commands := fits.commands
  have header :
    HeaderReadsBack (executableBytes image) mhExecute (executableCommands image).length
      executableFlags := by
    rw [executableBytes_split image]
    exact
      headerBytes_readsBack (fileType := mhExecute) (ncmds := (executableCommands image).length)
        (sizeofcmds := (executableCommands image).flatten.length) (flags := executableFlags)
        ⟨by decide, by
          have :=
            length_le_flatten (lists := executableCommands image)
              (fun cmd mem => by
                have := (executableCommands_sized image cmd mem).2
                omega)
          simp only [pageSize, headerSize] at commands
          omega, by decide⟩
        ((executableCommands image).flatten ++ executableTail image)
  obtain ⟨mapped, hZeroEdit⟩ := executable_mapped image
  obtain ⟨zero, edit, hSegs⟩ := hZeroEdit
  exact
    ⟨zero, edit,
      { ncmds := header.ncmds
        segments := hSegs.1
        zeroName := hSegs.2
        mapped := by
          rw [← hSegs.1]
          exact mapped }⟩

/-- Loading the file the writer gives for an image that `imageFits` accepts gives the state
`Loaded.ofImage`. The proof reads every command and table `load` looks at back from the file. -/
public theorem load_executableBytes {config : LoadConfig} {image : Image}
    (fits : imageFits image = true) :
    ∀ loaded,
      load config (executableBytes image) = .ok loaded → loaded = Loaded.ofImage config image := by
  intro loaded loads
  obtain ⟨code, rest, fit⟩ := imageFits_fits fits
  obtain ⟨zero, edit, shape⟩ := image_cmds_shape fit
  obtain ⟨text, textFind, textAddr⟩ := text_found fit zero edit shape.zeroName
  have found := executable_found fit
  obtain ⟨main, mainFind, mainOffset⟩ := found.main
  obtain ⟨symtab, symtabFind, symFields⟩ := found.symtab
  obtain ⟨dysymtab, dysymtabFind, indirectOff⟩ := found.dysymtab
  obtain ⟨lc, parts⟩ := load_parts loads
  have hText := parts.textFound
  have hMain := parts.mainFound
  have hSym := parts.symtabFound
  have hDysym := parts.dysymtabFound
  simp only [shape.ncmds, executable_commands, shape.segments, textFind, mainFind, symtabFind,
    dysymtabFind, Option.some.injEq] at hText hMain hSym hDysym
  have entry :
    config.loadBias + readLe lc.text 24 8 + readLe lc.main 8 8 = config.loadBias + image.entry := by
    have := fit.entry.1
    rw [← hText, ← hMain, textAddr, mainOffset]
    omega
  have tables :
    ImportTables.mk (executableBytes image)
        (((executableBytes image).drop (readLe lc.symtab 16 4)).take (readLe lc.symtab 20 4))
        (readLe lc.symtab 8 4) (readLe lc.dysymtab 56 4) =
      importTables image := by
    rw [← hSym, ← hDysym, symFields.1, symFields.2.1, symFields.2.2, indirectOff]
    rfl
  obtain ⟨first, stubs⟩ := stubs_image fit
  have importsOk := parts.importsOk
  have loadedEq := parts.loadedEq
  simp only [shape.ncmds, executable_commands, shape.segments, shape.mapped, entry, tables,
    mappings_image fit, headers_image fit, stubs.filtered] at importsOk loadedEq
  by_cases nothing : image.imports.length = 0
  · simp only [nothing, ne_eq, not_true_eq_false, ite_false, List.mapM_nil, pure, Except.pure,
      Except.ok.injEq] at importsOk loadedEq
    rw [loadedEq, ← importsOk, Loaded.ofImage_of_imports (List.eq_nil_of_length_eq_zero nothing)]
    simp [fit.pie]
  obtain ⟨data, importsFit⟩ := fit.imports.resolve_left (fun empty => nothing (by simp [empty]))
  obtain ⟨placed, isData, gotEq⟩ := got_image importsFit nothing
  have nonempty : image.imports.isEmpty = false :=
    List.isEmpty_eq_false_iff.mpr fun h => nothing (by simp [h])
  simp only [nothing, ne_eq, not_false_eq_true, ite_true, List.mapM_cons, List.mapM_nil,
    stubImports_image ⟨fit, importsFit⟩ stubs.isCode, bind_eq_ok, pure, Except.pure,
    Except.ok.injEq, gotEq, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    pointerSlots_image importsFit isData] at importsOk loadedEq
  obtain ⟨_, hImpHead, hImpTail⟩ := importsOk
  obtain ⟨_, hImpNil, hImpEq⟩ := hImpTail
  rw [← hImpEq, ← hImpHead, ← hImpNil] at loadedEq
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.isEmpty_map, nonempty,
    Bool.false_eq_true, ite_false] at loadedEq
  rw [loadedEq,
    show
      slotOverlay config.background (image.imports.map fun imp => config.loadBias + imp.slot) =
        slotBytes config config.loadBias image.imports
      by
      funext bytes addr
      simp [slotOverlay, slotBytes, inSlot, List.any_map, Function.comp_def]]
  simp [Loaded.ofImage, fit.pie, nonempty]

/-- Every state the Mach-O loader gives places the stack: it checks the stack and gives the
state of its segments, with only the bytes of the imports' words and the imports changed. -/
public theorem load_stackPlaced {config : LoadConfig} {file : List UInt8} {loaded : Loaded}
    (loads : load config file = .ok loaded) : StackPlaced 0 config loaded := by
  obtain ⟨lc, parts⟩ := load_parts loads
  rw [parts.loadedEq]
  have placed := stackPlaced_ofSegments parts.stackChecked
  split
  · exact placed _ _
  · simp only [StackPlaced, Loaded.ofSegments, Memory.writable] at placed ⊢
    exact placed _ 0

/-- At any address outside every `slot..slot+8` interval, `slotOverlay` returns the original byte. -/
theorem slotOverlay_outside {background : Nat → UInt8} {slots : List Nat} {bytes : Nat → UInt8}
    {addr : Nat} (outside : ∀ slot ∈ slots, addr < slot ∨ slot + 8 ≤ addr) :
    slotOverlay background slots bytes addr = bytes addr := by
  suffices slots.any (fun slot => slot ≤ addr && addr < slot + 8) = false by
    simp [slotOverlay, this]
  simpa [not_and] using fun slot mem => by
    have := outside slot mem
    omega

/-- The Mach-O loader refuses a slide that is not a multiple of the page size, so every
successful load has a page-aligned load bias. -/
public theorem load_bias_aligned {config : LoadConfig} {file : List UInt8} {loaded : Loaded}
    (loads : load config file = .ok loaded) : config.loadBias % pageSize = 0 := by
  obtain ⟨lc, parts⟩ := load_parts loads
  exact parts.biasAligned

/-- Every state the Mach-O loader produces has pairwise disjoint mapping regions. -/
theorem load_disjoint {config : LoadConfig} {file : List UInt8} {loaded : Loaded}
    (loads : load config file = .ok loaded) :
    disjointRegions (loaded.mappings.map Mapping.region) = true := by
  obtain ⟨lc, parts⟩ := load_parts loads
  rw [parts.loadedEq]
  split <;> simpa using parts.disjoint

/-- The last section of a segment that fits ends at the end of the segment's memory range. -/
private theorem segmentSections_last_end {count : Nat} {placed : PlacedSegment}
    (fits : PlacedFits count placed) :
    let last := (segmentSections count placed).getLastD default
    last.addr + last.size = placed.segment.vaddr + placed.segment.memSize := by
  cases h : placed.segment.memSize
  · have inside := fits.inside.1
    have stubs := fits.stubs
    have words := fits.words
    unfold segmentSections
    split <;> cases k : placed.segment.kind <;>
      simp [executableSection, restSection, k, stubSize] at * <;>
      omega
  · have s := segmentSections_spans fits
    have h1 := s.first
    have h2 := s.size
    omega

/-- Each element of a list of commands appears with its trailing bytes in `suffixes`. -/
private theorem mem_suffixes :
    ∀ {cmds : List (List UInt8)} {rest cmd : List UInt8},
      cmd ∈ cmds → ∃ tail, cmd ++ tail ∈ suffixes cmds rest
  | [], _, _, mem => by cases mem
  | _ :: _, _, _, mem => by
    rcases List.mem_cons.mp mem with rfl | h
    · exact ⟨_, List.mem_cons_self⟩
    · obtain ⟨t, ht⟩ := mem_suffixes h
      exact ⟨t, List.mem_cons_of_mem _ ht⟩

/-- Loading the executable written for an image that `imageFits` accepts succeeds only when every
image segment command passes `segmentProblem`. -/
private theorem imageSuffixes_segmentProblem {config : LoadConfig} {image : Image} {loaded : Loaded}
    (fits : imageFits image = true) (loads : load config (executableBytes image) = .ok loaded) :
    ∀ cmd ∈ imageSuffixes image,
      segmentProblem (executableBytes image) config.loadBias cmd = none := by
  obtain ⟨code, rest, fit⟩ := imageFits_fits fits
  obtain ⟨zero, edit, shape⟩ := image_cmds_shape fit
  obtain ⟨lc, parts⟩ := load_parts loads
  have noProb := parts.noProblem
  simp only [shape.ncmds, executable_commands, shape.segments, shape.mapped] at noProb
  cases filtered :
    (imageSuffixes image).filterMap (segmentProblem (executableBytes image) config.loadBias) with
  | nil => exact fun cmd mem => List.filterMap_eq_nil_iff.mp filtered cmd mem
  | cons _ _ =>
    rw [filtered] at noProb
    cases noProb

/-- **What the loader of macOS guarantees of the mappings it gives for an image that fits**: no
two mappings overlap, and each covers its file bytes and ends at or below `2^47`. The proof uses
`load_disjoint`, `load_executableBytes` to identify the mappings, `load_stackPlaced` for the stack,
and `segmentProblem` on each image segment command for the `2^47` bound. -/
public theorem load_mappings {config : LoadConfig} {image : Image} {loaded : Loaded}
    (fits : imageFits image = true) (loads : load config (executableBytes image) = .ok loaded) :
    disjointRegions (loaded.mappings.map Mapping.region) = true ∧
      ∀ mapping ∈ loaded.mappings,
        mapping.bytes.length ≤ mapping.region.size ∧
          mapping.region.base + mapping.region.size ≤ 2 ^ 47 := by
  refine ⟨load_disjoint loads, ?_⟩
  obtain ⟨code, rest, fit⟩ := imageFits_fits fits
  have stack := load_stackPlaced loads
  have problems := imageSuffixes_segmentProblem fits loads
  intro mapping member
  rw [load_executableBytes fits loaded loads,
    show
      (Loaded.ofImage config image).mappings =
        image.segments.map (imageMapping config.loadBias) ++ [stackMapping config]
      by
      unfold Loaded.ofImage
      simp only [fit.pie, ite_true]
      split <;> rfl,
    List.mem_append, List.mem_map, List.mem_singleton] at member
  rcases member with ⟨seg, segMem, rfl⟩ | rfl
  · refine ⟨(fit.each seg segMem).2.1, ?_⟩
    rw [← placeSegments_segments pageSize pageSize image.segments] at segMem
    obtain ⟨placed, placedMem, rfl⟩ := List.mem_map.mp segMem
    obtain ⟨index, indexLt, placedAt⟩ := List.mem_iff_getElem.mp placedMem
    have := placeSegments_length pageSize pageSize image.segments
    obtain ⟨tail, suffixMem⟩ :=
      mem_suffixes (cmds := imageCommands image) (rest :=
        (linkEditCommands image).flatten ++ executableTail image)
        (List.mem_map.mpr
          ⟨(index, placed),
            List.mem_iff_getElem.mpr
              ⟨index, by
                simp [placedImage]
                omega, by simp [placedImage, List.getElem_zip, placedAt]⟩,
            rfl⟩)
    have noProblem := problems _ suffixMem
    dsimp only [segmentProblem] at noProblem
    iterate 2 
      split at noProblem
      · cases noProblem
    rename_i notOutside
    iterate 2 
      split at noProblem
      · cases noProblem
    have read :=
      (SegmentCommand.readsBack
          (imageSegmentCommand_fits (index := index) (placedFits fit placedMem)) tail).sections
    have lastEnd := segmentSections_last_end (placedFits fit placedMem)
    rw [read] at notOutside
    simp only [not_or] at notOutside
    have := notOutside.2
    simp only [show
          (imageSegmentCommand image index placed).sections =
            segmentSections image.imports.length placed
          from rfl,
      imageMapping] at this ⊢
    omega
  · have := stack.2.1
    have := stack.2.2.1.2
    simp only [stackMapping, List.length_nil]
    omega

end Millipede.MachO

namespace Millipede

/-- The Mach-O format proves what an object format must: reading back an object's file gives it
in the writer's form by `readRelocatable_relocatableBytes`, the loader starts a linked image's
executable in its state by `load_executableBytes`, since the link checks that the image fits,
and the loader places the stack by `load_stackPlaced`. -/
theorem ObjectFormat.macho_verified : ObjectFormat.macho.Verified where
  readWrite _ wellFormed := by
    simp only [ObjectFormat.macho]
    exact MachO.readRelocatable_relocatableBytes wellFormed
  loadLinked objects opts image links config loaded loads := by
    simp only [ObjectFormat.macho, Bytes.bind_eq_ok] at links
    obtain ⟨linked, -, links⟩ := links
    by_cases fits : MachO.imageFits linked = true
    · simp only [fits, Bool.not_true, Bool.false_eq_true, ite_false, pure, Except.pure, bind,
        Except.bind, Except.ok.injEq] at links
      subst links
      simp only [ObjectFormat.macho] at loads
      exact MachO.load_executableBytes fits loaded loads
    · simp [fits, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at links
  loadStack _ _ _ loads := by
    simp only [ObjectFormat.macho] at loads
    exact MachO.load_stackPlaced loads

end Millipede

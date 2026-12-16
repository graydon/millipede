module

public import Millipede.Object.MachOProofs
public import Millipede.Object.MachOLoad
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

@[expose] public section

namespace Millipede.MachO

open Millipede.Obj Millipede.Bytes Millipede.Loader

/-! ## Images that fit -/

/-- The imports of an image lie where the writer puts its stubs and words: the `i`-th thunk
`stubSize * i` bytes into the code's segment and the `i`-th word `8 * i` bytes into the one data
segment, both inside the segments' bytes. This is proof-only evidence. -/
structure ImportsFit (image : Image) (code data : Segment) : Prop where
  /-- the one data segment -/
  unique : image.segments.filter (·.kind = .data) = [data]
  /-- each thunk, word and name -/
  each : ∀ i (inRange : i < image.imports.length),
    image.imports[i].thunk = code.vaddr + stubSize * i ∧
      image.imports[i].slot = data.vaddr + 8 * i ∧ 0 ∉ image.imports[i].symbol.toUTF8.toList
  /-- the stubs and the words lie in the segments' bytes -/
  room : stubSize * image.imports.length ≤ code.bytes.length ∧
    8 * image.imports.length ≤ data.bytes.length

/-- An image fits the executable written for it, as `imageFits` checks. This is proof-only
evidence. -/
structure ImageFits (image : Image) (code : Segment) (rest : List Segment) : Prop where
  /-- the first segment holds code and no other does -/
  segments : image.segments = code :: rest ∧ code.kind = .text ∧ ∀ other ∈ rest, other.kind ≠ .text
  /-- the image is position independent -/
  pie : image.positionIndependent = true
  /-- each segment's numbers fit, its file bytes lie in its memory, and zero-initialised data
  has no file bytes -/
  each : ∀ segment ∈ image.segments, segment.vaddr + segment.memSize < 2 ^ 64 ∧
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
theorem imageFits_fits {image : Image} (fits : imageFits image = true) :
    ∃ code rest, ImageFits image code rest := by
  cases segments : image.segments with
  | nil => simp [imageFits, segments] at fits
  | cons code rest =>
    simp only [imageFits, segments, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
      List.all_eq_true, bne_iff_ne, ne_eq, Bool.or_eq_true, List.isEmpty_iff] at fits
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨pie, -⟩, text⟩, others⟩, -⟩, each⟩, base⟩, entry⟩, commands⟩, file⟩,
      imports⟩ := fits
    refine ⟨code, rest, ⟨segments, text, others⟩, pie, ?_, ⟨base, entry⟩, commands, file, ?_⟩
    · rw [segments]
      intro segment mem
      obtain ⟨⟨fits, inside⟩, bss⟩ := each segment (segments ▸ mem)
      exact ⟨fits, inside, fun kind => by simpa [kind] using bss⟩
    · unfold importsFit at imports
      rw [segments] at imports
      split at imports
      · rename_i first data same filtered
        simp only [List.cons.injEq] at same
        obtain ⟨rfl, -⟩ := same
        right
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at imports
        obtain ⟨⟨each, stubs⟩, words⟩ := imports
        refine ⟨data, ⟨segments ▸ filtered, fun i inRange => ?_, stubs, words⟩⟩
        have := each (image.imports[i], i) (List.mem_zipIdx_iff_getElem?.mpr (by simp))
        simp at this
        exact ⟨this.1.1, this.1.2, by simpa using this.2⟩
      · left; simpa using imports

/-! ## The segments' commands -/

/-- What a segment needs for its command to fit: its numbers fit, its bytes lie in the file,
which is shorter than `2^32` bytes, and its stubs or words lie in its bytes. This is proof-only
evidence. -/
structure PlacedFits (count : Nat) (placed : PlacedSegment) : Prop where
  /-- its address and size in memory fit in 64 bits -/
  wide : placed.segment.vaddr + placed.segment.memSize < 2 ^ 64
  /-- its bytes lie in its memory and in the file's first `2^32` bytes -/
  inside : placed.segment.bytes.length ≤ placed.segment.memSize ∧
    placed.offset + placed.segment.bytes.length < 2 ^ 32
  /-- its stubs lie in its bytes, when it holds code -/
  stubs : count ≠ 0 → placed.segment.kind = .text → stubSize * count ≤ placed.segment.bytes.length
  /-- its words lie in its bytes, when it holds data -/
  words : count ≠ 0 → placed.segment.kind = .data → 8 * count ≤ placed.segment.bytes.length

/-- A section header fits when each of its numbers does. -/
theorem SectionHeader.fits_iff (header : SectionHeader) :
    header.Fits ↔ (header.sectname.length = 16 ∧ header.segname.length = 16) ∧
      (header.addr < 2 ^ 64 ∧ header.size < 2 ^ 64) ∧
      (header.offset < 2 ^ 32 ∧ header.align < 2 ^ 32 ∧ header.reloff < 2 ^ 32 ∧
        header.nreloc < 2 ^ 32 ∧ header.flags < 2 ^ 32 ∧ header.reserved1 < 2 ^ 32 ∧
        header.reserved2 < 2 ^ 32) :=
  ⟨fun fits => ⟨fits.1, fits.2, fits.3⟩, fun fits => ⟨fits.1, fits.2.1, fits.2.2⟩⟩

/-- Each section header of a segment that fits fits. -/
theorem segmentSections_fits {count : Nat} {placed : PlacedSegment} (fits : PlacedFits count placed) :
    ∀ header ∈ segmentSections count placed, header.Fits := by
  obtain ⟨wide, ⟨inside, file⟩, stubs, words⟩ := fits
  simp only [Nat.reducePow] at wide file
  intro header mem
  unfold segmentSections at mem
  split at mem
  · simp only [List.mem_singleton] at mem; subst mem
    simp only [executableSection, SectionHeader.fits_iff, field16_length]
    split <;> cases placed.segment.kind <;> simp [sectionFlags, codeAttributes, sZerofill] <;> omega
  · rename_i nonzero
    cases kind : placed.segment.kind <;> simp only [kind, List.mem_cons, List.not_mem_nil,
      or_false] at mem
    · have := stubs nonzero kind
      rcases mem with rfl | rfl <;>
        simp [executableSection, stubsHeader, restSection, SectionHeader.fits_iff, field16_length,
          codeAttributes, sSymbolStubs, stubSize] at * <;> omega
    · subst mem; simp [executableSection, SectionHeader.fits_iff, field16_length, sectionFlags]; omega
    · have := words nonzero kind
      rcases mem with rfl | rfl <;>
        simp [executableSection, gotHeader, restSection, SectionHeader.fits_iff, field16_length,
          sNonLazyPointers] at * <;> omega
    · subst mem; simp [executableSection, SectionHeader.fits_iff, field16_length, sectionFlags,
        sZerofill]; omega

/-- How the sections of a segment span it: there is one, the first starts at the segment's
address and at its bytes in the file, and they cover its memory size. This is proof-only
evidence. -/
structure Spans (headers : List SectionHeader) (placed : PlacedSegment) : Prop where
  /-- there is a section -/
  nonempty : headers ≠ []
  /-- the first starts at the segment's address -/
  first : (headers.headD default).addr = placed.segment.vaddr
  /-- the sections cover the segment's memory size -/
  size : (headers.getLastD default).addr + (headers.getLastD default).size -
    (headers.headD default).addr = placed.segment.memSize
  /-- the first's contents start at the segment's bytes, unless it is zero-filled -/
  offset : (headers.headD default).offset =
    if placed.segment.kind = .bss then 0 else placed.offset

/-- The sections of a segment that fits span it. -/
theorem segmentSections_spans {count : Nat} {placed : PlacedSegment}
    (fits : PlacedFits count placed) : Spans (segmentSections count placed) placed := by
  obtain ⟨-, ⟨inside, -⟩, stubs, words⟩ := fits
  unfold segmentSections
  split
  · constructor <;> simp [executableSection]
  · rename_i nonzero
    cases kind : placed.segment.kind
    · have := stubs nonzero kind
      constructor <;> simp [executableSection, stubsHeader, restSection, kind, stubSize] at *; omega
    · constructor <;> simp [executableSection, kind]
    · have := words nonzero kind
      constructor <;> simp [executableSection, gotHeader, restSection, kind] at *; omega
    · constructor <;> simp [executableSection, kind]

/-- The command of a segment that fits fits. -/
theorem imageSegmentCommand_fits {image : Image} {index : Nat} {placed : PlacedSegment}
    (fits : PlacedFits image.imports.length placed) :
    (imageSegmentCommand image index placed).Fits := by
  have := fits.wide
  have := fits.inside
  refine ⟨?_, ?_, ?_, segmentSections_fits fits⟩
  · simp only [imageSegmentCommand]; split <;> split <;> omega
  · simp only [imageSegmentCommand]; cases placed.segment.kind <;> decide
  · simp only [imageSegmentCommand]
    unfold segmentSections; split
    · simp
    · cases kind : placed.segment.kind <;> simp [kind]

/-- The loader maps the command of a segment that fits as `imageMapping` maps the segment, when
the file holds the segment's bytes at its offset and zero-initialised data has no bytes. -/
theorem segmentMapping_image {image : Image} {index : Nat} {placed : PlacedSegment}
    {file : List UInt8} (fits : PlacedFits image.imports.length placed)
    (bss : placed.segment.kind = .bss → placed.segment.bytes = [])
    (split : ∃ before tail, file = before ++ placed.segment.bytes ++ tail ∧
      before.length = placed.offset) (slide : Nat) (rest : List UInt8) :
    segmentMapping file slide ((imageSegmentCommand image index placed).bytes ++ rest) =
      imageMapping slide placed.segment := by
  have read := SegmentCommand.readsBack (imageSegmentCommand_fits (index := index) fits) rest
  have spans := segmentSections_spans fits
  obtain ⟨before, tail, split, length⟩ := split
  simp only [segmentMapping, read.sections, read.prot, read.fileoff, read.filesize]
  simp only [imageSegmentCommand]
  rw [spans.size, spans.first, spans.offset]
  have start : (if index = 0 then placed.offset else 0) ≤ placed.offset := by split <;> omega
  -- the file bytes from the first section's offset to the segment's end are the segment's
  have bytes : ((file.drop (if placed.segment.kind = .bss then 0 else placed.offset)).take
      ((if placed.segment.kind = .bss then 0
          else placed.offset - if index = 0 then placed.offset else 0) +
        (if placed.segment.kind = .bss then 0
          else (if index = 0 then placed.offset else 0) + placed.segment.bytes.length) -
        (if placed.segment.kind = .bss then 0 else placed.offset))) = placed.segment.bytes := by
    by_cases zero : placed.segment.kind = .bss
    · simp [zero, bss zero]
    · simp only [zero, ite_false]
      rw [show placed.offset - (if index = 0 then placed.offset else 0) +
        ((if index = 0 then placed.offset else 0) + placed.segment.bytes.length) - placed.offset =
          placed.segment.bytes.length by omega, split, ← length]
      simp
  simp only [imageMapping, bytes, Mapping.mk.injEq, Region.mk.injEq, and_true, true_and]
  have perms : ∀ kind : SectionKind, decide (segmentProt kind / 2 % 2 = 1) =
      (kind == .data || kind == .bss) ∧ decide (segmentProt kind / 4 % 2 = 1) = (kind == .text) := by
    intro kind; cases kind <;> decide
  exact perms _

/-! ## The load commands -/

/-- A segment has at most two sections. -/
theorem segmentSections_length (count : Nat) (placed : PlacedSegment) :
    (segmentSections count placed).length ≤ 2 := by
  unfold segmentSections; split
  · simp
  · cases kind : placed.segment.kind <;> simp [kind]

/-- What follows an executable's load commands: the rest of the first page, the segments and
`__LINKEDIT`. -/
def executableTail (image : Image) : List UInt8 :=
  zeros (pageSize - headerSize - (executableCommands image).flatten.length) ++
    (segmentBodies pageSize (placedImage image) ++
      (zeros (linkEditOffset image - (pageSize + (segmentBodies pageSize (placedImage image)).length)) ++
        ((linkEdit image).bind ++ (linkEdit image).symbols ++ (linkEdit image).strings ++
          (linkEdit image).indirect)))

/-- An executable is its header, its load commands and what follows them. -/
theorem executableBytes_split (image : Image) :
    executableBytes image = headerBytes mhExecute (executableCommands image).length
      (executableCommands image).flatten.length executableFlags ++
        ((executableCommands image).flatten ++ executableTail image) := by
  simp [executableBytes, executablePrefix, executableTail]

private theorem dyldPath_length : dyldPath.length = 14 := by decide
private theorem libSystemPath_length : libSystemPath.length = 27 := by decide

private theorem read_cmd (tag : Nat) (h : tag < 2 ^ 32) {f : List UInt8} (r : List UInt8) :
    readLe (command tag f ++ r) 0 4 = tag := read_command _ _ _ h

private theorem read_symtab (a b c d : Nat) (r : List UInt8) :
    readLe (symtabCommand a b c d ++ r) 0 4 = lcSymtab := read_command _ _ _ (by decide)

private theorem read_dysymtab (idx : Dysymtab) (r : List UInt8) :
    readLe (idx.bytes ++ r) 0 4 = lcDysymtab := read_command _ _ _ (by decide)

private theorem read_buildVersion (r : List UInt8) :
    readLe (buildVersionCommand ++ r) 0 4 = lcBuildVersion := read_command _ _ _ (by decide)

/-- Each load command of an executable has its length in its size field. -/
theorem executableCommands_sized (image : Image) :
    ∀ cmd ∈ executableCommands image, readLe cmd 4 4 = cmd.length ∧ 8 ≤ cmd.length := by
  simp only [executableCommands, linkEditCommands, imageCommands, List.mem_cons, List.mem_append,
    List.mem_map, List.not_mem_nil, or_false]
  rintro cmd (rfl | ⟨⟨index, placed⟩, -, rfl⟩ | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  · exact SegmentCommand.sized (by simp [pageZeroCommand])
  · exact SegmentCommand.sized (by
      have := segmentSections_length image.imports.length placed
      simp only [imageSegmentCommand]; omega)
  · exact SegmentCommand.sized (by simp [linkEditCommand])
  all_goals exact command_sized _ _ (by
    simp [length_le, zeros, dyldPath_length, libSystemPath_length, alignUp])

/-- A list of nonempty lists has no more lists than its flattening has elements. -/
theorem length_le_flatten {α : Type} {lists : List (List α)} (nonempty : ∀ list ∈ lists, 0 < list.length) :
    lists.length ≤ lists.flatten.length := by
  induction lists with
  | nil => simp
  | cons list rest ih =>
    have := nonempty list List.mem_cons_self
    have := ih (fun other mem => nonempty other (List.mem_cons_of_mem _ mem))
    simp only [List.flatten_cons, List.length_append, List.length_cons]; omega

/-- Walking the load commands of an executable finds each command the writer wrote. -/
theorem executable_commands (image : Image) :
    commands (executableBytes image) (executableCommands image).length headerSize =
      suffixes (executableCommands image) (executableTail image) := by
  have walk := commands_flatten (headerBytes mhExecute (executableCommands image).length
    (executableCommands image).flatten.length executableFlags) (executableCommands image)
    (executableTail image) (executableCommands_sized image)
  rw [headerBytes_length] at walk
  rw [executableBytes_split]; exact walk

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
    (suffixes cmds rest).find? found = Option.none := by
  induction cmds <;> simp_all [suffixes]

/-- A segment has a section. -/
theorem segmentSections_ne_nil (count : Nat) (placed : PlacedSegment) :
    segmentSections count placed ≠ [] := by
  unfold segmentSections; split
  · simp
  · cases kind : placed.segment.kind <;> simp [kind]

/-- Each command of an image's segments is a segment command with sections, whatever follows
it. -/
theorem imageCommands_shape {image : Image} {cmd : List UInt8} (mem : cmd ∈ imageCommands image)
    (tail : List UInt8) :
    readLe (cmd ++ tail) 0 4 = lcSegment64 ∧ readLe (cmd ++ tail) 64 4 ≠ 0 := by
  simp only [imageCommands, List.mem_map] at mem
  obtain ⟨⟨index, placed⟩, -, rfl⟩ := mem
  have count := segmentSections_length image.imports.length placed
  have shape := SegmentCommand.read_shape (seg := imageSegmentCommand image index placed)
    (by simp only [imageSegmentCommand]; omega) tail
  refine ⟨shape.1, ?_⟩
  rw [shape.2.2]
  simpa [imageSegmentCommand] using segmentSections_ne_nil image.imports.length placed

/-- The suffixes of the commands of an executable after the image's segment commands. -/
abbrev editSuffixes (image : Image) : List (List UInt8) :=
  suffixes (linkEditCommands image) (executableTail image)

/-- The suffixes of the image's segment commands. -/
abbrev imageSuffixes (image : Image) : List (List UInt8) :=
  suffixes (imageCommands image) ((linkEditCommands image).flatten ++ executableTail image)

/-- The load commands of an executable: `__PAGEZERO`, the image's segments and the rest. -/
theorem executable_suffixes (image : Image) :
    suffixes (executableCommands image) (executableTail image) =
      ((pageZeroCommand image).bytes ++ ((imageCommands image ++ linkEditCommands image).flatten ++
        executableTail image)) :: (imageSuffixes image ++ editSuffixes image) := by
  simp only [executableCommands, suffixes, suffixes_append]

/-- Among the commands after the image's segments, only `__LINKEDIT` is a segment, and it has no
sections. -/
theorem editSuffixes_segments (image : Image) :
    ∃ edit, (editSuffixes image).filter (readLe · 0 4 = lcSegment64) = [edit] ∧
      readLe edit 64 4 = 0 := by
  have shape := SegmentCommand.read_shape (seg := linkEditCommand image) (by simp [linkEditCommand])
  refine ⟨(linkEditCommand image).bytes ++ (((linkEditCommands image).drop 1).flatten ++
    executableTail image), ?_, by rw [(shape _).2.2]; simp [linkEditCommand]⟩
  simp only [editSuffixes, linkEditCommands, suffixes, List.filter_cons, List.filter_nil,
    List.drop_succ_cons, List.drop_zero, fun r => (shape r).1, read_cmd lcDyldInfoOnly (by decide),
    read_symtab, read_dysymtab, read_cmd lcLoadDylinker (by decide), read_cmd lcUuid (by decide),
    read_buildVersion, read_cmd lcMain (by decide), read_cmd lcLoadDylib (by decide)]
  simp only [lcSegment64, lcDyldInfoOnly, lcSymtab, lcDysymtab, lcLoadDylinker, lcUuid,
    lcBuildVersion, lcMain, lcLoadDylib, Nat.reduceEqDiff, decide_true, decide_false, ite_true]
  rfl

/-- The segment commands of an executable are `__PAGEZERO`, the image's segments and
`__LINKEDIT`, and those with sections are the image's. -/
theorem executable_mapped (image : Image) :
    ((suffixes (executableCommands image) (executableTail image)).filter
        (readLe · 0 4 = lcSegment64)).filter (readLe · 64 4 ≠ 0) = imageSuffixes image ∧
    ∃ zero edit, (suffixes (executableCommands image) (executableTail image)).filter
        (readLe · 0 4 = lcSegment64) = zero :: (imageSuffixes image ++ [edit]) ∧
      (zero.drop 8).take 16 = field16 pageZeroSegment := by
  obtain ⟨edit, editSegments, editEmpty⟩ := editSuffixes_segments image
  have zero := SegmentCommand.read_shape (seg := pageZeroCommand image) (by simp [pageZeroCommand])
  have images := filter_suffixes_all (keep := (readLe · 0 4 = lcSegment64)) (cmds := imageCommands image)
    (fun cmd mem tail => by simp [(imageCommands_shape mem tail).1])
    ((linkEditCommands image).flatten ++ executableTail image)
  have sections := filter_suffixes_all (keep := (readLe · 64 4 ≠ 0)) (cmds := imageCommands image)
    (fun cmd mem tail => by simp [(imageCommands_shape mem tail).2])
    ((linkEditCommands image).flatten ++ executableTail image)
  have segments : (suffixes (executableCommands image) (executableTail image)).filter
      (readLe · 0 4 = lcSegment64) =
        ((pageZeroCommand image).bytes ++ ((imageCommands image ++ linkEditCommands image).flatten ++
          executableTail image)) :: (imageSuffixes image ++ [edit]) := by
    rw [executable_suffixes, List.filter_cons, List.filter_append, images]
    simp only [editSuffixes] at editSegments
    simp [fun rest => (zero rest).1, editSegments]
  refine ⟨?_, _, edit, segments, by rw [(zero _).2.1]; simp [pageZeroCommand, field16_of_length,
    field16_length]⟩
  rw [segments, List.filter_cons, List.filter_append, sections]
  have zEmpty : ∀ rest, readLe ((pageZeroCommand image).bytes ++ rest) 64 4 = 0 :=
    fun rest => (zero rest).2.2.trans (by simp [pageZeroCommand])
  simp [zEmpty, editEmpty]

/-! ## The segments' mappings -/

/-- The bytes of each placed segment lie in the executable at the segment's offset, when the
header and the commands fit in the first page. -/
theorem executableBytes_segment {image : Image} {placed : PlacedSegment}
    (commands : headerSize + (executableCommands image).flatten.length ≤ pageSize)
    (mem : placed ∈ placedImage image) :
    ∃ before tail : List UInt8, executableBytes image = before ++ placed.segment.bytes ++ tail ∧
      before.length = placed.offset := by
  obtain ⟨before, tail, split, length⟩ := segmentBodies_split (by decide : 0 < pageSize) mem
  refine ⟨executablePrefix image ++ before, tail ++ (zeros (linkEditOffset image -
    (pageSize + (segmentBodies pageSize (placedImage image)).length)) ++ ((linkEdit image).bind ++
      (linkEdit image).symbols ++ (linkEdit image).strings ++ (linkEdit image).indirect)), ?_, ?_⟩
  · rw [executableBytes, placedImage, split]; simp
  · simp [executablePrefix, headerBytes, length_le, zeros, headerSize] at commands ⊢
    omega

/-- Each placed segment of an image that fits fits. -/
theorem placedFits {image : Image} {code : Segment} {rest : List Segment}
    (fits : ImageFits image code rest) {placed : PlacedSegment} (mem : placed ∈ placedImage image) :
    PlacedFits image.imports.length placed := by
  have inImage : placed.segment ∈ image.segments := by
    rw [← placeSegments_segments pageSize pageSize image.segments]; exact List.mem_map_of_mem mem
  obtain ⟨wide, inside, -⟩ := fits.each _ inImage
  obtain ⟨before, tail, split, length⟩ := executableBytes_segment fits.commands mem
  have file := fits.file; rw [split] at file; simp only [List.length_append] at file
  refine ⟨wide, ⟨inside, by omega⟩, fun nonzero text => ?_, fun nonzero data => ?_⟩
  all_goals rcases fits.imports with none | ⟨dataSegment, importsFit⟩
  all_goals try (simp [none] at nonzero)
  · obtain ⟨segments, -, others⟩ := fits.segments
    rw [segments, List.mem_cons] at inImage
    rcases inImage with same | other
    · rw [same]; exact importsFit.room.1
    · exact absurd text (others _ other)
  · have : placed.segment ∈ image.segments.filter (·.kind = .data) := by simp [inImage, data]
    rw [importsFit.unique, List.mem_singleton] at this; rw [this]; exact importsFit.room.2

/-- Mapping over the image's segment commands is mapping over its placed segments, when what
is mapped does not depend on the command's index. -/
theorem imageCommands_map {β : Type} {image : Image} {view : List UInt8 → β}
    {each : PlacedSegment → β}
    (same : ∀ index, ∀ placed ∈ placedImage image, view (imageSegmentCommand image index placed).bytes =
      each placed) :
    (imageCommands image).map view = (placedImage image).map each := by
  have length : (placedImage image).length ≤ (List.range image.segments.length).length := by
    simp [placedImage, placeSegments_length]
  rw [imageCommands, List.map_map]
  conv => rhs; rw [← List.map_snd_zip length, List.map_map]
  apply List.map_congr_left
  rintro ⟨index, placed⟩ zipped
  exact same index placed (List.of_mem_zip zipped).2

/-- The loader maps the image's segment commands as `imageMapping` maps the image's segments. -/
theorem mappings_image {image : Image} {code : Segment} {rest : List Segment}
    (fits : ImageFits image code rest) (slide : Nat) :
    (imageSuffixes image).map (segmentMapping (executableBytes image) slide) =
      image.segments.map (imageMapping slide) := by
  have mapped : ∀ index, ∀ placed ∈ placedImage image, ∀ tail,
      segmentMapping (executableBytes image) slide
        ((imageSegmentCommand image index placed).bytes ++ tail) = imageMapping slide placed.segment := by
    intro index placed mem tail
    have inImage : placed.segment ∈ image.segments := by
      rw [← placeSegments_segments pageSize pageSize image.segments]
      exact List.mem_map_of_mem mem
    exact segmentMapping_image (placedFits fits mem) (fits.each _ inImage).2.2
      (executableBytes_segment fits.commands mem) slide tail
  rw [map_suffixes (view := segmentMapping (executableBytes image) slide)]
  · rw [imageCommands_map (each := fun placed => imageMapping slide placed.segment)]
    · conv => rhs; rw [← placeSegments_segments pageSize pageSize image.segments]
      simp [placedImage]
    · intro index placed mem
      simpa using mapped index placed mem []
  · intro cmd mem tail
    simp only [imageCommands, List.mem_map] at mem
    obtain ⟨⟨index, placed⟩, zipped, rfl⟩ := mem
    have inPlaced := (List.of_mem_zip zipped).2
    rw [mapped index placed inPlaced tail, ← mapped index placed inPlaced [], List.append_nil]

/-! ## The stubs and the words of the imports -/

/-- The flags of the sections of an executable's segments. -/
theorem executableSection_flags (kind : SectionKind) (name : List UInt8) (spot : SectionSpot)
    (flags : Nat) : (executableSection kind name spot flags).flags = flags := rfl

@[inherit_doc executableSection_flags]
theorem restSection_flags (kind : SectionKind) (part : Nat) (placed : PlacedSegment)
    (flags : Nat) : (restSection kind part placed flags).flags = flags := rfl

@[inherit_doc executableSection_flags]
theorem stubsHeader_flags (count : Nat) (placed : PlacedSegment) :
    (stubsHeader count placed).flags = codeAttributes + sSymbolStubs := rfl

@[inherit_doc executableSection_flags]
theorem gotHeader_flags (count : Nat) (placed : PlacedSegment) :
    (gotHeader count placed).flags = sNonLazyPointers := rfl


/-- The types of the sections of an executable's segments, in the low byte of their flags. -/
theorem stubsHeader_type (count : Nat) (placed : PlacedSegment) :
    (stubsHeader count placed).flags % 256 = sSymbolStubs := by
  rw [stubsHeader_flags]; decide
@[inherit_doc stubsHeader_type]
theorem gotHeader_type (count : Nat) (placed : PlacedSegment) :
    (gotHeader count placed).flags % 256 = sNonLazyPointers := by
  rw [gotHeader_flags]; decide
@[inherit_doc stubsHeader_type]
theorem restSection_type (kind : SectionKind) (part : Nat) (placed : PlacedSegment) (flags : Nat) :
    (restSection kind part placed flags).flags % 256 = flags % 256 := by
  rw [restSection_flags]
@[inherit_doc stubsHeader_type]
theorem executableSection_type (kind : SectionKind) (name : List UInt8) (spot : SectionSpot)
    (flags : Nat) : (executableSection kind name spot flags).flags % 256 = flags % 256 := by
  rw [executableSection_flags]
@[inherit_doc stubsHeader_type]
theorem sectionFlags_type (kind : SectionKind) :
    sectionFlags kind % 256 = if kind = .bss then sZerofill else 0 := by
  cases kind <;> decide

@[inherit_doc stubsHeader_type]
theorem codeAttributes_type : codeAttributes % 256 = 0 := by decide

/-- A segment has a section of a type, stubs or words, only when it holds code or data
respectively and the image imports something. -/
theorem segmentSections_filter (count : Nat) (placed : PlacedSegment) :
    (segmentSections count placed).filter (·.flags % 256 = sSymbolStubs) =
      (if count ≠ 0 ∧ placed.segment.kind = .text then [stubsHeader count placed] else []) ∧
    (segmentSections count placed).filter (·.flags % 256 = sNonLazyPointers) =
      (if count ≠ 0 ∧ placed.segment.kind = .data then [gotHeader count placed] else []) := by
  unfold segmentSections
  split
  all_goals
    rename_i nonzero
    cases kind : placed.segment.kind <;>
      simp only [kind, nonzero, List.filter_cons, List.filter_nil, stubsHeader_type,
        restSection_type, gotHeader_type, executableSection_type, sectionFlags_type,
        codeAttributes_type]
  all_goals simp [sSymbolStubs, sNonLazyPointers, sZerofill, nonzero]

/-- The section headers of the image's segment commands are those of its placed segments. -/
theorem headers_image {image : Image} {code : Segment} {rest : List Segment}
    (fits : ImageFits image code rest) :
    (imageSuffixes image).flatMap sectionHeaders =
      (placedImage image).flatMap (segmentSections image.imports.length) := by
  have read : ∀ index, ∀ placed ∈ placedImage image, ∀ tail,
      sectionHeaders ((imageSegmentCommand image index placed).bytes ++ tail) =
        segmentSections image.imports.length placed := fun index placed mem tail =>
    (SegmentCommand.readsBack (imageSegmentCommand_fits (placedFits fits mem)) tail).sections
  rw [List.flatMap_def, map_suffixes (view := sectionHeaders), imageCommands_map
    (each := segmentSections image.imports.length), ← List.flatMap_def]
  · intro index placed mem; simpa using read index placed mem []
  · intro cmd mem tail
    simp only [imageCommands, List.mem_map] at mem
    obtain ⟨⟨index, placed⟩, zipped, rfl⟩ := mem
    have inPlaced := (List.of_mem_zip zipped).2
    rw [read index placed inPlaced tail, ← read index placed inPlaced [], List.append_nil]

/-- Keeping the images of the elements a predicate holds of. -/
theorem flatMap_singletons {α β : Type} (items : List α) (keep : α → Prop) [DecidablePred keep]
    (image : α → β) :
    items.flatMap (fun item => if keep item then [image item] else []) =
      (items.filter keep).map image := by
  induction items with
  | nil => rfl
  | cons item rest ih => by_cases kept : keep item <;> simp [kept, ih]

/-- The image's first placed segment holds its code. -/
theorem placedImage_first {image : Image} {code : Segment} {rest : List Segment}
    (fits : ImageFits image code rest) :
    ∃ first others, placedImage image = first :: others ∧ first.segment = code ∧
      others.map PlacedSegment.segment = rest := by
  have placed := placeSegments_segments pageSize pageSize image.segments
  rw [fits.segments.1] at placed
  cases shape : placedImage image with
  | nil => simp [placedImage, fits.segments.1, placeSegments] at shape
  | cons first others =>
    rw [placedImage, fits.segments.1] at shape
    rw [shape] at placed
    simp only [List.map_cons, List.cons.injEq] at placed
    exact ⟨_, _, rfl, placed⟩

/-- An image's executable has one section of stubs, at the start of its code, when the image
imports something, and none otherwise. -/
theorem stubs_image {image : Image} {code : Segment} {rest : List Segment}
    (fits : ImageFits image code rest) :
    ∃ first, (placedImage image).head? = some first ∧ first.segment = code ∧
      ((placedImage image).flatMap (segmentSections image.imports.length)).filter
          (·.flags % 256 = sSymbolStubs) =
        if image.imports.length ≠ 0 then [stubsHeader image.imports.length first] else [] := by
  obtain ⟨first, others, placed, isCode, segments⟩ := placedImage_first fits
  refine ⟨first, by simp [placed], isCode, ?_⟩
  rw [placed, List.filter_flatMap, List.flatMap_cons, (segmentSections_filter _ _).1]
  have none : others.flatMap (fun placed => (segmentSections image.imports.length placed).filter
      (·.flags % 256 = sSymbolStubs)) = [] := by
    simp only [List.flatMap_eq_nil_iff, (segmentSections_filter _ _).1]
    intro other mem
    simp [fits.segments.2.2 _ (segments ▸ List.mem_map_of_mem mem)]
  rw [none, isCode, fits.segments.2.1]
  by_cases zero : image.imports.length = 0 <;> simp [zero]

/-- An image's executable has one section of words, at the start of its data, when the image
imports something. -/
theorem got_image {image : Image} {code data : Segment}
    (importsFit : ImportsFit image code data) (nonzero : image.imports.length ≠ 0) :
    ∃ placed, placed.segment = data ∧
      ((placedImage image).flatMap (segmentSections image.imports.length)).filter
          (·.flags % 256 = sNonLazyPointers) = [gotHeader image.imports.length placed] := by
  rw [List.filter_flatMap]
  simp only [(segmentSections_filter _ _).2, nonzero, ne_eq, not_false_eq_true, true_and]
  rw [flatMap_singletons]
  have unique := importsFit.unique
  rw [← placeSegments_segments pageSize pageSize image.segments, List.filter_map] at unique
  obtain ⟨placed, others, kept, isData, none⟩ := List.map_eq_cons_iff.mp unique
  simp only [List.map_eq_nil_iff] at none; subst none
  refine ⟨placed, isData, ?_⟩
  simp only [Function.comp_def] at kept; simp [placedImage, kept]

/-! ## The imports' names -/

/-- The tables the loader names an image's imports with, where the writer puts them. -/
def importTables (image : Image) : ImportTables :=
  let symoff : Nat := linkEditOffset image + (linkEdit image).bind.length
  let stroff : Nat := symoff + (linkEdit image).symbols.length
  { file := executableBytes image,
    strings := ((executableBytes image).drop stroff).take (linkEdit image).strings.length,
    symoff, indirectOff := stroff + (linkEdit image).strings.length }

/-- An image's executable holds `__LINKEDIT` from its offset to its end. -/
theorem executable_linkEdit {image : Image}
    (commands : headerSize + (executableCommands image).flatten.length ≤ pageSize) :
    ∃ front, executableBytes image = front ++ ((linkEdit image).bind ++
      ((linkEdit image).symbols ++ ((linkEdit image).strings ++ (linkEdit image).indirect))) ∧
      front.length = linkEditOffset image := by
  have start : (executablePrefix image).length = pageSize := by
    simp [executablePrefix, headerBytes, length_le, zeros, headerSize] at commands ⊢; omega
  have aligned := le_alignUp (pageSize + (segmentBodies pageSize (placedImage image)).length) pageSize
  refine ⟨executablePrefix image ++ segmentBodies pageSize (placedImage image) ++
    zeros (linkEditOffset image - (pageSize + (segmentBodies pageSize (placedImage image)).length)),
    by simp [executableBytes], ?_⟩
  simp only [List.length_append, start, zeros, List.length_replicate, linkEditOffset] at aligned ⊢
  omega

/-- An image's executable holds `__LINKEDIT` from its offset to its end. -/
theorem linkEdit_drop {image : Image}
    (commands : headerSize + (executableCommands image).flatten.length ≤ pageSize) :
    (executableBytes image).drop (linkEditOffset image) = (linkEdit image).bind ++
      ((linkEdit image).symbols ++ ((linkEdit image).strings ++ (linkEdit image).indirect)) := by
  obtain ⟨front, shape, length⟩ := executable_linkEdit commands
  rw [shape, ← length, List.drop_left]

/-- The loader names each import of an image that fits by its indirect symbol, its symbol and
its name. -/
theorem importName_image {image : Image} {code data : Segment} {rest : List Segment}
    (fits : ImageFits image code rest) (importsFit : ImportsFit image code data) {i : Nat}
    (inRange : i < image.imports.length) :
    (importTables image).name i = .ok image.imports[i].symbol := by
  have edit := linkEdit_drop fits.commands
  have file := fits.file
  have names := StringTable.build_holds (image.imports.map ImageImport.symbol)
  have nameIn := StringTable.offset_lt names i (by simpa using inRange)
  obtain ⟨tail, named⟩ := names.2 i (by simpa using inRange)
  have length := congrArg List.length edit
  simp only [List.length_drop, List.length_append] at length
  have indirectLength : (linkEdit image).indirect.length = 4 * (2 * image.imports.length) := by
    simp [linkEdit, length_flatten_records (le 4) (length_le 4)]; omega
  have stringsLength : (linkEdit image).strings.length =
      (importNames image).bytes.length + (alignUp (importNames image).bytes.length 8 -
        (importNames image).bytes.length) := by
    simp [linkEdit, paddedTable, zeros]
  -- the indirect entry holds the import's index, and its symbol's record holds its name's offset
  have symbols : (executableBytes image).drop (importTables image).symoff =
      (linkEdit image).symbols ++ ((linkEdit image).strings ++ (linkEdit image).indirect) := by
    simp only [importTables]; rw [← List.drop_drop, edit, List.drop_left]
  have stringsAt : (executableBytes image).drop
      ((importTables image).symoff + (linkEdit image).symbols.length) =
        (linkEdit image).strings ++ (linkEdit image).indirect := by
    rw [← List.drop_drop, symbols, List.drop_left]
  have indirectAt : (executableBytes image).drop (importTables image).indirectOff =
      (linkEdit image).indirect := by
    rw [show (importTables image).indirectOff = (importTables image).symoff +
      (linkEdit image).symbols.length + (linkEdit image).strings.length from rfl,
      ← List.drop_drop, stringsAt, List.drop_left]
  have indirect : readLe (executableBytes image) ((importTables image).indirectOff + 4 * i) 4 = i := by
    rw [← readLe_drop, indirectAt]
    simp only [linkEdit, List.map_append, List.flatten_append]
    rw [readLe_eq, Nat.mul_comm, drop_flatten_records (le 4) (length_le 4) _ _
      (by simpa using inRange)]
    simp [take_le_append, leValue_le]; omega
  have symbol : readLe (executableBytes image) ((importTables image).symoff +
      nlistSize * readLe (executableBytes image) ((importTables image).indirectOff + 4 * i) 4) 4 =
        (importNames image).offset i := by
    rw [indirect, ← readLe_drop, symbols, Nat.mul_comm]
    simp only [linkEdit]
    rw [readLe_eq, drop_flatten_records (fun k => importSymbolBytes ((importNames image).offset k))
      (fun _ => by simp [importSymbolBytes, length_le, nlistSize]) _ _ (by simpa using inRange)]
    simp [importSymbolBytes, take_le_append, leValue_le]
    simp only [importNames] at *
    omega
  simp only [ImportTables.name, show (importTables image).file = executableBytes image from rfl,
    symbol, show (importTables image).strings = (linkEdit image).strings by
      have := stringsAt; simp only [importTables] at this ⊢; rw [this]; simp]
  apply readName_of_drop _ (importsFit.each i inRange).2.2
  refine ⟨tail ++ zeros (alignUp (importNames image).bytes.length 8 - (importNames image).bytes.length), ?_⟩
  simp only [linkEdit, paddedTable, importNames] at named nameIn ⊢
  rw [List.drop_append_of_le_length (Nat.le_of_lt nameIn), named]; simp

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
    (fits : ImageFits image code rest) (importsFit : ImportsFit image code data)
    {first : PlacedSegment} (isCode : first.segment = code) (slide : Nat) :
    stubImports (importTables image) slide (stubsHeader image.imports.length first) =
      .ok (image.imports.map fun imp => { symbol := imp.symbol, entry := slide + imp.thunk }) := by
  obtain ⟨addr, size, reserved1, reserved2⟩ := stubsHeader_fields image.imports.length first
  rw [stubImports, size, reserved1, reserved2, addr, isCode,
    Nat.mul_div_cancel_left _ (by decide : 0 < stubSize)]
  conv => rhs; rw [← map_range_getD image.imports, List.map_map]
  apply mapM_ok_of_mem; simp only [List.mem_range]; intro i inRange
  rw [Nat.zero_add, importName_image fits importsFit inRange]
  simp [List.getD_eq_getElem?_getD, inRange, (importsFit.each i inRange).1, pure, Except.pure,
    bind, Except.bind, Nat.add_assoc]

/-- The words dyld writes for an image that fits are those of its imports at the slide. -/
theorem pointerSlots_image {image : Image} {code data : Segment}
    (importsFit : ImportsFit image code data) {placed : PlacedSegment} (isData : placed.segment = data)
    (slide : Nat) :
    pointerSlots slide (gotHeader image.imports.length placed) =
      image.imports.map fun imp => slide + imp.slot := by
  obtain ⟨addr, size⟩ := gotHeader_fields image.imports.length placed
  rw [pointerSlots, size, addr, isData, Nat.mul_div_cancel_left _ (by decide : 0 < 8)]
  conv => rhs; rw [← map_range_getD image.imports, List.map_map]
  apply List.map_congr_left; intro i inRange; rw [List.mem_range] at inRange
  simp [List.getD_eq_getElem?_getD, inRange, (importsFit.each i inRange).2.1, Nat.add_assoc]

/-! ## The commands found by type -/

/-- The commands of an executable `load` finds by type, with the fields it reads. This is
proof-only evidence. -/
structure Found (image : Image) (cmds : List (List UInt8)) : Prop where
  /-- the entry's command holds the entry's offset from the header -/
  main : ∃ main, cmds.find? (fun x => decide (readLe x 0 4 = lcMain)) = some main ∧
    readLe main 8 8 = image.entry - textBase image
  /-- the symbol table's command holds where the symbols and the strings lie -/
  symtab : ∃ symtab, cmds.find? (fun x => decide (readLe x 0 4 = lcSymtab)) = some symtab ∧
    readLe symtab 8 4 = (importTables image).symoff ∧
    readLe symtab 16 4 = (importTables image).symoff + (linkEdit image).symbols.length ∧
    readLe symtab 20 4 = (linkEdit image).strings.length
  /-- the index's command holds where the indirect symbol table lies -/
  dysymtab : ∃ dysymtab, cmds.find? (fun x => decide (readLe x 0 4 = lcDysymtab)) = some dysymtab ∧
    readLe dysymtab 56 4 = (importTables image).indirectOff

private theorem find?_ne {c t : Nat} (ne : t ≠ c) {k : List UInt8} {ks : List (List UInt8)}
    {r : List UInt8} (h : ∀ r', readLe (k ++ r') 0 4 = t) :
    (suffixes (k :: ks) r).find? (fun x => decide (readLe x 0 4 = c)) =
      (suffixes ks r).find? (fun x => decide (readLe x 0 4 = c)) := by
  simp only [suffixes, List.find?_cons, h, decide_eq_false ne]

private theorem find?_eq {c : Nat} {k : List UInt8} {ks : List (List UInt8)} {r : List UInt8}
    (h : ∀ r', readLe (k ++ r') 0 4 = c) :
    (suffixes (k :: ks) r).find? (fun x => decide (readLe x 0 4 = c)) =
      some (k ++ (ks.flatten ++ r)) := by
  simp only [suffixes, List.find?_cons, h, decide_true]

/-- `load` finds the entry, the symbol table and its index among the commands of an executable
that fits. -/
theorem executable_found {image : Image} {code : Segment} {rest : List Segment}
    (fits : ImageFits image code rest) :
    Found image (suffixes (executableCommands image) (executableTail image)) := by
  obtain ⟨front, shape, length⟩ := executable_linkEdit fits.commands
  have edit := congrArg List.length shape
  have file := fits.file; have entry := fits.entry.2
  simp only [List.length_append] at edit; simp only [Nat.reducePow] at file entry
  have symoff : (importTables image).symoff < 4294967296 := by simp only [importTables]; omega
  have stroff : (importTables image).symoff + (linkEdit image).symbols.length < 4294967296 := by
    simp only [importTables]; omega
  have strsize : (linkEdit image).strings.length < 4294967296 := by omega
  have indirect : (importTables image).indirectOff < 4294967296 := by simp only [importTables]; omega
  have zero := SegmentCommand.read_shape (seg := pageZeroCommand image) (by simp [pageZeroCommand])
  have zeroType : ∀ t, readLe ((pageZeroCommand image).bytes ++ t) 0 4 = lcSegment64 := fun t => (zero t).1
  have editType : ∀ t, readLe ((linkEditCommand image).bytes ++ t) 0 4 = lcSegment64 :=
    fun t => (SegmentCommand.read_shape (seg := linkEditCommand image) (by simp [linkEditCommand]) t).1
  have images := fun code (ne : code ≠ lcSegment64) =>
    find?_suffixes_none (found := fun x => decide (readLe x 0 4 = code)) (cmds := imageCommands image)
      (fun cmd mem tail => by simp [(imageCommands_shape mem tail).1, Ne.symm ne])
      ((linkEditCommands image).flatten ++ executableTail image)
  have skip2 : ∀ {c : Nat}, c ≠ lcSegment64 → c ≠ lcDyldInfoOnly →
      (suffixes (executableCommands image) (executableTail image)).find?
        (fun x => decide (readLe x 0 4 = c)) =
        (suffixes ((linkEditCommands image).drop 2) (executableTail image)).find?
          (fun x => decide (readLe x 0 4 = c)) := fun {c} h1 h2 => by
    rw [executable_suffixes, List.find?_cons, zeroType, decide_eq_false (Ne.symm h1),
      List.find?_append, images _ h1, Option.none_or, editSuffixes, linkEditCommands,
      find?_ne h1.symm editType, find?_ne h2.symm (read_cmd lcDyldInfoOnly (by decide))]; rfl
  refine ⟨?_, ?_, ?_⟩
  · constructor; constructor
    · rw [skip2 (by decide) (by decide), linkEditCommands, List.drop_succ_cons, List.drop_succ_cons,
        List.drop_zero, find?_ne (by decide) (read_symtab _ _ _ _), find?_ne (by decide) (read_dysymtab _),
        find?_ne (by decide) (read_cmd lcLoadDylinker (by decide)),
        find?_ne (by decide) (read_cmd lcUuid (by decide)),
        find?_ne (by decide) read_buildVersion, find?_eq (read_cmd lcMain (by decide))]
    · rw [show (8 : Nat) = 8 + 0 from rfl, read_command_field _ _ _ (by simp [length_le]),
        readLe_here_le]; omega
  · constructor; constructor
    · rw [skip2 (by decide) (by decide), linkEditCommands, List.drop_succ_cons, List.drop_succ_cons,
        List.drop_zero, find?_eq (read_symtab _ _ _ _)]
    · simp only [importTables] at symoff stroff ⊢
      refine ⟨?_, ?_, ?_⟩
      · rw [show (8 : Nat) = 8 + 0 from rfl, symtabCommand, read_command_field _ _ _ (by simp [length_le])]
        simp only [List.append_assoc]; rw [readLe_here_le]; omega
      · rw [show (16 : Nat) = 8 + 8 from rfl, symtabCommand, read_command_field _ _ _ (by simp [length_le])]
        simp only [List.append_assoc, readLe_skip_le, Nat.reduceLeDiff, Nat.reduceSub,
          Nat.le_refl, Nat.sub_self]; rw [readLe_here_le]; omega
      · rw [show (20 : Nat) = 8 + 12 from rfl, symtabCommand, read_command_field _ _ _ (by simp [length_le])]
        simp only [List.append_assoc, readLe_skip_le, Nat.reduceLeDiff, Nat.reduceSub,
          Nat.le_refl, Nat.sub_self]; rw [← List.append_nil (le 4 _), readLe_here_le]; omega
  · constructor; constructor
    · rw [skip2 (by decide) (by decide), linkEditCommands, List.drop_succ_cons, List.drop_succ_cons,
        List.drop_zero, find?_ne (by decide) (read_symtab _ _ _ _), find?_eq (read_dysymtab _)]
    · simp only [importTables] at indirect ⊢
      rw [show (56 : Nat) = 8 + 48 from rfl, Dysymtab.bytes, read_command_field _ _ _ (by simp [length_le, zeros])]
      simp only [List.append_assoc, readLe_skip_le,
        readLe_skip (by simp [zeros] : (zeros 24).length = 24), Nat.reduceLeDiff, Nat.reduceSub,
        Nat.le_refl, Nat.sub_self]; rw [readLe_here_le]; omega

/-- The first of an executable's segment commands named `__TEXT` is the code's, whose address is
that of the header. -/
theorem text_found {image : Image} {code : Segment} {rest : List Segment}
    (fits : ImageFits image code rest) (zero edit : List UInt8)
    (zeroName : (zero.drop 8).take 16 = field16 pageZeroSegment) :
    ∃ text, (zero :: (imageSuffixes image ++ [edit])).find?
        (fun cmd => decide ((cmd.drop 8).take 16 = field16 textSegment)) = some text ∧
      readLe text 24 8 = textBase image := by
  obtain ⟨first, others, placed, isCode, -⟩ := placedImage_first fits
  have count : image.segments.length = others.length + 1 := by
    have := placeSegments_length pageSize pageSize image.segments
    rw [← placedImage, placed] at this; simp at this; omega
  have commands : imageCommands image = (imageSegmentCommand image 0 first).bytes ::
      ((List.range others.length).zip others).map
        (fun (index, placed) => (imageSegmentCommand image (index + 1) placed).bytes) := by
    rw [imageCommands, placed, count, List.range_succ_eq_map]
    simp [List.zip_map_left]
  have mem : first ∈ placedImage image := by simp [placed]
  have read := SegmentCommand.readsBack (imageSegmentCommand_fits (index := 0) (placedFits fits mem))
  have zeroNot : ¬field16 pageZeroSegment = field16 textSegment := by decide
  refine ⟨(imageSegmentCommand image 0 first).bytes ++
    ((((List.range others.length).zip others).map
      (fun (index, placed) => (imageSegmentCommand image (index + 1) placed).bytes)).flatten ++
        ((linkEditCommands image).flatten ++ executableTail image)), ?_, (read _).vmaddr.trans ?_⟩
  · rw [imageSuffixes, commands, suffixes, List.find?_cons, zeroName, List.cons_append,
      List.find?_cons, (read _).segname]
    simp only [imageSegmentCommand, isCode, fits.segments.2.1, executableSegName,
      field16_of_length (field16_length _), zeroNot, decide_false, decide_true]
  · simp [imageSegmentCommand, textBase, placed]

/-! ## A successful load -/

/-- Loading the file the writer gives for an image that `imageFits` accepts gives the state
`Loaded.ofImage`. The proof reads every command and table `load` looks at back from the file. -/
theorem load_executableBytes {config : LoadConfig} {image : Image} (fits : imageFits image = true) :
    ∀ loaded, load config (executableBytes image) = .ok loaded →
      loaded = Loaded.ofImage config image := by
  intro loaded loads
  obtain ⟨code, rest, fit⟩ := imageFits_fits fits
  have commands := fit.commands
  have few := length_le_flatten (lists := executableCommands image)
    (fun cmd mem => by have := (executableCommands_sized image cmd mem).2; omega)
  have header := headerBytes_readsBack (fileType := mhExecute)
    (ncmds := (executableCommands image).length)
    (sizeofcmds := (executableCommands image).flatten.length) (flags := executableFlags)
    ⟨by decide, by simp only [pageSize, headerSize] at commands; omega, by decide⟩
    ((executableCommands image).flatten ++ executableTail image)
  rw [← executableBytes_split] at header
  obtain ⟨mapped, zero, edit, segments, zeroName⟩ := executable_mapped image
  have mappedEq : (zero :: (imageSuffixes image ++ [edit])).filter
      (fun x => decide ¬readLe x 64 4 = 0) = imageSuffixes image := by rw [← segments]; exact mapped
  obtain ⟨text, textFind, textAddr⟩ := text_found fit zero edit zeroName
  obtain ⟨⟨main, mainFind, mainOffset⟩, ⟨symtab, symtabFind, symoff, stroff, strsize⟩,
    ⟨dysymtab, dysymtabFind, indirectOff⟩⟩ := executable_found fit
  have entry : config.loadBias + readLe text 24 8 + readLe main 8 8 =
      config.loadBias + image.entry := by have := fit.entry.1; rw [textAddr, mainOffset]; omega
  have tables : ImportTables.mk (executableBytes image)
      (((executableBytes image).drop (readLe symtab 16 4)).take (readLe symtab 20 4))
      (readLe symtab 8 4) (readLe dysymtab 56 4) = importTables image := by
    rw [symoff, stroff, strsize, indirectOff]; rfl
  unfold load at loads
  simp only [header.magic, header.cpu, header.fileType, header.ncmds, header.flags,
    executable_commands, segments, ne_eq, not_true_eq_false, ite_false, mappedEq, textFind,
    mainFind, symtabFind, dysymtabFind, entry, tables, mappings_image fit, headers_image fit,
    executableFlags, Nat.reduceDiv, Nat.reduceMod] at loads
  obtain ⟨first, -, isCode, stubsEq⟩ := stubs_image fit
  simp only [stubsEq, Nat.one_ne_zero, ite_false] at loads
  cases hProb : ((imageSuffixes image).filterMap (segmentProblem (executableBytes image) config.loadBias)).head? with
  | some p => simp only [hProb, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at loads; split at loads <;> cases loads
  | none =>
    simp only [hProb] at loads
    split at loads
    · simp only [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at loads; cases loads
    simp only [bind_eq_ok] at loads; obtain ⟨-, -, loads⟩ := loads
    split at loads
    · simp only [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at loads; cases loads
    -- the image imports nothing, or its stubs and words are where the writer puts them
    by_cases nothing : image.imports.length = 0
    · have empty : image.imports = [] := List.eq_nil_of_length_eq_zero nothing
      simp [nothing, pure, Except.pure, bind, Except.bind] at loads
      rw [Loaded.ofImage_of_imports empty, ← loads]
      simp [fit.pie]
    rcases fit.imports with empty | ⟨data, importsFit⟩
    · simp [empty] at nothing
    obtain ⟨placed, isData, gotEq⟩ := got_image importsFit nothing
    have nonempty : image.imports.isEmpty = false :=
      List.isEmpty_eq_false_iff.mpr (by intro h; simp [h] at nothing)
    simp only [nothing, ne_eq, not_false_eq_true, ite_true, List.mapM_cons, List.mapM_nil,
      stubImports_image fit importsFit isCode, gotEq, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, pointerSlots_image importsFit isData,
      pure, Except.pure, bind, Except.bind, List.flatten_cons, List.flatten_nil,
      List.isEmpty_map, nonempty, Bool.false_eq_true, ite_false, Except.ok.injEq] at loads
    subst loads
    have overlay : slotOverlay config.background
        (image.imports.map fun imp => config.loadBias + imp.slot) =
          slotBytes config config.loadBias image.imports := by
      funext bytes addr; simp [slotOverlay, slotBytes, inSlot, List.any_map, Function.comp_def]
    rw [overlay]; unfold Loaded.ofImage
    simp only [fit.pie, ite_true, nonempty, Bool.false_eq_true, ite_false]

/-- Every state the Mach-O loader gives places the stack: it checks the stack and gives the
state of its segments, with only the bytes of the imports' words and the imports changed. -/
theorem load_stackPlaced {config : LoadConfig} {file : List UInt8} {loaded : Loaded}
    (loads : load config file = .ok loaded) : StackPlaced 0 config loaded := by
  unfold load at loads
  simp only [ite_eq_ok, bind_eq_ok, throw_eq_ok, false_and, exists_false, and_false,
    false_or] at loads
  obtain ⟨-, -, -, -, -, loads⟩ := loads
  -- each check that throws is passed
  split at loads
  · simp only [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at loads; cases loads
  all_goals
    iterate 4 (split at loads <;> try (rw [throw_eq_ok] at loads; cases loads))
    simp only [bind_eq_ok] at loads
    obtain ⟨⟨⟩, checked, loads⟩ := loads
    rw [ite_eq_ok] at loads
    rcases loads with ⟨bad, hBad⟩ | ⟨-, loads⟩
    · simp only [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hBad; cases hBad
    obtain ⟨imports, -, loads⟩ := bind_eq_ok.mp loads
    have placed := stackPlaced_ofSegments checked
    split at loads <;> simp only [pure, Except.pure, Except.ok.injEq] at loads <;> subst loads
    · exact placed _ _
    · simp only [StackPlaced, Loaded.ofSegments, Memory.writable] at placed ⊢
      exact placed _ 0

/-- At any address outside every `slot..slot+8` interval, `slotOverlay` returns the original byte. -/
theorem slotOverlay_outside {background : Nat → UInt8} {slots : List Nat}
    {bytes : Nat → UInt8} {addr : Nat}
    (outside : ∀ slot ∈ slots, addr < slot ∨ slot + 8 ≤ addr) :
    slotOverlay background slots bytes addr = bytes addr := by
  have notIn : slots.any (fun slot => slot ≤ addr && addr < slot + 8) = false := by
    simp only [List.any_eq_false, Bool.and_eq_true, decide_eq_true_eq, not_and]
    intro slot mem
    have apart : addr < slot ∨ slot + 8 ≤ addr := outside slot mem
    omega
  simp [slotOverlay, notIn]

/-- The Mach-O loader refuses a slide that is not a multiple of the page size, so every
successful load has a page-aligned load bias. -/
theorem load_bias_aligned {config : LoadConfig} {file : List UInt8} {loaded : Loaded}
    (loads : load config file = .ok loaded) : config.loadBias % pageSize = 0 := by
  unfold load at loads
  simp only [ite_eq_ok, bind_eq_ok, throw_eq_ok, false_and, exists_false, and_false,
    false_or] at loads
  obtain ⟨-, -, -, -, aligned, -⟩ := loads
  omega

/-- Every state the Mach-O loader produces has pairwise disjoint mapping regions. -/
theorem load_disjoint {config : LoadConfig} {file : List UInt8} {loaded : Loaded}
    (loads : load config file = .ok loaded) :
    disjointRegions (loaded.mappings.map Mapping.region) = true := by
  unfold load at loads
  simp only [ite_eq_ok, bind_eq_ok, throw_eq_ok, false_and, exists_false, and_false,
    false_or] at loads
  obtain ⟨-, -, -, -, -, loads⟩ := loads
  split at loads
  · simp only [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at loads; cases loads
  all_goals
    iterate 4 (split at loads <;> try (rw [throw_eq_ok] at loads; cases loads))
    simp only [bind_eq_ok] at loads
    obtain ⟨⟨⟩, -, loads⟩ := loads
    rw [ite_eq_ok] at loads
    rcases loads with ⟨bad, hBad⟩ | ⟨disjoint, loads⟩
    · simp only [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hBad; cases hBad
    obtain ⟨imports, -, loads⟩ := bind_eq_ok.mp loads
    split at loads <;> simp only [pure, Except.pure, Except.ok.injEq] at loads <;> subst loads <;>
      simpa using disjoint

/-- The last section of a segment that fits ends at the end of the segment's memory range. -/
private theorem segmentSections_last_end {count : Nat} {placed : PlacedSegment}
    (fits : PlacedFits count placed) :
    let last := (segmentSections count placed).getLastD default
    last.addr + last.size = placed.segment.vaddr + placed.segment.memSize := by
  obtain ⟨-, ⟨inside, -⟩, stubs, words⟩ := fits
  unfold segmentSections
  split
  · simp [executableSection]
  · rename_i nonzero
    cases kind : placed.segment.kind
    · have := stubs nonzero kind
      simp [executableSection, restSection, kind, stubSize] at *; omega
    · simp [executableSection, kind]
    · have := words nonzero kind
      simp [executableSection, restSection, kind] at *; omega
    · simp [executableSection, kind]

/-- Each element of a list of commands appears with its trailing bytes in `suffixes`. -/
private theorem mem_suffixes {cmds : List (List UInt8)} {rest cmd : List UInt8}
    (mem : cmd ∈ cmds) : ∃ tail, cmd ++ tail ∈ suffixes cmds rest := by
  induction cmds with
  | nil => cases mem
  | cons first later ih =>
    rcases List.mem_cons.mp mem with rfl | inLater
    · exact ⟨later.flatten ++ rest, List.mem_cons_self⟩
    · obtain ⟨tail, memTail⟩ := ih inLater
      exact ⟨tail, List.mem_cons_of_mem _ memTail⟩

/-- When `filterMap` yields no `some`, every element of the list maps to `none`. -/
private theorem head?_filterMap_none {α β : Type} {f : α → Option β} {items : List α}
    (noneHead : (items.filterMap f).head? = none) : ∀ item ∈ items, f item = none := by
  cases filtered : items.filterMap f with
  | nil =>
    intro item mem
    exact List.filterMap_eq_nil_iff.mp filtered item mem
  | cons first rest =>
    rw [filtered] at noneHead
    cases noneHead

/-- Loading the executable written for an image that `imageFits` accepts succeeds only when every
image segment command passes `segmentProblem`. -/
private theorem imageSuffixes_segmentProblem {config : LoadConfig} {image : Image}
    {loaded : Loaded} (fits : imageFits image = true)
    (loads : load config (executableBytes image) = .ok loaded) :
    ∀ cmd ∈ imageSuffixes image,
      segmentProblem (executableBytes image) config.loadBias cmd = none := by
  obtain ⟨code, rest, fit⟩ := imageFits_fits fits
  have commands := fit.commands
  have few := length_le_flatten (lists := executableCommands image)
    (fun cmd mem => by have := (executableCommands_sized image cmd mem).2; omega)
  have header := executableBytes_split image ▸ headerBytes_readsBack (fileType := mhExecute)
    (ncmds := (executableCommands image).length)
    (sizeofcmds := (executableCommands image).flatten.length) (flags := executableFlags)
    ⟨by decide, by simp only [pageSize, headerSize] at commands; omega, by decide⟩
    ((executableCommands image).flatten ++ executableTail image)
  obtain ⟨mapped, zero, edit, segments, -⟩ := executable_mapped image
  have mappedEq : (zero :: (imageSuffixes image ++ [edit])).filter
      (fun x => decide ¬readLe x 64 4 = 0) = imageSuffixes image := by rw [← segments]; exact mapped
  unfold load at loads
  simp only [header.magic, header.cpu, header.fileType, header.ncmds, header.flags,
    executable_commands, segments, ne_eq, not_true_eq_false, ite_false, mappedEq,
    executableFlags, Nat.reduceDiv, Nat.reduceMod, ite_eq_ok, bind_eq_ok, throw_eq_ok, false_and,
    exists_false, and_false, false_or] at loads
  obtain ⟨-, loads⟩ := loads
  cases hProb : ((imageSuffixes image).filterMap
      (segmentProblem (executableBytes image) config.loadBias)).head? with
  | some p => simp only [hProb, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at loads; cases loads.2
  | none => exact head?_filterMap_none hProb

/-- **What the loader of macOS guarantees of the mappings it gives for an image that fits**: no
two mappings overlap, and each covers its file bytes and ends at or below `2^47`. The proof uses
`load_disjoint`, `load_executableBytes` to identify the mappings, `load_stackPlaced` for the stack,
and `segmentProblem` on each image segment command for the `2^47` bound. -/
theorem load_mappings {config : LoadConfig} {image : Image} {loaded : Loaded}
    (fits : imageFits image = true)
    (loads : load config (executableBytes image) = .ok loaded) :
    disjointRegions (loaded.mappings.map Mapping.region) = true ∧
      ∀ mapping ∈ loaded.mappings, mapping.bytes.length ≤ mapping.region.size ∧
        mapping.region.base + mapping.region.size ≤ 2 ^ 47 := by
  refine ⟨load_disjoint loads, ?_⟩
  obtain ⟨code, rest, fit⟩ := imageFits_fits fits
  have asImage : loaded = Loaded.ofImage config image := load_executableBytes fits loaded loads
  have stack : StackPlaced 0 config loaded := load_stackPlaced loads
  have problems := imageSuffixes_segmentProblem fits loads
  intro mapping member
  rw [asImage] at member
  have mappingsEq : (Loaded.ofImage config image).mappings =
      image.segments.map (imageMapping config.loadBias) ++ [stackMapping config] := by
    unfold Loaded.ofImage
    simp only [fit.pie, ite_true]
    split <;> rfl
  rw [mappingsEq, List.mem_append, List.mem_map, List.mem_singleton] at member
  rcases member with ⟨seg, segMem, rfl⟩ | rfl
  · refine ⟨(fit.each seg segMem).2.1, ?_⟩
    rw [← placeSegments_segments pageSize pageSize image.segments] at segMem
    obtain ⟨placed, placedMem, rfl⟩ := List.mem_map.mp segMem
    obtain ⟨index, indexLt, placedAt⟩ := List.mem_iff_getElem.mp placedMem
    change index < (placedImage image).length at indexLt
    change (placedImage image)[index] = placed at placedAt
    have lenEq : (placedImage image).length = image.segments.length :=
      placeSegments_length pageSize pageSize image.segments
    have inZip : (index, placed) ∈ (List.range image.segments.length).zip (placedImage image) :=
      List.mem_iff_getElem.mpr ⟨index, by simp [lenEq]; omega, by
        simp [List.getElem_zip, placedAt]⟩
    obtain ⟨tail, suffixMem⟩ := mem_suffixes
      (rest := (linkEditCommands image).flatten ++ executableTail image)
      (List.mem_map.mpr ⟨(index, placed), inZip, rfl⟩)
    have noProblem := problems _ suffixMem
    dsimp only [segmentProblem] at noProblem
    split at noProblem; · cases noProblem
    split at noProblem; · cases noProblem
    rename_i notOutside
    split at noProblem; · cases noProblem
    split at noProblem; · cases noProblem
    have placedFit : PlacedFits image.imports.length placed := placedFits fit placedMem
    have read := SegmentCommand.readsBack (imageSegmentCommand_fits (index := index) placedFit) tail
    have lastEnd := segmentSections_last_end placedFit
    rw [read.sections] at notOutside
    simp only [not_or] at notOutside
    have notLess := notOutside.2
    change ¬ (_ < ((segmentSections image.imports.length placed).getLastD default).addr +
      ((segmentSections image.imports.length placed).getLastD default).size) at notLess
    simp only [imageMapping]
    omega
  · simp only [stackMapping, List.length_nil]
    have stackSizeLe : config.stackSize ≤ config.stackTop := stack.2.1
    have stackTopLe : config.stackTop ≤ 2 ^ 47 := stack.2.2.1.2
    omega

end Millipede.MachO

namespace Millipede

/-- The Mach-O format proves what an object format must: reading back an object's file gives it
in the writer's form by `readRelocatable_relocatableBytes`, the loader starts a linked image's
executable in its state by `load_executableBytes`, since the link checks that the image fits,
and the loader places the stack by `load_stackPlaced`. -/
theorem ObjectFormat.macho_verified : ObjectFormat.macho.Verified where
  readWrite _ wellFormed := by simp only [ObjectFormat.macho]; exact MachO.readRelocatable_relocatableBytes wellFormed
  loadLinked objects opts image links config loaded loads := by
    simp only [ObjectFormat.macho, Bytes.bind_eq_ok] at links
    obtain ⟨linked, -, links⟩ := links
    by_cases fits : MachO.imageFits linked = true
    · simp only [fits, Bool.not_true, Bool.false_eq_true, ite_false, pure, Except.pure, bind,
        Except.bind, Except.ok.injEq] at links
      subst links
      simp only [ObjectFormat.macho] at loads; exact MachO.load_executableBytes fits loaded loads
    · simp [fits, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at links
  loadStack _ _ _ loads := by
    simp only [ObjectFormat.macho] at loads; exact MachO.load_stackPlaced loads

end Millipede

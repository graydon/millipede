module

public import Millipede.Object.MachOLoad
public import Millipede.Object.MachOProofs
import Millipede.Object.MachOReadProofs

/-!
# Proofs about the Mach-O loader model

The headline is `load_executableBytes`: when the loader model loads the file the writer gives for
an image that `imageFits` accepts, the state it gives is `Loaded.ofImage`. `ObjectFormat.macho_verified`
proves `ObjectFormat.Verified` for Mach-O, and `load_bias_aligned`, `load_stackPlaced`, and
`load_mappings` record the slide alignment, stack placement, disjointness, and size and address
bounds of the loader.

Theorem map:
- `executable_commands` and `executable_mapped` walk the Mach-O load commands and isolate the
  image's segment commands.
- `mappings_image`, `stubs_image`, `got_image`, and `importName_image` map segments via
  `Wire.placed_segments_map_eq` and `Wire.segmentBodies_at_offset`, and decode `__LINKEDIT` via
  `Wire.PartList` and `RecordTableView`.
- `executable_found` and `text_found` locate `LC_MAIN`, `LC_SYMTAB`, `LC_DYSYMTAB`, and `__TEXT`.
- `load_parts` unpacks `MachO.load` once, feeding `load_executableBytes`, `load_stackPlaced`,
  `load_bias_aligned`, and `load_mappings` using `Wire.LoaderMappingChecks`.
-/

namespace Millipede.MachO

open Millipede.Obj Millipede.Bytes Millipede.Loader Millipede.Wire

/-! ## Images that fit -/

/-- The imports of an image lie where the writer puts its stubs and words. This is proof-only
evidence. -/
private structure ImportsFit (image : Image) (code data : Segment) : Prop where
  /-- the one data segment -/
  unique : image.segments.filter (·.kind = .data) = [data]
  /-- each thunk, word, and name -/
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
private structure ImageFits (image : Image) (code : Segment) (rest : List Segment) : Prop where
  /-- the first segment holds code and no other does -/
  segments : image.segments = code :: rest ∧ code.kind = .text ∧ ∀ other ∈ rest, other.kind ≠ .text
  /-- the image is position independent -/
  pie : image.positionIndependent = true
  /-- each segment's numbers fit, its file bytes lie in its memory, and bss has no file bytes -/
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

private theorem imageFits_fits {image : Image} (fits : imageFits image = true) :
    ∃ code rest, ImageFits image code rest := by
  cases segs : image.segments with
  | nil => simp [imageFits, segs] at fits
  | cons code
    rest =>
    simp only [imageFits, segs, importsFit, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
      List.all_eq_true, bne_iff_ne, ne_eq, Bool.or_eq_true, List.isEmpty_iff, and_assoc] at fits
    refine
      ⟨code, rest, ⟨segs, by grind, by grind⟩, by grind, fun seg mem => by grind,
        ⟨by grind, by grind⟩, by grind, by grind, ?_⟩
    split at fits
    · rename_i _ data same filtered
      cases same
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.contains_eq_mem,
        and_assoc] at fits
      refine .inr ⟨data, ⟨by rwa [segs], fun i _ => ?_, by grind, by grind⟩⟩
      have h : (image.imports[i], i) ∈ image.imports.zipIdx :=
        List.mem_zipIdx_iff_getElem?.mpr (by simp)
      grind
    · exact .inl (by grind)

/-! ## The segments' commands -/

/-- Bounds ensuring a placed segment's `LC_SEGMENT_64` command and sections fit Mach-O fields.
This is proof-only evidence. -/
private structure PlacedFits (count : Nat) (placed : PlacedSegment) : Prop where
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

private theorem segmentSections_card (count : Nat) (placed : PlacedSegment) :
    1 ≤ (segmentSections count placed).length ∧ (segmentSections count placed).length ≤ 2 := by
  unfold segmentSections
  split
  · simp
  · cases k : placed.segment.kind <;> simp [k]

private theorem segmentSections_fits {count : Nat} {placed : PlacedSegment}
    (fits : PlacedFits count placed) : ∀ header ∈ segmentSections count placed, header.Fits := by
  have wide := fits.wide
  have inside := fits.inside.1
  have file := fits.inside.2
  simp only [Nat.reducePow] at wide file
  intro header mem
  unfold segmentSections at mem
  split at mem
  · cases List.mem_singleton.mp mem
    unfold executableSection
    split <;> cases placed.segment.kind <;>
      (refine ⟨⟨field16_length _, field16_length _⟩, ?_, ?_⟩ <;>
          simp [sectionFlags, codeAttributes, sZerofill] <;>
          omega)
  · rename_i nz
    have := fits.stubs nz
    have := fits.words nz
    cases k : placed.segment.kind <;>
      simp only [k, List.mem_cons, List.not_mem_nil, or_false] at mem <;>
      (first
        | subst mem
        | rcases mem with rfl | rfl) <;>
      (refine ⟨⟨field16_length _, field16_length _⟩, ?_, ?_⟩ <;>
          simp [executableSection, stubsHeader, gotHeader, restSection, codeAttributes,
            sSymbolStubs, sNonLazyPointers, sectionFlags, sZerofill, stubSize, k] at * <;>
          omega)

/-- Address and file-offset span of a placed segment's section headers. This is proof-only
evidence. -/
private structure Spans (headers : List SectionHeader) (placed : PlacedSegment) : Prop where
  /-- the first section starts at the segment's virtual address -/
  addr : (headers.headD default).addr = placed.segment.vaddr
  /-- the last section ends at the segment's virtual end -/
  endAddr :
    (headers.getLastD default).addr + (headers.getLastD default).size =
      placed.segment.vaddr + placed.segment.memSize
  /-- the first section's file offset matches `placed.offset` unless the segment is bss -/
  offset : (headers.headD default).offset = if placed.segment.kind = .bss then 0 else placed.offset

private theorem segmentSections_spans {count : Nat} {placed : PlacedSegment}
    (fits : PlacedFits count placed) : Spans (segmentSections count placed) placed := by
  have inside := fits.inside.1
  unfold segmentSections
  split
  · exact ⟨by simp [executableSection], by simp [executableSection], by simp [executableSection]⟩
  · rename_i nz
    have hStubs := fits.stubs nz
    have hWords := fits.words nz
    cases k : placed.segment.kind <;>
      exact
        ⟨by
          simp [executableSection, stubsHeader, gotHeader, restSection, k,
            stubSize] at hStubs hWords ⊢,
          by
          simp [executableSection, stubsHeader, gotHeader, restSection, k,
            stubSize] at hStubs hWords ⊢
          try omega, by
          simp [executableSection, stubsHeader, gotHeader, restSection, k,
            stubSize] at hStubs hWords ⊢⟩

private theorem imageSegmentCommand_fits {image : Image} {index : Nat} {placed : PlacedSegment}
    (fits : PlacedFits image.imports.length placed) :
    (imageSegmentCommand image index placed).Fits := by
  have := fits.wide
  have := fits.inside
  have := (segmentSections_card image.imports.length placed).2
  exact
    ⟨by grind [imageSegmentCommand], by
      simp only [imageSegmentCommand]
      cases placed.segment.kind <;> decide, by
      simp only [imageSegmentCommand]
      omega, segmentSections_fits fits⟩

/-! ## The load commands -/

private def executableTail (image : Image) : List UInt8 :=
  zeros (pageSize - headerSize - (executableCommands image).flatten.length) ++
    (segmentBodies pageSize (placedImage image) ++
      (zeros
          (linkEditOffset image -
            (pageSize + (segmentBodies pageSize (placedImage image)).length)) ++
        ((linkEdit image).bind ++ (linkEdit image).symbols ++ (linkEdit image).strings ++
          (linkEdit image).indirect)))

private theorem executableBytes_split (image : Image) :
    executableBytes image =
      headerBytes mhExecute (executableCommands image).length
          (executableCommands image).flatten.length executableFlags ++
        ((executableCommands image).flatten ++ executableTail image) := by
  simp [executableBytes, executablePrefix, executableTail]

private theorem executableCommands_sized (image : Image) :
    ∀ cmd ∈ executableCommands image, readLe cmd 4 4 = cmd.length ∧ 8 ≤ cmd.length := by
  simp only [executableCommands, linkEditCommands, imageCommands, List.mem_cons, List.mem_append,
    List.mem_map, List.not_mem_nil, or_false]
  rintro cmd (rfl | ⟨⟨_, placed⟩, -, rfl⟩ | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  · exact SegmentCommand.sized (by simp [pageZeroCommand])
  · exact
      SegmentCommand.sized
        (by
          have := (segmentSections_card image.imports.length placed).2
          simp [imageSegmentCommand]
          omega)
  · exact SegmentCommand.sized (by simp [linkEditCommand])
  all_goals
    exact
      command_sized _ _
        (by
          simp [length_le, zeros, (by decide : dyldPath.length = 14),
            (by decide : libSystemPath.length = 27), alignUp])

private theorem executable_commands (image : Image) :
    commands (executableBytes image) (executableCommands image).length headerSize =
      suffixes (executableCommands image) (executableTail image) := by
  have walk :=
    commands_flatten
      (headerBytes mhExecute (executableCommands image).length
        (executableCommands image).flatten.length executableFlags)
      (executableCommands image) (executableTail image) (executableCommands_sized image)
  rw [headerBytes_length] at walk
  rwa [executableBytes_split]

private theorem read_command_mod (cmd : Nat) (fields rest : List UInt8) :
    readLe (command cmd fields ++ rest) 0 4 = cmd % 2 ^ 32 := by
  simp [command, readLe_eq, take_le_append, leValue_le]

private theorem imageCommands_shape {image : Image} {cmd : List UInt8}
    (mem : cmd ∈ imageCommands image) (tail : List UInt8) :
    readLe (cmd ++ tail) 0 4 = lcSegment64 ∧ readLe (cmd ++ tail) 64 4 ≠ 0 := by
  obtain ⟨entry, -, rfl⟩ := List.mem_map.mp mem
  have card := segmentSections_card image.imports.length entry.2
  have shape :=
    SegmentCommand.read_shape (seg := imageSegmentCommand image entry.1 entry.2)
      (by
        simp only [imageSegmentCommand]
        omega)
      tail
  exact
    ⟨shape.1, by
      rw [shape.2.2]
      simp only [imageSegmentCommand]
      omega⟩

private abbrev editSuffixes (image : Image) : List (List UInt8) :=
  suffixes (linkEditCommands image) (executableTail image)

private abbrev imageSuffixes (image : Image) : List (List UInt8) :=
  suffixes (imageCommands image) ((linkEditCommands image).flatten ++ executableTail image)

private theorem executable_suffixes (image : Image) :
    suffixes (executableCommands image) (executableTail image) =
      ((pageZeroCommand image).bytes ++
          ((imageCommands image ++ linkEditCommands image).flatten ++ executableTail image)) ::
        (imageSuffixes image ++ editSuffixes image) := by
  simp only [executableCommands, suffixes, suffixes_append]

private theorem list_length_le_flatten {ls : List (List UInt8)} (pos : ∀ l ∈ ls, 0 < l.length) :
    ls.length ≤ ls.flatten.length := by
  induction ls with
  | nil => simp
  | cons l _ ih =>
    have := pos l List.mem_cons_self
    have := ih fun x mx => pos x (List.mem_cons_of_mem _ mx)
    simp only [List.flatten_cons, List.length_append, List.length_cons]
    omega

/-- Shape of the Mach-O load commands of an executable written for `image`. This is proof-only
evidence. -/
private structure MappedCmds (image : Image) (zero edit : List UInt8) : Prop where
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

private theorem executable_mapped {image : Image}
    (cmdsFit : headerSize + (executableCommands image).flatten.length ≤ pageSize) :
    ∃ zero edit, MappedCmds image zero edit := by
  have hEdit := SegmentCommand.read_shape (seg := linkEditCommand image) (by simp [linkEditCommand])
  have hZero := SegmentCommand.read_shape (seg := pageZeroCommand image) (by simp [pageZeroCommand])
  have editSegs :
    (editSuffixes image).filter (readLe · 0 4 = lcSegment64) =
      [(linkEditCommand image).bytes ++
          (((linkEditCommands image).drop 1).flatten ++ executableTail image)] := by
    simp only [editSuffixes, linkEditCommands, suffixes, List.filter_cons, List.filter_nil,
      List.drop_succ_cons, List.drop_zero, fun r => (hEdit r).1, symtabCommand, Dysymtab.bytes,
      buildVersionCommand, read_command_mod, lcSegment64, lcDyldInfoOnly, lcSymtab, lcDysymtab,
      lcLoadDylinker, lcUuid, lcBuildVersion, lcMain, lcLoadDylib]
    rfl
  refine
    ⟨(pageZeroCommand image).bytes ++
        ((imageCommands image ++ linkEditCommands image).flatten ++ executableTail image),
      (linkEditCommand image).bytes ++
        (((linkEditCommands image).drop 1).flatten ++ executableTail image),
      { ncmds := by
          rw [executableBytes_split image]
          have hLe :=
            list_length_le_flatten (ls := executableCommands image) fun cmd mem => by
              have := (executableCommands_sized image cmd mem).2
              omega
          exact
            (headerBytes_readsBack (fileType := mhExecute) (ncmds :=
                (executableCommands image).length) (sizeofcmds :=
                (executableCommands image).flatten.length) (flags := executableFlags)
                ⟨by decide, by
                  simp only [pageSize, headerSize] at cmdsFit
                  omega, by decide⟩
                _).ncmds
        segments := by
          rw [executable_suffixes, List.filter_cons, List.filter_append,
            filter_suffixes_all (keep := (readLe · 0 4 = lcSegment64)) (cmds := imageCommands image)
              (fun cmd mem tail => by simp [(imageCommands_shape mem tail).1]) _]
          simp only [editSuffixes] at editSegs
          simp [fun r => (hZero r).1, editSegs]
        zeroName := by
          rw [(hZero _).2.1]
          simp [pageZeroCommand, field16_of_length, field16_length]
        mapped := by
          rw [List.filter_cons, List.filter_append,
            filter_suffixes_all (keep := (readLe · 64 4 ≠ 0)) (cmds := imageCommands image)
              (fun cmd mem tail => by simp [(imageCommands_shape mem tail).2]) _,
            List.filter_cons, List.filter_nil, (hZero _).2.2, (hEdit _).2.2]
          simp [pageZeroCommand, linkEditCommand] }⟩

/-! ## The segments' mappings -/

private theorem executablePrefix_length {image : Image}
    (commands : headerSize + (executableCommands image).flatten.length ≤ pageSize) :
    (executablePrefix image).length = pageSize := by
  simp only [executablePrefix, List.length_append, headerBytes_length, zeros, List.length_replicate,
    headerSize] at commands ⊢
  omega

private theorem executableBytes_segment {image : Image} {placed : PlacedSegment}
    (commands : headerSize + (executableCommands image).flatten.length ≤ pageSize)
    (mem : placed ∈ placedImage image) :
    ∃ before tail : List UInt8,
      executableBytes image = before ++ placed.segment.bytes ++ tail ∧
        before.length = placed.offset := by
  have hLen := executablePrefix_length commands
  obtain ⟨before, tail, hSplit⟩ :=
    segmentBodies_at_offset (page := pageSize) (pfx := executablePrefix image) (trailer :=
      zeros
          (linkEditOffset image -
            (pageSize + (segmentBodies pageSize (placedImage image)).length)) ++
        ((linkEdit image).bind ++ (linkEdit image).symbols ++ (linkEdit image).strings ++
          (linkEdit image).indirect))
      (by decide) (by rwa [hLen])
  rw [hLen] at hSplit
  exact
    ⟨before, tail, by
      rw [← hSplit.1]
      simp [executableBytes, placedImage, List.append_assoc], hSplit.2⟩

private theorem placedFits {image : Image} {code : Segment} {rest : List Segment}
    (fits : ImageFits image code rest) {placed : PlacedSegment} (mem : placed ∈ placedImage image) :
    PlacedFits image.imports.length placed := by
  have inImage := placed_segment_mem mem
  obtain ⟨_, _, hSplit⟩ := executableBytes_segment fits.commands mem
  have file := fits.file
  rw [hSplit.1, List.length_append, List.length_append, hSplit.2] at file
  refine
    ⟨(fits.each _ inImage).1, ⟨(fits.each _ inImage).2.1, by omega⟩, fun nz text => ?_,
      fun nz data => ?_⟩
  all_goals
    rcases fits.imports with none | ⟨dataSeg, impFit⟩
    · simp [none] at nz
  · have hCons : placed.segment ∈ code :: rest := by rwa [← fits.segments.1]
    rcases List.mem_cons.mp hCons with rfl | other
    · exact impFit.room.1
    · exact absurd text (fits.segments.2.2 _ other)
  · have hF : placed.segment ∈ image.segments.filter (·.kind = .data) := by simp [inImage, data]
    rw [impFit.unique, List.mem_singleton] at hF
    rw [hF]
    exact impFit.room.2

private theorem imageSuffixes_map {β : Type} {image : Image} {read : List UInt8 → β}
    {each : PlacedSegment → β}
    (same :
      ∀ index,
        ∀ placed ∈ placedImage image,
          ∀ tail, read ((imageSegmentCommand image index placed).bytes ++ tail) = each placed) :
    (imageSuffixes image).map read = (placedImage image).map each := by
  rw [map_suffixes (cmds := imageCommands image) (view := fun c => read (c ++ []))]
  · have hLen : (placedImage image).length ≤ (List.range image.segments.length).length := by
      simp [placedImage, placeSegments_length]
    rw [imageCommands, List.map_map]
    conv =>
      rhs
      rw [← List.map_snd_zip hLen, List.map_map]
    exact List.map_congr_left fun ⟨i, p⟩ hz => by simpa using same i p (List.of_mem_zip hz).2 []
  · intro cmd mem tail
    obtain ⟨entry, hz, rfl⟩ := List.mem_map.mp mem
    rw [same entry.1 entry.2 (List.of_mem_zip hz).2 tail,
      same entry.1 entry.2 (List.of_mem_zip hz).2 []]

private theorem segmentMapping_image_at {image : Image} {code : Segment} {rest : List Segment}
    (fits : ImageFits image code rest) {placed : PlacedSegment} (mem : placed ∈ placedImage image) :
    ∀ (index slide : Nat) (tail : List UInt8),
      segmentMapping (executableBytes image) slide
          ((imageSegmentCommand image index placed).bytes ++ tail) =
        imageMapping slide placed.segment := by
  intro index slide tail
  have pfits := placedFits fits mem
  have read := SegmentCommand.readsBack (imageSegmentCommand_fits (index := index) pfits) tail
  have spans := segmentSections_spans pfits
  obtain ⟨_, _, hSplit⟩ := executableBytes_segment fits.commands mem
  have bss := (fits.each _ (placed_segment_mem mem)).2.2
  have hLen := hSplit.2
  simp only [segmentMapping, read.sections, read.prot, read.fileoff, read.filesize]
  simp only [imageSegmentCommand, spans.addr, spans.endAddr, spans.offset, Nat.add_sub_cancel_left]
  have bytes :
    (((executableBytes image).drop (if placed.segment.kind = .bss then 0 else placed.offset)).take
        ((if placed.segment.kind = .bss then 0
            else placed.offset - if index = 0 then placed.offset else 0) +
            (if placed.segment.kind = .bss then 0
            else (if index = 0 then placed.offset else 0) + placed.segment.bytes.length) -
          (if placed.segment.kind = .bss then 0 else placed.offset))) =
      placed.segment.bytes := by
    rw [hSplit.1]
    by_cases zero : placed.segment.kind = .bss <;> by_cases z : index = 0 <;>
      simp [zero, z, bss, ← hLen]
  simp only [imageMapping, bytes, Mapping.mk.injEq, Region.mk.injEq, and_true, true_and]
  have hPerms (k : SectionKind) :
    decide (segmentProt k / 2 % 2 = 1) = (k == .data || k == .bss) ∧
      decide (segmentProt k / 4 % 2 = 1) = (k == .text) := by
    cases k <;> decide
  exact hPerms placed.segment.kind

private theorem mappings_image {image : Image} {code : Segment} {rest : List Segment}
    (fits : ImageFits image code rest) (slide : Nat) :
    (imageSuffixes image).map (segmentMapping (executableBytes image) slide) =
      image.segments.map (imageMapping slide) := by
  rw [imageSuffixes_map (each := fun placed => imageMapping slide placed.segment)
      fun index _ mem tail => segmentMapping_image_at fits mem index slide tail]
  exact placed_segments_map_eq fun _ _ => rfl

/-! ## The stubs and the words of the imports -/

private theorem segmentSections_filter (count : Nat) (placed : PlacedSegment) :
    (segmentSections count placed).filter (·.flags % 256 = sSymbolStubs) =
        (if count ≠ 0 ∧ placed.segment.kind = .text then [stubsHeader count placed] else []) ∧
      (segmentSections count placed).filter (·.flags % 256 = sNonLazyPointers) =
        (if count ≠ 0 ∧ placed.segment.kind = .data then [gotHeader count placed] else []) := by
  have hStub : ∀ c p, (stubsHeader c p).flags % 256 = sSymbolStubs := fun _ _ => by
    simp [stubsHeader, executableSection]
    decide
  have hGot : ∀ c p, (gotHeader c p).flags % 256 = sNonLazyPointers := fun _ _ => by
    simp [gotHeader, executableSection]
    decide
  have hSec : ∀ k, sectionFlags k % 256 = if k = .bss then sZerofill else 0 := fun k => by
    cases k <;> decide
  have hCode : codeAttributes % 256 = 0 := by decide
  unfold segmentSections
  split
  all_goals
    rename_i nz
    cases kind : placed.segment.kind <;>
      simp only [kind, nz, List.filter_cons, List.filter_nil, hStub, hGot, restSection,
        executableSection, hSec, hCode]
  all_goals simp [sSymbolStubs, sNonLazyPointers, sZerofill, nz]

private theorem headers_image {image : Image} {code : Segment} {rest : List Segment}
    (fits : ImageFits image code rest) :
    (imageSuffixes image).flatMap sectionHeaders =
      (placedImage image).flatMap (segmentSections image.imports.length) := by
  rw [List.flatMap_def, imageSuffixes_map (each := segmentSections image.imports.length), ←
    List.flatMap_def]
  exact fun _ _ mem tail =>
    (SegmentCommand.readsBack (imageSegmentCommand_fits (placedFits fits mem)) tail).sections

private theorem stubs_image {image : Image} {code : Segment} {rest : List Segment}
    (fits : ImageFits image code rest) :
    ∃ first,
      first.segment = code ∧
        ((placedImage image).flatMap (segmentSections image.imports.length)).filter
            (·.flags % 256 = sSymbolStubs) =
          if image.imports.length ≠ 0 then [stubsHeader image.imports.length first] else [] := by
  have hSegs := placeSegments_segments pageSize pageSize image.segments
  cases h : placedImage image with
  | nil => simp [placedImage, fits.segments.1, placeSegments] at h
  | cons first others =>
    rw [placedImage] at h
    rw [h, fits.segments.1, List.map_cons, List.cons.injEq] at hSegs
    refine ⟨first, hSegs.1, ?_⟩
    rw [List.filter_flatMap, List.flatMap_cons, (segmentSections_filter _ _).1,
      List.flatMap_eq_nil_iff.2 fun other mem => by
        rw [(segmentSections_filter _ _).1]
        have inRest : other.segment ∈ rest := by
          rw [← hSegs.2]
          exact List.mem_map_of_mem mem
        simp [fits.segments.2.2 _ inRest],
      hSegs.1, fits.segments.2.1]
    by_cases z : image.imports.length = 0 <;> simp [z]

private theorem got_image {image : Image} {code data : Segment}
    (importsFit : ImportsFit image code data) (nonzero : image.imports.length ≠ 0) :
    ∃ placed,
      placed.segment = data ∧
        ((placedImage image).flatMap (segmentSections image.imports.length)).filter
            (·.flags % 256 = sNonLazyPointers) =
          [gotHeader image.imports.length placed] := by
  have unique := importsFit.unique
  rw [← placeSegments_segments pageSize pageSize image.segments, List.filter_map] at unique
  obtain ⟨placed, others, hCons⟩ := List.map_eq_cons_iff.mp unique
  refine ⟨placed, hCons.2.1, ?_⟩
  have hFlat :
    ∀ items : List PlacedSegment,
      items.flatMap
          (fun p => if p.segment.kind = .data then [gotHeader image.imports.length p] else []) =
        (items.filter (·.segment.kind = .data)).map (gotHeader image.imports.length) := by
    intro items
    induction items with
    | nil => rfl
    | cons x _ ih => by_cases h : x.segment.kind = .data <;> simp [h, ih]
  rw [List.filter_flatMap]
  simp only [(segmentSections_filter _ _).2, nonzero, ne_eq, not_false_eq_true, true_and, hFlat]
  have kept := hCons.1
  simp only [Function.comp_def] at kept
  simp [placedImage, kept, List.map_eq_nil_iff.mp hCons.2.2]

/-! ## The imports' names -/

private def importTables (image : Image) : ImportTables :=
  let symoff : Nat := linkEditOffset image + (linkEdit image).bind.length
  let stroff : Nat := symoff + (linkEdit image).symbols.length
  { file := executableBytes image,
    strings := ((executableBytes image).drop stroff).take (linkEdit image).strings.length, symoff,
    indirectOff := stroff + (linkEdit image).strings.length }

private def executableParts (image : Image) : PartList :=
  [executablePrefix image, segmentBodies pageSize (placedImage image),
    zeros (linkEditOffset image - (pageSize + (segmentBodies pageSize (placedImage image)).length)),
    (linkEdit image).bind, (linkEdit image).symbols, (linkEdit image).strings,
    (linkEdit image).indirect]

private theorem executableBytes_eq_parts (image : Image) :
    executableBytes image = PartList.bytes (executableParts image) := by
  simp [executableBytes, executableParts, PartList.bytes]

/-- Byte slices of the `__LINKEDIT` tables inside `executableBytes image`. This is proof-only
evidence. -/
private structure LinkEditSlices (image : Image) : Prop where
  /-- `__LINKEDIT` begins at part 3 of `executableParts image` -/
  linkOffset : linkEditOffset image = PartList.offset (executableParts image) 3
  /-- dropping to `symoff` exposes symbols, strings, and indirect indices -/
  symbolsDrop :
    (executableBytes image).drop (importTables image).symoff =
      (linkEdit image).symbols ++ ((linkEdit image).strings ++ (linkEdit image).indirect)
  /-- slicing the string table recovers `(linkEdit image).strings` -/
  stringsSlice :
    ((executableBytes image).drop
            ((importTables image).symoff + (linkEdit image).symbols.length)).take
        (linkEdit image).strings.length =
      (linkEdit image).strings
  /-- dropping to `indirectOff` exposes `(linkEdit image).indirect` -/
  indirectDrop :
    (executableBytes image).drop (importTables image).indirectOff = (linkEdit image).indirect

private theorem executableParts_slices {image : Image}
    (commands : headerSize + (executableCommands image).flatten.length ≤ pageSize) :
    LinkEditSlices image := by
  have aligned :=
    le_alignUp (pageSize + (segmentBodies pageSize (placedImage image)).length) pageSize
  have hLink : linkEditOffset image = PartList.offset (executableParts image) 3 := by
    simp only [executableParts, PartList.offset, executablePrefix_length commands, zeros,
      List.length_replicate, linkEditOffset] at aligned ⊢
    omega
  exact
    { linkOffset := hLink
      symbolsDrop := by
        simpa [executableParts, PartList.bytes] using
          PartList.drop_at_eq (executableBytes_eq_parts image) (index := 4)
            (by
              simp [executableParts, importTables] at hLink ⊢
              omega)
      stringsSlice := by
        rw [executableBytes_eq_parts,
          show
            (importTables image).symoff + (linkEdit image).symbols.length =
              PartList.offset (executableParts image) 5
            by
            simp [executableParts, importTables] at hLink ⊢
            omega]
        exact
          PartList.slice_at (parts := executableParts image) (index := 5)
            (by simp [executableParts])
      indirectDrop := by
        simpa [executableParts, PartList.bytes] using
          PartList.drop_at_eq (executableBytes_eq_parts image) (index := 6)
            (by
              simp [executableParts, importTables] at hLink ⊢
              omega) }

private theorem importName_image {image : Image} {code data : Segment} {rest : List Segment}
    (fit : ImageFits image code rest) (impFit : ImportsFit image code data) :
    ∀ {i : Nat} (inRange : i < image.imports.length),
      (importTables image).name i = .ok image.imports[i].symbol := by
  intro i inRange
  have slices := executableParts_slices fit.commands
  have hFileLen := fit.file
  rw [executableBytes_eq_parts, PartList.bytes_length] at hFileLen
  have indTable :
    RecordTableView.Valid
      { file := executableBytes image, base := (importTables image).indirectOff, stride := 4,
        enc := le 4, items := List.range image.imports.length } :=
    ⟨length_le 4, ((List.range image.imports.length).map (le 4)).flatten, by
      rw [slices.indirectDrop, linkEdit, List.map_append, List.flatten_append]⟩
  obtain ⟨_, hIndAt⟩ := indTable.drop_at (index := i) (by simpa using inRange)
  have hInd : readLe (executableBytes image) ((importTables image).indirectOff + 4 * i) 4 = i := by
    rw [readLe_at_drop hIndAt, List.getElem_range]
    refine readLe_here_le ?_
    simp only [executableParts, List.length_cons, List.length_nil, PartList.offset, linkEdit,
      List.length_append, List.length_range,
      length_flatten_records (le 4) (length_le 4)] at hFileLen
    omega
  have symTable :
    RecordTableView.Valid
      { file := executableBytes image, base := (importTables image).symoff, stride := nlistSize,
        enc := fun k => importSymbolBytes ((importNames image).offset k),
        items := List.range image.imports.length } :=
    ⟨fun _ => by simp [importSymbolBytes, length_le, nlistSize], _, slices.symbolsDrop⟩
  obtain ⟨_, hSymAt⟩ := symTable.drop_at (index := i) (by simpa using inRange)
  have hName :=
    StringTable.build_read_at (names := image.imports.map ImageImport.symbol) (index := i)
      (by simpa using inRange) (by simpa using (impFit.each i inRange).2.2)
      (zeros (alignUp (importNames image).bytes.length 8 - (importNames image).bytes.length))
  simp only [List.getElem_map] at hName
  have hSym :
    readLe (executableBytes image)
        ((importTables image).symoff +
          nlistSize * readLe (executableBytes image) ((importTables image).indirectOff + 4 * i) 4)
        4 =
      (importNames image).offset i := by
    rw [hInd, readLe_at_drop hSymAt, List.getElem_range]
    simp only [importSymbolBytes, List.append_assoc]
    refine readLe_here_le ?_
    simp only [executableParts, List.length_cons, List.length_nil, PartList.offset, linkEdit,
      paddedTable, zeros, List.length_append, List.length_replicate, importNames] at hFileLen ⊢
    omega
  simp only [ImportTables.name, show (importTables image).file = executableBytes image from rfl,
    hSym, show (importTables image).strings = (linkEdit image).strings from slices.stringsSlice]
  exact hName.2

private theorem stubImports_image {image : Image} {code data : Segment} {rest : List Segment}
    (fit : ImageFits image code rest) (impFit : ImportsFit image code data) :
    ∀ {first : PlacedSegment},
      first.segment = code →
        ∀ slide : Nat,
          stubImports (importTables image) slide (stubsHeader image.imports.length first) =
            .ok
              (image.imports.map fun imp =>
                { symbol := imp.symbol, entry := slide + imp.thunk }) := by
  intro first isCode slide
  rw [stubImports]
  simp only [stubsHeader, executableSection, isCode,
    Nat.mul_div_cancel_left _ (by decide : 0 < stubSize)]
  exact
    range_mapM_ok fun i inRange => by
      rw [Nat.zero_add, importName_image fit impFit inRange]
      simp [(impFit.each i inRange).1, pure, Except.pure, bind, Except.bind, Nat.add_assoc]

private theorem pointerSlots_image {image : Image} {code data : Segment}
    (importsFit : ImportsFit image code data) {placed : PlacedSegment}
    (isData : placed.segment = data) (slide : Nat) :
    pointerSlots slide (gotHeader image.imports.length placed) =
      image.imports.map fun imp => slide + imp.slot := by
  rw [pointerSlots]
  simp only [gotHeader, executableSection, isData, Nat.mul_div_cancel_left _ (by decide : 0 < 8)]
  exact range_map_eq fun i inRange => by simp [(importsFit.each i inRange).2.1, Nat.add_assoc]

/-! ## The commands found by type -/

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
  have images : (imageSuffixes image).find? (readLe · 0 4 = c) = none := by
    have hNone :
      ∀ {cmds : List (List UInt8)} {r},
        (∀ cmd ∈ cmds, ∀ t, decide (readLe (cmd ++ t) 0 4 = c) = false) →
          (suffixes cmds r).find? (readLe · 0 4 = c) = none := by
      intro cmds r h
      induction cmds <;> simp_all [suffixes]
    exact hNone fun cmd mem tail => by simp [(imageCommands_shape mem tail).1, h1.symm]
  rw [executable_suffixes, List.find?_cons, zeroType, decide_eq_false h1.symm, List.find?_append,
    images, Option.none_or, editSuffixes, linkEditCommands, suffixes, List.find?_cons, editType,
    decide_eq_false h1.symm, find?_cmd_ne (by simpa [lcDyldInfoOnly] using Ne.symm h2)]
  rfl

/-- The `LC_MAIN`, `LC_SYMTAB`, and `LC_DYSYMTAB` command suffixes located in an executable. This
is data. -/
private structure FoundCmds where
  /-- the `LC_MAIN` command suffix -/
  main : List UInt8
  /-- the `LC_SYMTAB` command suffix -/
  symtab : List UInt8
  /-- the `LC_DYSYMTAB` command suffix -/
  dysymtab : List UInt8

/-- Lookup and field-readback results for `LC_MAIN`, `LC_SYMTAB`, and `LC_DYSYMTAB` in
`executableCommands image`. This is proof-only evidence. -/
private structure Found (image : Image) (fc : FoundCmds) : Prop where
  /-- `LC_MAIN` is found at `fc.main` -/
  mainFind :
    (suffixes (executableCommands image) (executableTail image)).find?
        (fun x => decide (readLe x 0 4 = lcMain)) =
      some fc.main
  /-- `entryoff` in `LC_MAIN` equals `image.entry - textBase image` -/
  mainOffset : readLe fc.main 8 8 = image.entry - textBase image
  /-- `LC_SYMTAB` is found at `fc.symtab` -/
  symtabFind :
    (suffixes (executableCommands image) (executableTail image)).find?
        (fun x => decide (readLe x 0 4 = lcSymtab)) =
      some fc.symtab
  /-- `symoff` in `LC_SYMTAB` equals `(importTables image).symoff` -/
  symoff : readLe fc.symtab 8 4 = (importTables image).symoff
  /-- `stroff` in `LC_SYMTAB` equals `(importTables image).symoff + (linkEdit image).symbols.length` -/
  stroff : readLe fc.symtab 16 4 = (importTables image).symoff + (linkEdit image).symbols.length
  /-- `strsize` in `LC_SYMTAB` equals `(linkEdit image).strings.length` -/
  strsize : readLe fc.symtab 20 4 = (linkEdit image).strings.length
  /-- `LC_DYSYMTAB` is found at `fc.dysymtab` -/
  dysymtabFind :
    (suffixes (executableCommands image) (executableTail image)).find?
        (fun x => decide (readLe x 0 4 = lcDysymtab)) =
      some fc.dysymtab
  /-- `indirectsymoff` in `LC_DYSYMTAB` equals `(importTables image).indirectOff` -/
  indirectOff : readLe fc.dysymtab 56 4 = (importTables image).indirectOff

private theorem executable_find_main {image : Image} (entry : image.entry < 2 ^ 64) :
    ∃ main,
      (suffixes (executableCommands image) (executableTail image)).find?
            (fun x => decide (readLe x 0 4 = lcMain)) =
          some main ∧
        readLe main 8 8 = image.entry - textBase image := by
  constructor
  constructor
  · rw [executable_find_skip2 image (by decide) (by decide), linkEditCommands, List.drop_succ_cons,
      List.drop_succ_cons, List.drop_zero]
    dsimp only [symtabCommand, Dysymtab.bytes, buildVersionCommand]
    iterate 5 rw [find?_cmd_ne (by decide)]
    exact find?_cmd_eq (by decide)
  · rw [← Nat.add_zero 8, ← readLe_drop, command_drop, List.append_assoc]
    exact readLe_here_le (by omega)

private theorem executable_found {image : Image} {code : Segment} {rest : List Segment}
    (fits : ImageFits image code rest) : ∃ fc, Found image fc := by
  have hLink := (executableParts_slices fits.commands).linkOffset
  have file := fits.file
  rw [executableBytes_eq_parts, PartList.bytes_length] at file
  simp only [executableParts, List.length_cons, List.length_nil, PartList.offset,
    executablePrefix_length fits.commands, zeros, List.length_replicate] at file hLink
  have hSkip := fun c h1 h2 => executable_find_skip2 image (c := c) h1 h2
  obtain ⟨main, hMainFind, hMainOff⟩ := executable_find_main fits.entry.2
  have hDysym :
    ∃ dysymtab,
      (suffixes (executableCommands image) (executableTail image)).find?
            (fun x => decide (readLe x 0 4 = lcDysymtab)) =
          some dysymtab ∧
        readLe dysymtab 56 4 = (importTables image).indirectOff := by
    constructor
    constructor
    · rw [hSkip _ (by decide) (by decide), linkEditCommands, List.drop_succ_cons,
        List.drop_succ_cons, List.drop_zero]
      dsimp only [symtabCommand, Dysymtab.bytes]
      rw [find?_cmd_ne (by decide), find?_cmd_eq (by decide)]
    · rw [show (56 : Nat) = 8 + 48 by rfl, ← readLe_drop, command_drop]
      simp only [List.append_assoc, readLe_skip_le,
        readLe_skip (show (zeros 24).length = 24 by rfl), Nat.reduceLeDiff, Nat.reduceSub,
        Nat.le_refl, Nat.sub_self, importTables]
      exact readLe_here_le (by omega)
  have hSymLen :=
    length_flatten_records (size := nlistSize)
      (fun k => importSymbolBytes ((importNames image).offset k))
      (fun _ => by simp [importSymbolBytes, length_le, nlistSize]) (List.range image.imports.length)
  have hReads := fun tail =>
    symtabCommand_reads (symoff := (importTables image).symoff) (nsyms := image.imports.length)
      (stroff := (importTables image).symoff + (linkEdit image).symbols.length) (strsize :=
      (linkEdit image).strings.length)
      ⟨by grind [importTables], by grind [linkEdit, List.length_range, nlistSize], by
        grind [importTables], by omega⟩
      tail
  obtain ⟨dysymtab, hDysymFind, hDysymOff⟩ := hDysym
  refine
    ⟨⟨main, _, dysymtab⟩,
      { mainFind := hMainFind
        mainOffset := hMainOff
        symtabFind := by
          rw [hSkip _ (by decide) (by decide), linkEditCommands, List.drop_succ_cons,
            List.drop_succ_cons, List.drop_zero, symtabCommand, find?_cmd_eq (by decide)]
        symoff := by simpa only [symtabCommand, importTables] using (hReads _).1
        stroff := by simpa only [symtabCommand, importTables] using (hReads _).2.2.1
        strsize := by simpa only [symtabCommand, importTables] using (hReads _).2.2.2
        dysymtabFind := hDysymFind
        indirectOff := hDysymOff }⟩

private theorem text_found {image : Image} {code : Segment} {rest : List Segment}
    (fits : ImageFits image code rest) {zero edit : List UInt8}
    (zeroName : (zero.drop 8).take 16 = field16 pageZeroSegment) :
    ∃ text,
      (zero :: (imageSuffixes image ++ [edit])).find?
            (fun cmd => decide ((cmd.drop 8).take 16 = field16 textSegment)) =
          some text ∧
        readLe text 24 8 = textBase image := by
  have hSegs := placeSegments_segments pageSize pageSize image.segments
  cases h : placedImage image with
  | nil => simp [placedImage, fits.segments.1, placeSegments] at h
  | cons first
    others =>
    have hCount : image.segments.length = others.length + 1 := by
      have := placeSegments_length pageSize pageSize image.segments
      rw [← placedImage, h] at this
      grind
    have hCode : first.segment = code := by
      rw [placedImage] at h
      rw [h, fits.segments.1, List.map_cons, List.cons.injEq] at hSegs
      exact hSegs.1
    have hCmds :
      imageCommands image =
        (imageSegmentCommand image 0 first).bytes ::
          ((List.range others.length).zip others).map
            (fun (i, p) => (imageSegmentCommand image (i + 1) p).bytes) := by
      rw [imageCommands, h, hCount, List.range_succ_eq_map]
      simp [List.zip_map_left]
    have read :=
      SegmentCommand.readsBack
        (imageSegmentCommand_fits (index := 0)
          (placedFits fits (by simp [h] : first ∈ placedImage image)))
    have zeroNot : ¬field16 pageZeroSegment = field16 textSegment := by decide
    have hSegName : (imageSegmentCommand image 0 first).segname = field16 textSegment := by
      simp [imageSegmentCommand, hCode, fits.segments.2.1, executableSegName]
    constructor
    constructor
    · rw [imageSuffixes, hCmds, suffixes, List.find?_cons, zeroName, List.cons_append,
        List.find?_cons, (read _).segname, hSegName, field16_of_length (field16_length _)]
      simp only [zeroNot, decide_false, decide_true]
      rfl
    · exact (read _).vmaddr.trans (by simp [imageSegmentCommand, textBase, h])

/-! ## A successful load -/

private abbrev loadedCmds (file : List UInt8) : List (List UInt8) :=
  commands file (readLe file 16 4) headerSize

private abbrev loadedMapped (file : List UInt8) : List (List UInt8) :=
  ((loadedCmds file).filter (readLe · 0 4 = lcSegment64)).filter (readLe · 64 4 ≠ 0)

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
  sectionsOk : ∀ cmd ∈ loadedMapped file, segmentProblem file config.loadBias cmd = none
  /-- the `__TEXT` segment command was found -/
  textFound :
    ((loadedCmds file).filter (readLe · 0 4 = lcSegment64)).find?
        (fun cmd => (cmd.drop 8).take 16 = field16 textSegment) =
      some lc.text
  /-- the `LC_MAIN` command was found -/
  mainFound : (loadedCmds file).find? (readLe · 0 4 = lcMain) = some lc.main
  /-- the `LC_SYMTAB` command was found -/
  symtabFound : (loadedCmds file).find? (readLe · 0 4 = lcSymtab) = some lc.symtab
  /-- the `LC_DYSYMTAB` command was found -/
  dysymtabFound : (loadedCmds file).find? (readLe · 0 4 = lcDysymtab) = some lc.dysymtab
  /-- the stack check succeeded -/
  stackChecked : checkStack 0 config = .ok ()
  /-- the base mappings' regions are pairwise disjoint -/
  disjoint :
    disjointRegions
        ((Loaded.ofSegments config ((loadedMapped file).map (segmentMapping file config.loadBias))
              (config.loadBias + readLe lc.text 24 8 + readLe lc.main 8 8)).mappings.map
          Mapping.region) =
      true
  /-- decoding the symbol-stubs sections yielded `lc.imports` -/
  importsOk :
    (((loadedMapped file).flatMap sectionHeaders).filter (·.flags % 256 = sSymbolStubs)).mapM
        (stubImports
          (ImportTables.mk file ((file.drop (readLe lc.symtab 16 4)).take (readLe lc.symtab 20 4))
            (readLe lc.symtab 8 4) (readLe lc.dysymtab 56 4))
          config.loadBias) =
      .ok lc.imports
  /-- `loaded` equals the base state, extended with slot overlays and imports when nonempty -/
  loadedEq :
    let base :=
      Loaded.ofSegments config ((loadedMapped file).map (segmentMapping file config.loadBias))
        (config.loadBias + readLe lc.text 24 8 + readLe lc.main 8 8)
    loaded =
      if lc.imports.flatten.isEmpty then base
      else
        { base with
          memory :=
            { base.memory with
              bytes :=
                slotOverlay config.background
                  (((loadedMapped file).flatMap sectionHeaders).filter
                      (·.flags % 256 = sNonLazyPointers) |>.flatMap
                    (pointerSlots config.loadBias))
                  base.memory.bytes },
          imports := lc.imports.flatten }

private theorem load_parts {config : LoadConfig} {file : List UInt8} {loaded : Loaded}
    (loads : load config file = .ok loaded) : ∃ lc : LoadCmds, LoadParts config file loaded lc := by
  unfold load at loads
  simp only [guard_eq_ok, ne_eq, Classical.not_not] at loads
  have r1 := loads.2.2
  have r2 := r1.2.2
  have aligned := r2.1
  have loads := r2.2
  iterate 5
    split at loads <;>
      try
        simp only [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at loads
        cases loads
        done
  simp only [bind_eq_ok, guard_eq_ok, Bool.not_eq_true, pure, Except.pure] at loads
  obtain ⟨⟨⟩, checked, r3⟩ := loads
  obtain ⟨disjoint, r4⟩ := r3
  obtain ⟨imports, importsOk, hLoaded⟩ := r4
  exact
    ⟨⟨_, _, _, _, imports⟩,
      { biasAligned := aligned
        sectionsOk := filterMap_head?_none (eq_none_of ‹_›)
        textFound := ‹_›
        mainFound := ‹_›
        symtabFound := ‹_›
        dysymtabFound := ‹_›
        stackChecked := checked
        disjoint := by simpa [loadedMapped, loadedCmds] using disjoint
        importsOk := by simpa [loadedMapped, loadedCmds] using importsOk
        loadedEq := by
          dsimp only [loadedMapped, loadedCmds]
          by_cases emp : imports.flatten.isEmpty <;> simp [emp] at hLoaded ⊢ <;>
            exact hLoaded.symm }⟩

/-- Loading the file the writer gives for an image that `imageFits` accepts gives the state
`Loaded.ofImage`. -/
public theorem load_executableBytes {config : LoadConfig} {image : Image}
    (fits : imageFits image = true) :
    ∀ loaded,
      load config (executableBytes image) = .ok loaded → loaded = Loaded.ofImage config image := by
  intro loaded loads
  obtain ⟨code, rest, fit⟩ := imageFits_fits fits
  obtain ⟨zero, edit, shape⟩ := executable_mapped fit.commands
  obtain ⟨text, textFind, textAddr⟩ := text_found fit (edit := edit) shape.zeroName
  obtain ⟨fc, hFound⟩ := executable_found fit
  obtain ⟨lc, parts⟩ := load_parts loads
  have hText := parts.textFound
  have hMain := parts.mainFound
  have hSym := parts.symtabFound
  have hDysym := parts.dysymtabFound
  simp only [loadedCmds, shape.ncmds, executable_commands, shape.segments, textFind,
    hFound.mainFind, hFound.symtabFind, hFound.dysymtabFind,
    Option.some.injEq] at hText hMain hSym hDysym
  have entry :
    config.loadBias + readLe lc.text 24 8 + readLe lc.main 8 8 = config.loadBias + image.entry := by
    have := fit.entry.1
    rw [← hText, ← hMain, textAddr, hFound.mainOffset]
    omega
  have tables :
    ImportTables.mk (executableBytes image)
        (((executableBytes image).drop (readLe lc.symtab 16 4)).take (readLe lc.symtab 20 4))
        (readLe lc.symtab 8 4) (readLe lc.dysymtab 56 4) =
      importTables image := by
    rw [← hSym, ← hDysym, hFound.symoff, hFound.stroff, hFound.strsize, hFound.indirectOff]
    rfl
  obtain ⟨first, isCode, stubsFiltered⟩ := stubs_image fit
  have importsOk := parts.importsOk
  have loadedEq := parts.loadedEq
  simp only [loadedCmds, loadedMapped, shape.ncmds, executable_commands, shape.segments,
    shape.mapped, entry, tables, mappings_image fit, headers_image fit,
    stubsFiltered] at importsOk loadedEq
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
    stubImports_image fit importsFit isCode, bind, Except.bind, pure, Except.pure, Except.ok.injEq,
    gotEq, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    pointerSlots_image importsFit isData] at importsOk loadedEq
  rw [← importsOk] at loadedEq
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

/-- Every state the Mach-O loader gives places the stack. -/
public theorem load_stackPlaced {config : LoadConfig} {file : List UInt8} {loaded : Loaded}
    (loads : load config file = .ok loaded) : StackPlaced 0 config loaded := by
  obtain ⟨_, parts⟩ := load_parts loads
  rw [parts.loadedEq]
  have placed := stackPlaced_ofSegments parts.stackChecked
  split
  · exact placed _ _
  · simp only [StackPlaced, Loaded.ofSegments, Memory.writable] at placed ⊢
    exact placed _ 0

/-- The Mach-O loader refuses a slide that is not a multiple of the page size, so every
successful load has a page-aligned load bias. -/
public theorem load_bias_aligned {config : LoadConfig} {file : List UInt8} {loaded : Loaded}
    (loads : load config file = .ok loaded) : config.loadBias % pageSize = 0 := by
  obtain ⟨_, parts⟩ := load_parts loads
  exact parts.biasAligned

private theorem mem_suffixes_of {cmds : List (List UInt8)} {rest cmd : List UInt8}
    (mem : cmd ∈ suffixes cmds rest) : ∃ c ∈ cmds, ∃ tail, cmd = c ++ tail := by
  induction cmds with
  | nil => cases mem
  | cons c _ ih =>
    rcases List.mem_cons.mp mem with rfl | h
    · exact ⟨c, List.mem_cons_self, _, rfl⟩
    · obtain ⟨x, hx, hTail⟩ := ih h
      obtain ⟨t, rfl⟩ := hTail
      exact ⟨x, List.mem_cons_of_mem _ hx, t, rfl⟩

/-- What the loader of macOS guarantees of the mappings it gives for an image that fits: no two
mappings overlap, and each covers its file bytes and ends at or below `2^47`. -/
public theorem load_mappings {config : LoadConfig} {image : Image} {loaded : Loaded}
    (fits : imageFits image = true) (loads : load config (executableBytes image) = .ok loaded) :
    disjointRegions (loaded.mappings.map Mapping.region) = true ∧
      ∀ mapping ∈ loaded.mappings,
        mapping.bytes.length ≤ mapping.region.size ∧
          mapping.region.base + mapping.region.size ≤ 2 ^ 47 := by
  obtain ⟨code, rest, fit⟩ := imageFits_fits fits
  obtain ⟨_, _, shape⟩ := executable_mapped fit.commands
  obtain ⟨_, parts⟩ := load_parts loads
  refine
    LoaderMappingChecks.mappings_ok
      { disjoint := by
          rw [parts.loadedEq]
          split <;> simpa using parts.disjoint
        mappingsEq := by
          rw [parts.loadedEq]
          split <;> rfl
        stack := load_stackPlaced loads
        segSize := fun mapping mem => by
          obtain ⟨cmd, cmdMem, rfl⟩ := List.mem_map.mp mem
          rw [loadedMapped, loadedCmds, shape.ncmds, executable_commands, shape.segments,
            shape.mapped] at cmdMem
          obtain ⟨c, cMem, hTail⟩ := mem_suffixes_of cmdMem
          obtain ⟨tail, rfl⟩ := hTail
          obtain ⟨entry, hz, rfl⟩ := List.mem_map.mp cMem
          have pMem := (List.of_mem_zip hz).2
          rw [segmentMapping_image_at fit pMem entry.1 config.loadBias tail]
          exact (fit.each _ (placed_segment_mem pMem)).2.1
        segBound := fun mapping mem => by
          obtain ⟨cmd, cmdMem, rfl⟩ := List.mem_map.mp mem
          have noProb := parts.sectionsOk cmd cmdMem
          rw [loadedMapped, loadedCmds, shape.ncmds, executable_commands, shape.segments,
            shape.mapped] at cmdMem
          obtain ⟨c, cMem, hTail⟩ := mem_suffixes_of cmdMem
          obtain ⟨tail, rfl⟩ := hTail
          obtain ⟨entry, hz, rfl⟩ := List.mem_map.mp cMem
          have pMem := (List.of_mem_zip hz).2
          rw [segmentMapping_image_at fit pMem entry.1 config.loadBias tail]
          dsimp only [segmentProblem] at noProb
          iterate 2 
            split at noProb
            · cases noProb
          rename_i notOutside
          iterate 2 
            split at noProb
            · cases noProb
          have read :=
            (SegmentCommand.readsBack
                (imageSegmentCommand_fits (index := entry.1) (placedFits fit pMem)) tail).sections
          have spans := segmentSections_spans (placedFits fit pMem)
          rw [read] at notOutside
          simp only [not_or,
            show
                (imageSegmentCommand image entry.1 entry.2).sections =
                  segmentSections image.imports.length entry.2
                from rfl,
            spans.endAddr, imageMapping] at notOutside ⊢
          omega }

end Millipede.MachO

namespace Millipede

/-- The Mach-O format proves what an object format must: reading back an object's file gives it in
the writer's form by `readRelocatable_relocatableBytes`, the loader starts a linked image's
executable in its state by `load_executableBytes`, and the loader places the stack by
`load_stackPlaced`. -/
theorem ObjectFormat.macho_verified : ObjectFormat.macho.Verified where
  readWrite _ wellFormed := by
    simp only [ObjectFormat.macho]
    exact MachO.readRelocatable_relocatableBytes wellFormed
  loadLinked _ _ _ links _ loaded loads := by
    simp only [ObjectFormat.macho] at links loads
    exact MachO.load_executableBytes (Wire.link_guard_ok links).2 loaded loads
  loadStack _ _ _ loads := by
    simp only [ObjectFormat.macho] at loads
    exact MachO.load_stackPlaced loads

end Millipede

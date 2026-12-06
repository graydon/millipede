module

public import Millipede.Object.Read
public import Millipede.Object.LoaderProofs

@[expose] public section

namespace Millipede.Reader

open Millipede.Obj Millipede.Elf Millipede.Loader

theorem byteArray_toList (bytes : ByteArray) : bytes.toList = bytes.data.toList := by
  have loop : ∀ i r, ByteArray.toList.loop bytes i r = r.reverse ++ bytes.data.toList.drop i := by
    intro i r
    fun_induction ByteArray.toList.loop bytes i r with
    | case1 i r inside ih =>
      have inData : i < bytes.data.toList.length := by rw [Array.length_toList]; exact inside
      rw [ih, List.drop_eq_getElem_cons (l := bytes.data.toList) inData]
      simp [ByteArray.get!, inside]
    | case2 i r outside =>
      have past : bytes.data.toList.length ≤ i := by
        rw [Array.length_toList]; exact Nat.le_of_not_lt outside
      simp [List.drop_eq_nil_of_le past]
  simp [ByteArray.toList, loop]

theorem fromUTF8_toUTF8 (name : String) :
    String.fromUTF8? ⟨name.toUTF8.toList.toArray⟩ = some name := by
  simp [String.fromUTF8?, byteArray_toList]
  exact ⟨name.isValidUTF8, rfl⟩

theorem readName_of_drop {table : List UInt8} {offset : Nat} {name : String} {rest : List UInt8}
    (found : table.drop offset = cString name ++ rest) (noZero : 0 ∉ name.toUTF8.toList) :
    readName table offset = .ok name := by
  have before : (cString name ++ rest).takeWhile (· ≠ 0) = name.toUTF8.toList := by
    rw [cString, List.append_assoc, List.takeWhile_append_of_pos]
    · simp
    · intro byte mem; simp only [ne_eq, decide_eq_true_eq]; rintro rfl; exact noZero mem
  simp only [readName, found]
  rw [before, fromUTF8_toUTF8]; rfl

/-! ## String tables -/

/-- Every name of a table holds its bytes followed by a zero at its offset. -/
def _root_.Millipede.Elf.StringTable.Holds (table : StringTable) (names : List String) : Prop :=
  table.offsets.length = names.length ∧ ∀ i (inRange : i < names.length),
    ∃ rest, table.bytes.drop (table.offset i) = cString names[i] ++ rest

theorem _root_.Millipede.Elf.StringTable.holds_foldl (names : List String) {table : StringTable} {done : List String}
    (holds : table.Holds done) :
    (names.foldl (fun (table : StringTable) (name : String) =>
        { bytes := table.bytes ++ cString name, offsets := table.offsets ++ [table.bytes.length] })
      table).Holds (done ++ names) := by
  induction names generalizing table done with
  | nil => simpa using holds
  | cons name names ih =>
    rw [List.foldl_cons, show done ++ name :: names = (done ++ [name]) ++ names by simp]
    apply ih
    refine ⟨by simp [holds.1], fun i inRange => ?_⟩
    simp only [StringTable.offset, List.length_append, List.length_cons, List.length_nil] at inRange ⊢
    by_cases old : i < done.length
    · obtain ⟨rest, found⟩ := holds.2 i old
      have inside : table.offset i < table.bytes.length := by
        have := congrArg List.length found; simp [cString] at this; omega
      refine ⟨rest ++ cString name, ?_⟩
      simp only [StringTable.offset, List.getD_eq_getElem?_getD] at found inside ⊢
      rw [List.getElem?_append_left (by rw [holds.1]; exact old),
        List.drop_append_of_le_length (Nat.le_of_lt inside), found, List.getElem_append_left old]
      simp
    · have last : i = done.length := by omega
      subst last
      refine ⟨[], ?_⟩
      simp [List.getD_eq_getElem?_getD, holds.1]

theorem _root_.Millipede.Elf.StringTable.build_holds (names : List String) : (StringTable.build names).Holds names :=
  StringTable.holds_foldl names (done := []) ⟨rfl, fun _ inRange => by simp at inRange⟩

/-! ## Where the writer puts the sections -/

/-- The section names' table of an object's file. -/
def sectionNames (obj : Object) : StringTable :=
  StringTable.build ((relocatableSections obj).map SectionEntry.name ++ [".shstrtab"])

/-- The sections of an object's file after the null section, the section names' table last. -/
def fileSections (obj : Object) : List SectionEntry :=
  relocatableSections obj ++
    [{ name := ".shstrtab", type := shtStrtab, flags := 0, align := 1,
       body := (sectionNames obj).bytes, size := (sectionNames obj).bytes.length }]

/-- The sections of an object's file as the writer places them. -/
def placedFile (obj : Object) : List PlacedSection :=
  placeSections fileHeaderSize (fileSections obj)

/-- The file offset of an object's section header table. -/
def headersOffset (obj : Object) : Nat :=
  alignUp (placedEnd fileHeaderSize (placedFile obj)) 8

/-- The section header table of an object's file. -/
def headerTable (obj : Object) : List UInt8 :=
  zeros sectionHeaderSize ++ ((List.range (placedFile obj).length).zip (placedFile obj) |>.map
    fun entry => sectionHeaderBytes ((sectionNames obj).offset entry.1) entry.2).flatten

/-- The file header the writer gives an object. -/
def relocatableHeader (obj : Object) : FileHeader :=
  { fileType := 1, entry := 0, phoff := 0, phnum := 0, shoff := headersOffset obj,
    shnum := (placedFile obj).length + 1, shstrndx := (placedFile obj).length }

/-- A relocatable file is its file header, its sections' contents and its section headers. -/
theorem relocatableBytes_eq (obj : Object) :
    relocatableBytes obj = (relocatableHeader obj).bytes ++
      (placedBodies fileHeaderSize (placedFile obj) ++
        zeros (headersOffset obj - placedEnd fileHeaderSize (placedFile obj)) ++
        headerTable obj) := by
  simp only [relocatableBytes, List.append_assoc]; rfl

/-- Placing sections keeps them in order. -/
theorem placeSections_entries (pos : Nat) (entries : List SectionEntry) :
    (placeSections pos entries).map PlacedSection.entry = entries := by
  induction entries generalizing pos <;> simp_all [placeSections]

/-- The contents of placed sections end where the last section ends. -/
theorem placedBodies_length (pos : Nat) (entries : List SectionEntry) :
    pos + (placedBodies pos (placeSections pos entries)).length =
      placedEnd pos (placeSections pos entries) := by
  induction entries generalizing pos with
  | nil => simp [placeSections, placedBodies, placedEnd]
  | cons entry rest ih =>
    have := Linker.le_alignUp pos entry.align
    have := ih (alignUp pos entry.align + entry.body.length)
    simp [placeSections, placedBodies, placedEnd, zeros] at this ⊢
    omega

/-- The contents of each placed section lie in the sections' part of the file at its offset. -/
theorem placedBodies_split {pos : Nat} {entries : List SectionEntry} {placed : PlacedSection}
    (mem : placed ∈ placeSections pos entries) :
    ∃ before tail : List UInt8,
      placedBodies pos (placeSections pos entries) = before ++ placed.entry.body ++ tail ∧
        pos + before.length = placed.offset := by
  induction entries generalizing pos with
  | nil => simp [placeSections] at mem
  | cons entry rest ih =>
    have above := Linker.le_alignUp pos entry.align
    simp only [placeSections, List.mem_cons] at mem
    rcases mem with rfl | mem
    · exact ⟨zeros (alignUp pos entry.align - pos),
        placedBodies (alignUp pos entry.align + entry.body.length)
          (placeSections (alignUp pos entry.align + entry.body.length) rest),
        by simp only [placeSections, placedBodies], by simp [zeros]; omega⟩
    · obtain ⟨before, tail, split, length⟩ := ih mem
      refine ⟨zeros (alignUp pos entry.align - pos) ++ entry.body ++ before, tail,
        by simp only [placeSections, placedBodies, split, List.append_assoc], ?_⟩
      simp [zeros]; omega

/-- The contents of each placed section lie in an object's file at the section's offset. -/
theorem relocatableBytes_section {obj : Object} {placed : PlacedSection}
    (mem : placed ∈ placedFile obj) :
    ∃ before tail : List UInt8,
      relocatableBytes obj = before ++ placed.entry.body ++ tail ∧
        before.length = placed.offset := by
  obtain ⟨before, tail, split, length⟩ := placedBodies_split mem
  refine ⟨(relocatableHeader obj).bytes ++ before, tail ++ (zeros (headersOffset obj -
    placedEnd fileHeaderSize (placedFile obj)) ++ headerTable obj), ?_, ?_⟩
  · rw [relocatableBytes_eq, placedFile, split]; simp
  · simp [FileHeader.bytes_length]; omega

/-- An object's section header table starts at the offset its file header names. -/
theorem relocatableBytes_drop_headers (obj : Object) :
    (relocatableBytes obj).drop (headersOffset obj) = headerTable obj := by
  have ends := placedBodies_length fileHeaderSize (fileSections obj)
  have aligned := Linker.le_alignUp (placedEnd fileHeaderSize (placedFile obj)) 8
  rw [relocatableBytes_eq, ← List.append_assoc, ← List.append_assoc]
  apply List.drop_left'
  simp [FileHeader.bytes_length, zeros, placedFile] at ends aligned ⊢
  simp [headersOffset, placedFile]
  omega

/-! ## Section headers -/

deriving instance Inhabited for SectionEntry, PlacedSection

/-- The section header the writer gives a placed section whose name is at `nameOffset`, as the
reader reads it. -/
def _root_.Millipede.Elf.PlacedSection.header (nameOffset : Nat) (placed : PlacedSection) :
    SectionHeader :=
  { name := nameOffset, type := placed.entry.type, flags := placed.entry.flags,
    offset := placed.offset, size := placed.entry.size, link := placed.entry.link,
    info := placed.entry.info, align := max placed.entry.align 1 }

/-- Every field of a section header fits in the writer's field for it. This is proof-only
evidence. -/
def SectionHeader.Fits (header : SectionHeader) : Prop :=
  header.name < 2 ^ 32 ∧ header.type < 2 ^ 32 ∧ header.flags < 2 ^ 64 ∧
    header.offset < 2 ^ 64 ∧ header.size < 2 ^ 64 ∧ header.link < 2 ^ 32 ∧
    header.info < 2 ^ 32 ∧ header.align < 2 ^ 64

/-- The section header of a placed section reads back, when its fields fit. -/
theorem readSectionHeader_bytes (nameOffset : Nat) (placed : PlacedSection) (rest : List UInt8)
    (fits : (placed.header nameOffset).Fits) :
    readSectionHeader (sectionHeaderBytes nameOffset placed ++ rest) 0 =
      placed.header nameOffset := by
  simp only [SectionHeader.Fits, PlacedSection.header] at fits
  simp_all [readSectionHeader, readLe_eq, sectionHeaderBytes, drop_le_append, take_le_append,
    Linker.leValue_le, PlacedSection.header]

/-- The null section header reads back as all zeros. -/
theorem readSectionHeader_null (rest : List UInt8) :
    readSectionHeader (zeros sectionHeaderSize ++ rest) 0 = default := by
  simp [readSectionHeader, readLe_eq, zeros, sectionHeaderSize, Core.Layout.bytesToNat]
  rfl

/-- A section header reads the same from the bytes after its offset. -/
theorem readSectionHeader_drop (file : List UInt8) (offset : Nat) :
    readSectionHeader file offset = readSectionHeader (file.drop offset) 0 := by
  simp [readSectionHeader, readLe_eq, List.drop_drop]

/-- A section header takes `sectionHeaderSize` bytes. -/
theorem sectionHeaderBytes_length (nameOffset : Nat) (placed : PlacedSection) :
    (sectionHeaderBytes nameOffset placed).length = sectionHeaderSize := by
  simp [sectionHeaderBytes, Linker.length_le, sectionHeaderSize]

/-- The section headers of an object's file read back as the null header followed by the
header of each placed section, when every header fits. -/
theorem sectionHeaders_relocatableBytes {obj : Object}
    (fits : ∀ k (inRange : k < (placedFile obj).length),
      ((placedFile obj)[k].header ((sectionNames obj).offset k)).Fits) :
    (List.range ((placedFile obj).length + 1)).map (fun i =>
        readSectionHeader (relocatableBytes obj) (headersOffset obj + i * sectionHeaderSize)) =
      default :: (List.range (placedFile obj).length).map (fun k =>
        ((placedFile obj).getD k default).header ((sectionNames obj).offset k)) := by
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  rw [List.cons.injEq]; refine ⟨?_, ?_⟩
  · -- the null header comes first
    rw [readSectionHeader_drop, Nat.zero_mul, Nat.add_zero, relocatableBytes_drop_headers,
      headerTable, readSectionHeader_null]
  · -- the `k`-th placed section's header follows `k` others after the null header
    apply List.ext_getElem (by simp)
    intro k inRange _
    simp only [List.getElem_map, List.getElem_range, Function.comp] at inRange ⊢
    simp only [List.length_map, List.length_range] at inRange
    have items : k < ((List.range (placedFile obj).length).zip (placedFile obj)).length := by
      simpa using inRange
    rw [readSectionHeader_drop, Nat.succ_mul, Nat.add_comm (k * _), ← Nat.add_assoc,
      ← List.drop_drop, ← List.drop_drop, relocatableBytes_drop_headers, headerTable,
      List.drop_left' (by simp [zeros]), ← List.append_nil (List.flatten _),
      drop_flatten_records (fun entry : Nat × PlacedSection =>
          sectionHeaderBytes ((sectionNames obj).offset entry.1) entry.2)
        (fun entry => sectionHeaderBytes_length _ _) _ [] items]
    simp only [List.getElem_zip, List.getElem_range]
    rw [readSectionHeader_bytes _ _ _ (fits k inRange)]
    simp [List.getD_eq_getElem?_getD, inRange]

end Millipede.Reader

module

public import Millipede.Object.MachORead
public import Millipede.Object.WireProofs

/-!
# Proofs about Mach-O load commands

The facts both the reader's and the loader's proofs read a Mach-O file with. `commands_flatten`
says that walking the load commands of a file the writer gives finds each command the writer
wrote, since each command's size field holds its length, `read_command` reads a command's type
back, `SegmentCommand.headerWire` and `headerWire` express the Mach-O header layouts as
`Wire.Record`s so every field readback is a `Record.readLe_at_eq` call, and
`SegmentCommand.readsBack` reads back every field of a segment command and its section headers via
`RecordTableView.Valid.map_eq_mul`.
-/

namespace Millipede.MachO

open Millipede.Obj Millipede.Bytes Millipede.Wire

/-! ## Load commands -/

/-- Skipping a prefix of length `k ≤ off` shifts the `readLe` offset. -/
public theorem readLe_skip {pre rest : List UInt8} {k off n : Nat} (len : pre.length = k)
    (past : k ≤ off) : readLe (pre ++ rest) off n = readLe rest (off - k) n :=
  Bytes.readLe_skip len past

/-- Skipping a little-endian `le c v` field past its end shifts the read offset. -/
public theorem readLe_skip_le {c v : Nat} {rest : List UInt8} {off n : Nat} (past : c ≤ off) :
    readLe (le c v ++ rest) off n = readLe rest (off - c) n :=
  Bytes.readLe_skip_le past

/-- Reading a little-endian `le c v` field at offset 0 reads back `v` when `v < 256 ^ c`. -/
public theorem readLe_here_le {c v : Nat} {rest : List UInt8} (fits : v < 256 ^ c) :
    readLe (le c v ++ rest) 0 c = v :=
  Bytes.readLe_here_le fits

/-- Each command of a list as the bytes from its start to the end of the file, `rest` after the
last. -/
@[expose]
public def suffixes : List (List UInt8) → List UInt8 → List (List UInt8)
  | [], _ => []
  | cmd :: later, rest => (cmd ++ (later.flatten ++ rest)) :: suffixes later rest

/-- A load command takes its size rounded up to 8 bytes. -/
public theorem command_length (cmd : Nat) (fields : List UInt8) :
    (command cmd fields).length = alignUp (8 + fields.length) 8 := by
  have := le_alignUp (8 + fields.length) 8
  simp [command, length_le, zeros]
  omega

/-- A command's type reads back, when it fits in 32 bits. -/
public theorem read_command (cmd : Nat) (fields rest : List UInt8) (fits : cmd < 2 ^ 32) :
    readLe (command cmd fields ++ rest) 0 4 = cmd := by
  simp [command, readLe_eq, take_le_append, leValue_le, fits]

/-- A command's fields start 8 bytes into it. -/
public theorem command_drop (cmd : Nat) (fields rest : List UInt8) :
    (command cmd fields ++ rest).drop 8 =
      fields ++ (zeros (alignUp (8 + fields.length) 8 - 8 - fields.length) ++ rest) := by
  simp [command, drop_le_append]

/-- Reading a little-endian field from a load command whose payload is a `Wire.Record`. -/
public theorem command_readLe_record {cmd index off width val : Nat} {record : Record}
    {rest : List UInt8} (atIdx : record[index]? = some (Field.le width val))
    (hOff : off = 8 + Record.offset record index) (fits : val < 256 ^ width) :
    readLe (command cmd (Record.bytes record) ++ rest) off width = val := by
  rw [hOff, ← readLe_drop, command_drop]
  exact Record.readLe_at_eq atIdx rfl fits

/-- A command's size field holds its length, which is at least 8, when it fits in 32 bits. -/
public theorem command_sized (cmd : Nat) (fields : List UInt8)
    (fits : alignUp (8 + fields.length) 8 < 2 ^ 32) :
    readLe (command cmd fields) 4 4 = (command cmd fields).length ∧
      8 ≤ (command cmd fields).length := by
  have := le_alignUp (8 + fields.length) 8
  rw [command_length]
  refine ⟨?_, by omega⟩
  simp [command, readLe_eq, drop_le_append, take_le_append, leValue_le, Nat.mod_eq_of_lt fits]

/-- Walking the load commands of a file finds each command the writer wrote, when each one's size
field holds its length. -/
public theorem commands_flatten (pre : List UInt8) (cmds : List (List UInt8)) (rest : List UInt8)
    (sized : ∀ cmd ∈ cmds, readLe cmd 4 4 = cmd.length ∧ 8 ≤ cmd.length) :
    commands (pre ++ (cmds.flatten ++ rest)) cmds.length pre.length = suffixes cmds rest := by
  induction cmds generalizing pre with
  | nil => rfl
  | cons cmd later ih =>
    obtain ⟨size, long⟩ := sized cmd List.mem_cons_self
    have shape :
      pre ++ ((cmd :: later).flatten ++ rest) = (pre ++ cmd) ++ (later.flatten ++ rest) := by simp
    have next :
      readLe ((pre ++ cmd) ++ (later.flatten ++ rest)) (pre.length + 4) 4 = cmd.length := by
      rw [← readLe_drop, List.append_assoc, List.drop_left, readLe_append_left (by omega), size]
    rw [shape, List.length_cons, commands, next, ← List.length_append,
      ih (pre ++ cmd) (fun other mem => sized other (List.mem_cons_of_mem _ mem))]
    simp [suffixes]

/-! ## Segment commands -/

/-- The numbers of a section header fit its fields and its names take 16 bytes each. This is
proof-only evidence. -/
public structure SectionHeader.Fits (header : SectionHeader) : Prop where
  /-- the names take 16 bytes -/
  names : header.sectname.length = 16 ∧ header.segname.length = 16
  /-- the address and size fit in 64 bits -/
  wide : header.addr < 2 ^ 64 ∧ header.size < 2 ^ 64
  /-- the other numbers fit in 32 bits -/
  narrow :
    header.offset < 2 ^ 32 ∧
      header.align < 2 ^ 32 ∧
      header.reloff < 2 ^ 32 ∧
      header.nreloc < 2 ^ 32 ∧
      header.flags < 2 ^ 32 ∧ header.reserved1 < 2 ^ 32 ∧ header.reserved2 < 2 ^ 32

/-- A field of 16 bytes takes 16 bytes. -/
public theorem field16_length (bytes : List UInt8) : (field16 bytes).length = 16 := by
  simp [field16, zeros]

/-- A field of 16 bytes holds bytes that take 16 bytes as they are. -/
public theorem field16_of_length {bytes : List UInt8} (sized : bytes.length = 16) :
    field16 bytes = bytes := by simp [field16, ← sized]

/-- A section header takes 80 bytes. -/
public theorem SectionHeader.bytes_length (header : SectionHeader) :
    header.bytes.length = sectionHeaderSize := by
  simp [SectionHeader.bytes, length_le, field16_length, sectionHeaderSize]

/-- A section header reads back, whatever bytes follow it, when its numbers fit. -/
public theorem readSectionHeader_bytes {header : SectionHeader} (fits : header.Fits)
    (rest : List UInt8) : readSectionHeader (header.bytes ++ rest) 0 = header := by
  have sectname := fits.names.1
  have segname := fits.names.2
  have wide := fits.wide
  have narrow := fits.narrow
  have names :
    (header.bytes ++ rest).take 16 = header.sectname ∧
      ((header.bytes ++ rest).drop 16).take 16 = header.segname := by
    simp only [SectionHeader.bytes, List.append_assoc, field16_of_length sectname,
      field16_of_length segname]
    exact ⟨List.take_left' sectname, by rw [List.drop_left' sectname, List.take_left' segname]⟩
  simp only [readSectionHeader, List.drop_zero, Nat.zero_add, names]
  simp only [SectionHeader.bytes, List.append_assoc, readLe_skip (field16_length _), readLe_skip_le,
    Nat.reduceLeDiff, Nat.reduceSub, Nat.le_refl, Nat.sub_self]
  rw [readLe_here_le (by omega), readLe_here_le (by omega), readLe_here_le (by omega),
    readLe_here_le (by omega), readLe_here_le (by omega), readLe_here_le (by omega),
    readLe_here_le (by omega), readLe_here_le (by omega), readLe_here_le (by omega)]

/-- A section header reads the same from the bytes after its offset. -/
public theorem readSectionHeader_drop (cmd : List UInt8) (offset : Nat) :
    readSectionHeader cmd offset = readSectionHeader (cmd.drop offset) 0 := by
  simp [readSectionHeader, readLe_drop]

/-- The numbers of a segment command that the loader reads fit their fields, and its sections'
headers fit. This is proof-only evidence. -/
public structure SegmentCommand.Fits (seg : SegmentCommand) : Prop where
  /-- the address, the file offset and the size in the file fit in 64 bits -/
  wide : seg.vmaddr < 2 ^ 64 ∧ seg.fileoff < 2 ^ 64 ∧ seg.filesize < 2 ^ 64
  /-- the permissions fit in 32 bits -/
  prot : seg.prot < 2 ^ 32
  /-- the sections number fewer than `2^24`, which keeps the command's size in 32 bits -/
  count : seg.sections.length < 2 ^ 24
  /-- each section's header fits -/
  sections : ∀ header ∈ seg.sections, header.Fits

/-- What the fields of a segment command read back as. This is proof-only evidence. -/
public structure SegmentCommand.ReadsBack (seg : SegmentCommand) (cmd : List UInt8) : Prop where
  /-- the type is `LC_SEGMENT_64` -/
  isSegment : readLe cmd 0 4 = lcSegment64
  /-- the name -/
  segname : (cmd.drop 8).take 16 = field16 seg.segname
  /-- the address -/
  vmaddr : readLe cmd 24 8 = seg.vmaddr
  /-- the file offset -/
  fileoff : readLe cmd 40 8 = seg.fileoff
  /-- the size in the file -/
  filesize : readLe cmd 48 8 = seg.filesize
  /-- the permissions the segment starts with -/
  prot : readLe cmd 60 4 = seg.prot
  /-- the number of sections -/
  nsects : readLe cmd 64 4 = seg.sections.length
  /-- the section headers -/
  sections : sectionHeaders cmd = seg.sections

/-- The size of a segment command fits in 32 bits, so its size field holds its length. -/
public theorem SegmentCommand.sized {seg : SegmentCommand} (count : seg.sections.length < 2 ^ 24) :
    readLe seg.bytes 4 4 = seg.bytes.length ∧ 8 ≤ seg.bytes.length := by
  apply command_sized
  simp [length_le, field16_length, length_flatten_records _ SectionHeader.bytes_length,
    sectionHeaderSize, alignUp]
  omega

/-- The fields of a segment command after its type and size. -/
@[expose]
public def SegmentCommand.fields (seg : SegmentCommand) (tail : List UInt8) : List UInt8 :=
  field16 seg.segname ++
    (le 8 seg.vmaddr ++
      (le 8 seg.vmsize ++
        (le 8 seg.fileoff ++
          (le 8 seg.filesize ++
            (le 4 seg.prot ++
              (le 4 seg.prot ++
                (le 4 seg.sections.length ++
                  (le 4 0 ++ ((seg.sections.map SectionHeader.bytes).flatten ++ tail)))))))))

private def SegmentCommand.headerWire (seg : SegmentCommand) : Record :=
  [.raw (field16 seg.segname), .le 8 seg.vmaddr, .le 8 seg.vmsize, .le 8 seg.fileoff,
    .le 8 seg.filesize, .le 4 seg.prot, .le 4 seg.prot, .le 4 seg.sections.length, .le 4 0]

private theorem SegmentCommand.drop_wire (seg : SegmentCommand) (rest : List UInt8) :
    ∃ tail,
      (seg.bytes ++ rest).drop 8 =
        Record.bytes seg.headerWire ++ ((seg.sections.map SectionHeader.bytes).flatten ++ tail) :=
  ⟨_, by
    rw [SegmentCommand.bytes, command_drop]
    simp only [SegmentCommand.headerWire, Record.bytes, Field.bytes, List.append_assoc,
      List.nil_append]
    rfl⟩

/-- The type, name and number of sections of a segment command read back, whatever its other
numbers, when it has fewer than `2^24` sections. -/
public theorem SegmentCommand.read_shape {seg : SegmentCommand}
    (count : seg.sections.length < 2 ^ 24) (rest : List UInt8) :
    readLe (seg.bytes ++ rest) 0 4 = lcSegment64 ∧
      ((seg.bytes ++ rest).drop 8).take 16 = field16 seg.segname ∧
      readLe (seg.bytes ++ rest) 64 4 = seg.sections.length := by
  obtain ⟨tail, body⟩ := seg.drop_wire rest
  refine ⟨?_, ?_, ?_⟩
  · rw [SegmentCommand.bytes]
    exact read_command _ _ _ (by decide)
  · rw [body]
    exact Record.slice_at_eq (record := seg.headerWire) (index := 0) rfl rfl (field16_length _)
  · rw [show (64 : Nat) = 8 + 56 by rfl, ← readLe_drop, body]
    exact
      Record.readLe_at_eq (record := seg.headerWire) (index := 7) rfl
        (by simp [SegmentCommand.headerWire, field16_length]) (by omega)

/-- Every field of a segment command the loader reads and its section headers read back,
whatever bytes follow it, when its numbers fit. Each section header is found with
`RecordTableView.Valid.map_eq_mul`. -/
public theorem SegmentCommand.readsBack {seg : SegmentCommand} (fits : seg.Fits)
    (rest : List UInt8) : seg.ReadsBack (seg.bytes ++ rest) := by
  have wide := fits.wide
  have prot := fits.prot
  obtain ⟨isSegment, segname, nsects⟩ := SegmentCommand.read_shape fits.count rest
  obtain ⟨tail, body⟩ := seg.drop_wire rest
  have hAt :
    ∀ {idx off w val},
      seg.headerWire[idx]? = some (.le w val) →
        off = 8 + Record.offset seg.headerWire idx →
        val < 256 ^ w → readLe (seg.bytes ++ rest) off w = val :=
    fun h hOff hFit => by
    rw [hOff, ← readLe_drop, body]
    exact Record.readLe_at_eq h rfl hFit
  refine
    ⟨isSegment, segname,
      hAt (idx := 1) rfl (by simp [SegmentCommand.headerWire, field16_length]) (by omega),
      hAt (idx := 3) rfl (by simp [SegmentCommand.headerWire, field16_length]) (by omega),
      hAt (idx := 4) rfl (by simp [SegmentCommand.headerWire, field16_length]) (by omega),
      hAt (idx := 6) rfl (by simp [SegmentCommand.headerWire, field16_length]) (by omega), nsects,
      ?_⟩
  rw [sectionHeaders, nsects]
  have table :
    RecordTableView.Valid
      { file := seg.bytes ++ rest, base := segmentHeaderSize, stride := sectionHeaderSize,
        enc := SectionHeader.bytes, items := seg.sections } :=
    ⟨SectionHeader.bytes_length, tail, by
      rw [show segmentHeaderSize = 8 + seg.headerWire.size by
          simp [SegmentCommand.headerWire, field16_length, segmentHeaderSize],
        ← List.drop_drop, body, Record.drop_end]⟩
  simpa using
    table.map_eq_mul (read := readSectionHeader) (decode := id) fun i hi t hDrop => by
      rw [readSectionHeader_drop, hDrop]
      exact readSectionHeader_bytes (fits.sections _ (List.getElem_mem hi)) t

/-! ## Commands found by a predicate -/

/-- The commands of two lists one after the other. -/
public theorem suffixes_append (front back : List (List UInt8)) (rest : List UInt8) :
    suffixes (front ++ back) rest =
      suffixes front (back.flatten ++ rest) ++ suffixes back rest := by
  induction front <;> simp_all [suffixes]

/-- Keeping the commands a predicate holds of, when it holds of each whatever follows it. -/
public theorem filter_suffixes_all {keep : List UInt8 → Bool} {cmds : List (List UInt8)}
    (all : ∀ cmd ∈ cmds, ∀ tail, keep (cmd ++ tail) = true) (rest : List UInt8) :
    (suffixes cmds rest).filter keep = suffixes cmds rest := by
  induction cmds <;> simp_all [suffixes]

/-- Mapping the commands with a function that reads only each command. -/
public theorem map_suffixes {β : Type} {read : List UInt8 → β} {view : List UInt8 → β}
    {cmds : List (List UInt8)} (same : ∀ cmd ∈ cmds, ∀ tail, read (cmd ++ tail) = view cmd)
    (rest : List UInt8) : (suffixes cmds rest).map read = cmds.map view := by
  induction cmds <;> simp_all [suffixes]

/-! ## File headers -/

/-- What the fields of a file header read back as. This is proof-only evidence. -/
public structure HeaderReadsBack (file : List UInt8) (fileType ncmds flags : Nat) : Prop where
  /-- the magic number of a 64-bit file -/
  magic : readLe file 0 4 = magic64
  /-- the CPU type of arm64 -/
  cpu : readLe file 4 4 = cpuArm64
  /-- the file type -/
  fileType : readLe file 12 4 = fileType
  /-- the number of load commands -/
  ncmds : readLe file 16 4 = ncmds
  /-- the flags -/
  flags : readLe file 24 4 = flags

private def headerWire (fileType ncmds sizeofcmds flags : Nat) : Record :=
  [.le 4 magic64, .le 4 cpuArm64, .le 4 0, .le 4 fileType, .le 4 ncmds, .le 4 sizeofcmds,
    .le 4 flags, .le 4 0]

private theorem headerBytes_eq_wire (fileType ncmds sizeofcmds flags : Nat) :
    headerBytes fileType ncmds sizeofcmds flags =
      Record.bytes (headerWire fileType ncmds sizeofcmds flags) := by
  simp [headerBytes, headerWire, Record.bytes, Field.bytes]

/-- A file header takes 32 bytes. -/
public theorem headerBytes_length (fileType ncmds sizeofcmds flags : Nat) :
    (headerBytes fileType ncmds sizeofcmds flags).length = headerSize := by
  rw [headerBytes_eq_wire, Record.bytes_length]
  rfl

/-- The fields of a file header read back, whatever bytes follow it, when they fit in 32 bits. -/
public theorem headerBytes_readsBack {fileType ncmds sizeofcmds flags : Nat}
    (fits : fileType < 2 ^ 32 ∧ ncmds < 2 ^ 32 ∧ flags < 2 ^ 32) (rest : List UInt8) :
    HeaderReadsBack (headerBytes fileType ncmds sizeofcmds flags ++ rest) fileType ncmds flags := by
  obtain ⟨fileType, ncmds, flags⟩ := fits
  rw [headerBytes_eq_wire]
  exact
    ⟨Record.readLe_at_eq (index := 0) rfl rfl (by decide),
      Record.readLe_at_eq (index := 1) rfl rfl (by decide),
      Record.readLe_at_eq (index := 3) rfl rfl (by omega),
      Record.readLe_at_eq (index := 4) rfl rfl (by omega),
      Record.readLe_at_eq (index := 6) rfl rfl (by omega)⟩

end Millipede.MachO

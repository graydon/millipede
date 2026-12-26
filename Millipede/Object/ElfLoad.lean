module

public import Millipede.Object.ElfRead
public import Millipede.Object.Format

/-!
# The ELF loader model

The loader model of Linux for an ELF executable: each loadable segment its program headers name
is mapped at its address plus the load bias with the permissions of its program header, and the
stack is the configuration's, which `Loader.checkStack` checks. `ElfLoadProofs` proves, as
`load_executableBytes`, that loading the file `executableBytes` gives for an image gives the
state `Loader.Loaded.ofImage`. `ObjectFormat.elf` joins the ELF writers, reader and loader with
Millipede's linker into the object format of Linux.
-/

namespace Millipede.Elf

open Millipede.Obj Millipede.Bytes Millipede.Loader

/-- A program header of an executable, as the loader reads it. This is data. -/
public structure ProgramHeader where
  /-- the type, `PT_LOAD` for a segment to map -/
  type : Nat
  /-- the permissions, `PF_X`, `PF_W` and `PF_R` as bits 0, 1 and 2 -/
  flags : Nat
  /-- the file offset of the segment's bytes -/
  offset : Nat
  /-- the address of the segment's first byte, before the load bias -/
  vaddr : Nat
  /-- the number of bytes the file holds for the segment -/
  fileSize : Nat
  /-- the number of bytes the segment occupies in memory -/
  memSize : Nat
  deriving DecidableEq, Repr

/-- The ELF64 program header at `offset` of a file. -/
@[expose] public def readProgramHeader64 (file : List UInt8) (offset : Nat) : ProgramHeader :=
  { type := readLe file offset 4, flags := readLe file (offset + 4) 4,
    offset := readLe file (offset + 8) 8, vaddr := readLe file (offset + 16) 8,
    fileSize := readLe file (offset + 32) 8, memSize := readLe file (offset + 40) 8 }

/-- The ELF32 program header at `offset` of a file. -/
@[expose] public def readProgramHeader32 (file : List UInt8) (offset : Nat) : ProgramHeader :=
  { type := readLe file offset 4, flags := readLe file (offset + 24) 4,
    offset := readLe file (offset + 4) 4, vaddr := readLe file (offset + 8) 4,
    fileSize := readLe file (offset + 16) 4, memSize := readLe file (offset + 20) 4 }

/-- The mapping of a loadable segment of a file at a load bias. -/
@[expose] public def segmentMapping (file : List UInt8) (bias : Nat) (header : ProgramHeader) : Mapping :=
  {
    region :=
      { base := bias + header.vaddr, size := header.memSize, writable := header.flags / 2 % 2 = 1 },
    executable := header.flags % 2 = 1, bytes := (file.drop header.offset).take header.fileSize }

/-- Load an ELF64 executable for `machine`, or refuse it when Linux would not run it as the
model describes: its loadable segments must lie at or below `2^47`. -/
@[expose] public def load64 (machine : Machine) (config : LoadConfig) (file : List UInt8) :
    Except String Loaded := do
  if file.take 8 ≠ ident64.take 8 then
    throw "not an ELF64 little-endian file"
  let fileType : Nat := readLe file 16 2
  if fileType ≠ 2 ∧ fileType ≠ 3 then
    throw "not an executable"
  if readLe file 18 2 ≠ machine.number then
    throw "not a file for the machine"
  let phoff : Nat := readLe file 32 8
  let phnum : Nat := readLe file 56 2
  if phnum ≠ 0 ∧ readLe file 54 2 ≠ programHeaderSize64 then
    throw "unexpected program header size"
  let headers : List ProgramHeader :=
    (List.range phnum).map fun i => readProgramHeader64 file (phoff + i * programHeaderSize64)
  let bias : Nat := if fileType = 3 then config.loadBias else 0
  if bias % pageSize ≠ 0 then
    throw "the load bias is not page aligned"
  let loads : List ProgramHeader := headers.filter fun header => header.type = ptLoad
  for header in loads do
    if file.length < header.offset + header.fileSize then
      throw "a segment runs past the file"
    if header.memSize < header.fileSize then
      throw "a segment is smaller than its file bytes"
    if 2 ^ 47 < bias + header.vaddr + header.memSize then
      throw "a segment lies above 2^47"
  if headers.any (fun header => header.type = ptGnuStack && header.flags % 2 = 1) then
    throw "the stack is executable"
  checkStack 0 config
  let segments : List Mapping := loads.map (segmentMapping file bias)
  let loaded : Loaded := Loaded.ofSegments config segments (bias + readLe file 24 8)
  if !disjointRegions (loaded.mappings.map Mapping.region) then
    throw "two mappings overlap"
  pure loaded

/-- Load an ELF32 executable for `machine`, or refuse it when Linux would not run it as the
model describes: its loadable segments must lie below `2^32`. -/
@[expose] public def load32 (machine : Machine) (config : LoadConfig) (file : List UInt8) :
    Except String Loaded := do
  if file.take 8 ≠ ident32.take 8 then
    throw "not an ELF32 little-endian file"
  let fileType : Nat := readLe file 16 2
  if fileType ≠ 2 ∧ fileType ≠ 3 then
    throw "not an executable"
  if readLe file 18 2 ≠ machine.number then
    throw "not a file for the machine"
  let phoff : Nat := readLe file 28 4
  let phnum : Nat := readLe file 44 2
  if phnum ≠ 0 ∧ readLe file 42 2 ≠ programHeaderSize32 then
    throw "unexpected program header size"
  let headers : List ProgramHeader :=
    (List.range phnum).map fun i => readProgramHeader32 file (phoff + i * programHeaderSize32)
  let bias : Nat := if fileType = 3 then config.loadBias else 0
  if bias % pageSize ≠ 0 then
    throw "the load bias is not page aligned"
  let loads : List ProgramHeader := headers.filter fun header => header.type = ptLoad
  for header in loads do
    if file.length < header.offset + header.fileSize then
      throw "a segment runs past the file"
    if header.memSize < header.fileSize then
      throw "a segment is smaller than its file bytes"
    if 2 ^ 32 - 1 < bias + header.vaddr + header.memSize then
      throw "a segment lies at or above 2^32"
  if headers.any (fun header => header.type = ptGnuStack && header.flags % 2 = 1) then
    throw "the stack is executable"
  checkStack 0 config (2 ^ 32 - 1)
  let segments : List Mapping := loads.map (segmentMapping file bias)
  let loaded : Loaded := Loaded.ofSegments config segments (bias + readLe file 24 4)
  if !disjointRegions (loaded.mappings.map Mapping.region) then
    throw "two mappings overlap"
  pure loaded

/-- Load an executable for `machine`, or refuse it when Linux would not run it as the model
describes: it must be an ELF32 or ELF64 little-endian executable for that machine whose loadable
segments fit in the file, lie below `2^32` (for 32-bit) or `2^47` (for 64-bit) and overlap neither
each other nor the stack, and whose stack is not executable, and the stack must pass
`checkStack`. -/
@[expose] public def load (machine : Machine) (config : LoadConfig) (file : List UInt8) :
    Except String Loaded :=
  match machine.width with
  | .w32 => load32 machine config file
  | .w64 => load64 machine config file

/-- Whether the numbers of an image fit the fields of the ELF executable written for it, which
imports nothing. -/
@[expose] public def imageFits (image : Image) : Bool :=
  match image.machine.width with
  | .w32 =>
    image.imports.isEmpty && decide (image.entry < 2 ^ 32) &&
      decide (image.segments.length + 1 < 2 ^ 16) &&
      decide
        ((image.segments.map fun segment => segment.bytes.length + pageSize).sum +
            fileHeaderSize32 + (image.segments.length + 1) * programHeaderSize32 <
          2 ^ 32) &&
      image.segments.all fun segment =>
        decide (segment.vaddr < 2 ^ 32) && decide (segment.memSize < 2 ^ 32)
  | .w64 =>
    image.imports.isEmpty && decide (image.entry < 2 ^ 64) &&
      decide (image.segments.length + 1 < 2 ^ 16) &&
      image.segments.all fun segment =>
        decide (segment.vaddr < 2 ^ 64) && decide (segment.memSize < 2 ^ 64) &&
          decide (segment.bytes.length < 2 ^ 47)

end Millipede.Elf

namespace Millipede

/-- The object format of Linux on a machine: ELF32 or ELF64 files, Millipede's linker, which
refuses an image that does not fit an ELF executable, and the loader model of Linux. -/
@[expose] public def ObjectFormat.elf (machine : Obj.Machine) : ObjectFormat where
  name :=
    match machine.width with
    | .w32 => "ELF32"
    | .w64 => "ELF64"
  writeObject := Elf.relocatableBytes
  readObject := Elf.readRelocatable
  normalize := Elf.normalize
  Faithful := Elf.WellFormed
  link objects opts := do
    let image ← Linker.link objects { opts with machine }
    if !Elf.imageFits image then
      throw "link: the image does not fit the fields of an executable"
    return image
  writeExecutable := Elf.executableBytes
  load := Elf.load machine
  stackMaxTop :=
    match machine.width with
    | .w32 => 2 ^ 32 - 1
    | .w64 => 2 ^ 47

end Millipede

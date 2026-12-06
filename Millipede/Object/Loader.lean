module

public import Millipede.Object.Elf

/-!
# The loader model

The loader model gives the state in which a program starts when Linux runs an ELF executable:
the memory with each loadable segment mapped at its address with the permissions of its program
header, a stack region of a declared size, the stack pointer at the top of that region and the
program counter at the entry address. The headline theorem runs the machine from this state, so
the model is part of the trusted base, and the ELF test backs it by running the executables the
writer gives.

The model is stricter than the kernel in two ways that only make it harder to prove a program
safe. A segment's region covers exactly its memory size, while the kernel maps whole pages, and
the stack region covers only the declared size below the stack pointer, while the kernel also maps
the arguments and environment above it. The bytes of the stack and of everything outside the
segments are given by the parameter `background`, so a theorem that holds for every background
holds whatever the kernel leaves there.

A position independent executable is loaded at the page-aligned load bias the configuration
gives, which the kernel chooses at random, so the theorem must hold for every bias.

`load_executableBytes.Statement` says that loading the file `executableBytes` gives for an image
maps each segment of the image at its address plus the bias.
-/

@[expose] public section

namespace Millipede.Loader

open Millipede.Obj Millipede.Elf

/-- How the program is started, beyond the bytes of its file. This is data the theorem
quantifies over. -/
structure LoadConfig where
  /-- the page-aligned address added to every address of a position independent executable -/
  loadBias : Nat
  /-- the address just past the stack region, where the stack pointer starts -/
  stackTop : Nat
  /-- the number of bytes of the stack region below `stackTop` -/
  stackSize : Nat
  /-- the bytes at every address that no segment gives -/
  background : Nat → UInt8

/-- A program header of an executable, as the loader reads it. This is data. -/
structure ProgramHeader where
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

/-- The little-endian number in `count` bytes of a file from `offset`, with bytes past the end of
the file read as zero. -/
def readLe (file : List UInt8) (offset count : Nat) : Nat :=
  (List.range count).foldr (fun i acc => acc * 256 + (file.getD (offset + i) 0).toNat) 0

/-- The program header at `offset` of a file. -/
def readProgramHeader (file : List UInt8) (offset : Nat) : ProgramHeader :=
  { type := readLe file offset 4, flags := readLe file (offset + 4) 4,
    offset := readLe file (offset + 8) 8, vaddr := readLe file (offset + 16) 8,
    fileSize := readLe file (offset + 32) 8, memSize := readLe file (offset + 40) 8 }

/-- A memory region of the started program with its permissions. This is data. -/
structure Mapping where
  /-- the addresses the mapping covers -/
  region : Region
  /-- whether instructions may be fetched from it -/
  executable : Bool
  /-- the bytes from the region's base that the file gives; the rest of the region is zero -/
  bytes : List UInt8
  deriving DecidableEq, Repr

/-- The state a program starts in. This is data, and the machine model's initial state is made
from it. -/
structure Loaded where
  /-- the mappings of the segments and the stack, in that order -/
  mappings : List Mapping
  /-- the memory: each segment's bytes over the background, with every mapping as a region -/
  memory : Memory
  /-- the address of the first instruction -/
  entry : Nat
  /-- the initial stack pointer -/
  stackPointer : Nat

/-- The mapping of a loadable segment of a file at a load bias. -/
def segmentMapping (file : List UInt8) (bias : Nat) (header : ProgramHeader) : Mapping :=
  { region := { base := bias + header.vaddr, size := header.memSize,
                writable := header.flags / 2 % 2 = 1 },
    executable := header.flags % 2 = 1,
    bytes := (file.drop header.offset).take header.fileSize }

/-- The bytes at every address after the mappings' file bytes are placed over a background, with
the rest of each mapping zero. -/
def placeBytes (background : Nat → UInt8) : List Mapping → Nat → UInt8
  | [] => background
  | mapping :: rest => fun addr =>
    if mapping.region.contains addr then mapping.bytes.getD (addr - mapping.region.base) 0
    else placeBytes background rest addr

/-- Whether two regions share an address. -/
def regionsOverlap (region other : Region) : Bool :=
  region.size ≠ 0 && other.size ≠ 0 &&
    region.base < other.base + other.size && other.base < region.base + region.size

/-- Whether no two regions of a list share an address. -/
def disjointRegions : List Region → Bool
  | [] => true
  | region :: rest => rest.all (fun other => !regionsOverlap region other) && disjointRegions rest

/-- Load an executable, or refuse it when Linux would not run it as the model describes: it must
be an ELF64 little-endian x86-64 executable whose loadable segments fit in the file, lie below
`2^47` and overlap neither each other nor the stack, and whose stack is not executable. The
stack top must be 16-byte aligned, as the kernel leaves it at the entry. -/
def load (config : LoadConfig) (file : List UInt8) : Except String Loaded := do
  if file.take 8 ≠ ident.take 8 then throw "not an ELF64 little-endian file"
  let fileType : Nat := readLe file 16 2
  if fileType ≠ 2 ∧ fileType ≠ 3 then throw "not an executable"
  if readLe file 18 2 ≠ machineX86_64 then throw "not an x86-64 file"
  let phoff : Nat := readLe file 32 8
  let phnum : Nat := readLe file 56 2
  if phnum ≠ 0 ∧ readLe file 54 2 ≠ programHeaderSize then
    throw "unexpected program header size"
  let headers : List ProgramHeader :=
    (List.range phnum).map fun i => readProgramHeader file (phoff + i * programHeaderSize)
  let bias : Nat := if fileType = 3 then config.loadBias else 0
  if bias % pageSize ≠ 0 then throw "the load bias is not page aligned"
  let loads : List ProgramHeader := headers.filter fun header => header.type = ptLoad
  for header in loads do
    if file.length < header.offset + header.fileSize then throw "a segment runs past the file"
    if header.memSize < header.fileSize then throw "a segment is smaller than its file bytes"
    if 2 ^ 47 < bias + header.vaddr + header.memSize then throw "a segment lies above 2^47"
  if headers.any (fun header => header.type = ptGnuStack && header.flags % 2 = 1) then
    throw "the stack is executable"
  if config.stackSize > config.stackTop then throw "the stack region starts below address zero"
  if config.stackTop % 16 ≠ 0 then throw "the stack top is not 16-byte aligned"
  let segments : List Mapping := loads.map (segmentMapping file bias)
  let stack : Mapping :=
    { region := { base := config.stackTop - config.stackSize, size := config.stackSize,
                  writable := true },
      executable := false, bytes := [] }
  let mappings : List Mapping := segments ++ [stack]
  if !disjointRegions (mappings.map Mapping.region) then throw "two mappings overlap"
  let entry : Nat := bias + readLe file 24 8
  pure { mappings := mappings,
         memory := { bytes := placeBytes config.background segments,
                     regions := mappings.map Mapping.region },
         entry := entry,
         stackPointer := config.stackTop }

/-- The regions instructions may be fetched from. -/
def Loaded.executableRegions (loaded : Loaded) : List Region :=
  (loaded.mappings.filter Mapping.executable).map Mapping.region

/-- Loading the executable the writer gives for an image maps each segment of the image, with its
bytes, at its address plus the bias when the image is position independent, and starts at the
image's entry. It is open, blocked on lemmas that read back the little-endian fields the writer
emits and on the bounds of the image's addresses. -/
def load_executableBytes.Statement : Prop :=
  ∀ (config : LoadConfig) (image : Image) (loaded : Loaded),
    load config (executableBytes image) = .ok loaded →
      let bias : Nat := if image.positionIndependent then config.loadBias else 0
      loaded.entry = bias + image.entry ∧
      (loaded.mappings.take image.segments.length).map
          (fun mapping => (mapping.region.base, mapping.region.size, mapping.bytes)) =
        image.segments.map
          (fun segment => (bias + segment.vaddr, segment.memSize, segment.bytes))

end Millipede.Loader

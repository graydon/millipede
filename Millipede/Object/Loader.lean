module

public import Millipede.Object.Image

/-!
# The state a program starts in

A loader model gives the state in which an operating system starts an executable: the memory with
each segment mapped at its address with the permissions of its kind, a stack region of a declared
size, the stack pointer at the top of that region and the program counter at the entry address.
The headline theorem runs the machine from this state, so each format's loader model is part of
the trusted base, and its tests back it by running the executables the writer gives.

A model is stricter than the operating system in two ways that only make it harder to prove a
program safe. A segment's region covers exactly its memory size, while the system maps whole
pages, and the stack region covers only the declared size below the stack pointer, while the
system also maps the arguments and environment above it. The bytes of the stack and of everything
outside the segments are given by the parameter `background`, so a theorem that holds for every
background holds whatever the system leaves there.

A position independent executable is loaded at the page-aligned load bias the configuration
gives, which the system chooses at random, so the theorem must hold for every bias. Every format
proves that its loader starts the executable written for an image in the state `Loaded.ofImage`,
and that the stack it gives is placed as `StackPlaced` says.
-/

namespace Millipede.Loader

open Millipede.Obj

/-- How the program is started, beyond the bytes of its file. This is data the theorem
quantifies over. -/
public structure LoadConfig where
  /-- the page-aligned address added to every address of a position independent executable -/
  loadBias : Nat
  /-- the address just past the stack region, where the stack pointer starts -/
  stackTop : Nat
  /-- the number of bytes of the stack region below `stackTop` -/
  stackSize : Nat
  /-- the bytes at every address that no segment gives -/
  background : Nat → UInt8
  /-- the handles of the standard input, output and error streams, which Windows gives the
  process and its `GetStdHandle` returns; other systems name the streams by number -/
  stdHandles : List Nat := [0x50, 0x54, 0x58]

/-- A memory region of the started program with its permissions. This is data. -/
public structure Mapping where
  /-- the addresses the mapping covers -/
  region : Region
  /-- whether instructions may be fetched from it -/
  executable : Bool
  /-- the bytes from the region's base that the file gives; the rest of the region is zero -/
  bytes : List UInt8
  deriving DecidableEq, Repr

/-- A function the program imports from a shared library, as the loader leaves it: the function's
symbol and the address of the thunk that jumps to it. This is data. -/
public structure LoadedImport where
  /-- the function's symbol -/
  symbol : String
  /-- the address of its thunk -/
  entry : Nat
  deriving DecidableEq, Repr

/-- The state a program starts in. This is data, and the machine model's initial state is made
from it. -/
public structure Loaded where
  /-- the mappings of the segments and the stack, in that order -/
  mappings : List Mapping
  /-- the memory: each segment's bytes over the background, with every mapping as a region -/
  memory : Memory
  /-- the address of the first instruction -/
  entry : Nat
  /-- the initial stack pointer -/
  stackPointer : Nat
  /-- the functions the program imports, each at its thunk -/
  imports : List LoadedImport := []
  /-- the handles of the standard streams, as the configuration gives them -/
  stdHandles : List Nat := []

/-- The bytes at every address after the mappings' file bytes are placed over a background, with
the rest of each mapping zero. -/
@[expose]
public def placeBytes (background : Nat → UInt8) : List Mapping → Nat → UInt8
  | [] => background
  | mapping :: rest => fun addr =>
    if mapping.region.contains addr then mapping.bytes.getD (addr - mapping.region.base) 0
    else placeBytes background rest addr

/-- Whether two regions share an address. -/
@[expose]
public def regionsOverlap (region other : Region) : Bool :=
  region.size ≠ 0 && other.size ≠ 0 && region.base < other.base + other.size &&
    other.base < region.base + region.size

/-- Whether no two regions of a list share an address. -/
@[expose]
public def disjointRegions : List Region → Bool
  | [] => true
  | region :: rest => rest.all (fun other => !regionsOverlap region other) && disjointRegions rest

/-- The regions instructions may be fetched from. -/
@[expose]
public def Loaded.executableRegions (loaded : Loaded) : List Region :=
  (loaded.mappings.filter Mapping.executable).map Mapping.region

/-- Check the stack the configuration places, as every operating system Millipede targets gives
it: its top `residue` above a multiple of 16, as the system leaves the stack pointer at the entry,
which is 8 on x86-64 Windows, which calls the entry, and 0 elsewhere, and the whole region above
the first page, the 4096 bytes from address zero, and at or below `maxTop`. -/
@[expose]
public def checkStack (residue : Nat) (config : LoadConfig) (maxTop : Nat := 2 ^ 47) :
    Except String Unit := do
  if config.stackSize > config.stackTop then
    throw "the stack region starts below address zero"
  if config.stackTop % 16 ≠ residue then
    throw "the stack top is not aligned as the system leaves it"
  if config.stackTop - config.stackSize < 4096 then
    throw "the stack reaches the first page"
  if maxTop < config.stackTop then
    throw s!"the stack lies above {maxTop}"

/-- The mapping of the stack region, below the stack top. -/
@[expose]
public def stackMapping (config : LoadConfig) : Mapping :=
  {
    region :=
      { base := config.stackTop - config.stackSize, size := config.stackSize, writable := true },
    executable := false, bytes := [] }

/-- The state a loader gives from the mappings of the segments, the stack below the stack top and
the entry address. -/
@[expose]
public def Loaded.ofSegments (config : LoadConfig) (segments : List Mapping) (entry : Nat) :
    Loaded :=
  { mappings := segments ++ [stackMapping config],
    memory :=
      { bytes := placeBytes config.background segments,
        regions := (segments ++ [stackMapping config]).map Mapping.region },
    entry := entry, stackPointer := config.stackTop, stdHandles := config.stdHandles }

/-- The mapping a segment of an image gets when the image is loaded at `bias`: its region starts
at its address plus the bias and covers its memory size, it is writable when it holds data and
executable when it holds code, and it holds the segment's bytes. -/
@[expose]
public def imageMapping (bias : Nat) (segment : Segment) : Mapping :=
  {
    region :=
      { base := bias + segment.vaddr, size := segment.memSize,
        writable := segment.kind == .data || segment.kind == .bss },
    executable := segment.kind == .text, bytes := segment.bytes }

/-- Whether an address lies in the word of an import at a bias, which the system's loader writes. -/
@[expose]
public def inSlot (bias : Nat) (imp : ImageImport) (addr : Nat) : Bool :=
  bias + imp.slot ≤ addr && addr < bias + imp.slot + 8

/-- The bytes of memory with the words of the imports at a bias taken from the background. -/
@[expose]
public def slotBytes (config : LoadConfig) (bias : Nat) (imports : List ImageImport)
    (bytes : Nat → UInt8) : Nat → UInt8 := fun addr =>
  if imports.any fun imp => inSlot bias imp addr then config.background addr else bytes addr

/-- The state an image starts in when it is loaded with a configuration: each segment mapped by
`imageMapping` at the bias, which is zero unless the image is position independent, the stack
region below the stack top, the stack pointer at the stack top and the program counter at the
entry plus the bias. Each import is at its thunk plus the bias, and the word its thunk reads
holds whatever the system's loader wrote there, which the model takes from the background. Every
format's loader is proved to start the file written for an image in this state. -/
@[expose]
public def Loaded.ofImage (config : LoadConfig) (image : Image) : Loaded :=
  let bias : Nat := if image.positionIndependent then config.loadBias else 0
  let loaded : Loaded :=
    Loaded.ofSegments config (image.segments.map (imageMapping bias)) (bias + image.entry)
  if image.imports.isEmpty then loaded
  else
    { loaded with
      memory :=
        { loaded.memory with bytes := slotBytes config bias image.imports loaded.memory.bytes },
      imports := image.imports.map fun imp => { symbol := imp.symbol, entry := bias + imp.thunk } }

/-- An image without imports starts in the state of its segments. -/
public theorem Loaded.ofImage_of_imports {config : LoadConfig} {image : Image}
    (none : image.imports = []) :
    Loaded.ofImage config image =
      let bias : Nat := if image.positionIndependent then config.loadBias else 0
      Loaded.ofSegments config (image.segments.map (imageMapping bias)) (bias + image.entry) := by
  simp [Loaded.ofImage, none]

/-- What every loader guarantees of the stack it gives: the top is `residue` above a multiple of
16 and above the stack's size, the region lies above the first page and at or below `maxTop`, the
stack pointer starts at the top, and the region may be written. -/
@[expose]
public def StackPlaced (residue : Nat) (config : LoadConfig) (loaded : Loaded)
    (maxTop : Nat := 2 ^ 47) : Prop :=
  config.stackTop % 16 = residue ∧
    config.stackSize ≤ config.stackTop ∧
    (4096 ≤ config.stackTop - config.stackSize ∧ config.stackTop ≤ maxTop) ∧
    loaded.stackPointer = config.stackTop ∧
    loaded.memory.writable (config.stackTop - config.stackSize) config.stackSize = true

/-- A loader that checks the stack and gives the state of its segments places the stack. -/
public theorem stackPlaced_ofSegments {residue : Nat} {config : LoadConfig} {maxTop : Nat}
    (checked : checkStack residue config maxTop = .ok ()) (segments : List Mapping) (entry : Nat) :
    StackPlaced residue config (Loaded.ofSegments config segments entry) maxTop := by
  simp only [checkStack] at checked
  repeat
    split at checked
    · cases checked
  refine ⟨by omega, by omega, ⟨by omega, by omega⟩, rfl, ?_⟩
  simp only [Loaded.ofSegments, Memory.writable, List.all_eq_true, List.mem_range, List.any_eq_true,
    List.mem_map, List.mem_append, List.mem_singleton]
  intro i lt
  exact
    ⟨_, ⟨_, Or.inr rfl, rfl⟩, by
      simp [stackMapping, Region.contains]
      omega⟩

end Millipede.Loader

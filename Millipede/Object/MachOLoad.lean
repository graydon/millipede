module

public import Millipede.Object.Format
public import Millipede.Object.MachORead

/-!
# The Mach-O loader model

The loader model of macOS on arm64, the kernel and dyld together, for a Mach-O executable. The
kernel maps each segment at its address plus the slide, which is the configuration's load bias, a
multiple of 16 KiB. The model maps each segment that has sections over the span of its sections,
with the segment's permissions and the bytes the file holds for it, which is less than the kernel
maps. Execution starts at the address `LC_MAIN` gives from the header's, with the stack the
configuration's, which `Loader.checkStack` checks.

dyld writes the address of each imported function into its word, so the model takes those words
from the background, and the stubs, the program's thunks, are where the program calls libSystem:
the `i`-th stub of a `__stubs` section calls the function its entry of the indirect symbol table
names. `MachOLoadProofs` proves, as `load_executableBytes`, that loading the file
`executableBytes` gives for an image gives the state `Loader.Loaded.ofImage`. `ObjectFormat.macho`
joins the Mach-O writers, reader and loader with Millipede's linker into the object format of
macOS.
-/

namespace Millipede.MachO

open Millipede.Obj Millipede.Bytes Millipede.Loader

/-- The mapping of a segment command with sections at a slide: the span of its sections, with
the segment's permissions and the bytes the file holds from the first section's offset to the end
of the segment's bytes in the file. -/
@[expose]
public def segmentMapping (file : List UInt8) (slide : Nat) (cmd : List UInt8) : Mapping :=
  let headers : List SectionHeader := sectionHeaders cmd
  let first : SectionHeader := headers.headD default
  let last : SectionHeader := headers.getLastD default
  let prot : Nat := readLe cmd 60 4
  {
    region :=
      { base := slide + first.addr, size := last.addr + last.size - first.addr,
        writable := prot / 2 % 2 = 1 },
    executable := prot / 4 % 2 = 1,
    bytes := (file.drop first.offset).take (readLe cmd 40 8 + readLe cmd 48 8 - first.offset) }

/-- Why the kernel would not map a segment command with sections as the model does, or nothing:
its bytes must lie in the file, its sections in it, the first section's offset in the file must
match its address, and the segment must lie below `2^47` after the slide. -/
@[expose]
public def segmentProblem (file : List UInt8) (slide : Nat) (cmd : List UInt8) : Option String :=
  let headers : List SectionHeader := sectionHeaders cmd
  let first : SectionHeader := headers.headD default
  let last : SectionHeader := headers.getLastD default
  let vmaddr : Nat := readLe cmd 24 8
  let fileoff : Nat := readLe cmd 40 8
  let filesize : Nat := readLe cmd 48 8
  if file.length < fileoff + filesize then some "a segment runs past the file"
  else
    if first.addr < vmaddr ∨ vmaddr + readLe cmd 32 8 < last.addr + last.size then
      some "a section lies outside its segment"
    else
      if filesize ≠ 0 ∧ first.offset + vmaddr ≠ fileoff + first.addr then
        some "a section's file offset does not match its address"
      else
        if 2 ^ 47 < slide + vmaddr + readLe cmd 32 8 then some "a segment lies above 2^47" else none

/-- What naming an imported function reads: the file, its string table, and the offsets of the
symbol table and the indirect symbol table. This is data. -/
public structure ImportTables where
  /-- the file -/
  file : List UInt8
  /-- the string table -/
  strings : List UInt8
  /-- the file offset of the symbol table -/
  symoff : Nat
  /-- the file offset of the indirect symbol table -/
  indirectOff : Nat

/-- The name of the symbol of the `index`-th entry of the indirect symbol table. -/
@[expose]
public def ImportTables.name (tables : ImportTables) (index : Nat) : Except String String :=
  let symbol : Nat := readLe tables.file (tables.indirectOff + 4 * index) 4
  readName tables.strings (readLe tables.file (tables.symoff + nlistSize * symbol) 4)

/-- The imports of a section of stubs at a slide: the `i`-th stub calls the function of entry
`reserved1 + i` of the indirect symbol table. -/
@[expose]
public def stubImports (tables : ImportTables) (slide : Nat) (header : SectionHeader) :
    Except String (List LoadedImport) :=
  (List.range (header.size / header.reserved2)).mapM fun i => do
    pure
        { symbol := ← tables.name (header.reserved1 + i),
          entry := slide + header.addr + header.reserved2 * i }

/-- The addresses of the words of a section of pointers that dyld writes, at a slide. -/
@[expose]
public def pointerSlots (slide : Nat) (header : SectionHeader) : List Nat :=
  (List.range (header.size / 8)).map fun i => slide + header.addr + 8 * i

/-- The bytes of memory with the words at `slots`, which dyld writes, taken from the background. -/
@[expose]
public def slotOverlay (background : Nat → UInt8) (slots : List Nat) (bytes : Nat → UInt8) :
    Nat → UInt8 := fun addr =>
  if slots.any (fun slot => slot ≤ addr && addr < slot + 8) then background addr else bytes addr

/-- Load an executable, or refuse it when macOS would not run it as the model describes: it must
be a position independent arm64 executable with a `__TEXT` segment, an entry, a symbol table and
its index, its segments with sections must pass `segmentProblem` and not overlap each other or
the stack, the slide must be a multiple of 16 KiB and the stack must pass `checkStack`. -/
@[expose]
public def load (config : LoadConfig) (file : List UInt8) : Except String Loaded := do
  if readLe file 0 4 ≠ magic64 then
    throw "not a 64-bit Mach-O file"
  if readLe file 4 4 ≠ cpuArm64 then
    throw "not an arm64 file"
  if readLe file 12 4 ≠ mhExecute then
    throw "not an executable"
  if readLe file 24 4 / 0x200000 % 2 = 0 then
    throw "not a position independent executable"
  let slide : Nat := config.loadBias
  if slide % pageSize ≠ 0 then
    throw "the slide is not a multiple of the page size"
  let cmds : List (List UInt8) := commands file (readLe file 16 4) headerSize
  let segments : List (List UInt8) := cmds.filter (readLe · 0 4 = lcSegment64)
  let mapped : List (List UInt8) := segments.filter (readLe · 64 4 ≠ 0)
  if let some problem := (mapped.filterMap (segmentProblem file slide)).head? then
    throw problem
  let some text := segments.find? (fun cmd => (cmd.drop 8).take 16 = field16 textSegment)
    | throw "no __TEXT segment"
  let some main := cmds.find? (readLe · 0 4 = lcMain) | throw "no entry"
  let some symtab := cmds.find? (readLe · 0 4 = lcSymtab) | throw "no symbol table"
  let some dysymtab := cmds.find? (readLe · 0 4 = lcDysymtab) | throw "no symbol table index"
  checkStack 0 config
  let loaded : Loaded :=
    Loaded.ofSegments config (mapped.map (segmentMapping file slide))
      (slide + readLe text 24 8 + readLe main 8 8)
  if !disjointRegions (loaded.mappings.map Mapping.region) then
    throw "two mappings overlap"
  let headers : List SectionHeader := mapped.flatMap sectionHeaders
  let tables : ImportTables :=
    { file, strings := (file.drop (readLe symtab 16 4)).take (readLe symtab 20 4),
      symoff := readLe symtab 8 4, indirectOff := readLe dysymtab 56 4 }
  let imports : List (List LoadedImport) ←
    (headers.filter (·.flags % 256 = sSymbolStubs)).mapM (stubImports tables slide)
  let slots : List Nat :=
    (headers.filter (·.flags % 256 = sNonLazyPointers)).flatMap (pointerSlots slide)
  if imports.flatten.isEmpty then
    return loaded
  return { loaded with
      memory :=
        { loaded.memory with bytes := slotOverlay config.background slots loaded.memory.bytes },
      imports := imports.flatten }

/-- Whether the imports of an image are as the executable writer lays them out: the `i`-th thunk
`stubSize * i` bytes into the code's segment, the first, and the `i`-th word `8 * i` bytes into
the one data segment, both inside their segments' bytes, with names that have no zero byte. -/
@[expose]
public def importsFit (image : Image) : Bool :=
  match image.segments, image.segments.filter (·.kind = .data) with
  | code :: _, [data] =>
    image.imports.zipIdx.all
        (fun (imp, index) =>
          imp.thunk = code.vaddr + stubSize * index && imp.slot = data.vaddr + 8 * index &&
            !imp.symbol.toUTF8.toList.contains 0) &&
      decide (stubSize * image.imports.length ≤ code.bytes.length) &&
      decide (8 * image.imports.length ≤ data.bytes.length)
  | _, _ => image.imports.isEmpty

/-- Whether an image fits the executable written for it: it is position independent code for
arm64, its first segment and only that one holds code and starts on a page, each segment's
numbers fit in 64 bits and its file bytes in its memory, none of zero-initialised data, the entry lies after the header, the
header and commands fit in the first page, the file is shorter than `2^32` bytes, and the imports
fit. -/
@[expose]
public def imageFits (image : Image) : Bool :=
  match image.segments with
  | [] => false
  | first :: rest =>
    image.positionIndependent && image.machine == .aarch64 && first.kind == .text &&
      rest.all (·.kind != .text) &&
      decide (first.vaddr % pageSize = 0) &&
      image.segments.all
        (fun segment =>
          decide (segment.vaddr + segment.memSize < 2 ^ 64) &&
            decide (segment.bytes.length ≤ segment.memSize) &&
            (segment.kind != .bss || segment.bytes.isEmpty)) &&
      decide (textBase image ≤ image.entry) &&
      decide (image.entry < 2 ^ 64) &&
      decide (headerSize + (executableCommands image).flatten.length ≤ pageSize) &&
      decide ((executableBytes image).length < 2 ^ 32) &&
      importsFit image

/-- The functions every executable imports from libSystem: `read`, `write`, `_exit` and `exit`,
which Mach-O spells with C's leading underscore. -/
@[expose]
public def libSystemImports : List Linker.DynImport :=
  ["_read", "_write", "__exit", "_exit"].map fun symbol => { library := libSystem, symbol }

/-- The options of a link for macOS: arm64, the imports of libSystem, 16 KiB pages, position
independent, from the first page above the 4 GiB of `__PAGEZERO` and the page of the header. -/
@[expose]
public def linkOptions (opts : Linker.LinkOptions) : Linker.LinkOptions :=
  { opts with
    machine := .aarch64, imports := libSystemImports, pageSize := pageSize,
    base := 0x100000000 + pageSize, positionIndependent := true }

end Millipede.MachO

namespace Millipede

/-- The object format of macOS on arm64: Mach-O files, Millipede's linker with the thunks of
libSystem's functions, which refuses an image that does not fit a Mach-O executable, and the
loader model of macOS. -/
@[expose]
public def ObjectFormat.macho : ObjectFormat where
  name := "Mach-O 64"
  writeObject := MachO.relocatableBytes
  readObject := MachO.readRelocatable
  normalize := MachO.normalize
  Faithful := MachO.WellFormed
  link objects opts := do
    let image ← Linker.linkImports objects (MachO.linkOptions opts)
    if !MachO.imageFits image then
      throw "link: the image does not fit the fields of a Mach-O executable"
    return image
  resolveInputs objects opts :=
    let opts' := MachO.linkOptions opts
    ((Linker.linkImportInputs objects opts').getD objects, opts')
  writeExecutable := MachO.executableBytes
  load := MachO.load

end Millipede

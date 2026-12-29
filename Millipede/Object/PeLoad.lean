module

public import Millipede.Object.CoffRead
public import Millipede.Object.Format
public import Millipede.Object.Pe

/-!
# The PE loader model

The loader model of Windows on x86-64 for a PE32+ executable. The executable is marked
`DYNAMIC_BASE` and has no base relocations, so Windows may map it at any base that is a multiple
of 64 KiB without patching it, and the model takes the base as the configuration's load bias.
The model maps each section at the base plus its address with the permissions of its
characteristics and the bytes the file holds for it, except the section that holds the import
directory, which only the loader reads. Execution starts at `AddressOfEntryPoint`, with the
stack the configuration's, which `Loader.checkStack` checks with the stack pointer 8 above a
multiple of 16, since Windows calls the entry. The stack must fit in the bytes the executable
commits.

The loader writes the address of each imported function into its word of the import address
table, so the model takes those words from the background. Windows knows nothing of thunks: the
program calls each function through a thunk of its own code, which jumps through the function's
word. The model takes the thunk of the import whose word is `n` bytes into the import address
table to be the code `n` bytes into the first section, `BaseOfCode`, as Millipede's linker places
them, which makes that placement part of the trusted model. The model covers systems whose three
standard streams have distinct handles, which `LoadConfig.stdHandles` gives and the state carries.

`PeLoadProofs` proves, as `load_executableBytes`, that loading the file `executableBytes` gives
for an image gives the state `Loader.Loaded.ofImage`. `ObjectFormat.pe` joins the COFF writer and
reader, Millipede's linker with the thunks of kernel32's functions and the runtime's objects, the
PE writer and this loader into the object format of Windows.
-/

namespace Millipede.Pe

open Millipede.Obj Millipede.Bytes Millipede.Coff Millipede.Loader

/-- The mapping of a section at a base: its address plus the base over its size in memory,
writable and executable as its characteristics say, with the bytes the file holds for it. -/
@[expose]
public def sectionMapping (file : List UInt8) (base : Nat) (header : SectionHeader) : Mapping :=
  {
    region :=
      { base := base + header.virtualAddress, size := header.virtualSize,
        writable := header.flags / 2 ^ 31 % 2 = 1 },
    executable := header.flags / 2 ^ 29 % 2 = 1,
    bytes := (file.drop header.rawPointer).take (min header.virtualSize header.rawSize) }

/-- Why Windows would not map a section as the model does, or nothing: its address must be on a
page, its bytes must lie in the file and it must lie below `2^47` at the base. -/
@[expose]
public def sectionProblem (file : List UInt8) (base : Nat) (header : SectionHeader) :
    Option String :=
  if header.virtualAddress % pageSize ≠ 0 then some "a section does not start on a page"
  else
    if file.length < header.rawPointer + min header.virtualSize header.rawSize then
      some "a section runs past the file"
    else
      if 2 ^ 47 < base + header.virtualAddress + header.virtualSize then
        some "a section lies above 2^47"
      else none

/-- The shapes of an import descriptor, whose key is its name, and of an entry of a lookup
table. -/
@[expose]
public def descriptorShape : RecordShape :=
  { size := 20, key := 12, width := 4 }

@[inherit_doc descriptorShape, expose]
public def lookupShape : RecordShape :=
  { size := 8, key := 0, width := 8 }

/-- What reading the imports looks at: the bytes of the import section, its address, and the
addresses of the code and of the import address table. This is data. -/
public structure ImportView where
  /-- the import section's bytes in the file, from its start to the file's end -/
  bytes : List UInt8
  /-- the import section's address relative to the image's -/
  base : Nat
  /-- `BaseOfCode`, where the thunks start -/
  codeBase : Nat
  /-- the address of the import address table -/
  iat : Nat

/-- The imports of the descriptor at `offset` of the import section: one per entry of its lookup
table, named by its hint/name entry, with its word the entry's place in the descriptor's import
address table and its thunk as far into the code as the word is into the import address table.
An import by ordinal is refused. -/
@[expose]
public def ImportView.descriptor (view : ImportView) (offset : Nat) :
    Except String (List ImageImport) := do
  let lookup : Nat := readLe view.bytes offset 4 - view.base
  let library : String ← readName view.bytes (readLe view.bytes (offset + 12) 4 - view.base)
  let table : Nat := readLe view.bytes (offset + 16) 4
  (List.range (countRecords lookupShape view.bytes view.bytes.length lookup)).mapM fun j => do
      let hint : Nat := readLe view.bytes (lookup + 8 * j) 8
      if 2 ^ 63 ≤ hint then
        throw "an import by ordinal"
      let symbol : String ← readName view.bytes (hint + 2 - view.base)
      let slot : Nat := table + 8 * j
      pure { library, symbol, thunk := view.codeBase + (slot - view.iat), slot }

/-- The imports of every descriptor of the import section, from its start. -/
@[expose]
public def ImportView.imports (view : ImportView) : Except String (List ImageImport) := do
  let count : Nat := countRecords descriptorShape view.bytes view.bytes.length 0
  let each : List (List ImageImport) ← (List.range count).mapM fun i => view.descriptor (20 * i)
  pure each.flatten

/-- Load an executable, or refuse it when Windows would not run it as the model describes: it
must be a PE32+ executable image for x86-64 marked `DYNAMIC_BASE`, its sections must pass
`sectionProblem` and not overlap each other or the stack, its import directory must start a
section, the base must be a multiple of 64 KiB, the stack must pass `checkStack 8` and fit in the
stack the executable commits, and the standard streams' handles must be three distinct ones. -/
@[expose]
public def load (config : LoadConfig) (file : List UInt8) : Except String Loaded := do
  if readLe file 0 2 ≠ 0x5A4D then
    throw "not an MZ file"
  let pe : Nat := readLe file 0x3C 4
  if readLe file pe 4 ≠ 0x4550 then
    throw "no PE signature"
  if readLe file (pe + 4) 2 ≠ machineAmd64 then
    throw "not an x86-64 image"
  if readLe file (pe + 22) 2 / 2 % 2 = 0 then
    throw "not an executable image"
  let optional : Nat := pe + 24
  if readLe file optional 2 ≠ 0x20B then
    throw "not a PE32+ image"
  if readLe file (optional + 70) 2 / 0x40 % 2 = 0 then
    throw "not a relocatable image"
  if readLe file (optional + 80) 8 < config.stackSize then
    throw "the stack is larger than the image commits"
  let base : Nat := config.loadBias
  if base % 0x10000 ≠ 0 then
    throw "the base is not a multiple of 64 KiB"
  if config.stdHandles.length ≠ 3 ∨ !config.stdHandles.Nodup then
    throw "the standard streams do not have three distinct handles"
  let headers : List SectionHeader :=
    (List.range (readLe file (pe + 6) 2)).map fun k =>
      readSectionHeader file (optional + readLe file (pe + 20) 2 + sectionHeaderSize * k)
  let importDir : Nat := readLe file (optional + 120) 4
  let mapped : List SectionHeader := headers.filter (·.virtualAddress ≠ importDir)
  if let some problem := (mapped.filterMap (sectionProblem file base)).head? then
    throw problem
  checkStack 8 config
  let loaded : Loaded :=
    Loaded.ofSegments config (mapped.map (sectionMapping file base))
      (base + readLe file (optional + 16) 4)
  if !disjointRegions (loaded.mappings.map Mapping.region) then
    throw "two mappings overlap"
  let some idata := headers.find? (·.virtualAddress = importDir) | throw "no import section"
  let imports : List ImageImport ←
    ImportView.imports
        { bytes := file.drop idata.rawPointer, base := idata.virtualAddress,
          codeBase := readLe file (optional + 20) 4, iat := readLe file (optional + 208) 4 }
  return { loaded with
      memory := { loaded.memory with bytes := slotBytes config base imports loaded.memory.bytes },
      imports := imports.map fun imp => { symbol := imp.symbol, entry := base + imp.thunk } }

/-- Whether the imports of an image are as the executable writer lays them out: at least one,
the `i`-th thunk `thunkSize * i` bytes into the code's segment, the first, and the `i`-th word
`8 * i` bytes into the first segment of data, both inside their segments' bytes, with names that
have no zero byte. -/
@[expose]
public def importsFit (image : Image) : Bool :=
  match image.segments, image.segments.find? (·.kind = .data) with
  | code :: _, some data =>
    !image.imports.isEmpty &&
      image.imports.zipIdx.all
        (fun (imp, index) =>
          imp.thunk = code.vaddr + thunkSize * index && imp.slot = data.vaddr + 8 * index &&
            decide (imp.slot < 2 ^ 32) &&
            !imp.symbol.toUTF8.toList.contains 0 &&
            !imp.library.toUTF8.toList.contains 0) &&
      decide (thunkSize * image.imports.length ≤ code.bytes.length) &&
      decide (8 * image.imports.length ≤ data.bytes.length)
  | _, _ => false

/-- Whether an image fits the executable written for it: it is position independent code for
x86-64 whose first segment holds code, each segment starts on a page before the import section
and has as many file bytes as it occupies in memory, none for uninitialized data, the numbers of
the headers and of the section headers fit their fields, the image and the file fit in 32 bits,
the headers fit in the first page, and the imports fit. -/
@[expose]
public def imageFits (image : Image) : Bool :=
  match image.segments with
  | [] => false
  | first :: _ =>
    image.positionIndependent && image.machine == .x86_64 && first.kind == .text &&
      image.segments.all
        (fun segment =>
          decide (segment.vaddr % pageSize = 0) && decide (segment.vaddr < importRva image) &&
            (if segment.kind = .bss then segment.bytes.isEmpty
            else decide (segment.bytes.length = segment.memSize))) &&
      (header image).fits &&
      (sectionHeaders image).all sectionFits &&
      decide (importRva image + (importBytes image).length < 2 ^ 32) &&
      decide (sectionTable + sectionHeaderSize * (image.segments.length + 1) ≤ pageSize) &&
      decide ((executableBytes image).length < 2 ^ 32) &&
      importsFit image

/-- The functions every executable imports from kernel32: the standard streams' handles, reading
and writing a file, and ending the process. -/
@[expose]
public def kernel32Imports : List Linker.DynImport :=
  ["GetStdHandle", "ReadFile", "WriteFile", "ExitProcess"].map fun symbol =>
    { library := "KERNEL32.dll", symbol }

/-- The options of a link for Windows: x86-64, the imports of kernel32, the runtime's objects
`prelude`, 4 KiB pages, position independent, from the page after the headers. -/
@[expose]
public def linkOptions (prelude : List Object) (opts : Linker.LinkOptions) : Linker.LinkOptions :=
  { opts with
    machine := .x86_64, imports := kernel32Imports, prelude, pageSize := pageSize, base := pageSize,
    positionIndependent := true }

end Millipede.Pe

namespace Millipede

/-- The object format of Windows on x86-64 with the objects of the program's runtime, `prelude`:
COFF objects, Millipede's linker with the thunks of kernel32's functions and the runtime, which
refuses an image that does not fit a PE executable, the PE writer and the loader model of
Windows, which calls the entry and so leaves the stack pointer 8 above a multiple of 16. -/
@[expose]
public def ObjectFormat.pe (prelude : List Obj.Object) : ObjectFormat where
  name := "PE32+"
  writeObject := Coff.relocatableBytes
  readObject := Coff.readRelocatable
  normalize := Coff.normalize
  Faithful := Coff.WellFormed
  link objects opts := do
    let image ← Linker.linkImports objects (Pe.linkOptions prelude opts)
    if !Pe.imageFits image then
      throw "link: the image does not fit the fields of a PE executable"
    return image
  resolveInputs objects opts :=
    let opts' := Pe.linkOptions prelude opts
    ((Linker.linkImportInputs objects opts').getD objects, opts')
  writeExecutable := Pe.executableBytes
  load := Pe.load
  stackResidue := 8

end Millipede

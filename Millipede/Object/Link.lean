module

public import Millipede.Object.Image

/-!
# The linker

Millipede's linker joins the relocatable objects of a program into an image. It takes the
objects in order, and each import of an object must resolve to an export of an earlier object,
so a program is linked library first and entry last, which is the order in which the
compositional theorem discharges each import's assumption.

The linker lays out every section of one kind together, code first, then read-only data, data and
zero-initialised data, each kind starting on a fresh page so that it can be mapped with its own
permissions. It then gives every symbol its address and patches each relocation's field in its
section's bytes. The image is position independent by default, so only relative relocations are
accepted there, and the kernel may load it at any page-aligned address.

A C object compiled to an ELF relocatable file is read by `Elf.readRelocatable` and links like
any other object. Static and shared C libraries are not linked: a C function that no object
defines is given with its address, `LinkOptions.cSymbols`, where the system places it, and an
import of it resolves to that address, which no object may define.

The proofs that the image holds each section's patched bytes at the section's address and that
each relocation's symbol resolves to the export of its name are `link_section` and
`resolve_find` in `Millipede.Object.LinkProofs`.
-/

namespace Millipede.Linker

open Millipede.Obj Millipede.Bytes

/-- A function an executable imports from a shared library of the system. This is data. -/
public structure DynImport where
  /-- the library, as the system's loader finds it -/
  library : String
  /-- the function's symbol, which the program calls -/
  symbol : String
  deriving DecidableEq, Repr, Inhabited

/-- What the linker is asked to produce. This is data. -/
public structure LinkOptions where
  /-- the name of the symbol where execution starts -/
  entry : String
  /-- the C functions the program calls that no object defines, each with the address the system
  gives it in the image's addresses, which a load bias moves as it moves the image -/
  cSymbols : List (String × Nat) := []
  /-- whether the image may be loaded at any page-aligned address -/
  positionIndependent : Bool := true
  /-- the address of the first segment -/
  base : Nat := 0x400000
  /-- the machine every object must be for, which the image is for -/
  machine : Machine := .x86_64
  /-- the size of the pages each kind of section starts on, so that it is mapped with its own
  permissions -/
  pageSize : Nat := 4096
  /-- the functions the executable imports from the system's shared libraries, which
  `linkImports` links through thunks -/
  imports : List DynImport := []
  /-- objects of the system's runtime, which `linkImports` links after the thunks and before the
  program's objects -/
  prelude : List Object := []

/-! ## Checking objects -/

/-- The width in bytes of the field a relocation patches. -/
@[expose]
public def fieldWidth : RelocKind → Nat
  | .pc32 => 4
  | .abs32 => 4
  | .abs64 => 8
  | .call26 => 4
  | .jal => 4

/-- Why a symbol of an object cannot be placed, or nothing when it is an import or lies inside
the section it names. -/
@[expose]
public def symbolProblem (obj : Object) (sym : Symbol) : Option String :=
  match sym.def? with
  | none => none
  | some place =>
    match obj.sections[place.1]? with
    | none => some s!"symbol {sym.name} names section {place.1}, which is missing"
    | some sec =>
      if sec.bytes.length < place.2 then
        some s!"symbol {sym.name} lies past the end of section {sec.name}"
      else none

/-- Why a relocation of an object cannot be applied, or nothing when its symbol exists and its
field lies inside a section with bytes in the file. -/
@[expose]
public def relocProblem (obj : Object) (reloc : Reloc) : Option String :=
  if obj.symbols.length ≤ reloc.symbol then
    some s!"a relocation names symbol {reloc.symbol}, which is missing"
  else
    match obj.sections[reloc.sectionIdx]? with
    | none => some s!"a relocation patches section {reloc.sectionIdx}, which is missing"
    | some sec =>
      if sec.kind = .bss then some s!"a relocation patches the zero-initialised section {sec.name}"
      else
        if sec.bytes.length < reloc.offset + fieldWidth reloc.kind then
          some s!"a relocation at offset {reloc.offset} runs past the end of {sec.name}"
        else none

/-- Check that every index in an object names something in it, and that every relocation's
field lies inside a section with bytes in the file. -/
@[expose]
public def checkObject (objName : String) (obj : Object) : Except String Unit :=
  match obj.symbols.filterMap (symbolProblem obj) ++ obj.relocs.filterMap (relocProblem obj) with
  | [] => pure ()
  | problem :: _ => throw s!"{objName}: {problem}"

/-- Check every object of a list, the first of which is at position `position`. -/
@[expose]
public def checkObjects : Nat → List Object → Except String Unit
  | _, [] => pure ()
  | position, obj :: rest => do
    checkObject s!"object {position}" obj
    checkObjects (position + 1) rest

/-! ## Layout -/

/-- A section of one of the linked objects. This is data. -/
public structure SectionRef where
  /-- the position of the object in the linked list -/
  object : Nat
  /-- the index of the section in its object -/
  index : Nat
  /-- the section -/
  sec : Section

/-- Every section of the linked objects, object by object. -/
@[expose]
public def sectionRefs (objects : List Object) : List SectionRef :=
  objects.zipIdx.flatMap fun (entry : Object × Nat) =>
    entry.1.sections.zipIdx.map fun (sec : Section × Nat) =>
      { object := entry.2, index := sec.2, sec := sec.1 }

/-- A section placed at an address. This is data. -/
public structure Placed where
  /-- the section -/
  ref : SectionRef
  /-- the address of its first byte -/
  addr : Nat

/-- Place sections one after another from `pos`, each at its alignment. -/
@[expose]
public def placeRun (pos : Nat) : List SectionRef → List Placed
  | [] => []
  | ref :: rest =>
    let addr : Nat := alignUp pos ref.sec.align
    { ref := ref, addr := addr } :: placeRun (addr + ref.sec.bytes.length) rest

/-- The end of the last placed section, or `pos` when there is none. -/
@[expose]
public def runEnd (pos : Nat) : List Placed → Nat
  | [] => pos
  | placed :: rest => runEnd (placed.addr + placed.ref.sec.bytes.length) rest

/-- The sections of one kind, placed from a page boundary. This is data. -/
public structure KindRun where
  /-- the kind of every section in the run -/
  kind : SectionKind
  /-- the page-aligned address where the run starts -/
  start : Nat
  /-- the sections with their addresses -/
  placed : List Placed
  /-- the address just past the last section -/
  stop : Nat

/-- The order of the kinds in an image. -/
@[expose]
public def kindOrder : List SectionKind :=
  [.text, .rodata, .data, .bss]

/-- Lay out the sections kind by kind from `pos`, each kind from a fresh page of `page` bytes. -/
@[expose]
public def layoutRuns (refs : List SectionRef) (page pos : Nat) : List SectionKind → List KindRun
  | [] => []
  | kind :: rest =>
    let start : Nat := alignUp pos page
    let placed : List Placed := placeRun start (refs.filter fun ref => ref.sec.kind = kind)
    let stop : Nat := runEnd start placed
    { kind := kind, start := start, placed := placed, stop := stop } ::
      layoutRuns refs page stop rest

/-- The layout of the sections of `objects` that `link` makes with `opts`: kind by kind from the
base address. -/
@[expose]
public def imageLayout (objects : List Object) (opts : LinkOptions) : List KindRun :=
  layoutRuns (sectionRefs objects) opts.pageSize opts.base kindOrder

/-- The address given to a section of an object. -/
@[expose]
public def sectionAddress (runs : List KindRun) (object index : Nat) : Option Nat :=
  ((runs.flatMap KindRun.placed).find? fun placed =>
        placed.ref.object = object && placed.ref.index = index).map
    Placed.addr

/-! ## Symbols -/

/-- A global symbol defined by a linked object, with its address. This is data. -/
public structure Export where
  /-- the symbol's name -/
  name : String
  /-- the symbol's address -/
  addr : Nat

/-- The C functions the options give, as exports at their addresses, which the resolution starts
from, so that an import of one resolves to its address and no object may define it. -/
@[expose]
public def LinkOptions.cExports (opts : LinkOptions) : List Export :=
  opts.cSymbols.map fun (name, addr) => { name, addr }

/-- What the resolution of the symbols of one object sees: the layout, the object's position and
the exports before it, the C functions' and the earlier objects'. This is data. -/
public structure SymbolScope where
  /-- the layout of every section -/
  runs : List KindRun
  /-- the position of the object whose symbols are resolved -/
  object : Nat
  /-- the exports before it -/
  exports : List Export

/-- The address of a symbol of the object at position `scope.object`: its section's address plus
its offset when it is defined there, and otherwise the address of the export before it with its
name, a C function's or an earlier object's. -/
@[expose]
public def symbolAddress (scope : SymbolScope) (sym : Symbol) : Except String Nat :=
  match sym.def? with
  | some place =>
    match sectionAddress scope.runs scope.object place.1 with
    | some addr => pure (addr + place.2)
    | none => throw s!"symbol {sym.name} names section {place.1}, which is missing"
  | none =>
    match scope.exports.find? fun ex => ex.name = sym.name with
    | some ex => pure ex.addr
    | none => throw s!"{sym.name} is not defined by an earlier object or given as a C function"

/-- The exports of an object, given the addresses of its symbols. -/
@[expose]
public def exportsOf (obj : Object) (addrs : List Nat) : List Export :=
  ((obj.symbols.zip addrs).filter fun (entry : Symbol × Nat) =>
        entry.1.global && entry.1.def?.isSome).map
    fun (entry : Symbol × Nat) => { name := entry.1.name, addr := entry.2 }

/-- Give every symbol of every object its address, in order, so that an import sees only the
exports of earlier objects. The result holds the addresses of each object's symbols and the
exports of all objects. This is data. -/
public structure Resolution where
  /-- the addresses of each object's symbols, in the objects' order -/
  addrs : List (List Nat)
  /-- the exports of every object -/
  exports : List Export

/-- Resolve the symbols of `objects`, the first of which is at position `object`, given the
exports of the objects before them. -/
@[expose]
public def resolve (runs : List KindRun) :
    Nat → List Export → List Object → Except String Resolution
  | _, exports, [] => pure { addrs := [], exports := exports }
  | object, exports, obj :: rest => do
    let scope : SymbolScope := { runs, object, exports }
    let addrs : List Nat ← obj.symbols.mapM (symbolAddress scope)
    let mine : List Export := exportsOf obj addrs
    for ex in mine do
      if
          exports.any (fun earlier => earlier.name = ex.name) ||
            (mine.filter fun other => other.name = ex.name).length > 1 then
        throw s!"{ex.name} is defined by more than one object"
    let later : Resolution ← resolve runs (object + 1) (exports ++ mine) rest
    pure { later with addrs := addrs :: later.addrs }

/-! ## Relocations -/

/-- What a relocation's field is computed from: the relocation's kind and addend, the address of
its symbol and the address of the field. This is data. -/
public structure FieldRequest where
  /-- the kind of the relocation -/
  kind : RelocKind
  /-- the address of the relocation's symbol -/
  target : Nat
  /-- the address of the field -/
  place : Nat
  /-- the relocation's addend -/
  addend : Int

/-- The request of relocation `reloc` whose symbol is at `target` and whose field is at `place`. -/
@[expose]
public def fieldRequest (reloc : Reloc) (target place : Nat) : FieldRequest :=
  { kind := reloc.kind, target, place, addend := reloc.addend }

/-- The opcode of the AArch64 instruction `bl`, whose low 26 bits a `call26` field fills. -/
@[expose]
public def call26Opcode : Nat :=
  0x94000000

/-- The opcode of the RISC-V instruction `jal ra`, its low 12 bits, which a `jal` field holds
under its immediate. -/
@[expose]
public def jalRaOpcode : Nat :=
  0x0EF

/-- The J-type immediate of the RISC-V `jal` for an even offset held in 21 bits as `imm`, placed
in the upper 20 bits of the word: bit 20 of the offset at bit 31, bits 10 to 1 at bits 30 to 21,
bit 11 at bit 20 and bits 19 to 12 at bits 19 to 12. -/
@[expose]
public def jalImmBits (imm : Nat) : Nat :=
  imm / 2 ^ 20 % 2 * 2 ^ 31 + imm / 2 % 2 ^ 10 * 2 ^ 21 + imm / 2 ^ 11 % 2 * 2 ^ 20 +
    imm / 2 ^ 12 % 2 ^ 8 * 2 ^ 12

/-- The bytes written into a relocation's field for `request`. A relative field holds
`target + addend - place` as a signed 32-bit number, and an absolute field holds
`target + addend`, which a position independent image cannot hold because its load address is
not known. A `call26` field is the instruction `bl` whose word offset is
`(target + addend - place) / 4`, which must be exact and fit 26 bits. A `jal` field is the
instruction `jal ra` whose offset is `target + addend - place`, which must be even and fit 21
bits. -/
@[expose]
public def relocField (request : FieldRequest) (positionIndependent : Bool) :
    Except String (List UInt8) :=
  match request.kind with
  | .pc32 =>
    let value : Int := request.target + request.addend - request.place
    if -2 ^ 31 ≤ value ∧ value < 2 ^ 31 then pure (le 4 (value % 2 ^ 32).toNat)
    else throw s!"a relative relocation at {request.place} cannot reach {request.target}"
  | .abs32 =>
    if positionIndependent then
      throw
        s!"an absolute relocation at {request.place} needs a load-time fix-up, which a \
        position independent executable without a dynamic loader cannot have"
    else
      let value : Int := request.target + request.addend
      if 0 ≤ value ∧ value < 2 ^ 32 then pure (le 4 value.toNat)
      else throw s!"an absolute relocation at {request.place} gives an address out of range"
  | .abs64 =>
    if positionIndependent then
      throw
        s!"an absolute relocation at {request.place} needs a load-time fix-up, which a \
        position independent executable without a dynamic loader cannot have"
    else
      let value : Int := request.target + request.addend
      if 0 ≤ value ∧ value < 2 ^ 64 then pure (le 8 value.toNat)
      else throw s!"an absolute relocation at {request.place} gives an address out of range"
  | .call26 =>
    let value : Int := request.target + request.addend - request.place
    if value % 4 = 0 ∧ -2 ^ 27 ≤ value ∧ value < 2 ^ 27 then
      pure (le 4 (call26Opcode + (value / 4 % 2 ^ 26).toNat))
    else throw s!"a call at {request.place} cannot reach {request.target}"
  | .jal =>
    let value : Int := request.target + request.addend - request.place
    if value % 2 = 0 ∧ -2 ^ 20 ≤ value ∧ value < 2 ^ 20 then
      pure (le 4 (jalRaOpcode + jalImmBits (value % 2 ^ 21).toNat))
    else throw s!"a call at {request.place} cannot reach {request.target}"

/-- Replace the bytes from `offset` by `field`. -/
@[expose]
public def patch (bytes : List UInt8) (offset : Nat) (field : List UInt8) : List UInt8 :=
  bytes.take offset ++ field ++ bytes.drop (offset + field.length)

/-- A relocation's field ready to be written: its offset in the section and its bytes. This is
data. -/
public structure Fix where
  /-- the offset of the field in its section -/
  offset : Nat
  /-- the bytes of the field -/
  field : List UInt8

/-- Apply fixes in order. -/
@[expose]
public def patchAll (bytes : List UInt8) : List Fix → List UInt8
  | [] => bytes
  | fix :: rest => patchAll (patch bytes fix.offset fix.field) rest

/-- Whether two fixes write disjoint ranges. -/
@[expose]
public def Fix.disjoint (fix other : Fix) : Bool :=
  fix.offset + fix.field.length ≤ other.offset || other.offset + other.field.length ≤ fix.offset

/-- Whether the fixes of a list write pairwise disjoint ranges. -/
@[expose]
public def pairwiseDisjoint : List Fix → Bool
  | [] => true
  | fix :: rest => rest.all fix.disjoint && pairwiseDisjoint rest

/-- One placed section to patch: the link's options, the section's object, the addresses of that
object's symbols and the placed section. This is data. -/
public structure SectionPatch where
  /-- what the linker is asked to produce -/
  opts : LinkOptions
  /-- the object the section belongs to -/
  obj : Object
  /-- the addresses of the object's symbols -/
  symbolAddrs : List Nat
  /-- the section with its address -/
  placed : Placed

/-- The request of relocation `reloc` of the section: its symbol's address and its field's. -/
@[expose]
public def SectionPatch.request (job : SectionPatch) (reloc : Reloc) : FieldRequest :=
  fieldRequest reloc (job.symbolAddrs.getD reloc.symbol 0) (job.placed.addr + reloc.offset)

/-- The fix of one relocation of a placed section. -/
@[expose]
public def relocFix (job : SectionPatch) (reloc : Reloc) : Except String Fix := do
  let field : List UInt8 ← relocField (job.request reloc) job.opts.positionIndependent
  pure { offset := reloc.offset, field := field }

/-- The fixes of one placed section: one for each relocation of its object that patches it. -/
@[expose]
public def sectionFixes (job : SectionPatch) : Except String (List Fix) :=
  (job.obj.relocs.filter fun reloc => reloc.sectionIdx = job.placed.ref.index).mapM (relocFix job)

/-- What patching every section of one link reads: the options, the objects in order and the
resolution of their symbols. This is data, fixed for one link. -/
public structure PatchContext where
  /-- what the linker is asked to produce -/
  opts : LinkOptions
  /-- the linked objects, in order -/
  objects : List Object
  /-- the addresses of every object's symbols -/
  resolution : Resolution

/-- The patch of the placed section `placed` in this link. -/
@[expose]
public def PatchContext.sectionPatch (ctx : PatchContext) (placed : Placed) : SectionPatch :=
  { opts := ctx.opts, obj := ctx.objects.getD placed.ref.object default,
    symbolAddrs := ctx.resolution.addrs.getD placed.ref.object [], placed }

/-- The bytes of a placed section after its relocations are applied. -/
@[expose]
public def linkedSection (ctx : PatchContext) (placed : Placed) : Except String (List UInt8) := do
  let fixes : List Fix ← sectionFixes (ctx.sectionPatch placed)
  if !pairwiseDisjoint fixes then
    throw s!"two relocations of section {placed.ref.sec.name} overlap"
  pure (patchAll placed.ref.sec.bytes fixes)

/-- The bytes of a run of placed sections from `pos`, with zero padding before each. -/
@[expose]
public def runBytes (pos : Nat) : List (Placed × List UInt8) → List UInt8
  | [] => []
  | entry :: rest =>
    zeros (entry.1.addr - pos) ++ entry.2 ++ runBytes (entry.1.addr + entry.2.length) rest

/-- The segment of a run of sections, or nothing when the run is empty. -/
@[expose]
public def runSegment (ctx : PatchContext) (run : KindRun) : Except String (Option Segment) := do
  if run.placed.isEmpty then
    return none
  if run.kind = .bss then
    return some
        { kind := run.kind, vaddr := run.start, bytes := [], memSize := run.stop - run.start }
  let contents : List (Placed × List UInt8) ←
    run.placed.mapM fun placed => do
        pure (placed, ← linkedSection ctx placed)
  return some
      { kind := run.kind, vaddr := run.start, bytes := runBytes run.start contents,
        memSize := run.stop - run.start }

/-- Link objects in order into an image that starts at the symbol `opts.entry`, or refuse with a
message naming what cannot be linked. -/
@[expose]
public def link (objects : List Object) (opts : LinkOptions) : Except String Image := do
  checkObjects 0 objects
  let runs : List KindRun := imageLayout objects opts
  let resolution : Resolution ← resolve runs 0 opts.cExports objects
  let ctx : PatchContext := { opts, objects, resolution }
  let segments : List (Option Segment) ← runs.mapM (runSegment ctx)
  match resolution.exports.find? fun ex => ex.name = opts.entry with
  | none =>
    throw s!"the entry symbol {opts.entry} is not defined"
  | some ex =>
    if objects.any (·.machine ≠ opts.machine) then
      throw "an object is not for the machine the program is linked for"
    pure
        { segments := segments.filterMap id, entry := ex.addr,
          positionIndependent := opts.positionIndependent, machine := opts.machine }

/-! ## Imports from shared libraries -/

/-- The code of a thunk on a machine, which jumps to the address held in a word, with the offset
and addend of the relative relocation that reaches the word. This is data. -/
public structure Thunk where
  /-- the thunk's bytes, with zero where the relocation's field is -/
  bytes : List UInt8
  /-- the offset of the field of a `pc32` relocation against the word -/
  field : Nat
  /-- the relocation's addend -/
  addend : Int

/-- The thunk of a machine: on x86-64 `jmp [rip + disp32]`, and on AArch64 `adr x16`, `ldrsw x17`,
`add x16, x16, x17`, `ldr x16, [x16]` and `br x16` with the word's offset from the thunk's last
four bytes there. RISC-V has none, since no RISC-V system needs imports. -/
@[expose]
public def thunkOf : Machine → Option Thunk
  | .x86_64 => some { bytes := [0xFF, 0x25, 0, 0, 0, 0, 0xCC, 0xCC], field := 2, addend := -4 }
  | .aarch64 =>
    some
      {
        bytes :=
          le 4 0x100000B0 ++ le 4 0xB9800211 ++ le 4 0x8B110210 ++ le 4 0xF9400210 ++
            le 4 0xD61F0200 ++
            le 4 0,
        field := 20, addend := 0 }
  | .riscv64 | .riscv32 => none

/-- The local symbol of the word of the `index`-th import. -/
@[expose]
public def slotName (index : Nat) : String :=
  "slot." ++ toString index

/-- The object of the thunks of `imports`: a `.text` section with one thunk per import, defining
the import's symbol, and a `.data` section with one word per import, which the thunk reads. -/
@[expose]
public def importObject (machine : Machine) (thunk : Thunk) (imports : List DynImport) : Object :=
  let count : Nat := imports.length
  {
    sections :=
      [{ name := ".text", kind := .text, align := 8,
         bytes := (List.replicate count thunk.bytes).flatten },
        { name := ".data", kind := .data, align := 8, bytes := zeros (8 * count) }],
    symbols :=
      imports.zipIdx.map
          (fun (imp, i) =>
            { name := imp.symbol, def? := some (0, i * thunk.bytes.length), global := true,
              size := thunk.bytes.length }) ++
        (List.range count).map fun i =>
          { name := slotName i, def? := some (1, 8 * i), global := false },
    relocs :=
      (List.range count).map fun i =>
        { sectionIdx := 0, offset := i * thunk.bytes.length + thunk.field, symbol := count + i,
          kind := .pc32, addend := thunk.addend },
    machine }

/-- The input objects linked by `linkImports` when `opts.machine` supports imports, in the exact
order `linkImports` passes to `link`. -/
@[expose]
public def linkImportInputs (objects : List Object) (opts : LinkOptions) : Option (List Object) :=
  if opts.imports.isEmpty then some (opts.prelude ++ objects)
  else
    (thunkOf opts.machine).map fun thunk =>
      importObject opts.machine thunk opts.imports :: opts.prelude ++ objects

/-- Link objects in order into an image that imports `opts.imports` from shared libraries: the
object of the thunks first, then the runtime's objects `opts.prelude`, then `objects`, so that a
call of an imported function reaches its thunk. Without imports this is `link`. -/
@[expose]
public def linkImports (objects : List Object) (opts : LinkOptions) : Except String Image := do
  if opts.imports.isEmpty then
    return ← link (opts.prelude ++ objects) opts
  let some thunk := thunkOf opts.machine | throw "link: the machine cannot import functions"
  let thunks : Object := importObject opts.machine thunk opts.imports
  let all : List Object := thunks :: opts.prelude ++ objects
  let image ← link all opts
  let runs : List KindRun := imageLayout all opts
  let some code := sectionAddress runs 0 0 | throw "link: the thunks are not placed"
  let some slots := sectionAddress runs 0 1 | throw "link: the slots are not placed"
  return { image with
      imports :=
        opts.imports.zipIdx.map fun (imp, i) =>
          { library := imp.library, symbol := imp.symbol, thunk := code + i * thunk.bytes.length,
            slot := slots + 8 * i } }

end Millipede.Linker

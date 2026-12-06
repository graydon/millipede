module

public import Millipede.Object
public import Millipede.Tests.ObjectSamples
meta import Millipede.Object
meta import Millipede.Core.Memory
meta import Millipede.Tests.ObjectSamples

/-!
# Tests of the linker and the loader model

The sample program of `Millipede.Tests.ObjectSamples` is linked and loaded, and the tests check
the addresses the linker gives, the fields it patches, its refusals, and that loading the
written executable gives the state `Loader.Loaded.ofImage` describes, as
`Loader.load_executableBytes` proves for every image that fits. Seeding the bug of an addend off
by one in `Linker.relocField` fails the guards on the patched fields, and seeding a wrong offset
in `Elf.loadHeaderBytes` fails the guard on the loaded mappings. Reading back the written sample
objects gives them in the writer's form, as `Reader.readRelocatable_relocatableBytes` proves for
every well-formed object, and seeding a symbol index off by one in `Reader.readReloc` fails those
guards.
-/

namespace Millipede.Tests.Object

open Millipede Millipede.Obj Millipede.Tests.ObjectSamples

/-- The image of the sample program. -/
def image : Except String Image :=
  Linker.link [answer, start] { entry := "_start" }

/-- The bytes of the image's segment at `addr`, from `addr`. -/
def segmentBytesAt (addr count : Nat) : Option (List UInt8) := do
  let image ← image.toOption
  let segment ← image.segments.find? fun segment => segment.vaddr = addr
  pure (segment.bytes.take count)

-- `exit_answer` is at the start of the code and `_start` after it at the next 16-byte boundary.
#guard image.toOption.map Image.entry = some 0x400020

-- The segments are code, read-only data, data and zero-initialised data, each on its own page.
#guard image.toOption.map (fun image => image.segments.map fun segment =>
    (segment.vaddr, segment.bytes.length, segment.memSize)) =
  some [(0x400000, 0x27, 0x27), (0x401000, 1, 1), (0x402000, 8, 8), (0x403000, 0, 8)]

-- The call at 0x400020 reaches 0x400000: its field at 0x400021 holds 0x400000 - 0x400025.
#guard (segmentBytesAt 0x400000 0x27).map (fun bytes => (bytes.drop 0x20).take 5) =
  some [0xe8, 0xdb, 0xff, 0xff, 0xff]

-- `movzx edi, byte [rip + answer]` ends at 0x400007 and reads 0x401000.
#guard (segmentBytesAt 0x400000 7) = some [0x0f, 0xb6, 0x3d, 0xf9, 0x0f, 0x00, 0x00]

-- `add rdi, [rip + bump]` ends at 0x40000e and reads 0x402000.
#guard (segmentBytesAt 0x400000 14).map (List.drop 7) =
  some [0x48, 0x03, 0x3d, 0xf2, 0x1f, 0x00, 0x00]

-- An import resolves only to an export of an earlier object.
#guard (Linker.link [start, answer] { entry := "_start" }).toOption.isNone

-- An import that names a declared C function is refused, since C libraries are not linked.
#guard match Linker.link [start] { entry := "_start", externs := ["exit_answer"] } with
  | .error message => message.endsWith "linking C libraries is not supported yet"
  | .ok _ => false

-- A symbol defined twice is refused.
#guard (Linker.link [exit42, exit42] { entry := "_start" }).toOption.isNone

-- An absolute relocation is refused in a position independent image and patched in a fixed one.
def absolute : Object :=
  { answer with relocs := [{ sectionIdx := 2, offset := 0, symbol := 0, kind := .abs64,
                              addend := 3 }] }

#guard (Linker.link [absolute, start] { entry := "_start" }).toOption.isNone

#guard ((Linker.link [absolute, start] { entry := "_start", positionIndependent := false
    }).toOption.bind fun image => (image.segments.find? fun segment => segment.vaddr = 0x402000)
    |>.map Segment.bytes) = some [0x03, 0x10, 0x40, 0, 0, 0, 0, 0]

/-- The start configuration of the tests: a bias of 0x10000000 and a stack of 64 KiB below
0x7fff0000 over a background of `0xcc` bytes. -/
def config : Loader.LoadConfig :=
  { loadBias := 0x10000000, stackTop := 0x7fff0000, stackSize := 0x10000,
    background := fun _ => 0xcc }

/-- The sample program as loaded. -/
def loaded : Except String Loader.Loaded := do
  Loader.load .x86_64 config (Elf.executableBytes (← image))

-- The sample image fits the file's fields, and loading it gives the mappings, entry and stack
-- pointer of `Loader.Loaded.ofImage`, which `Loader.load_executableBytes` proves in general.
#guard match image, loaded with
  | .ok image, .ok loaded =>
    image.entry < 2 ^ 64 && image.segments.length + 1 < 2 ^ 16 &&
    image.segments.all (fun segment => segment.vaddr < 2 ^ 64 && segment.memSize < 2 ^ 64 &&
      segment.bytes.length < 2 ^ 47) &&
    loaded.mappings == (Loader.Loaded.ofImage config image).mappings &&
    loaded.entry == (Loader.Loaded.ofImage config image).entry &&
    loaded.stackPointer == (Loader.Loaded.ofImage config image).stackPointer
  | _, _ => false

-- Only the code is executable, and the stack sits below its top.
#guard loaded.toOption.map (fun loaded => (loaded.executableRegions, loaded.stackPointer)) =
  some ([{ base := 0x10400000, size := 0x27, writable := false }], 0x7fff0000)

-- Memory holds the call at the loaded entry, zero in `bss`, and the background elsewhere.
#guard loaded.toOption.map (fun loaded =>
    (loaded.memory.readBytes loaded.entry 2, loaded.memory.readNat 0x10403000 8,
     loaded.memory.bytes 0x7ffeff00, loaded.memory.readable 0x10403008 1,
     loaded.memory.writable 0x10400000 1, loaded.memory.writable 0x7fffffff 1)) =
  some ([0xe8, 0xdb], 0, 0xcc, false, false, false)

-- The sample objects meet the bounds of `Reader.WellFormed` that are not about indices, and
-- reading the written objects gives them back in the form the writer stores them.
#guard [exit42, start, answer, absolute].all fun obj =>
  (Elf.relocatableBytes obj).length < 2 ^ 32 && 2 * obj.sections.length + 5 < 2 ^ 16 &&
    obj.sections.all fun sec => sec.kind != .bss || sec.bytes.all (· == 0)

#guard [exit42, start, answer, absolute].all fun obj =>
  (Reader.readRelocatable (Elf.relocatableBytes obj)).toOption == some (Reader.normalize obj)

-- The form differs from the object only by the order of the symbols in `answer`, where the
-- global `exit_answer` moves after the locals.
#guard [exit42, start].all fun obj => Reader.normalize obj == obj
#guard (Reader.normalize answer).symbols.map Symbol.name =
  ["answer", "bump", "scratch", "exit_answer"]

-- A file that is not an ELF relocatable object is refused.
#guard (Reader.readRelocatable ((Elf.relocatableBytes exit42).set 16 2)).toOption.isNone

end Millipede.Tests.Object

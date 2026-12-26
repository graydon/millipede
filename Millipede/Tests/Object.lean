module

public import Millipede.Object
public import Millipede.Tests.ObjectSamples
meta import Millipede.Object
meta import Millipede.Core.Memory
meta import Millipede.Tests.ObjectSamples
public import Millipede.Target.X64.Toolchain
public import Millipede.Object.Link
meta import Millipede.Target.X64.Toolchain
meta import Millipede.Object.Link

/-!
# Tests of the linker and the loader model

The sample program of `Millipede.Tests.ObjectSamples` is linked and loaded, and the tests check
the addresses the linker gives, the fields it patches, its refusals, and that loading the
written executable gives the state `Loader.Loaded.ofImage` describes, as
`Elf.load_executableBytes` proves for every image that fits. Seeding the bug of an addend off
by one in `Linker.relocField` fails the guards on the patched fields, and seeding a wrong offset
in `Elf.loadHeaderBytes64` fails the guard on the loaded mappings. Reading back the written sample
objects gives them in the writer's form, as `Elf.readRelocatable_relocatableBytes` proves for
every well-formed object, and seeding a symbol index off by one in `Elf.readReloc64` fails those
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

-- An import of a C function given at an address resolves to it: the call at 0x400000 reaches
-- 0x500000, so its field holds 0x500000 - 0x400005.
#guard match Linker.link [start] { entry := "_start", cSymbols := [("exit_answer", 0x500000)] } with
  | .ok image => image.segments.head?.map (·.bytes.take 5) = some [0xe8, 0xfb, 0xff, 0x0f, 0x00]
  | .error _ => false

-- An object may not define a C function given at an address.
#guard (Linker.link [answer, start]
  { entry := "_start", cSymbols := [("exit_answer", 0x500000)] }).toOption.isNone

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
  Elf.load .x86_64 config (Elf.executableBytes (← image))

-- The sample image fits the file's fields, and loading it gives the mappings, entry and stack
-- pointer of `Loader.Loaded.ofImage`, which `Elf.load_executableBytes` proves in general.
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

-- The sample objects meet the bounds of `Elf.WellFormed` that are not about indices, and
-- reading the written objects gives them back in the form the writer stores them.
#guard [exit42, start, answer, absolute].all fun obj =>
  (Elf.relocatableBytes obj).length < 2 ^ 32 && 2 * obj.sections.length + 5 < 2 ^ 16 &&
    obj.sections.all fun sec => sec.kind != .bss || sec.bytes.all (· == 0)

#guard [exit42, start, answer, absolute].all fun obj =>
  (Elf.readRelocatable (Elf.relocatableBytes obj)).toOption == some (Elf.normalize obj)

-- The form differs from the object only by the order of the symbols in `answer`, where the
-- global `exit_answer` moves after the locals.
#guard [exit42, start].all fun obj => Elf.normalize obj == obj
#guard (Elf.normalize answer).symbols.map Symbol.name =
  ["answer", "bump", "scratch", "exit_answer"]

-- A file that is not an ELF relocatable object is refused.
#guard (Elf.readRelocatable ((Elf.relocatableBytes exit42).set 16 2)).toOption.isNone

-- ELF32 / `riscv32` relocatable object round-trip, `abs32` relocation, and `2^32` loader bound.
def rv32Callee : Object :=
  { sections := [{ name := ".text", kind := .text, align := 4, bytes := Bytes.zeros 8 },
                 { name := ".data", kind := .data, align := 4, bytes := Bytes.zeros 4 }],
    symbols := [{ name := "helper", def? := some (0, 0), global := true, size := 8 },
                { name := "slot", def? := some (1, 0), global := false, size := 4 }],
    relocs := [{ sectionIdx := 1, offset := 0, symbol := 0, kind := .abs32, addend := 4 }],
    machine := .riscv32 }

def rv32Caller : Object :=
  { sections := [{ name := ".text", kind := .text, align := 4, bytes := Bytes.zeros 4 }],
    symbols := [{ name := "helper", def? := none, global := true },
                { name := "_start", def? := some (0, 0), global := true, size := 4 }],
    relocs := [{ sectionIdx := 0, offset := 0, symbol := 0, kind := .jal, addend := 0 }],
    machine := .riscv32 }

#guard (Elf.relocatableBytes rv32Callee).take 8 == (Elf.ident .w32).take 8
#guard (Elf.readRelocatable (Elf.relocatableBytes rv32Callee)).toOption ==
  some (Elf.normalize rv32Callee)
#guard (Elf.readRelocatable (Elf.relocatableBytes rv32Caller)).toOption ==
  some (Elf.normalize rv32Caller)
#guard (Linker.link [rv32Callee, rv32Caller] { entry := "_start", machine := .riscv32 }).toOption.isNone

def rv32Image : Except String Image :=
  Linker.link [rv32Callee, rv32Caller]
    { entry := "_start", positionIndependent := false, machine := .riscv32 }

#guard match rv32Image with
  | .ok img =>
    Elf.imageFits img &&
      (img.segments.find? fun s => s.vaddr = 0x401000).map Segment.bytes =
        some [0x04, 0x00, 0x40, 0x00] &&
      match Elf.load .riscv32 config (Elf.executableBytes img) with
      | .ok loaded =>
        loaded.mappings == (Loader.Loaded.ofImage config img).mappings &&
        loaded.entry == (Loader.Loaded.ofImage config img).entry &&
        loaded.stackPointer == (Loader.Loaded.ofImage config img).stackPointer
      | .error _ => false
  | .error _ => false

def rv32TooHigh : Image :=
  { segments := [{ kind := .text, vaddr := 0xfffff000, bytes := Bytes.zeros 4, memSize := 0x2000 }],
    entry := 0xfffff000, positionIndependent := false, machine := .riscv32 }

#guard (Elf.load .riscv32 config (Elf.executableBytes rv32TooHigh)).toOption.isNone

end Millipede.Tests.Object


/-! ### ObjectRun -/

/-!
# Running linked programs on the machine model

A linked sample program is written as an executable, loaded by the loader model and run on the
x86-64 machine model, and it must exit with status 42, as the same executable does on the host
in `scripts/test-elf.sh`. Seeding an addend off by one in `Linker.relocField` makes the call land
inside `mov edi, 42`, and the run no longer exits with 42.
-/

namespace Millipede.Tests.ObjectRun

open Millipede Millipede.Obj Millipede.Tests.ObjectSamples

/-- The start configuration: a bias of 0x10000000 and a stack of 64 KiB below 0x7fff0000 over a
background of `0xcc` bytes. -/
def config : Loader.LoadConfig :=
  { loadBias := 0x10000000, stackTop := 0x7fff0000, stackSize := 0x10000,
    background := fun _ => 0xcc }

/-- The exit status of a program linked from `objects`, run for at most `fuel` steps from the
start configuration of the tests, or `none` when it does not exit. -/
def exitStatus (objects : List Object) (fuel : Nat) : Option Nat := do
  let image ← (Linker.link objects { entry := "_start" }).toOption
  let loaded ← (Elf.load .x86_64 config (Elf.executableBytes image)).toOption
  let env : X64.MachEnv :=
    X64.machEnv (fun _ _ => { result := 0, bytesOut := [] }) loaded
  match X64.run env fuel (X64.startState loaded) with
  | .exited state => state.exitStatus
  | _ => none

#guard exitStatus [exit42] 10 = some 42
#guard exitStatus [exitCall, start] 10 = some 42

end Millipede.Tests.ObjectRun

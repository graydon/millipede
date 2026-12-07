module

public import Millipede.Object.Obj

/-!
# Sample arm64 objects

Hand-built objects whose code is hand-encoded AArch64, used by the tests of the Mach-O writer,
reader and loader. `exitAnswer` and `start` form a program whose `_start` calls `exit_answer`,
which calls libSystem's `exit` with status 42, and they link in the order `[exitAnswer, start]`.
`rich` holds every kind of section, local, external and undefined symbols in an order Mach-O does
not keep, and both kinds of relocation, among them an `abs64` whose patched word holds its addend.
-/

@[expose] public section

namespace Millipede.Tests.MachOSamples

open Millipede.Obj

/-- `movz x0, #42`, `bl _exit`: `exit_answer`, which ends the process with status 42 through
libSystem. -/
def exitAnswer : Object where
  sections := [{ name := ".text", kind := .text, align := 16,
                 bytes := [0x40, 0x05, 0x80, 0xd2, 0, 0, 0, 0x94] }]
  symbols := [{ name := "exit_answer", def? := some (0, 0), global := true, size := 8 },
              { name := "_exit", def? := none, global := true }]
  relocs := [{ sectionIdx := 0, offset := 4, symbol := 1, kind := .call26, addend := 0 }]
  machine := .aarch64

/-- `bl exit_answer`, `udf #0`: `_start`. -/
def start : Object where
  sections := [{ name := ".text", kind := .text, align := 16, bytes := [0, 0, 0, 0x94, 0, 0, 0, 0] }]
  symbols := [{ name := "_start", def? := some (0, 0), global := true, size := 8 },
              { name := "exit_answer", def? := none, global := false }]
  relocs := [{ sectionIdx := 0, offset := 0, symbol := 1, kind := .call26, addend := 0 }]
  machine := .aarch64

/-- An object with code that calls a local function and an import, a byte of constant data, two
words of data that hold the addresses of the byte and of the code plus 3, the second word holding
its addend 3 as Mach-O keeps it, and a zeroed word. -/
def rich : Object where
  sections := [{ name := ".text", kind := .text, align := 4,
                 bytes := [0, 0, 0, 0x94, 0, 0, 0, 0x94, 0xc0, 0x03, 0x5f, 0xd6] },
               { name := ".rodata", kind := .rodata, align := 1, bytes := [40] },
               { name := ".data", kind := .data, align := 8,
                 bytes := [0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0] },
               { name := ".bss", kind := .bss, align := 8, bytes := List.replicate 8 0 }]
  symbols := [{ name := "answer", def? := some (1, 0), global := false, size := 1 },
              { name := "rich_entry", def? := some (0, 0), global := true, size := 12 },
              { name := "_write", def? := none, global := true },
              { name := "helper", def? := some (0, 8), global := false, size := 4 },
              { name := "table", def? := some (2, 0), global := true, size := 16 },
              { name := "scratch", def? := some (3, 0), global := false, size := 8 }]
  relocs := [{ sectionIdx := 2, offset := 8, symbol := 1, kind := .abs64, addend := 3 },
             { sectionIdx := 0, offset := 0, symbol := 3, kind := .call26, addend := 0 },
             { sectionIdx := 2, offset := 0, symbol := 0, kind := .abs64, addend := 0 },
             { sectionIdx := 0, offset := 4, symbol := 2, kind := .call26, addend := 0 }]
  machine := .aarch64

end Millipede.Tests.MachOSamples

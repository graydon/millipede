module

public import Millipede.Object.Obj

/-!
# Sample x86-64 objects for Windows

Hand-built objects whose code is hand-encoded x86-64, used by the tests of the COFF writer and
reader, the PE writer and loader and the Windows model. `answer` is a program whose `_start` exits
with status 42 through the runtime's `__mp_exit`. `rich` holds every kind of section, local,
external and undefined symbols, a name longer than 8 bytes, and relocations of every type the
writer gives: `REL32` with addends `-4` and `4`, which its field holds plus 4, `REL32_1` and
`ADDR64` with addends 0 and 3, the latter held by its field.
-/

@[expose] public section

namespace Millipede.Tests.PeSamples

open Millipede.Obj

/-- `sub rsp, 8`, `mov edi, 42`, `call __mp_exit`: `_start`, which Windows calls, so that `rsp` is
16-byte aligned at the call. -/
def answer : Object where
  sections := [{ name := ".text", kind := .text, align := 16,
                 bytes := [0x48, 0x83, 0xEC, 0x08, 0xBF, 0x2A, 0, 0, 0, 0xE8, 0, 0, 0, 0] }]
  symbols := [{ name := "_start", def? := some (0, 0), global := true, size := 14 },
              { name := "__mp_exit", def? := none, global := true }]
  relocs := [{ sectionIdx := 0, offset := 10, symbol := 1, kind := .pc32, addend := -4 }]

/-- An object with code that calls a local function and an import, loads the address of a byte
of constant data plus 8 and compares a byte of data with 7, then two words of data that hold the
addresses of the byte and of the code plus 3, and a zeroed word. -/
def rich : Object where
  sections := [{ name := ".text", kind := .text, align := 16,
                 bytes := [0xE8, 0, 0, 0, 0, 0xE8, 0, 0, 0, 0, 0x48, 0x8D, 0x05, 8, 0, 0, 0,
                           0x80, 0x3D, 0, 0, 0, 0, 7, 0xC3, 0xC3] },
               { name := ".rodata", kind := .rodata, align := 1, bytes := [40] },
               { name := ".data", kind := .data, align := 8,
                 bytes := [0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0] },
               { name := ".bss", kind := .bss, align := 8, bytes := List.replicate 8 0 }]
  symbols := [{ name := "answer", def? := some (1, 0), global := false, size := 1 },
              { name := "rich_entry", def? := some (0, 0), global := true, size := 25 },
              { name := "WriteFile", def? := none, global := false },
              { name := "helper", def? := some (0, 25), global := false, size := 1 },
              { name := "table", def? := some (2, 0), global := true, size := 16 },
              { name := "scratch", def? := some (3, 0), global := false, size := 8 }]
  relocs := [{ sectionIdx := 2, offset := 8, symbol := 1, kind := .abs64, addend := 3 },
             { sectionIdx := 0, offset := 1, symbol := 3, kind := .pc32, addend := -4 },
             { sectionIdx := 2, offset := 0, symbol := 0, kind := .abs64, addend := 0 },
             { sectionIdx := 0, offset := 6, symbol := 2, kind := .pc32, addend := -4 },
             { sectionIdx := 0, offset := 13, symbol := 0, kind := .pc32, addend := 4 },
             { sectionIdx := 0, offset := 19, symbol := 4, kind := .pc32, addend := -5 }]

end Millipede.Tests.PeSamples

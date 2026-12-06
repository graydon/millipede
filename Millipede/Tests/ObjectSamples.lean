module

public import Millipede.Object.Obj

/-!
# Sample objects

Hand-built objects whose code is hand-encoded x86-64, used by the tests of the ELF writer, the
linker and the loader. Together they form a program whose `_start` calls `exit_answer`, which
loads the byte `answer` from read-only data, adds the word `bump` from writable data and exits
with the sum, 42. They link in the order `[answer, start]`, because an import resolves only to
an export of an earlier object.
-/

@[expose] public section

namespace Millipede.Tests.ObjectSamples

open Millipede.Obj

/-- A single object whose `_start` runs `mov edi, 42; mov eax, 60; syscall`, which exits with
status 42. -/
def exit42 : Object where
  sections := [{ name := ".text", kind := .text, align := 16,
                 bytes := [0xbf, 42, 0, 0, 0, 0xb8, 60, 0, 0, 0, 0x0f, 0x05] }]
  symbols := [{ name := "_start", def? := some (0, 0), global := true, size := 12 }]
  relocs := []

/-- The object holding `_start`, which runs `call exit_answer` and then `ud2`, which faults. The
call's displacement is an `R_X86_64_PLT32` relocation to the import `exit_answer`. -/
def start : Object where
  sections := [{ name := ".text", kind := .text, align := 16,
                 bytes := [0xe8, 0, 0, 0, 0, 0x0f, 0x0b] }]
  symbols := [{ name := "_start", def? := some (0, 0), global := true, size := 7 },
              { name := "exit_answer", def? := none, global := true }]
  relocs := [{ sectionIdx := 0, offset := 1, symbol := 1, kind := .pc32, addend := -4 }]

/-- The object holding `exit_answer`, which runs `movzx edi, byte [rip + answer]`,
`add rdi, [rip + bump]`, `mov eax, 60` and `syscall`. The byte `answer` is 40 in read-only data
and the word `bump` is 2 in writable data, both local symbols reached by `R_X86_64_PC32`
relocations, and a zeroed word `scratch` lies in `bss`. -/
def answer : Object where
  sections := [{ name := ".text", kind := .text, align := 16,
                 bytes := [0x0f, 0xb6, 0x3d, 0, 0, 0, 0,
                           0x48, 0x03, 0x3d, 0, 0, 0, 0,
                           0xb8, 60, 0, 0, 0,
                           0x0f, 0x05] },
               { name := ".rodata", kind := .rodata, align := 1, bytes := [40] },
               { name := ".data", kind := .data, align := 8, bytes := [2, 0, 0, 0, 0, 0, 0, 0] },
               { name := ".bss", kind := .bss, align := 8, bytes := List.replicate 8 0 }]
  symbols := [{ name := "answer", def? := some (1, 0), global := false, size := 1 },
              { name := "exit_answer", def? := some (0, 0), global := true, size := 21 },
              { name := "bump", def? := some (2, 0), global := false, size := 8 },
              { name := "scratch", def? := some (3, 0), global := false, size := 8 }]
  relocs := [{ sectionIdx := 0, offset := 3, symbol := 0, kind := .pc32, addend := -4 },
             { sectionIdx := 0, offset := 10, symbol := 2, kind := .pc32, addend := -4 }]

/-- An object holding `exit_answer` as `mov edi, 42; mov eax, 60; syscall`, which the machine
model decodes, so that `[exitCall, start]` runs on the model. -/
def exitCall : Object where
  sections := exit42.sections
  symbols := [{ name := "exit_answer", def? := some (0, 0), global := true, size := 12 }]
  relocs := []

end Millipede.Tests.ObjectSamples

module

import Millipede.Object.Emit
import Millipede.Object.MachOLoad
import Millipede.Object.PeLoad
import Millipede.Target.X64.Windows

/-!
# The `millipede-link` command

`millipede-link -o OUT [-e ENTRY] [--fixed] [--format elf|macho|pe] FILE.o …` links relocatable
files in order and writes the executable `OUT`, entered at `_start` unless `-e` names another.
When `--format` is omitted, the format is detected from the magic bytes of the first input file,
which identify ELF, 64-bit Mach-O or x86-64 COFF.

ELF links for the machine of the first object and is position independent unless `--fixed` is
given. Mach-O links position independent executables for arm64 macOS against `libSystem`, and PE
links position independent executables for x86-64 Windows with the runtime prelude and `kernel32`.
It writes no ledger.
-/

namespace Millipede.LinkMain

/-- The object and executable format of a link. This is data. -/
inductive Format where
  /-- ELF32 and ELF64 relocatable objects and executables -/
  | elf
  /-- 64-bit Mach-O relocatable objects and executable for arm64 macOS -/
  | macho
  /-- x86-64 COFF relocatable objects and PE32+ executable for Windows -/
  | pe
  deriving DecidableEq, Repr

/-- The command line of `millipede-link`. This is data. -/
structure Args where
  /-- the executable to write -/
  output : Option String := none
  /-- the entry symbol -/
  entry : String := "_start"
  /-- whether the executable is position independent -/
  positionIndependent : Bool := true
  /-- the object format named on the command line, or none when detected from the first input -/
  format : Option Format := none
  /-- the objects, in link order -/
  inputs : List String := []

/-- Parse the `--format` option's argument. -/
def parseFormat : String → Except String Format
  | "elf" => pure .elf
  | "macho" => pure .macho
  | "pe" => pure .pe
  | name => throw s!"unknown format {name}"

/-- Parse the command line. -/
def parseArgs : List String → Args → Except String Args
  | [], args => pure args
  | "-o" :: path :: rest, args => parseArgs rest { args with output := some path }
  | "-e" :: name :: rest, args => parseArgs rest { args with entry := name }
  | "--fixed" :: rest, args => parseArgs rest { args with positionIndependent := false }
  | "--format" :: name :: rest, args => do
    parseArgs rest { args with format := some (← parseFormat name) }
  | input :: rest, args =>
    if input.startsWith "-" then throw s!"unknown option {input}"
    else parseArgs rest { args with inputs := args.inputs ++ [input] }

/-- Usage text. -/
def usage : String :=
  "usage: millipede-link -o OUT [-e ENTRY] [--fixed] [--format elf|macho|pe] FILE.o ..."

/-- Detect the object format from the leading magic bytes of the first input file. -/
def detectFormat (bytes : List UInt8) : Except String Format :=
  if bytes.take 4 == [0x7F, 0x45, 0x4C, 0x46] then pure .elf
  else
    if bytes.take 4 == [0xCF, 0xFA, 0xED, 0xFE] then pure .macho
    else
      if bytes.take 2 == [0x64, 0x86] then pure .pe
      else throw "cannot detect object format from magic bytes"

/-- The `ObjectFormat` used to read objects, and to link them for the first object's machine when
linking ELF. -/
def objectFormat (format : Format) (machine : Obj.Machine := .x86_64) : ObjectFormat :=
  match format with
  | .elf => .elf machine
  | .macho => .macho
  | .pe => .pe X64.runtimePrelude

/-- Read, link and emit an executable in the named or detected format. -/
def linkBytes (args : Args) (files : List (String × List UInt8)) : Except String (List UInt8) := do
  let format : Format ←
    match args.format, files with
    | some format, _ =>
      pure format
    | none, (_, bytes) :: _ =>
      detectFormat bytes
    | none, [] =>
      throw "no input files"
  let reader : ObjectFormat := objectFormat format
  let objects : List Obj.Object ←
    files.mapM fun (input, bytes) =>
        match reader.readObject bytes with
        | .ok object => pure object
        | .error message => throw s!"{input}: {message}"
  let machine : Obj.Machine := (objects.head?.map (·.machine)).getD .x86_64
  let targetFormat : ObjectFormat := objectFormat format machine
  let image : Obj.Image ←
    targetFormat.link objects
        { entry := args.entry, positionIndependent := args.positionIndependent }
  pure (targetFormat.writeExecutable image)

end Millipede.LinkMain

open Millipede in
/-- Run `millipede-link`. -/
public def main (argv : List String) : IO UInt32 := do
  match LinkMain.parseArgs argv {} with
  | .error message =>
    IO.eprintln s!"{message}\n{LinkMain.usage}";
    pure 2
  | .ok { output := none, .. } | .ok { inputs := [], .. } =>
    IO.eprintln LinkMain.usage;
    pure 2
  | .ok args@{ output := some path, .. } =>
    try
      let files : List (String × List UInt8) ←
        args.inputs.mapM fun (input : String) => do
            pure (input, (← IO.FS.readBinFile input).toList)
      match LinkMain.linkBytes args files with
      | .error message =>
        IO.eprintln s!"millipede-link: {message}";
        pure 1
      | .ok bytes =>
        Emit.writeExecutableFile path ⟨bytes.toArray⟩
        pure 0
    catch error =>
      IO.eprintln s!"millipede-link: {error}";
      pure 1

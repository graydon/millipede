module

public import Millipede.Object.Emit

/-!
# The `millipede-link` command

`millipede-link -o OUT [-e ENTRY] [--fixed] FILE.o …` reads ELF relocatable files, links them in
the order given with Millipede's linker for the machine of the first file and writes the
executable `OUT`. The entry symbol is
`_start` unless `-e` names another, and the executable is position independent unless `--fixed`
asks for one loaded at its link address. It writes no ledger, which `mp emit` writes for a
program it compiled.
-/

@[expose] public section

namespace Millipede.LinkMain

/-- The command line of `millipede-link`. This is data. -/
structure Args where
  /-- the executable to write -/
  output : Option String := none
  /-- the entry symbol -/
  entry : String := "_start"
  /-- whether the executable is position independent -/
  positionIndependent : Bool := true
  /-- the objects, in link order -/
  inputs : List String := []

/-- Parse the command line. -/
def parseArgs : List String → Args → Except String Args
  | [], args => pure args
  | "-o" :: path :: rest, args => parseArgs rest { args with output := some path }
  | "-e" :: name :: rest, args => parseArgs rest { args with entry := name }
  | "--fixed" :: rest, args => parseArgs rest { args with positionIndependent := false }
  | input :: rest, args =>
    if input.startsWith "-" then throw s!"unknown option {input}"
    else parseArgs rest { args with inputs := args.inputs ++ [input] }

/-- Usage text. -/
def usage : String :=
  "usage: millipede-link -o OUT [-e ENTRY] [--fixed] FILE.o ..."

end Millipede.LinkMain

open Millipede in
/-- Run `millipede-link`. -/
public def main (argv : List String) : IO UInt32 := do
  match LinkMain.parseArgs argv {} with
  | .error message => IO.eprintln s!"{message}\n{LinkMain.usage}"; pure 2
  | .ok { output := none, .. } => IO.eprintln LinkMain.usage; pure 2
  | .ok args@{ output := some path, .. } =>
    try
      let objects ← args.inputs.mapM fun (input : String) => Emit.readObjectFile input
      -- the program is linked for the machine of its first object
      let machine : Obj.Machine := (objects.head?.map (·.machine)).getD .x86_64
      match Linker.link objects
          { entry := args.entry, positionIndependent := args.positionIndependent, machine } with
      | .error message => IO.eprintln s!"millipede-link: {message}"; pure 1
      | .ok image =>
        Emit.writeExecutableFile path (Elf.writeExecutable image)
        pure 0
    catch error =>
      IO.eprintln s!"millipede-link: {error}"; pure 1

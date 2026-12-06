module

public import Millipede.Meta.Module
public import Millipede.Compile.Driver
public import Millipede.Object.Emit
public import Millipede.Target.Target
public meta import Millipede.Meta.Module
public meta import Millipede.Compile.Driver
public meta import Millipede.Object.Emit
public meta import Millipede.Target.Target

/-!
# Emitting a module's object

`mp emit "path.o"` compiles the current module's Millipede functions for x86-64 Linux and writes
the object as an ELF relocatable file at `path.o`. A module whose specifications are not all
proved is refused, with a message that names the functions left.
-/

@[expose] public meta section

namespace Millipede.Meta

open Lean Elab Command

/-- `mp emit "path.o"` writes the current module's object file. -/
syntax (name := mpEmit) "mp " "emit " str : command

@[command_elab mpEmit] def elabMpEmit : CommandElab := fun stx => do
  let path := stx[2].isStrLit?.getD ""
  let unproved := (moduleFns (← getEnv)).filter (!·.proved) |>.map (·.name)
  unless unproved.isEmpty do
    throwErrorAt stx "the specifications of {unproved} are not proved, so the module is not \
      compiled"
  let m ← liftCoreM currentModule
  match Driver.compileModule X64.linuxToolchain [] m with
  | .error msg => throwErrorAt stx "the module is refused: {msg}"
  | .ok obj => Emit.writeObjectFile path obj

end Millipede.Meta

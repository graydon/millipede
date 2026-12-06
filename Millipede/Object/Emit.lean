module

public import Millipede.Object.Read
public import Millipede.Object.Link
public import Millipede.Object.Ledger

/-!
# Writing objects and executables

The functions here read and write what the compiler and the linker give: a module's object as
an ELF relocatable file, and a program's executable. `mp emit` and the `millipede-link` command
call them.
-/

@[expose] public section

namespace Millipede.Emit

open Millipede.Obj

/-- Write an object as an ELF relocatable file. -/
def writeObjectFile (path : System.FilePath) (obj : Object) : IO Unit :=
  IO.FS.writeBinFile path (Elf.writeRelocatable obj)

/-- Read an ELF relocatable file as an object. -/
def readObjectFile (path : System.FilePath) : IO Object := do
  match Reader.readRelocatable (← IO.FS.readBinFile path).toList with
  | .ok obj => pure obj
  | .error message => throw (IO.userError s!"{path}: {message}")

/-- The permissions of an executable: everyone may read and run it, and its owner may write it. -/
def executableRights : IO.FileRight :=
  { user := { read := true, write := true, execution := true },
    group := { read := true, execution := true },
    other := { read := true, execution := true } }

/-- Write the bytes of an executable and mark the file executable. -/
def writeExecutableFile (path : System.FilePath) (bytes : ByteArray) : IO Unit := do
  IO.FS.writeBinFile path bytes
  IO.setAccessRights path executableRights

end Millipede.Emit

module

public import Millipede.Object.ElfLoad
public import Millipede.Object.Link
public import Millipede.Object.Ledger

/-!
# Writing objects and executables

Reading and writing a module's relocatable file and a program's executable, for `mp emit` and
`millipede-link`.
-/

@[expose] public section

namespace Millipede.Emit

open Millipede.Obj

/-- Write an object as a relocatable file of a format, ELF unless another is given. -/
def writeObjectFile (path : System.FilePath) (obj : Object)
    (format : ObjectFormat := .elf obj.machine) : IO Unit :=
  IO.FS.writeBinFile path ⟨(format.writeObject obj).toArray⟩

/-- Read a relocatable file of a format, ELF unless another is given, as an object. -/
def readObjectFile (path : System.FilePath) (format : ObjectFormat := .elf .x86_64) :
    IO Object := do
  match format.readObject (← IO.FS.readBinFile path).toList with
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

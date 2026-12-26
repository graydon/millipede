module

public import Millipede.Object.Link
public import Millipede.Object.Loader

/-!
# Object formats

An object format is what a target knows of the files of its operating system: the writer and
reader of relocatable objects, the linker that joins objects into an image, the writer of
executables and the trusted model of the system's loader. ELF, Mach-O and PE/COFF are instances.

`ObjectFormat.Verified` holds the three facts every instance proves and the rest of the compiler
relies on: reading back the relocatable file the writer gives for a faithful object gives the
object in the writer's form, the loader starts the executable of every image the linker gives in
the state `Loader.Loaded.ofImage`, and every state the loader gives places the stack as
`Loader.StackPlaced` says.
-/

namespace Millipede

/-- An object format with the loader of its operating system. This is data, except `Faithful`,
which is the proof-only condition under which the reader gives back what the writer wrote. -/
public structure ObjectFormat where
  /-- the format's name, such as `ELF32` or `ELF64` -/
  name : String
  /-- the bytes of a relocatable object file -/
  writeObject : Obj.Object → List UInt8
  /-- the object of a relocatable file, or a message saying why it is refused -/
  readObject : List UInt8 → Except String Obj.Object
  /-- the object as the writer stores it, such as with its symbols reordered -/
  normalize : Obj.Object → Obj.Object
  /-- whether the writer stores an object faithfully, such as with its numbers fitting the
  fields of the file -/
  Faithful : Obj.Object → Prop
  /-- the image that linking objects in order gives, or a message saying why they do not link -/
  link : List Obj.Object → Linker.LinkOptions → Except String Obj.Image
  /-- the objects and options the linker resolves symbol addresses against -/
  resolveInputs : List Obj.Object → Linker.LinkOptions → List Obj.Object × Linker.LinkOptions :=
    fun objects opts => (objects, opts)
  /-- the bytes of an executable file for an image -/
  writeExecutable : Obj.Image → List UInt8
  /-- the state the operating system starts an executable in, or a message saying why it
  refuses the file; this is the trusted loader model -/
  load : Loader.LoadConfig → List UInt8 → Except String Loader.Loaded
  /-- how far above a multiple of 16 the system leaves the stack pointer at the entry: 8 when it
  calls the entry on x86-64, as Windows does, and 0 otherwise -/
  stackResidue : Nat := 0
  /-- the largest address the loader permits for `stackTop` -/
  stackMaxTop : Nat := 2 ^ 47

/-- What every object format proves of its writers, reader and loader. This is proof-only
evidence. -/
public structure ObjectFormat.Verified (format : ObjectFormat) : Prop where
  /-- reading the relocatable file written for a faithful object gives it in the writer's form -/
  readWrite :
    ∀ obj,
      format.Faithful obj → format.readObject (format.writeObject obj) = .ok (format.normalize obj)
  /-- the loader starts the executable written for a linked image in the state of the image -/
  loadLinked :
    ∀ objects opts image,
      format.link objects opts = .ok image →
        ∀ config loaded,
          format.load config (format.writeExecutable image) = .ok loaded →
            loaded = Loader.Loaded.ofImage config image
  /-- every state the loader gives places the stack -/
  loadStack :
    ∀ config file loaded,
      format.load config file = .ok loaded →
        Loader.StackPlaced format.stackResidue config loaded format.stackMaxTop

end Millipede

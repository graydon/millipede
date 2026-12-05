module

public import Millipede.Top.BuildOne
public import Millipede.Object.ModuleC

@[expose] public section

/-!
# Building a test program for a target

`Tests.buildFor o p t` is the file of program `p` for target `t` under options `o`, which is
`Mod.buildOne`: the program compiled as one module and linked alone. A target that the module
path does not support is refused. `Tests.x64Image` and `Tests.x64ObjOf` give the image and the
objects of the same module for the tests that run an image or write an object.
-/

namespace Millipede.Tests

/-- The file of `p` for `t`, compiled as one module and linked alone. -/
def buildFor (o : Compile.Options) (p : Program) (t : Target) : Except String ByteArray :=
  Mod.buildOne o p t

/-- The compiled modules of program `p` for x64, built by `Mod.build` from one source module that
imports nothing. -/
def x64Out (o : Compile.Options) (p : Program) : Except String (List Mod.Out) :=
  Mod.build o (ModSrcI.ofProgram "main" p) (fun _ => none)

/-- The image of `x64Out o p`, linked alone. -/
def x64Image (o : Compile.Options) (p : Program) : Except String Image := do
  Mod.linkImage (Mod.x64Tgt o) (← x64Out o p)

/-- The objects of `x64Out o p` joined into one object, whose entry symbol is `Mod.entrySym`. -/
def x64ObjOf (o : Compile.Options) (p : Program) : Except String Obj := do
  let ms ← x64Out o p
  pure (Obj.concat (ms.flatMap fun m => m.fobjs ++ [m.dobj]))

end Millipede.Tests

module

public import Millipede.Top.BuildOne

@[expose] public section

/-!
# Building a test program for a target

`Tests.buildFor o p t` is the file of program `p` for target `t` under options `o`. On x64 Linux
it is `Mod.buildOne`, the program compiled as one module and linked alone. The module path
supports no other target, so the other targets still go through `compileWith`.
-/

namespace Millipede.Tests

/-- The file of `p` for `t`, from the module path when it supports `t` and from `compileWith`
otherwise. -/
def buildFor (o : Compile.Options) (p : Program) (t : Target) : Except String ByteArray :=
  if t.name == x64Linux.name then Mod.buildOne o p t else compileWith o p t

end Millipede.Tests

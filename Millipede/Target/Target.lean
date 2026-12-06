module

public import Millipede.Target.X64.Toolchain

/-!
# The targets built

The toolchains of the targets Millipede builds, by name, from which a driver chooses one. The
default is x86-64 Linux.
-/

@[expose] public section

namespace Millipede

/-- The toolchains Millipede builds, the default first. -/
def toolchains : List Toolchain := [X64.linuxToolchain]

/-- The toolchain with a name, such as `x86_64-linux`. -/
def toolchainNamed? (name : String) : Option Toolchain :=
  toolchains.find? (·.name == name)

end Millipede

module

public import Millipede.Target.X64.Toolchain
public import Millipede.Target.A64.Toolchain
public import Millipede.Target.A64.RoundTrip
public import Millipede.Target.A64.SelectCorrect
public import Millipede.Target.A64.SelLaws
public import Millipede.Target.RV64.Toolchain
public import Millipede.Target.RV64.RoundTrip
public import Millipede.Target.RV64.SelectCorrect
public import Millipede.Target.RV64.SelLaws
public import Millipede.Target.RV64.SelPatternsEnter

/-!
# The targets built

The toolchains of the targets Millipede builds, by name, from which a driver chooses one. The
default is x86-64 Linux, and AArch64 Linux and RISC-V 64 Linux are the others.
-/

@[expose] public section

namespace Millipede

/-- The toolchains Millipede builds, the default first. -/
def toolchains : List Toolchain :=
  [X64.linuxToolchain, A64.linuxToolchain, RV64.linuxToolchain]

/-- The toolchain with a name, such as `x86_64-linux`, `aarch64-linux` or `riscv64-linux`. -/
def toolchainNamed? (name : String) : Option Toolchain :=
  toolchains.find? (·.name == name)

end Millipede

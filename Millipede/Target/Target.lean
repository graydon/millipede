module

public import Millipede.Target.X64.Toolchain
public import Millipede.Target.A64.Toolchain
public import Millipede.Target.A64.RoundTrip
public import Millipede.Target.A64.SelProof
public import Millipede.Target.A64.Macos
public import Millipede.Target.X64.Windows
public import Millipede.Target.RV64.Toolchain
public import Millipede.Target.RV64.RoundTrip
public import Millipede.Target.RV64.SelProof
public import Millipede.Target.RV64.LinkFacts

/-!
# The targets built

The toolchains of the targets Millipede builds, by name, from which a driver chooses one. The
default is x86-64 Linux, and AArch64 Linux, RISC-V 64 Linux, arm64 macOS and x86-64 Windows are
the others.
-/

@[expose] public section

namespace Millipede

/-- The toolchains Millipede builds, the default first. -/
def toolchains : List Toolchain :=
  [X64.linuxToolchain, A64.linuxToolchain, RV64.linuxToolchain, A64.macosToolchain,
    X64.windowsToolchain]

/-- The toolchain with a name, such as `x86_64-linux`, `aarch64-linux`, `riscv64-linux`,
`arm64-macos` or `x86_64-windows`. -/
def toolchainNamed? (name : String) : Option Toolchain :=
  toolchains.find? (·.name == name)

end Millipede

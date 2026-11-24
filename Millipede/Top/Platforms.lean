import Millipede.Top.Compile
import Millipede.Object.Pe.Laws
import Millipede.Object.MachO.Laws

/-!
# The Windows and macOS targets: what is proved and what is open

`x64Windows` and `arm64MacOS` compile a program as the Linux target of their ISA does and then
replace each system-call instruction by a call of a routine that the backend adds, with a start
sequence at the entry point (Millipede/Target/X64/Windows.lean, Millipede/Target/A64/MacOS.lean).
Their loader models start the process after the start sequence, and on Windows the model of
`kernel32.dll` lies on a page of its own, where the loader model points the import slots.

This module proves what the loader models give for a file the writers made: the import slots
resolve to the model functions, and loading gives the linked image with the system's memory added
and the entry moved past the start sequence. The soundness of each target is open. Its statement
is `CompileSound.Statement compile` at the target, which would follow from the shared composition
of `Top/Sound.lean` once three things are proved for each target: that a call of the routine from a
selected block does what the system-call instruction does under the Linux-shaped model, that the
start sequence leaves the registers that the loader model gives, and the loader start of
`A64.init_of_link` and `X64.init_of_link` for the new formats.
-/

namespace Millipede

namespace X64.Win

/-- The model's `kernel32.dll` has the four imported functions, at the addresses of the model
functions in order. -/
theorem resolve_k32 :
    Pe.resolveAll k32Resolve Pe.Config.win64.dll Pe.Config.win64.funcs =
      some [k32Addr 0, k32Addr 1, k32Addr 2, k32Addr 3] := by decide

/-- Loading a file that the PE writer made from `img`, whose entry holds the start sequence that
jumps to `e`, gives the image padded as the writer pads it, with the headers, the import section
whose slots hold the model functions' addresses, the page of model code, and the entry `e`. -/
theorem fmt_load_write {img : Image} {bs : List UInt8} {e : UInt64}
    (h : fmt.write img = .ok bs) (hs : startAt (Pe.padImg img) = some e) :
    fmt.load bs = some (((Pe.expected Pe.Config.win64 img).withSystem
      [k32Addr 0, k32Addr 1, k32Addr 2, k32Addr 3] [k32Page] e).init windows) :=
  Pe.loadSys_write h resolve_k32 hs

end X64.Win

namespace A64.Mac

/-- Loading a file that the Mach-O writer made from `img`, whose entry holds the start sequence
that branches to `e`, gives the image's initial state with the entry `e`. -/
theorem fmt_load_write {img : Image} {bs : List UInt8} {e : UInt64}
    (h : fmt.write img = .ok bs) (hs : startAt (MachO.padImage (2 ^ 14) img) = some e) :
    fmt.load bs = some ({ img with entry := e }.init macos) :=
  MachO.loadStart_write h hs

end A64.Mac

/-- The soundness of the compiler for x64 Windows, the statement of `compile_sound` at
`x64Windows`. -/
def X64Windows.Sound.Statement : Prop := CompileSound.Statement compile x64Windows

/-- The soundness of the compiler for arm64 macOS, the statement of `compile_sound` at
`arm64MacOS`. -/
def A64MacOS.Sound.Statement : Prop := CompileSound.Statement compile arm64MacOS

end Millipede

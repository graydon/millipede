import Millipede.Top.Compile
import Millipede.Object.Pe.Laws
import Millipede.Object.MachO.Laws
import Millipede.Target.A64.MacOSProof

/-!
# The Windows and macOS targets: what is proved and what is open

`x64Windows` and `arm64MacOS` compile a program as the Linux target of their ISA does and then
replace each system-call instruction by a call of a routine that the backend adds, with a start
sequence at the entry point (Millipede/Target/X64/Windows.lean, Millipede/Target/A64/MacOS.lean).
Their loader models start the process after the start sequence, and on Windows the model of
`kernel32.dll` lies on a page of its own, where the loader model points the import slots.

This module proves what the loader models give for a file the writers made: the import slots
resolve to the model functions, and loading gives the linked image with the system's memory added
and the entry moved past the start sequence. The soundness of each target is open. On macOS its
statement is `CompileSound.Statement compile` at the target. The machine-level step is proved:
from any state at `bl mp_mac_sys`, the macOS machine ends where one Linux step through `svc #0`
ends, up to three registers that the selected code does not keep live. The statement would follow
from the shared composition of `Top/Sound.lean` once that step is used in the simulation of an
extern call, whose shared proof takes the system call to be one instruction, and once the start
sequence and the loader start of `A64.init_of_link` are proved for the new format.

On Windows that statement is false, because `WriteFile` and `ReadFile` report a failure as false
and the routine then returns `2^64 - 1`, where the Linux model hands the program whatever result
word the oracle gives. A program that exits with the result of a `write`, under an oracle that
answers the `write` with `-9`, exits with status `-9` in the source and `-1` on the Windows model,
which Tests/Platforms.lean checks. The routine also caps the length of a transfer at `2^31 - 1`.
So the Windows statement holds only for oracles whose result words are below `2^63` or
`2^64 - 1`, and for programs whose data region is shorter than `2^31` bytes, so that every buffer
is shorter than the cap.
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

/-- An oracle whose result words a Windows function can report through `mp_win_sys`: each is
a count below `2^63`, or `2^64 - 1` for a failure. -/
def Oracle.WinResults (ω : Oracle) : Prop :=
  ∀ h c, (ω.answer h c).result.toNat < 2 ^ 63 ∨ (ω.answer h c).result = 0 - 1

/-- The soundness of the compiler for x64 Windows, the statement of `compile_sound` at
`x64Windows` for programs whose data region is shorter than `2^31` bytes and for the oracles of
`Oracle.WinResults`. -/
def X64Windows.Sound.Statement : Prop :=
  ∀ (p : Program) (b : ByteArray), compile p x64Windows = .ok b → p.Safe → p.memBytes < 2 ^ 31 →
    ∃ s₀, x64Windows.fmt.load b.data.toList = some s₀ ∧
      ∀ ω : Oracle, ω.WinResults →
        let m := Machine.run x64Windows s₀ ω
        m.NeverStuck ∧
        TraceEq m.trace (p.events ω) ∧
        m.StackWithin (p.stackBytes x64Windows.φ) ∧
        m.StepsWithin (p.events ω) (fun k => p.stepCost k ω x64Windows.κ)

/-- The soundness of the compiler for arm64 macOS, the statement of `compile_sound` at
`arm64MacOS`. -/
def A64MacOS.Sound.Statement : Prop := CompileSound.Statement compile arm64MacOS

end Millipede

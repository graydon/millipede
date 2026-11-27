module

public import Millipede.Target.X64.WinInit

@[expose] public section

/-!
# The system calls of x64 Windows

On the Windows platform a system call is `call mp_win_sys`. The routine saves the registers it
uses, aligns `rsp`, reserves its frame and calls `ExitProcess`, or `GetStdHandle` and then
`WriteFile` or `ReadFile`, through the import address table. The model code of each function
makes the Linux system call under the Linux trap and translates its result. The run of a `write`
or `read` takes at most `sysSteps` machine steps, moves `rsp` down by at most `sysStack` bytes and
writes only those bytes besides the call's own, so the shared system-call law `Sel.Ops.SysCall`
holds with the window `sysStack`, for the oracles of `Oracle.WinResults` and for lengths below
`2^31`.
-/

namespace Millipede.X64.Win

/-- The Linux system-call registers of x64: the number and the result in `rax`, the arguments in
`rdi`, `rsi` and `rdx`. -/
def linuxRegs : LinuxRegs isa :=
  ⟨fun r => r.gpr .rax, fun i r => r.gpr (sysArg i), fun v r => r.set .rax v⟩

/-- The code of a system call on the Windows platform, `call mp_win_sys`, runs as the shared law
`Sel.Ops.SysCall` requires of the x64 selector on `plat`. -/
def SysCall.Statement : Prop :=
  ∀ (k c : Nat) (mb : Sel.Flags) (lvo : Option RegAlloc.LiveSets) (ms : String), KC k c →
    (selOps k c mb (plat {})).SysCall linux (conv k c mb (plat {}))
      (selector k c mb lvo (plat {}) ms) linuxRegs

end Millipede.X64.Win

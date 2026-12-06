module

public import Millipede.Target.X64.Kit
public import Millipede.Target.X64.Select
public import Millipede.Tests.SelectSamples
public import Millipede.Tests.E2EPrograms
meta import Millipede.Target.X64.Kit
meta import Millipede.Target.X64.Select
meta import Millipede.Tests.SelectSamples
meta import Millipede.Tests.E2EPrograms

/-!
# The shared selector gives x86-64 the same code

`X64.Sel.select`, x86-64 selection through `Backend.SelKit`, gives the same instructions as
`X64.select` on every sample function and on every function of the end-to-end programs, and the
same refusals. Moving the result of a system call from the destination's register rather than
from `r11` in `SelKit.selectSyscall` makes the check fail on `mp_write`.
-/

@[expose] public section

namespace Millipede.X64.Tests.SelectKitSame

open Millipede.Tests.SelectSamples
open Millipede.Tests.E2E

/-- Whether both selectors give one function the same code, or both refuse it with one message. -/
def same (fn : Lin.Fn (Lin.Loc Reg)) : Bool :=
  match X64.select fn, X64.Sel.select fn with
  | .ok old, .ok new => old == new
  | .error old, .error new => old == new
  | _, _ => false

/-- Whether both selectors agree on every function of a Core module after the backend. -/
def sameModule (module : Core.Module) : Bool :=
  match Lower.lower .w64 module with
  | .error _ => false
  | .ok flat => flat.fns.all fun flatFn =>
    match Backend.runFn X64.regConv (Linearize.fn flatFn) with
    | .error _ => false
    | .ok allocated => same allocated

#guard sampleModule.fns.all same
#guard sameModule countdownModule
#guard sameModule helloModule
#guard sameModule bumperModule
#guard sameModule counterModule
#guard sameModule twiceModule
#guard sameModule multiModule
#guard same { add3 with params := [.reg .r11, .reg .rax, .stack 0] }
#guard same { add3 with stackSlots := 0 }
#guard same { add3 with code := [.ret [.loc (.reg .rcx)]] }

end Millipede.X64.Tests.SelectKitSame

module

public import Tests.Top
meta import Tests.Top

@[expose] public section

/-!
# The standard convention on x64

Each program is compiled for x64 Linux with `Compile.Options.abi` set, loaded by the ELF loader
model and run by the machine model, and the run is compared with the source as in `Tests.Top`:
the trace, the instruction bound and the stack bound. The soundness theorem covers these images,
and the image differs from the one compiled
without the option, so the calls are selected under the standard convention. A wrong expected
trace is noticed.
-/

namespace Millipede.Tests.X64Abi

open Millipede Millipede.Tests.Core Millipede.Tests.Lower Millipede.Tests.Lin Millipede.Tests.Top

/-- The options with the standard convention. -/
def oAbi : Compile.Options := { abi := true }

/-- Compiles `p` for x64 Linux with options `o`, loads and runs it for at most `fuel` steps. It
returns the final events, the instruction count, whether the machine halted, the deepest stack
and the instruction count at each event. -/
def runWith (o : Compile.Options) (ω : Oracle) (p : Program) (fuel : Nat) :
    Option (List Event × Nat × Bool × Nat × List Nat) := do
  let b ← (compileWith o p x64Linux).toOption
  let s₀ ← x64Linux.fmt.load b.data.toList
  let (s, d, ats) ← runTrack x64Linux ω (x64Linux.isa.sp s₀.regs) fuel (s₀, 0) 0 []
  pure (s.1.world.events, s.2, s.1.world.halted, d, ats)

/-- The check of `Tests.Top.agreesOn` under options `o`, against the source trace `ev` of the
step at which the source halts. -/
def agreesWith (o : Compile.Options) (ω : Oracle) (p : Program) (fuel : Nat)
    (ev : Nat → List Event := p.events ω) : Bool :=
  match runWith o ω p fuel, haltStep ω p 20 with
  | some (ev', instrs, halted, depth, ats), some k =>
    halted && ev' == ev k && instrs ≤ costUpTo x64Linux.κ ω p k &&
      eventsInBudget x64Linux.κ ω p ats && depth ≤ p.stackBytes x64Linux.φ
  | _, _ => false

/-- Whether the image under the standard convention differs from the default one. -/
def differs (p : Program) : Bool :=
  match compileWith oAbi p x64Linux, compileWith {} p x64Linux with
  | .ok b, .ok b' => b.data != b'.data
  | _, _ => false

/-- The soundness theorem holds with the option set. -/
example : CompileSound.Statement (compileWith oAbi) x64Linux :=
  compileWith_sound_of_backend oAbi (x64Backend oAbi) (x64Backend_laws oAbi) rfl

#guard agreesWith oAbi ω0 callProg 20000
#guard agreesWith oAbi ωc callProg 20000
#guard differs callProg
-- The program compiles with every Core pass, without falling back.
#guard (compileWith { oAbi with fallback := false } callProg x64Linux).toBool
-- A wrong expected trace is noticed.
#guard !agreesWith oAbi ωc callProg 20000 (fun k => (callProg.events ωc k).drop 1)

end Millipede.Tests.X64Abi

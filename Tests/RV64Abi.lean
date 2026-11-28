module

public import Tests.Top
public import Millipede.Top.SoundRV64
meta import Tests.Top

@[expose] public section

/-!
# The standard convention on RV64

Each program is compiled for RV64 Linux with `Compile.Options.abi` set, loaded by the ELF loader
model and run by the machine model, and the run is compared with the source as in `Tests.Top`:
the trace, the instruction bound and the stack bound. The soundness theorem covers these images,
and the image differs from the one compiled without the option, so the calls are selected under
the standard convention. A wrong expected trace is noticed.

Without the Core passes `callProg` keeps its calls, and `clamp3` reads its last parameter and its
memory address after a call, so both are copied at its entry; the image runs as the source, and
the same allocation without the copies is refused by the selector. A callee saves at its entry
exactly the preserved registers its code writes, so a function that writes none saves nothing.
-/

namespace Millipede.Tests.RV64Abi

open Millipede Millipede.Tests.Core Millipede.Tests.Lower Millipede.Tests.Lin Millipede.Tests.Top

/-- The options with the standard convention. -/
def oAbi : Compile.Options := { abi := true }

/-- Compiles `p` for RV64 Linux with options `o`, loads and runs it for at most `fuel` steps. It
returns the final events, the instruction count, whether the machine halted, the deepest stack
and the instruction count at each event. -/
def runWith (o : Compile.Options) (ω : Oracle) (p : Program) (fuel : Nat) :
    Option (List Event × Nat × Bool × Nat × List Nat) := do
  let b ← (compileWith o p rv64Linux).toOption
  let s₀ ← rv64Linux.fmt.load b.data.toList
  let (s, d, ats) ← runTrack rv64Linux ω (rv64Linux.isa.sp s₀.regs) fuel (s₀, 0) 0 []
  pure (s.1.world.events, s.2, s.1.world.halted, d, ats)

/-- The check of `Tests.Top.agreesOn` under options `o`, against the source trace `ev` of the
step at which the source halts. -/
def agreesWith (o : Compile.Options) (ω : Oracle) (p : Program) (fuel : Nat)
    (ev : Nat → List Event := p.events ω) : Bool :=
  match runWith o ω p fuel, haltStep ω p 20 with
  | some (ev', instrs, halted, depth, ats), some k =>
    halted && ev' == ev k && instrs ≤ costUpTo rv64Linux.κ ω p k &&
      eventsInBudget rv64Linux.κ ω p ats && depth ≤ p.stackBytes rv64Linux.φ
  | _, _ => false

/-- Whether the image under the standard convention differs from the default one. -/
def differs (p : Program) : Bool :=
  match compileWith oAbi p rv64Linux, compileWith {} p rv64Linux with
  | .ok b, .ok b' => b.data != b'.data
  | _, _ => false

/-- The soundness theorem holds with the option set. -/
example : CompileSound.Statement (compileWith oAbi) rv64Linux :=
  compileWith_sound_of_backend oAbi (rv64Backend oAbi) (rv64Backend_laws oAbi) rfl

#guard agreesWith oAbi ω0 callProg 20000
#guard agreesWith oAbi ωc callProg 20000
#guard differs callProg
-- The program compiles with every Core pass, without falling back.
#guard (compileWith { oAbi with fallback := false } callProg rv64Linux).toBool
-- A wrong expected trace is noticed.
#guard !agreesWith oAbi ωc callProg 20000 (fun k => (callProg.events ωc k).drop 1)

/-- The options with the standard convention and no Core pass. -/
def oAbi0 : Compile.Options := { oAbi with opt := {}, fallback := false }

/-- The linearized program of `p` under options `o`, before the Lin passes. -/
def linAt (o : Compile.Options) (p : Program) : Lin.Prog :=
  match Compile.lowerAt (o.opt.optimize rv64Linux.κ rv64Linux.φ p) with
  | .ok l => Compile.pre o (Lin.linearizeTab l.tab l.memBytes)
  | .error _ => default

/-- The RV64 classes of options `o` without the entry copies and `main`'s zeros. -/
def noCopy (o : Compile.Options) : RegAlloc.Alloc.Classes :=
  { Compile.rv64Cls o (Compile.rv64C o) with entryCopy := false }

#guard agreesWith oAbi0 ω0 callProg 20000
#guard agreesWith oAbi0 ωc callProg 20000
#guard agreesWith { oAbi0 with callerFirst := none } ωc callProg 20000

/-- Selects the allocation of `callProg` with the classes `cl` under `oAbi0`. -/
def selWith (cl : RegAlloc.Alloc.Classes) : Bool :=
  (RV64.Select.select (Compile.rv64K oAbi0) (Compile.rv64C oAbi0)
    (RegAlloc.Alloc.allocOrId cl (linAt oAbi0 callProg)) oAbi0.selRV64).toBool

-- Without the copies a parameter leaves its argument location and the selector refuses.
#guard selWith (Compile.rv64Cls oAbi0 (Compile.rv64C oAbi0)) && !selWith (noCopy oAbi0)

-- The entry saves the listed preserved registers after `addi sp; sd ra`, and the return restores
-- them before `ld ra; addi sp; jalr`. A function that keeps its return address in `ra` leaves out
-- the store and the load.
#guard (RV64.Select.abiEntry false 2 [0, 3]).length == 4
#guard (RV64.Select.abiTail false 2 [0, 3]).length == 5
#guard (RV64.Select.abiEntry false 2 []).length == 2
#guard (RV64.Select.abiEntry true 2 [0, 3]).length == 3
#guard (RV64.Select.abiTail true 2 [0, 3]).length == 4

end Millipede.Tests.RV64Abi

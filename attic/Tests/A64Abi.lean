module

public import Tests.Top
meta import Tests.Top

@[expose] public section

/-!
# The standard convention on arm64

Each program is compiled for arm64 Linux with `Compile.Options.abi` set, loaded by the ELF loader
model and run by the machine model, and the run is compared with the source as in `Tests.Top`:
the trace, the instruction bound and the stack bound. The soundness theorem covers these images,
and the image differs from the one compiled without the option, so the calls are selected under
the standard convention. A wrong expected trace is noticed.

Without the Core passes `callProg` keeps its calls, and `clamp3` reads its last parameter and its
memory address after a call, so both are copied at its entry; the image runs as the source, and
the same allocation without the copies is refused by the selector. A callee saves at its entry
exactly the preserved registers its code writes, so a function that writes none saves nothing.
-/

namespace Millipede.Tests.A64Abi

open Millipede Millipede.Tests.Core Millipede.Tests.Lower Millipede.Tests.Lin Millipede.Tests.Top

/-- The options with the standard convention. -/
def oAbi : Compile.Options := { abi := true }

/-- Compiles `p` for arm64 Linux with options `o`, loads and runs it for at most `fuel` steps. It
returns the final events, the instruction count, whether the machine halted, the deepest stack
and the instruction count at each event. -/
def runWith (o : Compile.Options) (oracle : Oracle) (p : Program) (fuel : Nat) :
    Option (List Event × Nat × Bool × Nat × List Nat) := do
  let b ← (compileWith o p arm64Linux).toOption
  let s₀ ← arm64Linux.fmt.load b.data.toList
  let (s, d, ats) ← runTrack arm64Linux oracle (arm64Linux.isa.sp s₀.regs) fuel (s₀, 0) 0 []
  pure (s.1.world.events, s.2, s.1.world.halted, d, ats)

/-- The check of `Tests.Top.agreesOn` under options `o`, against the source trace `ev` of the
step at which the source halts. -/
def agreesWith (o : Compile.Options) (oracle : Oracle) (p : Program) (fuel : Nat)
    (ev : Nat → List Event := p.events oracle) : Bool :=
  match runWith o oracle p fuel, haltStep oracle p 20 with
  | some (ev', instrs, halted, depth, ats), some k =>
    halted && ev' == ev k && instrs ≤ costUpTo arm64Linux.costModel oracle p k &&
      eventsInBudget arm64Linux.costModel oracle p ats && depth ≤ p.stackBytes arm64Linux.frameModel
  | _, _ => false

/-- Whether the image under the standard convention differs from the one under the caller-saves
convention. -/
def differs (p : Program) : Bool :=
  match compileWith oAbi p arm64Linux, compileWith { abi := false } p arm64Linux with
  | .ok b, .ok b' => b.data != b'.data
  | _, _ => false

/-- The soundness theorem holds with the option set. -/
example : CompileSound.Statement (compileWith oAbi) arm64Linux :=
  compileWith_sound_of_backend oAbi (a64Backend oAbi) (a64Backend_laws oAbi) rfl

#guard agreesWith oAbi oracle0 callProg 20000
#guard agreesWith oAbi histOracle callProg 20000
#guard differs callProg
-- The program compiles with every Core pass, without falling back.
#guard (compileWith { oAbi with fallback := false } callProg arm64Linux).toBool
-- A wrong expected trace is noticed.
#guard !agreesWith oAbi histOracle callProg 20000 (fun k => (callProg.events histOracle k).drop 1)

/-- The options with the standard convention and no Core pass. -/
def oAbi0 : Compile.Options := { oAbi with opt := {}, fallback := false }

/-- The linearized program of `p` under options `o`, before the Lin passes. -/
def linAt (o : Compile.Options) (p : Program) : Lin.Prog :=
  match Compile.lowerAt (o.opt.optimize arm64Linux.costModel arm64Linux.frameModel p) with
  | .ok l => Compile.pre o (Lin.linearizeTab l.tab l.memBytes)
  | .error _ => default

/-- The arm64 classes of options `o` without the entry copies and `main`'s zeros. -/
def noCopy (o : Compile.Options) : RegAlloc.Alloc.Classes :=
  { Compile.a64Cls o (Compile.a64C o) with entryCopy := false }

#guard agreesWith oAbi0 oracle0 callProg 20000
#guard agreesWith oAbi0 histOracle callProg 20000
#guard agreesWith { oAbi0 with callerFirst := none } histOracle callProg 20000

/-- Selects the allocation of `callProg` with the classes `cl` under `oAbi0`. -/
def selWith (cl : RegAlloc.Alloc.Classes) : Bool :=
  (RegAlloc.A64Reg.select (Compile.a64K oAbi0) (Compile.a64C oAbi0)
    (RegAlloc.Alloc.allocOrId cl (linAt oAbi0 callProg)) oAbi0.selA64).toBool

-- Without the copies a parameter leaves its argument location and the selector refuses.
#guard selWith (Compile.a64Cls oAbi0 (Compile.a64C oAbi0)) && !selWith (noCopy oAbi0)

-- The entry saves the listed preserved registers after `sub sp; str x30`, and the return restores
-- them before `ldr x30; add sp; ret`. A function that keeps its return address in `x30` leaves out
-- the store and the load.
#guard (RegAlloc.A64Reg.abiEntry false 2 [0, 3]).length == 4
#guard (RegAlloc.A64Reg.abiTail false 2 [0, 3]).length == 5
#guard (RegAlloc.A64Reg.abiEntry false 2 []).length == 2
#guard (RegAlloc.A64Reg.abiEntry true 2 [0, 3]).length == 3
#guard (RegAlloc.A64Reg.abiTail true 2 [0, 3]).length == 4

/-- The registers holding the word parameters at the entry of `clamp3` (function 1 of
`callProg`, three word parameters in slots 16, 17 and 18, first parameter first) when the
backend's classes `cl` allocate it under `oAbi0`, provided the checker accepts the allocation. -/
def clamp3Regs (cl : RegAlloc.Alloc.Classes) : Option (List Nat) :=
  let k := Compile.a64K oAbi0
  let cl := { cl with callerFirst := oAbi0.allocCf }
  let P := RegAlloc.Alloc.prepare cl (linAt oAbi0 callProg)
  let (P', maps, _) := RegAlloc.Alloc.allocate cl P
  if !(RegAlloc.check P P' maps && RegAlloc.frameOk cl.k cl.c P P') then none else
  [16, 17, 18].mapM fun y => (((maps.getD 1 #[]).getD 0 []).lookup y).map fun x => (RegAlloc.A64Reg.loc k x).toNat

-- The three word parameters of `clamp3` arrive in `x0 x1 x2`, the first three argument registers of
-- the standard convention, and the pins of caller-saved locations in slot order would put them
-- elsewhere.
#guard clamp3Regs (Compile.a64Cls oAbi0 (Compile.a64C oAbi0)) == some [0, 1, 2]
#guard clamp3Regs { Compile.a64Cls oAbi0 (Compile.a64C oAbi0) with
  pins := fun _ => [(16, 0), (17, 1), (18, 2), (0, 3)] } == some [4, 5, 6]

end Millipede.Tests.A64Abi

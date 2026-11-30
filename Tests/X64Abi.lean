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

Without the Core passes `callProg` keeps its calls, and `clamp3` reads its last parameter and its
memory address after a call, so both are copied at its entry; the image runs as the source, and the
same allocation without the copies is refused by the selector. A value that a call passes to a
parameter is allocated to the parameter's argument location, which saves moves. The three word
parameters of `clamp3` arrive in `rdi rsi rdx`, in System V order. A leaf function of `callProg`
needs no stack words, so its entry and return leave `rsp` alone. A call moves only the argument
words its callee reads at entry. A Lin program whose `main` reads a slot before writing it gets that
slot set to zero at `main`'s entry, so the backend accepts it, and the convention's check refuses it
without the zeros. Every call of `callProg` runs with `rsp` a multiple of 16, which the default
convention misses.
-/

namespace Millipede.Tests.X64Abi

open Millipede Millipede.Tests.Core Millipede.Tests.Lower Millipede.Tests.Lin Millipede.Tests.Top

/-- The options with the standard convention. -/
def oAbi : Compile.Options := { abi := true }

/-- Compiles `p` for x64 Linux with options `o`, loads and runs it for at most `fuel` steps. It
returns the final events, the instruction count, whether the machine halted, the deepest stack
and the instruction count at each event. -/
def runWith (o : Compile.Options) (oracle : Oracle) (p : Program) (fuel : Nat) :
    Option (List Event × Nat × Bool × Nat × List Nat) := do
  let b ← (compileWith o p x64Linux).toOption
  let s₀ ← x64Linux.fmt.load b.data.toList
  let (s, d, ats) ← runTrack x64Linux oracle (x64Linux.isa.sp s₀.regs) fuel (s₀, 0) 0 []
  pure (s.1.world.events, s.2, s.1.world.halted, d, ats)

/-- The check of `Tests.Top.agreesOn` under options `o`, against the source trace `ev` of the
step at which the source halts. -/
def agreesWith (o : Compile.Options) (oracle : Oracle) (p : Program) (fuel : Nat)
    (ev : Nat → List Event := p.events oracle) : Bool :=
  match runWith o oracle p fuel, haltStep oracle p 20 with
  | some (ev', instrs, halted, depth, ats), some k =>
    halted && ev' == ev k && instrs ≤ costUpTo x64Linux.costModel oracle p k &&
      eventsInBudget x64Linux.costModel oracle p ats && depth ≤ p.stackBytes x64Linux.frameModel
  | _, _ => false

/-- Whether the image under the standard convention differs from the one under the caller-saves
convention. -/
def differs (p : Program) : Bool :=
  match compileWith oAbi p x64Linux, compileWith { abi := false } p x64Linux with
  | .ok b, .ok b' => b.data != b'.data
  | _, _ => false

/-- The soundness theorem holds with the option set. -/
example : CompileSound.Statement (compileWith oAbi) x64Linux :=
  compileWith_sound_of_backend oAbi (x64Backend oAbi) (x64Backend_laws oAbi) rfl

#guard agreesWith oAbi oracle0 callProg 20000
#guard agreesWith oAbi histOracle callProg 20000
#guard differs callProg
-- The program compiles with every Core pass, without falling back.
#guard (compileWith { oAbi with fallback := false } callProg x64Linux).toBool
-- A wrong expected trace is noticed.
#guard !agreesWith oAbi histOracle callProg 20000 (fun k => (callProg.events histOracle k).drop 1)

/-- The options with the standard convention and no Core pass. -/
def oAbi0 : Compile.Options := { oAbi with opt := {}, fallback := false }

/-- The linearized program of `p` under options `o`, before the Lin passes. -/
def linAt (o : Compile.Options) (p : Program) : Lin.Prog :=
  match Compile.lowerAt (o.opt.optimize x64Linux.costModel x64Linux.frameModel p) with
  | .ok l => Compile.pre o (Lin.linearizeTab l.tab l.memBytes)
  | .error _ => default

/-- The x64 classes of options `o` without the entry copies and `main`'s zeros. -/
def noCopy (o : Compile.Options) : RegAlloc.Alloc.Classes :=
  { Compile.x64Cls o (Compile.x64C o) with entryCopy := false }

-- `clamp3` (function 1) copies its last parameter, in slot 18, and its memory address at entry.
#guard RegAlloc.Alloc.entryCopies (Compile.x64Cls oAbi0 6) (linAt oAbi0 callProg) 1 == [18, 0]
#guard agreesWith oAbi0 oracle0 callProg 20000
#guard agreesWith oAbi0 histOracle callProg 20000
/-- Selects the allocation of `callProg` with the classes `cl` under `oAbi0`. -/
def selWith (cl : RegAlloc.Alloc.Classes) : Bool :=
  ((RegAlloc.Alloc.alloc cl (linAt oAbi0 callProg)).bind fun Q =>
    X64.select (Compile.x64K oAbi0) (Compile.x64C oAbi0) Q oAbi0.selX64).toBool

-- Without the copies the parameter leaves its argument location, and the allocation or the
-- selection is refused.
#guard selWith (Compile.x64Cls oAbi0 (Compile.x64C oAbi0)) && !selWith (noCopy oAbi0)

-- Under the convention the allocator tries the caller-saved locations first for values live
-- across no call, whatever `callerFirst` says.
#guard oAbi0.allocCf == none && { oAbi0 with callerFirst := some true }.allocCf == none

/-- The number of instructions of `P` selected under `oAbi0`, or 0 when the selector refuses. -/
def selLen (P : Lin.Prog) : Nat :=
  match X64.select (Compile.x64K oAbi0) (Compile.x64C oAbi0) P oAbi0.selX64 with
  | .ok A => A.funs.foldl (fun m f => m + f.entry.length + (f.blocks.map List.length).sum) 0
  | .error _ => 0

/-- `callProg` allocated as the backend allocates it under `oAbi0`, with `callHint` set to `h`. -/
def allocHint (h : Bool) : Lin.Prog :=
  match RegAlloc.Alloc.alloc { Compile.x64Cls oAbi0 (Compile.x64C oAbi0) with
    callerFirst := oAbi0.allocCf, callHint := h } (linAt oAbi0 callProg) with
  | .ok Q => Q
  | .error _ => default

-- `callProg` has a leaf function that needs no stack words, so the image under the standard
-- convention runs it without moving `rsp`, and the runs above agree with the source.
#guard (allocHint true).funs.any (X64.frameless (Compile.x64K oAbi0) (Compile.x64C oAbi0))

-- A value passed to a callee's parameter takes the parameter's argument location, so the
-- selected code is shorter with the hint.
#guard 0 < selLen (allocHint true) && selLen (allocHint true) < selLen (allocHint false)

/-- The registers holding the word parameters at the entry of `clamp3` (function 1 of
`callProg`, three word parameters in slots 16, 17 and 18) when the backend's classes `cl` allocate
it under `oAbi0`, provided the checker accepts the allocation. -/
def clamp3Regs (cl : RegAlloc.Alloc.Classes) : Option (List X64.Reg) :=
  let k := Compile.x64K oAbi0
  let cl := { cl with callerFirst := oAbi0.allocCf }
  let P := RegAlloc.Alloc.prepare cl (linAt oAbi0 callProg)
  let (P', maps, _) := RegAlloc.Alloc.allocate cl P
  if !(RegAlloc.check P P' maps && RegAlloc.frameOk cl.k cl.c P P') then none else
  [16, 17, 18].mapM fun y => (((maps.getD 1 #[]).getD 0 []).lookup y).map (X64.loc k)

-- The three word parameters of `clamp3` arrive in `rdi rsi rdx`, the first three System V
-- argument registers, and the pins of caller-saved locations in slot order would put them in
-- `r8 r9 rcx`.
#guard clamp3Regs (Compile.x64Cls oAbi0 (Compile.x64C oAbi0)) == some [.rdi, .rsi, .rdx]
#guard clamp3Regs { Compile.x64Cls oAbi0 (Compile.x64C oAbi0) with
  pins := fun _ => [(16, 0), (17, 1), (18, 2), (0, 3)] } == some [.r8, .r9, .rcx]

-- A function with five word parameters takes them in `rdi rsi rdx rcx r8` and the address of
-- its memory region in `r9`.
#guard (Compile.x64Pins oAbi (Flat.FR + 5)).map (fun p => (p.1, X64.creg p.2)) ==
  [(16, .rdi), (17, .rsi), (18, .rdx), (19, .rcx), (20, .r8), (0, .r9)]

-- Of six argument words whose callee reads only location `k + 5`, the call moves one: the five
-- zeros are not loaded.
#guard ((X64.abiOps 5 6 { abi := true }).argLd 5 6 0 (· == 10)
  (List.replicate 5 (.imm 0) ++ [.slot 0])).map List.length == some 1
#guard ((X64.abiOps 5 6 { abi := true }).argLd 5 6 0 (fun _ => true)
  (List.replicate 5 (.imm 0) ++ [.slot 0])).map List.length == some 6

-- `useDiv`'s `main` reads a slot before writing it; with the zeros the backend accepts it, and
-- without them the convention's check refuses its allocation.
#guard (RegAlloc.Alloc.entryZeros (linOf useDiv)).getD (linOf useDiv).main [] != [] &&
  (((x64Backend oAbi).prep (linOf useDiv)).bind (x64Backend oAbi).select).toBool
#guard !((RegAlloc.Alloc.alloc (noCopy oAbi) (Compile.pre oAbi (linOf useDiv))).bind
  (RegAlloc.Live.abiCheck (noCopy oAbi))).toBool

/-- The values of `rsp` before each `call` of a run of `p` compiled for x64 Linux with options
`o`, for at most `fuel` steps. A step is a call when it lowers `rsp` by one word and leaves at
the new `rsp` the address of an instruction that follows the step's own, its return address. -/
def callSps (o : Compile.Options) (oracle : Oracle) (p : Program) (fuel : Nat) : Option (List UInt64) := do
  let b ← (compileWith o p x64Linux).toOption
  let s₀ ← x64Linux.fmt.load b.data.toList
  go fuel (s₀, 0) []
where
  go : Nat → x64Linux.sem.State → List UInt64 → Option (List UInt64)
    | 0, _, acc => some acc
    | fuel + 1, s, acc =>
      if s.1.world.halted then some acc
      else match x64Linux.sem.step oracle s with
        | none => none
        | some s' =>
          let sp := s.1.regs.gpr .rsp
          let rip := s.1.regs.rip
          let isCall := s'.1.regs.gpr .rsp = sp - 8 &&
            match X64.load64 s'.1.mem (sp - 8) with
            | some v => rip < v && v ≤ rip + 15
            | none => false
          go fuel s' (if isCall then acc ++ [sp] else acc)

/-- The residues modulo 16 of `rsp` at the calls of `callProg` compiled with options `o`. -/
def callResidues (o : Compile.Options) : Option (List Nat) :=
  (callSps o histOracle callProg 20000).map fun (l : List UInt64) => l.map (·.toNat % 16)

-- Under the standard convention every call of `callProg` is made with `rsp` a multiple of 16, at
-- each number of preserved locations. The default convention, which does not round frames, makes
-- calls with `rsp` 8 more than a multiple of 16 when it has no preserved location.
#guard [0, 1, 2, 3, 4, 5].all fun r => match callResidues { oAbi0 with regs := some r } with
  | some rs => !rs.isEmpty && rs.all (· == 0)
  | none => false
#guard (callResidues { oAbi0 with abi := false, regs := some 0 }).any (·.any (· != 0))

end Millipede.Tests.X64Abi

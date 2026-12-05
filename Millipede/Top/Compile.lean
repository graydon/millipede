module

public import Millipede.Top.Statement
public import Millipede.Compile.Certified
public import Millipede.Compile.Hoist
public import Millipede.Compile.AssembleProof
public import Millipede.Target.X64.Budget
public import Millipede.Object.Link
public import Millipede.Object.Elf.Laws
public import Millipede.Opt.Config
public import Millipede.Core.CloseCoh
public import Millipede.RegAlloc.Alloc
public import Millipede.RegAlloc.IdOps
public import Millipede.RegAlloc.Branch
public import Millipede.Compile.Unit
public import Millipede.Compile.LowerTab
public import Millipede.Core.SiteFacts
public import Millipede.Core.CohSig

@[expose] public section

/-!
# Targets, compiler options and the x64 register settings

`x64Linux` bundles the x64 ISA model, the Linux system-call model, the static ELF64 format with its
loader model, the cost model `X64.costModel` and the frame model `X64.frameModel`. `Compile.Options` holds the settings of one compile: the Core passes to run,
the register budget and the backend improvements that can be turned off.

The module compiler (`Mod.build`) reads these settings for each function of a module. Before
lowering it runs `Compile.checks`, which refuses a program that the borrow checker rejects or that
has a lens, constructor or split without a certificate of its law. The x64 register locations and
the argument registers of the standard C calling convention follow.
-/

namespace Millipede

/-- The x64 Linux target, which bundles the x64 ISA model, the Linux system-call ABI and static
ELF64. -/
def x64Linux : Target where
  name := "x64-linux"
  isa := X64.isa
  abi := X64.linux
  fmt := Elf.x64Linux X64.linux
  costModel := X64.costModel
  frameModel := X64.frameModel

namespace Compile

/-- The compiler's options. -/
structure Options where
  /-- the number of preserved register locations, at most `X64.maxK`; with 0 every location is a
  frame slot, and `none` takes the default `X64.kDefault` -/
  regs : Option Nat := none
  /-- let the allocator give one location to the values that copies make equal
  (`RegAlloc.Alloc.Classes.copies`), so that the moves between them select to no code; when
  `false`, two values live at the same point never share a location -/
  copies : Bool := true
  /-- rewrite the identity operations `op x, a, w` of Lin (`bor` by 0, `mul` by 1, …) to moves
  before the allocation (`RegAlloc.idOps`), so that `bor x, x, 0` and `mul i, i, 1` select to no
  code; when `false`, they are selected as operations, as before -/
  idOps : Bool := true
  /-- select a jump whose target the code reaches by falling through silent instructions, such as
  the jumps around an empty branch, as no code (`Sel.jumpSilent`); when `false`, every jump is
  selected as a jump, as before -/
  jumps : Bool := true
  /-- with allocation on, branch on the comparisons a condition was computed from and use the
  constants a slot is known to hold as operands (`RegAlloc.Branch.branches`), so that the
  allocator drops the definitions that only fed them; when `false`, a condition is computed into a
  slot and tested, as before -/
  branches : Bool := true
  /-- the Core passes, all of them by default -/
  opt : Opt.Config := Opt.Config.all
  /-- fall back to fewer passes when the pipeline refuses the optimised program; when `false`, the
  refusal is reported, which the test suites use -/
  fallback : Bool := true
deriving Repr, DecidableEq, Inhabited

/-- The selection options of the options. -/
def Options.sel (o : Options) : Sel.Flags := { jumps := o.jumps }

/-- The checks before lowering, which are the certificates of the building blocks and the borrow
checker. -/
def checks (p : Program) : Bool :=
  p.init.certified && p.step.certified && p.wf

/-- The refusal of a program that fails the checks before lowering. -/
def checksMsg : String :=
  "compile: a term the borrow checker rejects, or a lens, constructor or split without a certificate of its law"

end Compile

/-- The number of x64 preserved register locations under options `o`, at most `X64.maxK`, one for
each of `rbx r12 r13 r14 r15`. -/
def Compile.x64K (o : Compile.Options) : Nat := min (o.regs.getD X64.kDefault) X64.maxK

/-- The caller-saved register locations of x64, all six of them, so that every argument register
of the standard convention is a location. -/
def Compile.x64C (_o : Compile.Options) : Nat := X64.cDefault

/-- The parameters an allocator fixes to argument locations under the standard convention in a
function whose calls pass `w` words, where argument word `j` is in caller-saved location
`k + L[j]` and `c` caller-saved locations exist. A call passes `Flat.FR` fixed words and then the
callee's `q = w - Flat.FR` argument words, and the lowering puts argument word `j` in slot
`Flat.FR + j`, which takes argument location `j`, as in C. Slot 0 is not pinned, because every
callee sets its base pointer itself. A pin whose location is not among the `c` is dropped. -/
def Compile.abiPins (L : List Nat) (c w : Nat) : List (Nat × Nat) :=
  let q := w - Flat.FR
  ((List.range q).map fun j => (Flat.FR + j, L.getD j c)).filter fun p => p.2 < c

/-- The caller-saved locations of the System V argument registers `rdi rsi rdx rcx r8 r9` on
x64, whose caller-saved registers are `r8 r9 rcx rdi rsi rdx` in order. -/
def Compile.x64Args : List Nat := [3, 4, 5, 2, 0, 1]

/-- The parameters the x64 allocator fixes to argument locations in a function whose calls pass
`w` words. -/
def Compile.x64Pins (o : Compile.Options) (w : Nat) : List (Nat × Nat) :=
  Compile.abiPins Compile.x64Args (Compile.x64C o) w

/-- The known targets, which `mpc --target` and `MP_TARGET` accept by name. -/
def targets : List Target := [x64Linux]

/-- The target named `n`, or `none` for an unknown name, which every driver refuses. -/
def Target.ofName? (n : String) : Option Target := targets.find? (·.name == n)

/-- The target that a driver option or `MP_TARGET` names. When the option is absent it is
`x64Linux`, and a name that is not a known target's is refused rather than replaced by a
default. -/
def Target.ofOption (v : Option String) : Except String Target :=
  match v with
  | none => .ok x64Linux
  | some n => match Target.ofName? n with
    | some t => .ok t
    | none => .error s!"unknown target '{n}' (known: {", ".intercalate (targets.map (·.name))})"

end Millipede

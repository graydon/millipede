module

public import Millipede.Top.Statement
public import Millipede.Compile.LowerLawful
public import Millipede.Compile.Hoist
public import Millipede.Compile.AssembleProof
public import Millipede.Target.X64.Budget
public import Millipede.Object.Link
public import Millipede.Object.Elf.Laws
public import Millipede.Target.A64.Select
public import Millipede.Opt.Config
public import Millipede.Core.CloseCoh
public import Millipede.RegAlloc.Alloc
public import Millipede.RegAlloc.A64Reg
public import Millipede.RegAlloc.IdOps
public import Millipede.RegAlloc.Branch
public import Millipede.Compile.Unit
public import Millipede.Compile.LowerTabFold
public import Millipede.Target.X64.Windows
public import Millipede.Target.A64.MacLib
public import Millipede.Target.RV64.Backend
public import Millipede.Opt.TabOpt
public import Millipede.Compile.WfTab

@[expose] public section

/-!
# The compiler, its backends and targets

`compile p t` runs one pipeline for every program:

```
Program --checks--> --lower--> Flat.Prog --hoist--> Flat.Tab.Prog
        --linearize (data region [0, memBytes))--> Lin.Prog --allocate (validated)--> Lin.Prog
        --select--> Asm.Prog (bss mp_mem) --budget check--> --assemble--> Obj --link--> Image
        --write (ELF)--> bytes
```

Before lowering, the Core passes of `o.opt` rewrite the program, and the soundness theorem speaks
of the source program. `Flat.lower` places values in byte memory, except small values that are
never borrowed, which live in frame slots. The root lives in static storage, at Lin address 0,
and each reactor step runs on it. Every pass that can refuse returns `Except String`, and
`compile` returns the first refusal and never emits anything else.

The compiler is split after lowering into a frontend and a backend. `Compile.front o p t` runs the
checks, the Core passes and `lower`, and gives the candidates of a `Compile.Code`, each the Flat
program of one configuration of Core passes, and `Compile.back o t` compiles the first candidate
that the backend accepts. `compileRun` is the second applied to the first, and a compilation
unit, which holds the candidates as data, carries them from one to the other through a file.

The passes after lowering form a `Backend`, which bundles the Lin passes before selection,
instruction selection, the budget check, the assembler and the linker settings, while the ELF
writer belongs to the target. Compiled code runs the Lin passes, the selection, the budget check and
the linker settings through `Backend.run`, which shares one selection between them, and a
`@[csimp]` lemma proves the pipeline equal. `backends o` registers one backend per target, and
`compileWith o p t` runs the backend registered under `t.name` and refuses every other target.
The Lin pass before selection is validated register allocation. An untrusted allocator renames
every frame slot to a location of a smaller frame, a checker validates the proposal, and a refused
proposal leaves the program as it was.

`compile` refuses, with a message, a program that the borrow checker rejects, that has a lens,
constructor or split without a certificate of its law, or that uses a construct outside the
fragment the memory lowering supports. It also refuses a program whose static memory does not
fit the address space, whose selected code needs more instructions per reactor step than the
target's cost model charges, that calls an extern the selector does not cover, or that exceeds
the size limits of the assembler and the linker. The stack bound and the frame discipline of the
lowered code are theorems, so they need no check. The linker enters at `main`'s symbol and asks
for exactly the Lin stack bound as the stack size, which the ELF writer records in
`PT_GNU_STACK`.

`x64Linux` bundles the x64 ISA model, the Linux system-call model, the static ELF64 format with its
loader model, the cost model `X64.costModel` and the frame model `X64.frameModel`, and `arm64Linux`
does the same for arm64. The soundness theorem is proved once for every lawful backend in
`Top/Sound.lean`. `x64Windows` selects with the x64 selector on the Windows platform of `X64.Win`,
and `arm64MacOS` with the arm64 register selector on the macOS platform of `A64.MacLib`. On both
platforms a system call is a call of a routine that the platform adds, which calls the system
library. Their soundness is described in `Top/Platforms.lean`.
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

/-- The arm64 Linux target, which bundles the arm64 ISA model, the Linux system-call ABI and static
ELF64 with 64 KiB layout pages. -/
def arm64Linux : Target where
  name := "arm64-linux"
  isa := A64.isa
  abi := A64.linux
  fmt := Elf.a64Linux A64.linux
  costModel := A64.costModel
  frameModel := A64.frameModel

/-- The RV64 Linux target, which bundles the RV64 ISA model, the Linux system-call ABI and static
ELF64 with 4 KiB pages. -/
def rv64Linux : Target where
  name := "rv64-linux"
  isa := RV64.isa
  abi := RV64.linux
  fmt := Elf.rv64Linux RV64.linux
  costModel := RV64.costModel
  frameModel := RV64.Select.frameModel

/-- A backend, which is what `compile` runs for one target after lowering. It holds the passes
before selection, instruction selection into an assembly program of its symbolic layer `arch`, the
budget check at the target's cost model with its refusal message, the architecture's part of the
assembler and the linker settings, all applied to the program that `prep` made of the linearized
one, when `prep` accepts it. The ELF writer is the target's `fmt.write`, and `Backend.Laws` is what
a backend proves. -/
structure Backend where
  target : Target
  arch : Asm.Arch
  /-- the Lin passes before selection, which perform validated register allocation and refuse the
  program when the checker refuses the allocation -/
  prep : Lin.Prog → Except String Lin.Prog
  select : Lin.Prog → Except String (Asm.Prog arch)
  /-- the budget check of the selected code at `target.costModel` -/
  budgetOk : Lin.Prog → Bool
  budgetMsg : String
  asm : Asm.Assembler arch
  linkConfig : Lin.Prog → Link.Config
/-- The assembler of backend `B`, which assembles a whole program into one object. -/
abbrev Backend.assemble (B : Backend) (A : Asm.Prog B.arch) : Except String Obj :=
  Asm.assemble B.asm A

namespace Compile

/-- The compiler's options. -/
structure Options where
  /-- the number of register locations, at most 14 on arm64 and 6 on x64; with 0 every location is
  a frame slot, and `none` takes each target's default, `X64.kDefault` or `A64Reg.kDefault` -/
  regs : Option Nat := none
  /-- the allocator's order of register classes: `some false` (the default, which executes fewer
  instructions on the high-pressure functions of doc/measurements.md) tries the preserved
  locations first for every value, `some true` the caller-saved ones, and `none` the caller-saved
  ones first exactly for the values live across no call; under `abi` the allocator takes `none`
  whatever this field says (`Options.allocCf`) -/
  callerFirst : Option Bool := some false
  /-- let the allocator give one location to the values that copies make equal
  (`RegAlloc.Alloc.Classes.copies`), so that the moves between them select to no code; when
  `false`, two values live at the same point never share a location -/
  copies : Bool := true
  /-- access the data region with displacement forms: `[address + off]` on x64, `[a, #off]` on
  arm64 and `off(a)` on RV64; when `false`, every access computes its address into a scratch
  register -/
  memBase : Bool := true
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
  /-- on x64, arm64 and RV64 Linux, select calls under the standard convention, in which a callee
  saves the preserved registers its code writes and the allocator places parameter `i` in argument
  location `k + i`; when `false`, the caller keeps its values across a call itself -/
  abi : Bool := true
deriving Repr, DecidableEq, Inhabited

/-- The allocator's order of register classes under the options: `callerFirst`, or `none` under
`abi`, because under the standard convention a function saves and restores each preserved
register it writes, so a value live across no call is cheaper in a caller-saved register. -/
def Options.allocCf (o : Options) : Option Bool := if o.abi then none else o.callerFirst

/-- The options with the old calling convention, which the Windows and macOS backends use. -/
def Options.noAbi (o : Options) : Options := { o with abi := false }

/-- The selection options of the options. -/
def Options.sel (o : Options) : Sel.Flags := { memBase := o.memBase, jumps := o.jumps }

/-- The selection options of x64 Linux, which are `sel` with the standard convention when `abi`
is set. -/
def Options.selX64 (o : Options) : Sel.Flags := { o.sel with abi := o.abi }

/-- The selection options of arm64 Linux, which are `sel` with the standard convention when `abi`
is set. -/
def Options.selA64 (o : Options) : Sel.Flags := { o.sel with abi := o.abi }

/-- The selection options of RV64 Linux, which are `sel` with the standard convention when `abi`
is set. -/
def Options.selRV64 (o : Options) : Sel.Flags := { o.sel with abi := o.abi }

/-- The Lin passes before the allocation: the identity operations as moves (`Options.idOps`),
then the branches on comparisons (`Options.branches`). -/
def pre (o : Options) (P : Lin.Prog) : Lin.Prog :=
  let P := if o.idOps then RegAlloc.idOps P else P
  if o.branches then RegAlloc.Branch.branches P else P

/-- The Lin passes of the options: `pre`, then validated allocation with the register classes `cl`
in the allocator's order of classes and with the copies of the options. The passes refuse the
program when the checker refuses the allocation. -/
def prep (o : Options) (cl : RegAlloc.Alloc.Classes) (P : Lin.Prog) : Except String Lin.Prog :=
  RegAlloc.Alloc.alloc { cl with callerFirst := o.allocCf, copies := o.copies } (pre o P)

/-- The linker settings for a selected x64 Lin program, which enter at `main`'s symbol and reserve
the static stack bound. -/
def linkConfig (P : Lin.Prog) : Link.Config :=
  Link.Config.x64Linux (X64.fnSym P.main) (P.stackBytes X64.frameModel)

/-- The linker settings for arm64, which enter at `main`'s symbol and reserve the static stack
bound. -/
def linkConfigA64 (P : Lin.Prog) : Link.Config :=
  Link.Config.a64Linux (Sel.fnSym P.main) (P.stackBytes A64.frameModel)

/-- The x64 linker settings for code selected with `k` preserved and `c` caller-saved register
locations, whose frames have no word for a caller-saved location: the stack bound under
`X64.frameModel.words k c`. -/
def linkConfigW (k c : Nat) (P : Lin.Prog) : Link.Config :=
  Link.Config.x64Linux (X64.fnSym P.main) (P.stackBytes (X64.frameModel.words k c))

/-- The arm64 linker settings for code selected with `k` preserved and `c` caller-saved register
locations: the stack bound under `A64.frameModel.words k c`. -/
def linkConfigA64W (k c : Nat) (P : Lin.Prog) : Link.Config :=
  Link.Config.a64Linux (Sel.fnSym P.main) (P.stackBytes (A64.frameModel.words k c))

/-- The RV64 linker settings for code selected with `k` preserved and `c` caller-saved register
locations: the stack bound under `RV64.Select.frameModel.words k c`. -/
def linkConfigRV64W (k c : Nat) (P : Lin.Prog) : Link.Config :=
  Link.Config.rv64Linux (Sel.fnSym P.main) (P.stackBytes (RV64.Select.frameModel.words k c))

/-- The checks before lowering, which are the certificates of the building blocks and the borrow
checker. -/
def checks (p : Program) : Bool :=
  p.init.certified && p.step.certified && p.wf

/-- The pipeline of backend `B` from a Flat program in table form with `M` bytes of static memory
up to the linked image. It linearizes, runs `B.prep` and `B.select`, checks the instruction
budget, assembles and links. -/
def backendOf (B : Backend) (tp : Flat.Tab.Prog) (M : Nat) : Except String Image := do
  let P ← B.prep (Lin.linearizeTab tp M)
  let A ← B.select P
  if B.budgetOk P = false then throw B.budgetMsg
  let obj ← B.assemble A
  Link.link (B.linkConfig P) [obj]

/-- The refusal of a program that fails the checks before lowering. -/
def checksMsg : String :=
  "compile: a term the borrow checker rejects, or a lens, constructor or split without a certificate of its law"

/-- The frontend's pipeline for one program: the checks before lowering, then `lower`, whose
callees are hoisted into a table. -/
def lowerAt (p : Program) : Except String Lowered := do
  if checks p = false then throw checksMsg
  let fp ← Flat.lower p
  pure ⟨Flat.hoist fp, p.memBytes⟩

/-- `checks` with each callee of the table `T` visited once. -/
def checksT (T : FnTable) (p : Program) : Bool := Flat.certifiedP T p && p.wfT T

theorem checksT_eq {T : FnTable} {p : Program} (h : p.Coh T) : checksT T p = checks p := by
  simp only [checksT, checks, Flat.certifiedP_eq h, Program.wfT_eq h]

/-- `lowerAt` with each named function of the table `T` lowered once. -/
def lowerAtT (T : FnTable) (p : Program) : Except String Lowered := do
  if checksT T p = false then throw checksMsg
  let tp ← Flat.lowerTab T p
  pure ⟨tp, Flat.memBytesT T p⟩

theorem lowerAtT_eq {T : FnTable} {p : Program} (h : p.Coh T) : lowerAtT T p = lowerAt p := by
  unfold lowerAtT lowerAt
  rw [checksT_eq h, Flat.lowerTab_eq h, Flat.memBytesT_eq h]
  cases Flat.lower p <;> rfl

/-- `lowerAt` on the program of an optimiser state. -/
def lowerAtSt {costModel : CostModel} {frameModel : FrameModel} : Opt.OptSt costModel frameModel → Except String Lowered
  | .tab tp _ => lowerAtT tp.table tp.prog
  | .inl ip => match ip.tab0 with
    | some tp => lowerAtT tp.1.table tp.1.prog
    | none => lowerAt (Opt.inlProg ip.nl ip.tp.prog)
  | .plain q => lowerAt q

theorem lowerAtSt_eq {costModel : CostModel} {frameModel : FrameModel} (s : Opt.OptSt costModel frameModel) :
    lowerAtSt s = lowerAt s.prog := by
  cases s with
  | tab tp => exact lowerAtT_eq tp.coh
  | inl ip =>
    simp only [lowerAtSt, Opt.OptSt.prog]
    split
    · rename_i tp _; rw [lowerAtT_eq tp.1.coh, tp.2]
    · rfl
  | plain => rfl

/-- The backend's pipeline for one lowered program, from `backendOf` up to the file contents. -/
def backOf (B : Backend) (l : Lowered) : Except String (List UInt8) := do
  let img ← backendOf B l.tab l.memBytes
  B.target.fmt.write img

/-- The pipeline of backend `B` up to the file contents. -/
def bytesOf (B : Backend) (p : Program) : Except String (List UInt8) :=
  (lowerAt p).bind (backOf B)

end Compile

/-- The number of x64 preserved register locations under options `o`. `r15` is reserved, so at
most five remain. -/
def Compile.x64K (o : Compile.Options) : Nat := min (o.regs.getD X64.kDefault) (X64.maxK - 1)

/-- The caller-saved register locations of x64, all six of them, so that every argument register
of the standard convention is a location. -/
def Compile.x64C (_o : Compile.Options) : Nat := X64.cDefault

/-- The parameters an allocator fixes to argument locations under the standard convention in a
function whose calls pass `w` words, where argument word `j` is in caller-saved location
`k + L[j]` and `c` caller-saved locations exist. A call passes `Flat.FR` fixed words and then the
callee's `q = w - Flat.FR` word parameters, and the lowering puts word parameter `j`, counted
from the first in the source, in slot `Flat.FR + j` and the address of the callee's memory
region in slot 0. Parameter `j` takes argument word `j`, as in C, and the address the next one.
A pin whose location is not among the `c` is dropped. -/
def Compile.abiPins (L : List Nat) (c w : Nat) : List (Nat × Nat) :=
  let q := w - Flat.FR
  (((List.range q).map fun j => (Flat.FR + j, L.getD j c)) ++ [(0, L.getD q c)]).filter
    fun p => p.2 < c

/-- The caller-saved locations of the System V argument registers `rdi rsi rdx rcx r8 r9` on
x64, whose caller-saved registers are `r8 r9 rcx rdi rsi rdx` in order. -/
def Compile.x64Args : List Nat := [3, 4, 5, 2, 0, 1]

/-- The parameters the x64 allocator fixes to argument locations under the standard convention
in a function whose calls pass `w` words, and none otherwise. -/
def Compile.x64Pins (o : Compile.Options) (w : Nat) : List (Nat × Nat) :=
  if o.abi then Compile.abiPins Compile.x64Args (Compile.x64C o) w else []

/-- The x64 register classes with `c` caller-saved register locations under options `o`. Under
the standard convention the parameters are pinned to their argument locations, a parameter live
after a call is copied at its function's entry, a function's slots read before written in which
every call passes zero are zeroed at its entry, and a function may read only argument locations
at entry. -/
def Compile.x64Cls (o : Compile.Options) (c : Nat) : RegAlloc.Alloc.Classes :=
  let cl := X64.cls (Compile.x64K o) c (if c = 0 then fun _ => [] else Compile.x64Pins o)
  if o.abi then
    { cl with
      entryCopy := true
      argWords := some (Compile.x64Args.filter (· < Compile.x64C o)) }
  else cl

/-- `x` after the check `chk`, which passes `x` on when the check passes. -/
def Compile.guarded {ε α : Type} (chk : Except ε Unit) (x : Except ε α) : Except ε α :=
  chk.bind fun _ => x

theorem Compile.guarded_ok {ε α : Type} {chk : Except ε Unit} {x : Except ε α} {a : α}
    (h : Compile.guarded chk x = .ok a) : x = .ok a := by
  cases chk <;> simp_all [Compile.guarded, Except.bind]

theorem Compile.guarded_isOk {ε α : Type} {chk : Except ε Unit} {x : Except ε α}
    (h : (Compile.guarded chk x).isOk = true) : x.isOk = true := by
  cases chk <;> simp_all [Compile.guarded, Except.bind, Except.isOk, Except.toBool]

@[simp] theorem Compile.x64Cls_k (o : Compile.Options) (c : Nat) :
    (Compile.x64Cls o c).k = Compile.x64K o := by
  unfold Compile.x64Cls; cases o.abi <;> rfl

@[simp] theorem Compile.x64Cls_c (o : Compile.Options) (c : Nat) : (Compile.x64Cls o c).c = c := by
  unfold Compile.x64Cls; cases o.abi <;> rfl

/-- The check of the standard convention on an allocated program `P`, which passes when `o.abi`
is off: every function reads at most the `x64C o` argument locations at entry. -/
def Compile.x64AbiOk (o : Compile.Options) (P : Lin.Prog) : Except String Unit :=
  RegAlloc.Live.abiCheck (Compile.x64Cls o (Compile.x64C o)) P

/-- The Lin passes of the x64 backend: allocation at `(x64K o, x64C o)`. -/
def Compile.x64Prep (o : Compile.Options) : Lin.Prog → Except String Lin.Prog :=
  Compile.prep o (Compile.x64Cls o (Compile.x64C o))

/-- The x64 backend, which allocates with `x64K o` preserved and `x64C o` caller-saved register
locations, selects at those locations with `X64.select`, checks its budget at `X64.costModel`, and
assembles with `X64.asm`. -/
def x64Backend (o : Compile.Options := {}) : Backend where
  target := x64Linux
  arch := X64.arch
  prep := Compile.x64Prep o
  select P := Compile.guarded (Compile.x64AbiOk o P)
    (X64.select (Compile.x64K o) (Compile.x64C o) P o.selX64)
  budgetOk P := X64.budgetAt (Compile.x64K o, Compile.x64C o) X64.costModel P o.selX64
  budgetMsg := "compile: the selected code needs more instructions per reactor step than the cost model X64.costModel charges"
  asm := X64.asm
  linkConfig P := Compile.linkConfigW (Compile.x64K o) (Compile.x64C o) P

/-- The preserved register locations of arm64 under options `o`. Under the standard convention
`x28` is reserved, so at most nine remain. -/
def Compile.a64K (o : Compile.Options) : Nat :=
  min (o.regs.getD RegAlloc.A64Reg.kDefault) (if o.abi then 9 else 10)

/-- The caller-saved register locations of arm64, all fourteen of them, so that every argument
register of the standard convention is a location. -/
def Compile.a64C (_o : Compile.Options) : Nat := RegAlloc.A64Reg.cDefault

/-- The caller-saved locations of the argument registers `x0 … x5` on arm64, whose caller-saved
registers are `x4 … x7`, `x10 … x14`, `x8` and `x0 … x3` in order. -/
def Compile.a64Args : List Nat := [10, 11, 12, 13, 0, 1]

/-- The parameters the arm64 allocator fixes to argument locations under the standard convention
in a function whose calls pass `w` words, and none otherwise. -/
def Compile.a64Pins (o : Compile.Options) (w : Nat) : List (Nat × Nat) :=
  if o.abi then Compile.abiPins Compile.a64Args (Compile.a64C o) w else []

/-- The arm64 register classes with `c` caller-saved register locations under options `o`. Under
the standard convention the parameters are pinned to their argument locations, a parameter live
after a call is copied at its function's entry, a function's slots read before written in which
every call passes zero are zeroed at its entry, and a function may read only argument locations
at entry. -/
def Compile.a64Cls (o : Compile.Options) (c : Nat) : RegAlloc.Alloc.Classes :=
  let cl := RegAlloc.A64Reg.cls (Compile.a64K o) c (if c = 0 then fun _ => [] else Compile.a64Pins o)
  if o.abi then
    { cl with
      entryCopy := true
      argWords := some (Compile.a64Args.filter (· < Compile.a64C o)) }
  else cl

@[simp] theorem Compile.a64Cls_c (o : Compile.Options) (c : Nat) : (Compile.a64Cls o c).c = c := by
  unfold Compile.a64Cls; cases o.abi <;> rfl

@[simp] theorem Compile.a64Cls_k (o : Compile.Options) (c : Nat) :
    (Compile.a64Cls o c).k = Compile.a64K o := by
  unfold Compile.a64Cls; cases o.abi <;> rfl

/-- The check of the standard convention on an allocated program `P` for arm64, which passes when
`o.abi` is off. -/
def Compile.a64AbiOk (o : Compile.Options) (P : Lin.Prog) : Except String Unit :=
  RegAlloc.Live.abiCheck (Compile.a64Cls o (Compile.a64C o)) P

/-- The Lin passes of the arm64 backend: allocation at `(a64K o, a64C o)`. -/
def Compile.a64Prep (o : Compile.Options) : Lin.Prog → Except String Lin.Prog :=
  Compile.prep o (Compile.a64Cls o (Compile.a64C o))

/-- The arm64 backend, which allocates with `a64K o` preserved and `a64C o` caller-saved register
locations, selects at those locations with `A64Reg.select`, checks its budget at `A64.costModel`,
and assembles with the word assembler. -/
def a64Backend (o : Compile.Options := {}) : Backend where
  target := arm64Linux
  arch := A64.arch
  prep := Compile.a64Prep o
  select P := Compile.guarded (Compile.a64AbiOk o P)
    (RegAlloc.A64Reg.select (Compile.a64K o) (Compile.a64C o) P o.selA64)
  budgetOk P := RegAlloc.A64Reg.budgetAt (Compile.a64K o, Compile.a64C o) P o.selA64
  budgetMsg := "compile: the selected code needs more instructions per reactor step than the cost model A64.costModel charges"
  asm := A64.asm
  linkConfig P := Compile.linkConfigA64W (Compile.a64K o) (Compile.a64C o) P

/-- The preserved register locations of RV64 under options `o`. Under the standard convention
`s11` and `s0` are reserved, so at most ten remain. -/
def Compile.rv64K (o : Compile.Options) : Nat :=
  min (o.regs.getD RV64.Select.kDefault) (if o.abi then 10 else 12)

/-- The caller-saved register locations of RV64, all ten of them, so that every argument register
of the standard convention is a location. -/
def Compile.rv64C (_o : Compile.Options) : Nat := RV64.Select.cDefault

/-- The caller-saved locations of the argument registers `a0 … a5` on RV64, whose caller-saved
registers are `t5 t6`, `a4 … a7` and `a0 … a3` in order. -/
def Compile.rv64Args : List Nat := [6, 7, 8, 9, 2, 3]

/-- The parameters the RV64 allocator fixes to argument locations under the standard convention
in a function whose calls pass `w` words, and none otherwise. -/
def Compile.rv64Pins (o : Compile.Options) (w : Nat) : List (Nat × Nat) :=
  if o.abi then Compile.abiPins Compile.rv64Args (Compile.rv64C o) w else []

/-- The RV64 register classes with `c` caller-saved register locations under options `o`. Under
the standard convention the parameters are pinned to their argument locations, a parameter live
after a call is copied at its function's entry, a function's slots read before written in which
every call passes zero are zeroed at its entry, and a function may read only argument locations
at entry. -/
def Compile.rv64Cls (o : Compile.Options) (c : Nat) : RegAlloc.Alloc.Classes :=
  let cl := RV64.Select.cls (Compile.rv64K o) c (if c = 0 then fun _ => [] else Compile.rv64Pins o)
  if o.abi then
    { cl with
      entryCopy := true
      argWords := some (Compile.rv64Args.filter (· < Compile.rv64C o)) }
  else cl

@[simp] theorem Compile.rv64Cls_c (o : Compile.Options) (c : Nat) : (Compile.rv64Cls o c).c = c := by
  unfold Compile.rv64Cls; cases o.abi <;> rfl

@[simp] theorem Compile.rv64Cls_k (o : Compile.Options) (c : Nat) :
    (Compile.rv64Cls o c).k = Compile.rv64K o := by
  unfold Compile.rv64Cls; cases o.abi <;> rfl

/-- The check of the standard convention on an allocated program `P` for RV64, which passes when
`o.abi` is off. -/
def Compile.rv64AbiOk (o : Compile.Options) (P : Lin.Prog) : Except String Unit :=
  RegAlloc.Live.abiCheck (Compile.rv64Cls o (Compile.rv64C o)) P

/-- The Lin passes of the RV64 backend: allocation at `(rv64K o, rv64C o)`. -/
def Compile.rv64Prep (o : Compile.Options) : Lin.Prog → Except String Lin.Prog :=
  Compile.prep o (Compile.rv64Cls o (Compile.rv64C o))

/-- The RV64 backend, which allocates with `rv64K o` preserved and `rv64C o` caller-saved register
locations, selects at those locations with `RV64.Select.select`, checks its budget at
`RV64.costModel`, and assembles with `RV64.asm`. -/
def rv64Backend (o : Compile.Options := {}) : Backend where
  target := rv64Linux
  arch := RV64.arch
  prep := Compile.rv64Prep o
  select P := Compile.guarded (Compile.rv64AbiOk o P)
    (RV64.Select.select (Compile.rv64K o) (Compile.rv64C o) P o.selRV64)
  budgetOk P := RV64.Select.budgetOk (Compile.rv64K o) (Compile.rv64C o) P o.selRV64
  budgetMsg := "compile: the selected code needs more instructions per reactor step than the cost model RV64.costModel charges"
  asm := RV64.asm
  linkConfig P := Compile.linkConfigRV64W (Compile.rv64K o) (Compile.rv64C o) P

/-- The x64 Windows target, which bundles the x64 ISA model, the Windows process model
`X64.Win.windows`, PE32+ with the process model of `X64.Win.fmt`, and the cost and frame models
of x64 with the system-call routine added. -/
def x64Windows : Target where
  name := "x64-windows"
  isa := X64.isa
  abi := X64.Win.windows
  fmt := X64.Win.fmt
  costModel := X64.Win.costModel
  frameModel := X64.Win.frameModel

/-- The arm64 macOS target, which bundles the arm64 ISA model, the process model
`A64.MacLib.macos`, Mach-O with the GOT and the model of libSystem, and the cost and frame models
of arm64 with the system-call routine added. -/
def arm64MacOS : Target where
  name := "arm64-macos"
  isa := A64.isa
  abi := A64.MacLib.macos
  fmt := A64.MacLib.fmt
  costModel := A64.MacLib.costModel
  frameModel := A64.frameModel

/-- The Lin passes of the x64 Windows backend: allocation at `(x64K o, x64C o)` under the
caller-saves convention. -/
def Compile.x64WinPrep (o : Compile.Options) : Lin.Prog → Except String Lin.Prog :=
  Compile.prep o.noAbi (X64.cls (Compile.x64K o) (Compile.x64C o))

/-- The x64 Windows backend with routine settings `rt`, which is the x64 backend with the
selector's platform `X64.Win.plat rt`: a system call is `call mp_win_sys`, the start function and
the routine follow the selected functions, the start function is the entry, the budget is checked
at `X64.Win.costModel`, and the program is linked by `X64.Win.linkConfig` with the routine's stack
added. It calls under the caller-saves convention whatever `o.abi` says. -/
def winBackend (o : Compile.Options := {}) (rt : X64.Win.Rt := {}) : Backend where
  target := x64Windows
  arch := X64.arch
  prep := Compile.x64WinPrep o
  select P := (X64.select (Compile.x64K o) (Compile.x64C o) P o.sel (X64.Win.plat rt)).map
    X64.Win.startMain
  budgetOk P := X64.budgetOk (Compile.x64K o) (Compile.x64C o) X64.Win.costModel P o.sel (X64.Win.plat rt)
  budgetMsg := "compile: the selected code needs more instructions per reactor step than the cost model X64.Win.costModel charges"
  asm := X64.asm
  linkConfig P := X64.Win.linkConfig
    ((Compile.linkConfigW (Compile.x64K o) (Compile.x64C o) P).stackSize + X64.Win.sysStack)

/-- The Lin passes of the arm64 macOS backend: allocation at `(a64K o, a64C o)` under the
caller-saves convention. -/
def Compile.a64MacPrep (o : Compile.Options) : Lin.Prog → Except String Lin.Prog :=
  Compile.prep o.noAbi (RegAlloc.A64Reg.cls (Compile.a64K o.noAbi) (Compile.a64C o))

/-- The arm64 macOS backend with routine settings `rt`, which is the arm64 backend with the
selector's platform `A64.MacLib.plat rt`: a system call is `bl mp_mac_sys`, the routine and the
start function follow the selected functions, the start function is the entry, the budget is checked
at `A64.MacLib.costModel`, and the program is linked by `A64.MacLib.linkConfig`. It calls under the
caller-saves convention whatever `o.abi` says. -/
def macBackend (o : Compile.Options := {}) (rt : A64.MacLib.Rt := {}) : Backend where
  target := arm64MacOS
  arch := A64.arch
  prep := Compile.a64MacPrep o
  select P := (RegAlloc.A64Reg.select (Compile.a64K o.noAbi) (Compile.a64C o) P o.sel (A64.MacLib.plat rt)).map
    A64.MacLib.startMain
  budgetOk P := RegAlloc.A64Reg.budgetOk (Compile.a64K o.noAbi) (Compile.a64C o) P o.sel (A64.MacLib.plat rt)
    A64.MacLib.costModel
  budgetMsg := "compile: the selected code needs more instructions per reactor step than the cost model A64.MacLib.costModel charges"
  asm := A64.asm
  linkConfig P := A64.MacLib.linkConfig (Compile.linkConfigA64W
    (Compile.a64K o.noAbi) (Compile.a64C o) P).stackSize

/-- The backends, one per target name. -/
def backends (o : Compile.Options := {}) : List Backend :=
  [x64Backend o, a64Backend o, winBackend o, macBackend o, rv64Backend o]

/-- The backend of a target, which is the one registered under its name. -/
def Backend.of? (t : Target) (o : Compile.Options := {}) : Option Backend :=
  (backends o).find? (·.target.name == t.name)

/-- The known targets, which `mpc --target`, `MP_TARGET` and `#mp_compile` accept by name. -/
def targets : List Target := (backends).map (·.target)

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

/-- The backend's pipeline on the first of the candidates `cs` whose lowered program, given by
`get`, it accepts, with that candidate's configuration. It returns `e` when there is no candidate
and the last refusal when it accepts none. -/
def Compile.runCands {β : Type} (get : β → Except String Compile.Lowered) (B : Backend) :
    List (Opt.Config × β) → Except String (List UInt8 × Opt.Config) →
    Except String (List UInt8 × Opt.Config)
  | [], e => e
  | (c, l) :: cs, _ => match (get l).bind (Compile.backOf B) with
    | .ok bs => .ok (bs, c)
    | .error e => Compile.runCands get B cs (.error e)

/-- The frontend of the compiler with options `o` for target `t`, which gives the candidates that
the backend tries in turn. When `o` enables no pass, or the source fails the checks before
lowering, the one candidate is the source. Otherwise the first candidate is the program optimised
by the passes of `o`, followed when `o.fallback` holds by the program optimised by ever shorter
prefixes of them, down to the source. A refusal of the optimised program is reported as such when
there is no fallback. Each candidate is lowered when the backend first asks for it. -/
def Compile.front (o : Compile.Options) (p : Program) (t : Target) :
    Compile.Code (Thunk (Except String Compile.Lowered)) :=
  if o.opt.passes.isEmpty || !Compile.checks p then
    ⟨[(Opt.Config.none, ⟨fun _ => Compile.lowerAt p⟩)], false⟩
  else
    ⟨(o.opt :: if o.fallback then o.opt.prefixes else []).map
      fun c => (c, ⟨fun _ => Compile.lowerAt (c.optimize t.costModel t.frameModel p)⟩), !o.fallback⟩

/-- `Compile.front` for a program over a library. It lowers the library program's closed program,
in which a call by name carries its callee's closed body, through the table of the library, so
that each function of the library is lowered once per key of its call sites and each call of it
becomes a call of that function. A candidate without Core passes is lowered by `lowerAtT`, and an
optimised candidate is optimised and lowered with each function of the table visited once while
the program stays in a table. -/
def Compile.frontL (o : Compile.Options) {p : Program} (t : Target) (l : Compile.Lib p) :
    Compile.Code (Thunk (Except String Compile.Lowered)) :=
  let q := l.lp.closed
  let T := l.T
  if o.opt.passes.isEmpty || !Compile.checksT T q then
    ⟨[(Opt.Config.none, ⟨fun _ => Compile.lowerAtT T q⟩)], false⟩
  else
    ⟨(o.opt :: if o.fallback then o.opt.prefixes else []).map
      fun c => (c, ⟨fun _ => if c.passes.isEmpty then Compile.lowerAtT T q
        else Compile.lowerAtSt (c.optimizeT t.costModel t.frameModel q T l.coh l.T_distinct)⟩), !o.fallback⟩

/-- The frontend over a library gives the candidates of the frontend on the closed program, so the
library changes the time the frontend takes and never its result. -/
theorem Compile.frontL_eq (o : Compile.Options) {p : Program} (t : Target) (l : Compile.Lib p) :
    Compile.frontL o t l = Compile.front o p t := by
  rw [show Compile.front o p t = Compile.front o l.lp.closed t by rw [l.closed]]
  unfold Compile.frontL Compile.front
  simp only [Compile.checksT_eq l.coh, Compile.lowerAtT_eq l.coh]
  split
  · rfl
  · congr 1
    refine List.map_congr_left fun c _ => ?_
    split
    · rename_i hc; simp [Opt.Config.optimize, hc]
    · rw [Compile.lowerAtSt_eq, Opt.Config.optimizeT_prog]

/-- The backend of the compiler with options `o` for target `t`: the backend registered for `t`
runs on the candidates of `c`, and every other target is refused. It returns the image and the
configuration of Core passes of the candidate it compiled. -/
def Compile.back {β : Type} (o : Compile.Options) (t : Target)
    (get : β → Except String Compile.Lowered) (c : Compile.Code β) :
    Except String (ByteArray × Opt.Config) :=
  match Backend.of? t o with
  | some B =>
    match Compile.runCands get B c.cands (.error "compile: no program to compile") with
    | .ok (bs, c') => .ok (⟨bs.toArray⟩, c')
    | .error e => .error (if c.wrap then "compile: the optimised program is refused: " ++ e else e)
  | none => .error ("compile: unsupported target " ++ t.name)

/-- The compiler with options `o`, which returns the image and the configuration of Core passes
whose program was compiled. It is the backend applied to the frontend's candidates, so it runs the
Core passes that `o` enables and then the backend registered for `t`, and it refuses any other
target. When the pipeline refuses the optimised program, it tries the program optimised by ever
shorter prefixes of the enabled passes, down to the source program, so a pass never makes an
accepted program refused. With `o.fallback` off it reports the refusal instead. The source must
pass the checks before lowering whether or not it is optimised, and with every pass off this is
the unoptimised compiler. -/
def compileRun (o : Compile.Options) (p : Program) (t : Target) :
    Except String (ByteArray × Opt.Config) :=
  Compile.back o t Thunk.get (Compile.front o p t)

/-- The compiler with options `o`, which returns the image of `compileRun`. -/
def compileWith (o : Compile.Options) (p : Program) (t : Target) : Except String ByteArray :=
  (compileRun o p t).map (·.1)

/-- The compiler with the default options, which run every Core pass and register allocation. -/
def compile (p : Program) (t : Target) : Except String ByteArray := compileWith {} p t

namespace Compile

theorem runCands_ok {β : Type} {get : β → Except String Lowered} {B : Backend}
    {bs : List UInt8} {c : Opt.Config} :
    ∀ {cs : List (Opt.Config × β)} {e : String}, runCands get B cs (.error e) = .ok (bs, c) →
      ∃ l, (c, l) ∈ cs ∧ (get l).bind (backOf B) = .ok bs
  | [], _, h => by cases h
  | (c', l) :: cs, _, h => by
    unfold runCands at h; split at h
    · rename_i hq; cases h; exact ⟨l, List.mem_cons_self, hq⟩
    · obtain ⟨l', hm, hl⟩ := runCands_ok h
      exact ⟨l', List.mem_cons_of_mem _ hm, hl⟩

/-- Every candidate of the frontend is the source optimised by its configuration, and the source
passes the checks before lowering unless the candidate is the source itself. -/
theorem front_mem {o : Options} {p : Program} {t : Target} {c : Opt.Config}
    {l : Thunk (Except String Lowered)} (h : (c, l) ∈ (front o p t).cands) :
    l.get = lowerAt (c.optimize t.costModel t.frameModel p) ∧ (checks p = true ∨ c = Opt.Config.none) := by
  unfold front at h
  split at h
  · simp only [List.mem_singleton, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨by rw [Opt.Config.optimize_none]; rfl, .inr rfl⟩
  · rename_i hc
    simp only [List.mem_map, Prod.mk.injEq] at h
    obtain ⟨c', -, rfl, rfl⟩ := h
    simp only [Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, not_or] at hc
    exact ⟨rfl, .inl (by simpa using hc.2)⟩

/-- What a successful `compileRun` compiled: the pipeline of the backend registered for `t` on
the source optimised by the configuration it returns. -/
theorem compileRun_spec {o : Options} {p : Program} {t : Target} {B : Backend}
    {bs : ByteArray} {c : Opt.Config} (hB : Backend.of? t o = some B)
    (h : compileRun o p t = .ok (bs, c)) :
    bytesOf B (c.optimize t.costModel t.frameModel p) = .ok bs.data.toList ∧
      (checks p = true ∨ c = Opt.Config.none) := by
  unfold compileRun back at h
  rw [hB] at h
  dsimp only at h
  split at h
  · rename_i bs' c' hr
    cases h
    obtain ⟨l, hm, hl⟩ := runCands_ok hr
    obtain ⟨hg, hc⟩ := front_mem hm
    rw [hg] at hl
    exact ⟨by simpa [bytesOf] using hl, hc⟩
  · cases h

theorem compileRun_bytesOf {o : Options} {p : Program} {t : Target} {B : Backend}
    {bs : ByteArray} {c : Opt.Config} (hB : Backend.of? t o = some B)
    (h : compileRun o p t = .ok (bs, c)) :
    bytesOf B (c.optimize t.costModel t.frameModel p) = .ok bs.data.toList :=
  (compileRun_spec hB h).1

/-- The backend on forced candidates is the backend on the candidates it forces. -/
theorem back_force {α : Type} (o : Options) (t : Target) (get : α → Except String Lowered)
    (c : Code (Thunk α)) : back o t get c.force = back o t (fun l => get l.get) c := by
  suffices h : ∀ (cs : List (Opt.Config × Thunk α)) B e,
      runCands get B (cs.map fun x => (x.1, x.2.get)) e = runCands (fun l => get l.get) B cs e by
    unfold back Code.force; simp only [h]
  intro cs B e
  induction cs generalizing e with
  | nil => rfl
  | cons x cs ih => obtain ⟨c, l⟩ := x; simp only [List.map_cons, runCands, ih]

end Compile

end Millipede

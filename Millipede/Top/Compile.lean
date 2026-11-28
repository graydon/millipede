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
proposal leaves the program as it was. `Options.regalloc := false` turns the pass off, and the
soundness theorem holds for both settings.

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
loader model, the cost model `X64.κ` and the frame model `X64.φ`, and `arm64Linux` does the same
for arm64. The soundness theorem is proved once for every lawful backend in `Top/Sound.lean`.
`x64Windows` selects with the x64 selector on the Windows platform of `X64.Win`, and `arm64MacOS`
with the arm64 register selector on the macOS platform of `A64.MacLib`. On both platforms a system
call is a call of a routine that the platform adds, which calls the system library. Their
soundness is described in `Top/Platforms.lean`.
-/

namespace Millipede

/-- The x64 Linux target, which bundles the x64 ISA model, the Linux system-call ABI and static
ELF64. -/
def x64Linux : Target where
  name := "x64-linux"
  isa := X64.isa
  abi := X64.linux
  fmt := Elf.x64Linux X64.linux
  κ := X64.κ
  φ := X64.φ

/-- The arm64 Linux target, which bundles the arm64 ISA model, the Linux system-call ABI and static
ELF64 with 64 KiB layout pages. -/
def arm64Linux : Target where
  name := "arm64-linux"
  isa := A64.isa
  abi := A64.linux
  fmt := Elf.a64Linux A64.linux
  κ := A64.κ
  φ := A64.φ

/-- The RV64 Linux target, which bundles the RV64 ISA model, the Linux system-call ABI and static
ELF64 with 4 KiB pages. -/
def rv64Linux : Target where
  name := "rv64-linux"
  isa := RV64.isa
  abi := RV64.linux
  fmt := Elf.rv64Linux RV64.linux
  κ := RV64.κ
  φ := RV64.Select.φ

/-- A backend, which is what `compile` runs for one target after lowering. It holds the passes
before selection, instruction selection into an assembly program of its symbolic layer `arch`,
the budget check at the target's cost model with its refusal message, the architecture's part of
the assembler and the linker settings, all applied to the program that `prep` made of the
linearized one. The ELF writer is the target's `fmt.write`, and `Backend.Laws` is what a backend
proves. -/
structure Backend where
  target : Target
  arch : Asm.Arch
  /-- the Lin passes before selection, which perform validated register allocation -/
  prep : Lin.Prog → Lin.Prog
  select : Lin.Prog → Except String (Asm.Prog arch)
  /-- the budget check of the selected code at `target.κ` -/
  budgetOk : Lin.Prog → Bool
  budgetMsg : String
  asm : Asm.Assembler arch
  linkConfig : Lin.Prog → Link.Config
  /-- the passes from the linearized program up to the linker settings, `prep` followed by
  `select`, `budgetOk` and `linkConfig`, at once, which compiled code runs so that they share their
  work -/
  run : Lin.Prog → Except String (Asm.Prog arch × Bool × Link.Config) := fun P =>
    (select (prep P)).map fun A => (A, budgetOk (prep P), linkConfig (prep P))
  run_eq : ∀ P, run P = (select (prep P)).map fun A => (A, budgetOk (prep P), linkConfig (prep P)) := by
    intro; rfl

/-- The assembler of backend `B`, which assembles a whole program into one object. -/
abbrev Backend.assemble (B : Backend) (A : Asm.Prog B.arch) : Except String Obj :=
  Asm.assemble B.asm A

namespace Compile

/-- The compiler's options. -/
structure Options where
  /-- run validated register allocation before selection; when `false`, the linearized program is
  selected as it is -/
  regalloc : Bool := true
  /-- the number of register locations, at most 14 on arm64 and 6 on x64; with 0 every location is
  a frame slot, and `none` takes each target's default, `X64.kDefault` or `A64Reg.kDefault` -/
  regs : Option Nat := none
  /-- the number of caller-saved register locations, which hold values not live across a call,
  at most 14 on arm64 and 6 on x64; `none` takes the target's default, `A64Reg.cDefault` or
  `X64.cDefault` -/
  cregs : Option Nat := none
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
  abi : Bool := false

/-- The allocator's order of register classes under the options: `callerFirst`, or `none` under
`abi`, because under the standard convention a function saves and restores each preserved
register it writes, so a value live across no call is cheaper in a caller-saved register. -/
def Options.allocCf (o : Options) : Option Bool := if o.abi then none else o.callerFirst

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

/-- The Lin pass of the options, which is validated allocation with the register classes `cl`, or
nothing. The allocation's frames are checked in the words of `cl`'s register locations, which
are those of a selection at `(cl.k, cl.c)`, so when the selector `ok` refuses that allocation the
program is allocated again with the classes `cl0`, which have no caller-saved locations and whose
frames are checked in locations, as every selection allows. -/
def prepA (o : Options) (cl cl0 : RegAlloc.Alloc.Classes) (ok : Lin.Prog → Bool) (P : Lin.Prog) :
    Lin.Prog :=
  if o.regalloc then
    let P1 := RegAlloc.Alloc.allocOrId { cl with callerFirst := o.allocCf, copies := o.copies } P
    if cl.c == 0 || ok P1 then P1 else RegAlloc.Alloc.allocOrId { cl0 with callerFirst := o.allocCf, copies := o.copies } P
  else P

/-- The Lin passes before the allocation: the identity operations as moves (`Options.idOps`),
then, with allocation on, the branches on comparisons (`Options.branches`). -/
def pre (o : Options) (P : Lin.Prog) : Lin.Prog :=
  let P := if o.idOps then RegAlloc.idOps P else P
  if o.branches && o.regalloc then RegAlloc.Branch.branches P else P

/-- The Lin passes of the options: `pre`, then `prepA`. -/
def prep (o : Options) (cl cl0 : RegAlloc.Alloc.Classes) (ok : Lin.Prog → Bool) (P : Lin.Prog) :
    Lin.Prog :=
  prepA o cl cl0 ok (pre o P)

/-- The passes from a linearized program up to the linker settings, with `prep o cl cl0` as the
Lin passes, where the selection `sel` that decides between the register classes `cl` and `cl0`
is also the one compiled when it succeeds: `now Q A` is the result for the program `Q` it selected
as `A`, and `fin Q` the result for a program `Q` the Lin passes made otherwise. -/
def runWith {A : Asm.Arch} (o : Options) (cl cl0 : RegAlloc.Alloc.Classes)
    (sel : Lin.Prog → Except String (Asm.Prog A))
    (fin : Lin.Prog → Except String (Asm.Prog A × Bool × Link.Config))
    (now : Lin.Prog → Asm.Prog A → Asm.Prog A × Bool × Link.Config) (P0 : Lin.Prog) :
    Except String (Asm.Prog A × Bool × Link.Config) :=
  let Q := pre o P0
  if o.regalloc then
    let P1 := RegAlloc.Alloc.allocOrId { cl with callerFirst := o.allocCf, copies := o.copies } Q
    if cl.c == 0 then fin P1
    else match sel P1 with
      | .ok A => .ok (now P1 A)
      | .error _ => fin (RegAlloc.Alloc.allocOrId { cl0 with callerFirst := o.allocCf, copies := o.copies } Q)
  else fin Q

/-- `runWith` computes `F` of the program the Lin passes make, when `fin` is `F` and `now` agrees
with `F` on every program `sel` selects. -/
theorem runWith_eq {A : Asm.Arch} {o : Options} {cl cl0 : RegAlloc.Alloc.Classes}
    {sel : Lin.Prog → Except String (Asm.Prog A)}
    {fin F : Lin.Prog → Except String (Asm.Prog A × Bool × Link.Config)}
    {now : Lin.Prog → Asm.Prog A → Asm.Prog A × Bool × Link.Config} {P0 : Lin.Prog}
    (hfin : ∀ Q, fin Q = F Q) (hnow : ∀ Q A, sel Q = .ok A → .ok (now Q A) = F Q) :
    runWith o cl cl0 sel fin now P0 = F (prep o cl cl0 (fun Q => (sel Q).isOk) P0) := by
  unfold runWith prep prepA
  dsimp only
  split
  · split
    · rename_i hc; simp only [hc, Bool.true_or, ite_true]; exact hfin _
    · rename_i hc
      split
      · rename_i A' hA
        simp only [hc, hA, Except.isOk, Except.toBool, Bool.false_or, ite_true]
        exact hnow _ _ hA
      · rename_i e hA
        simp only [hc, hA, Except.isOk, Except.toBool, Bool.false_or, Bool.false_eq_true, ite_false]
        exact hfin _
  · exact hfin _

/-- The linker settings for a selected x64 Lin program, which enter at `main`'s symbol and reserve
the static stack bound. -/
def linkConfig (P : Lin.Prog) : Link.Config :=
  Link.Config.x64Linux (X64.fnSym P.main) (P.stackBytes X64.φ)

/-- The linker settings for arm64, which enter at `main`'s symbol and reserve the static stack
bound. -/
def linkConfigA64 (P : Lin.Prog) : Link.Config :=
  Link.Config.a64Linux (Sel.fnSym P.main) (P.stackBytes A64.φ)

/-- The x64 linker settings for code selected with `k` preserved and `c` caller-saved register
locations, whose frames have no word for a caller-saved location: the stack bound under
`X64.φ.words k c`. -/
def linkConfigW (k c : Nat) (P : Lin.Prog) : Link.Config :=
  Link.Config.x64Linux (X64.fnSym P.main) (P.stackBytes (X64.φ.words k c))

/-- The arm64 linker settings for code selected with `k` preserved and `c` caller-saved register
locations: the stack bound under `A64.φ.words k c`. -/
def linkConfigA64W (k c : Nat) (P : Lin.Prog) : Link.Config :=
  Link.Config.a64Linux (Sel.fnSym P.main) (P.stackBytes (A64.φ.words k c))

/-- The RV64 linker settings for code selected with `k` preserved and `c` caller-saved register
locations: the stack bound under `RV64.Select.φ.words k c`. -/
def linkConfigRV64W (k c : Nat) (P : Lin.Prog) : Link.Config :=
  Link.Config.rv64Linux (Sel.fnSym P.main) (P.stackBytes (RV64.Select.φ.words k c))

/-- The checks before lowering, which are the certificates of the building blocks and the borrow
checker. -/
def checks (p : Program) : Bool :=
  p.init.certified && p.step.certified && p.wf

/-- The pipeline of backend `B` from a Flat program in table form with `M` bytes of static memory
up to the linked image. It linearizes, runs `B.prep` and `B.select`, checks the instruction
budget, assembles and links. -/
def backendOf (B : Backend) (tp : Flat.Tab.Prog) (M : Nat) : Except String Image := do
  let P := B.prep (Lin.linearizeTab tp M)
  let A ← B.select P
  if B.budgetOk P = false then throw B.budgetMsg
  let obj ← B.assemble A
  Link.link (B.linkConfig P) [obj]

/-- The refusal of a program that fails the checks before lowering. -/
def checksMsg : String :=
  "compile: a term the borrow checker rejects, or a lens, constructor or split without a certificate of its law"

/-- `backendOf` through `B.run`, which is what the compiled code runs. -/
def backendOfFast (B : Backend) (tp : Flat.Tab.Prog) (M : Nat) : Except String Image := do
  let (A, ok, cfg) ← B.run (Lin.linearizeTab tp M)
  if ok = false then throw B.budgetMsg
  let obj ← B.assemble A
  Link.link cfg [obj]

@[csimp] theorem backendOf_eq_fast : @backendOf = @backendOfFast := by
  funext B tp M
  simp only [backendOf, backendOfFast, B.run_eq]
  cases B.select (B.prep (Lin.linearizeTab tp M)) <;> rfl

/-- The frontend's pipeline for one program: the checks before lowering, then `lower`, whose
callees are hoisted into a table. -/
def lowerAt (p : Program) : Except String Lowered := do
  if checks p = false then throw checksMsg
  let fp ← Flat.lower p
  pure ⟨Flat.hoist fp, p.memBytes⟩

/-- `checks` with each callee of the table visited once. -/
def checksT {p : Program} (tb : Table p) : Bool := Flat.certifiedP tb.T p && p.wfT tb.T

theorem checksT_eq {p : Program} (tb : Table p) : checksT tb = checks p := by
  simp only [checksT, checks, Flat.certifiedP_eq tb.coh, Program.wfT_eq tb.coh]

/-- `lowerAt` with each named function of the table lowered once. -/
def lowerAtT {p : Program} (tb : Table p) : Except String Lowered := do
  if checksT tb = false then throw checksMsg
  let tp ← Flat.lowerTab tb.T p
  pure ⟨tp, Flat.memBytesT tb.T p⟩

theorem lowerAtT_eq {p : Program} (tb : Table p) : lowerAtT tb = lowerAt p := by
  unfold lowerAtT lowerAt
  rw [checksT_eq, Flat.lowerTab_eq tb.coh, Flat.memBytesT_eq tb.coh]
  cases Flat.lower p <;> rfl

/-- `lowerAt` for a program in a table, with each callee of the table checked and lowered once. -/
def lowerAtTab (tp : Opt.TabProg) : Except String Lowered := do
  if (Flat.certifiedP tp.T tp.q && tp.q.wfT tp.T) = false then throw checksMsg
  let t ← Flat.lowerTab tp.T tp.q
  pure ⟨t, Flat.memBytesT tp.T tp.q⟩

theorem lowerAtTab_eq (tp : Opt.TabProg) : lowerAtTab tp = lowerAt tp.q := by
  unfold lowerAtTab lowerAt
  rw [Flat.certifiedP_eq tp.coh, Program.wfT_eq tp.coh, Flat.lowerTab_eq tp.coh,
    Flat.memBytesT_eq tp.coh]
  simp only [checks, Bool.and_assoc]
  cases Flat.lower tp.q <;> rfl

/-- `lowerAt` on the program of an optimiser state. -/
def lowerAtSt {κ : CostModel} {φ : FrameModel} : Opt.OptSt κ φ → Except String Lowered
  | .tab tp _ => lowerAtTab tp
  | .inl ip => match ip.tab0 with
    | some tp => lowerAtTab tp.1
    | none => lowerAt (Opt.inlProg ip.tp.q)
  | .plain q => lowerAt q

theorem lowerAtSt_eq {κ : CostModel} {φ : FrameModel} (s : Opt.OptSt κ φ) :
    lowerAtSt s = lowerAt s.prog := by
  cases s with
  | tab => exact lowerAtTab_eq _
  | inl ip =>
    simp only [lowerAtSt, Opt.OptSt.prog]
    split
    · rename_i tp _; rw [lowerAtTab_eq, tp.2]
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

/-- The number of x64 register locations under options `o`, which is 0 with allocation off.
`r15` is reserved, so at most five preserved locations remain. -/
def Compile.x64K (o : Compile.Options) : Nat :=
  if o.regalloc then min (o.regs.getD X64.kDefault) (X64.maxK - 1)
  else 0

/-- The caller-saved register locations of x64 under options `o` (none with allocation off). -/
def Compile.x64C (o : Compile.Options) : Nat :=
  if o.regalloc then min (o.cregs.getD X64.cDefault) X64.maxC else 0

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
after a call is copied at its function's entry, `main`'s slots read before written are zeroed at
its entry, and a function may read only argument locations at entry. -/
def Compile.x64Cls (o : Compile.Options) (c : Nat) : RegAlloc.Alloc.Classes :=
  let cl := X64.cls (Compile.x64K o) c (if c = 0 then fun _ => [] else Compile.x64Pins o)
  if o.abi then
    { cl with entryCopy := true, argWords := some (Compile.x64Args.filter (· < Compile.x64C o)) }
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

/-- The Lin pass of the x64 backend: allocation at `(x64K o, x64C o)`, or at `(x64K o, 0)` when
the selector refuses that. -/
def Compile.x64Prep (o : Compile.Options) : Lin.Prog → Lin.Prog :=
  Compile.prep o (Compile.x64Cls o (Compile.x64C o)) (Compile.x64Cls o 0)
    (fun Q => (Compile.guarded (Compile.x64AbiOk o Q)
      (X64.select (Compile.x64K o) (Compile.x64C o) Q o.selX64)).isOk)

/-- The x64 backend, which allocates with `x64K o` preserved and `x64C o` caller-saved register
locations, selects with `X64.selectFb`, which falls back to preserved locations only and then to
slot locations when the register selector refuses, checks its budget at `X64.κ`, and assembles
with `X64.asm`. -/
def x64Backend (o : Compile.Options := {}) : Backend where
  target := x64Linux
  arch := X64.arch
  prep := Compile.x64Prep o
  select P := Compile.guarded (Compile.x64AbiOk o P)
    (X64.selectFb (Compile.x64K o) (Compile.x64C o) P o.selX64)
  budgetOk P := X64.budgetOk (Compile.x64K o) (Compile.x64C o) X64.κ P o.selX64
  budgetMsg := "compile: the selected code needs more instructions per reactor step than the cost model X64.κ charges"
  asm := X64.asm
  linkConfig P := Compile.linkConfigW (X64.kcUsed (Compile.x64K o) (Compile.x64C o) P o.selX64).1
    (X64.kcUsed (Compile.x64K o) (Compile.x64C o) P o.selX64).2 P
  run := Compile.runWith o (Compile.x64Cls o (Compile.x64C o)) (Compile.x64Cls o 0)
    (fun Q => Compile.guarded (Compile.x64AbiOk o Q)
      (X64.select (Compile.x64K o) (Compile.x64C o) Q o.selX64))
    (fun Q => Compile.guarded (Compile.x64AbiOk o Q)
      (let (r, kc) := X64.selKc (Compile.x64K o) (Compile.x64C o) Q o.selX64
      r.map fun A => (A, X64.budgetAt kc X64.κ Q o.selX64, Compile.linkConfigW kc.1 kc.2 Q)))
    (fun Q A => (A, X64.budgetAt (Compile.x64K o, Compile.x64C o) X64.κ Q o.selX64,
      Compile.linkConfigW (Compile.x64K o) (Compile.x64C o) Q))
  run_eq P := Compile.runWith_eq
    (F := fun Q => (Compile.guarded (Compile.x64AbiOk o Q)
      (X64.selectFb (Compile.x64K o) (Compile.x64C o) Q o.selX64)).map fun A =>
      (A, X64.budgetOk (Compile.x64K o) (Compile.x64C o) X64.κ Q o.selX64,
        Compile.linkConfigW (X64.kcUsed (Compile.x64K o) (Compile.x64C o) Q o.selX64).1
          (X64.kcUsed (Compile.x64K o) (Compile.x64C o) Q o.selX64).2 Q))
    (fun Q => by
      simp only [X64.selKc_eq, X64.budgetOk_eq_fast, Compile.guarded]
      cases Compile.x64AbiOk o Q <;> rfl)
    (fun Q A h => by
      have h' := Compile.guarded_ok h
      have hok : (X64.select (Compile.x64K o) (Compile.x64C o) Q o.selX64).isOk = true := by
        rw [h']; rfl
      revert h
      simp only [Compile.guarded]
      cases Compile.x64AbiOk o Q
      · intro h; cases h
      · intro _
        simp only [Except.bind, X64.selectFb, Sel.selectFb, X64.kcUsed_of_ok hok, h',
          X64.budgetOk_eq_fast, X64.budgetOkFast]
        rfl)

/-- The register locations of arm64 under options `o` (none with allocation off). Under the
standard convention `x28` is reserved, so at most nine preserved locations remain. -/
def Compile.a64K (o : Compile.Options) : Nat :=
  if o.regalloc then min (o.regs.getD RegAlloc.A64Reg.kDefault) (if o.abi then 9 else 10) else 0

/-- The caller-saved register locations of arm64 under options `o` (none with allocation off). -/
def Compile.a64C (o : Compile.Options) : Nat :=
  if o.regalloc then min (o.cregs.getD RegAlloc.A64Reg.cDefault) 14 else 0

/-- The caller-saved locations of the argument registers `x0 … x5` on arm64, whose caller-saved
registers are `x4 … x7`, `x10 … x14`, `x8` and `x0 … x3` in order. -/
def Compile.a64Args : List Nat := [10, 11, 12, 13, 0, 1]

/-- The parameters the arm64 allocator fixes to argument locations under the standard convention
in a function whose calls pass `w` words, and none otherwise. -/
def Compile.a64Pins (o : Compile.Options) (w : Nat) : List (Nat × Nat) :=
  if o.abi then Compile.abiPins Compile.a64Args (Compile.a64C o) w else []

/-- The arm64 register classes with `c` caller-saved register locations under options `o`. Under
the standard convention the parameters are pinned to their argument locations, a parameter live
after a call is copied at its function's entry, `main`'s slots read before written are zeroed at
its entry, and a function may read only argument locations at entry. -/
def Compile.a64Cls (o : Compile.Options) (c : Nat) : RegAlloc.Alloc.Classes :=
  let cl := RegAlloc.A64Reg.cls (Compile.a64K o) c (if c = 0 then fun _ => [] else Compile.a64Pins o)
  if o.abi then
    { cl with entryCopy := true, argWords := some (Compile.a64Args.filter (· < Compile.a64C o)) }
  else cl

@[simp] theorem Compile.a64Cls_c (o : Compile.Options) (c : Nat) : (Compile.a64Cls o c).c = c := by
  unfold Compile.a64Cls; cases o.abi <;> rfl

/-- The check of the standard convention on an allocated program `P` for arm64, which passes when
`o.abi` is off. -/
def Compile.a64AbiOk (o : Compile.Options) (P : Lin.Prog) : Except String Unit :=
  RegAlloc.Live.abiCheck (Compile.a64Cls o (Compile.a64C o)) P

/-- The Lin pass of the arm64 backend: allocation at `(a64K o, a64C o)`, or at `(a64K o, 0)` when
the selector refuses that. -/
def Compile.a64Prep (o : Compile.Options) : Lin.Prog → Lin.Prog :=
  Compile.prep o (Compile.a64Cls o (Compile.a64C o)) (Compile.a64Cls o 0)
    (fun Q => (Compile.guarded (Compile.a64AbiOk o Q)
      (RegAlloc.A64Reg.select (Compile.a64K o) (Compile.a64C o) Q o.selA64)).isOk)

/-- The arm64 backend, which allocates with `a64K o` preserved and `a64C o` caller-saved register
locations, selects with `A64Reg.selectFb`, which falls back to preserved locations only and then
to slot locations when the register selector refuses, checks its budget at `A64.κ`, and assembles
with the word assembler. -/
def a64Backend (o : Compile.Options := {}) : Backend where
  target := arm64Linux
  arch := A64.arch
  prep := Compile.a64Prep o
  select P := Compile.guarded (Compile.a64AbiOk o P)
    (RegAlloc.A64Reg.selectFb (Compile.a64K o) (Compile.a64C o) P o.selA64)
  budgetOk P := RegAlloc.A64Reg.budgetOk (Compile.a64K o) (Compile.a64C o) P o.selA64
  budgetMsg := "compile: the selected code needs more instructions per reactor step than the cost model A64.κ charges"
  asm := A64.asm
  linkConfig P := Compile.linkConfigA64W (RegAlloc.A64Reg.kcUsed (Compile.a64K o) (Compile.a64C o) P o.selA64).1
    (RegAlloc.A64Reg.kcUsed (Compile.a64K o) (Compile.a64C o) P o.selA64).2 P
  run := Compile.runWith o (Compile.a64Cls o (Compile.a64C o)) (Compile.a64Cls o 0)
    (fun Q => Compile.guarded (Compile.a64AbiOk o Q)
      (RegAlloc.A64Reg.select (Compile.a64K o) (Compile.a64C o) Q o.selA64))
    (fun Q => Compile.guarded (Compile.a64AbiOk o Q)
      (let (r, kc) := RegAlloc.A64Reg.selKc (Compile.a64K o) (Compile.a64C o) Q o.selA64
      r.map fun A => (A, RegAlloc.A64Reg.budgetAt kc Q o.selA64, Compile.linkConfigA64W kc.1 kc.2 Q)))
    (fun Q A => (A, RegAlloc.A64Reg.budgetAt (Compile.a64K o, Compile.a64C o) Q o.selA64,
      Compile.linkConfigA64W (Compile.a64K o) (Compile.a64C o) Q))
  run_eq P := Compile.runWith_eq
    (F := fun Q => (Compile.guarded (Compile.a64AbiOk o Q)
      (RegAlloc.A64Reg.selectFb (Compile.a64K o) (Compile.a64C o) Q o.selA64)).map fun A =>
      (A, RegAlloc.A64Reg.budgetOk (Compile.a64K o) (Compile.a64C o) Q o.selA64,
        Compile.linkConfigA64W (RegAlloc.A64Reg.kcUsed (Compile.a64K o) (Compile.a64C o) Q o.selA64).1
          (RegAlloc.A64Reg.kcUsed (Compile.a64K o) (Compile.a64C o) Q o.selA64).2 Q))
    (fun Q => by
      simp only [RegAlloc.A64Reg.selKc_eq, RegAlloc.A64Reg.budgetOk_eq_fast, Compile.guarded]
      cases Compile.a64AbiOk o Q <;> rfl)
    (fun Q A h => by
      have h' := Compile.guarded_ok h
      have hok : (RegAlloc.A64Reg.select (Compile.a64K o) (Compile.a64C o) Q o.selA64).isOk = true := by
        rw [h']; rfl
      revert h
      simp only [Compile.guarded]
      cases Compile.a64AbiOk o Q
      · intro h; cases h
      · intro _
        simp only [Except.bind, RegAlloc.A64Reg.selectFb, Sel.selectFb, RegAlloc.A64Reg.kcUsed_of_ok hok, h',
          RegAlloc.A64Reg.budgetOk_eq_fast, RegAlloc.A64Reg.budgetOkFast]
        rfl)

/-- The register locations of RV64 under options `o` (none with allocation off). Under the
standard convention `s11` and `s0` are reserved, so at most ten preserved locations remain. -/
def Compile.rv64K (o : Compile.Options) : Nat :=
  if o.regalloc then min (o.regs.getD RV64.Select.kDefault) (if o.abi then 10 else 12) else 0

/-- The caller-saved register locations of RV64 under options `o` (none with allocation off). -/
def Compile.rv64C (o : Compile.Options) : Nat :=
  if o.regalloc then min (o.cregs.getD RV64.Select.cDefault) 10 else 0

/-- The caller-saved locations of the argument registers `a0 … a5` on RV64, whose caller-saved
registers are `t5 t6`, `a4 … a7` and `a0 … a3` in order. -/
def Compile.rv64Args : List Nat := [6, 7, 8, 9, 2, 3]

/-- The parameters the RV64 allocator fixes to argument locations under the standard convention
in a function whose calls pass `w` words, and none otherwise. -/
def Compile.rv64Pins (o : Compile.Options) (w : Nat) : List (Nat × Nat) :=
  if o.abi then Compile.abiPins Compile.rv64Args (Compile.rv64C o) w else []

/-- The RV64 register classes with `c` caller-saved register locations under options `o`. Under
the standard convention the parameters are pinned to their argument locations, a parameter live
after a call is copied at its function's entry, `main`'s slots read before written are zeroed at
its entry, and a function may read only argument locations at entry. -/
def Compile.rv64Cls (o : Compile.Options) (c : Nat) : RegAlloc.Alloc.Classes :=
  let cl := RV64.Select.cls (Compile.rv64K o) c (if c = 0 then fun _ => [] else Compile.rv64Pins o)
  if o.abi then
    { cl with entryCopy := true, argWords := some (Compile.rv64Args.filter (· < Compile.rv64C o)) }
  else cl

@[simp] theorem Compile.rv64Cls_c (o : Compile.Options) (c : Nat) : (Compile.rv64Cls o c).c = c := by
  unfold Compile.rv64Cls; cases o.abi <;> rfl

/-- The check of the standard convention on an allocated program `P` for RV64, which passes when
`o.abi` is off. -/
def Compile.rv64AbiOk (o : Compile.Options) (P : Lin.Prog) : Except String Unit :=
  RegAlloc.Live.abiCheck (Compile.rv64Cls o (Compile.rv64C o)) P

/-- The Lin pass of the RV64 backend: allocation at `(rv64K o, rv64C o)`, or at `(rv64K o, 0)` when
the selector refuses that. -/
def Compile.rv64Prep (o : Compile.Options) : Lin.Prog → Lin.Prog :=
  Compile.prep o (Compile.rv64Cls o (Compile.rv64C o)) (Compile.rv64Cls o 0)
    (fun Q => (Compile.guarded (Compile.rv64AbiOk o Q)
      (RV64.Select.select (Compile.rv64K o) (Compile.rv64C o) Q o.selRV64)).isOk)

/-- The RV64 backend, which allocates with `rv64K o` preserved and `rv64C o` caller-saved register
locations, selects with `RV64.Select.selectFb`, which falls back to preserved locations only and
then to slot locations when the register selector refuses, checks its budget at `RV64.κ`, and
assembles with `RV64.asm`. -/
def rv64Backend (o : Compile.Options := {}) : Backend where
  target := rv64Linux
  arch := RV64.arch
  prep := Compile.rv64Prep o
  select P := Compile.guarded (Compile.rv64AbiOk o P)
    (RV64.Select.selectFb (Compile.rv64K o) (Compile.rv64C o) P o.selRV64)
  budgetOk P := RV64.Select.budgetOk (Compile.rv64K o) (Compile.rv64C o) P o.selRV64
  budgetMsg := "compile: the selected code needs more instructions per reactor step than the cost model RV64.κ charges"
  asm := RV64.asm
  linkConfig P := Compile.linkConfigRV64W
    (RV64.Select.kcUsed (Compile.rv64K o) (Compile.rv64C o) P o.selRV64).1
    (RV64.Select.kcUsed (Compile.rv64K o) (Compile.rv64C o) P o.selRV64).2 P

/-- The x64 Windows target, which bundles the x64 ISA model, the Windows process model
`X64.Win.windows`, PE32+ with the process model of `X64.Win.fmt`, and the cost and frame models
of x64 with the system-call routine added. -/
def x64Windows : Target where
  name := "x64-windows"
  isa := X64.isa
  abi := X64.Win.windows
  fmt := X64.Win.fmt
  κ := X64.Win.κ
  φ := X64.Win.φ

/-- The arm64 macOS target, which bundles the arm64 ISA model, the process model
`A64.MacLib.macos`, Mach-O with the GOT and the model of libSystem, and the cost and frame models
of arm64 with the system-call routine added. -/
def arm64MacOS : Target where
  name := "arm64-macos"
  isa := A64.isa
  abi := A64.MacLib.macos
  fmt := A64.MacLib.fmt
  κ := A64.MacLib.κ
  φ := A64.φ

/-- The Lin pass of the x64 Windows backend with routine settings `rt`: the pass of `x64Prep`,
with the selection on the Windows platform deciding between the register classes. -/
def Compile.x64WinPrep (o : Compile.Options) (rt : X64.Win.Rt := {}) : Lin.Prog → Lin.Prog :=
  Compile.prep o (X64.cls (Compile.x64K o) (Compile.x64C o)) (X64.cls (Compile.x64K o) 0)
    (fun Q => (X64.select (Compile.x64K o) (Compile.x64C o) Q o.sel (X64.Win.plat rt)).isOk)

/-- The x64 Windows backend with routine settings `rt`, which is the x64 backend with the
selector's platform `X64.Win.plat rt`: a system call is `call mp_win_sys`, the start function and
the routine follow the selected functions, the start function is the entry, the budget is checked
at `X64.Win.κ`, and the program is linked by `X64.Win.linkConfig` with the routine's stack
added. -/
def winBackend (o : Compile.Options := {}) (rt : X64.Win.Rt := {}) : Backend where
  target := x64Windows
  arch := X64.arch
  prep := Compile.x64WinPrep o rt
  select P := (X64.selectFb (Compile.x64K o) (Compile.x64C o) P o.sel (X64.Win.plat rt)).map
    X64.Win.startMain
  budgetOk P := X64.budgetOk (Compile.x64K o) (Compile.x64C o) X64.Win.κ P o.sel (X64.Win.plat rt)
  budgetMsg := "compile: the selected code needs more instructions per reactor step than the cost model X64.Win.κ charges"
  asm := X64.asm
  linkConfig P := X64.Win.linkConfig ((Compile.linkConfigW
    (X64.kcUsed (Compile.x64K o) (Compile.x64C o) P o.sel (X64.Win.plat rt)).1
    (X64.kcUsed (Compile.x64K o) (Compile.x64C o) P o.sel (X64.Win.plat rt)).2 P).stackSize +
      X64.Win.sysStack)


/-- The Lin pass of the arm64 macOS backend with routine settings `rt`: the pass of `a64Prep`,
with the selection on the macOS platform deciding between the register classes. -/
def Compile.a64MacPrep (o : Compile.Options) (rt : A64.MacLib.Rt := {}) : Lin.Prog → Lin.Prog :=
  Compile.prep o (RegAlloc.A64Reg.cls (Compile.a64K o) (Compile.a64C o))
    (RegAlloc.A64Reg.cls (Compile.a64K o) 0)
    (fun Q => (RegAlloc.A64Reg.select (Compile.a64K o) (Compile.a64C o) Q o.sel (A64.MacLib.plat rt)).isOk)

/-- The arm64 macOS backend with routine settings `rt`, which is the arm64 backend with the
selector's platform `A64.MacLib.plat rt`: a system call is `bl mp_mac_sys`, the routine and the
start function follow the selected functions, the start function is the entry, the budget is
checked at `A64.MacLib.κ`, and the program is linked by `A64.MacLib.linkConfig`. -/
def macBackend (o : Compile.Options := {}) (rt : A64.MacLib.Rt := {}) : Backend where
  target := arm64MacOS
  arch := A64.arch
  prep := Compile.a64MacPrep o rt
  select P := (RegAlloc.A64Reg.selectFb (Compile.a64K o) (Compile.a64C o) P o.sel (A64.MacLib.plat rt)).map
    A64.MacLib.startMain
  budgetOk P := RegAlloc.A64Reg.budgetOk (Compile.a64K o) (Compile.a64C o) P o.sel (A64.MacLib.plat rt)
    A64.MacLib.κ
  budgetMsg := "compile: the selected code needs more instructions per reactor step than the cost model A64.MacLib.κ charges"
  asm := A64.asm
  linkConfig P := A64.MacLib.linkConfig (Compile.linkConfigA64W
    (RegAlloc.A64Reg.kcUsed (Compile.a64K o) (Compile.a64C o) P o.sel (A64.MacLib.plat rt)).1
    (RegAlloc.A64Reg.kcUsed (Compile.a64K o) (Compile.a64C o) P o.sel (A64.MacLib.plat rt)).2 P).stackSize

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
      fun c => (c, ⟨fun _ => Compile.lowerAt (c.optimize t.κ t.φ p)⟩), !o.fallback⟩

/-- `Compile.front` for a program with a table. A candidate without Core passes is lowered by
`lowerAtT`, and an optimised candidate is optimised and lowered with each function of the table
visited once while the program stays in a table. -/
def Compile.frontT (o : Compile.Options) {p : Program} (t : Target) (tb : Compile.Table p) :
    Compile.Code (Thunk (Except String Compile.Lowered)) :=
  if o.opt.passes.isEmpty || !Compile.checksT tb then
    ⟨[(Opt.Config.none, ⟨fun _ => Compile.lowerAtT tb⟩)], false⟩
  else
    ⟨(o.opt :: if o.fallback then o.opt.prefixes else []).map
      fun c => (c, ⟨fun _ => if c.passes.isEmpty then Compile.lowerAtT tb
        else Compile.lowerAtSt (c.optimizeT t.κ t.φ p tb.T tb.coh tb.distinct)⟩), !o.fallback⟩

theorem Compile.frontT_eq (o : Compile.Options) {p : Program} (t : Target) (tb : Compile.Table p) :
    Compile.frontT o t tb = Compile.front o p t := by
  unfold Compile.frontT Compile.front
  simp only [Compile.checksT_eq, Compile.lowerAtT_eq]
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
    l.get = lowerAt (c.optimize t.κ t.φ p) ∧ (checks p = true ∨ c = Opt.Config.none) := by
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
    bytesOf B (c.optimize t.κ t.φ p) = .ok bs.data.toList ∧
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
    bytesOf B (c.optimize t.κ t.φ p) = .ok bs.data.toList :=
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

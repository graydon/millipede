module

public import Millipede.Top.Statement
public import Millipede.Compile.LowerLawful
public import Millipede.Compile.Hoist
public import Millipede.Compile.AssembleProof
public import Millipede.Target.X64.Budget
public import Millipede.Target.A64.SelB
public import Millipede.Object.Link
public import Millipede.Object.Elf.Laws
public import Millipede.Opt.Config
public import Millipede.Core.CloseCoh
public import Millipede.RegAlloc.Alloc
public import Millipede.RegAlloc.IdOps
public import Millipede.RegAlloc.Branch
public import Millipede.Compile.Unit
public import Millipede.Compile.LowerTabFold
public import Millipede.Opt.TabOpt
public import Millipede.Compile.WfTab

@[expose] public section

/-!
# Targets, compiler options and the steps shared by every compile

`x64Linux` bundles the x64 ISA model, the Linux system-call model, the static ELF64 format with its
loader model, the cost model `X64.costModel` and the frame model `X64.frameModel`, and `arm64Linux`
does the same for arm64. `Compile.Options` holds the settings of one compile: the Core passes to run,
the register budget and the backend improvements that can be turned off.

The module compiler (`Mod.build`) runs the steps defined here on each function of a module.
`Compile.lowerAt` runs the checks before lowering and then `lower`, and refuses, with a message, a
program that the borrow checker rejects or that has a lens, constructor or split without a
certificate of its law. `Compile.prep` is the Lin pass before selection, which is validated
register allocation: an untrusted allocator renames every frame slot to a location of a smaller
frame, a checker validates the proposal, and a refused proposal fails the compile. The x64
settings of the allocation, the argument registers of the standard C calling convention and the
linker settings follow.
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

/-- The arm64 Linux target, which bundles the arm64 ISA model, the Linux system-call ABI, static
ELF64 with 64 KiB layout pages and the frame model of the C convention. -/
def arm64Linux : Target where
  name := "arm64-linux"
  isa := A64.isa
  abi := A64.linux
  fmt := Elf.a64Linux A64.linux
  costModel := A64.cCostModel
  frameModel := A64.cFrameModel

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

/-- The Lin passes before the allocation: the identity operations as moves (`Options.idOps`),
then the branches on comparisons (`Options.branches`). -/
def pre (o : Options) (P : Lin.Prog) : Lin.Prog :=
  let P := if o.idOps then RegAlloc.idOps P else P
  if o.branches then RegAlloc.Branch.branches P else P

/-- The Lin passes of the options: `pre`, then validated allocation with the register classes `cl`
and with the copies of the options. The passes refuse the
program when the checker refuses the allocation. -/
def prep (o : Options) (cl : RegAlloc.Alloc.Classes) (P : Lin.Prog) : Except String Lin.Prog :=
  RegAlloc.Alloc.alloc { cl with copies := o.copies } (pre o P)

/-- The linker settings for a selected x64 Lin program, which enter at `main`'s symbol and reserve
the static stack bound. -/
def linkConfig (P : Lin.Prog) : Link.Config :=
  Link.Config.x64Linux (X64.fnSym P.main) (P.stackBytes X64.frameModel)

/-- The x64 linker settings for code selected with `k` preserved and `c` caller-saved register
locations, whose frames have no word for a caller-saved location: the stack bound under
`X64.frameModel.words k c`. -/
def linkConfigW (k c : Nat) (P : Lin.Prog) : Link.Config :=
  Link.Config.x64Linux (X64.fnSym P.main) (P.stackBytes (X64.frameModel.words k c))

/-- The checks before lowering, which are the certificates of the building blocks and the borrow
checker. -/
def checks (p : Program) : Bool :=
  p.init.certified && p.step.certified && p.wf

/-- The refusal of a program that fails the checks before lowering. -/
def checksMsg : String :=
  "compile: a term the borrow checker rejects, or a lens, constructor or split without a certificate of its law"

/-- The frontend's pipeline for one program: the checks before lowering, then `lower`, whose
callees are hoisted into a table. -/
def lowerAt (p : Program) : Except String Lowered := do
  if checks p = false then throw checksMsg
  let fp ← Flat.lower p
  pure ⟨Flat.hoist fp, p.mainData⟩

/-- `checks` with each callee of the table `T` visited once. -/
def checksT (T : FnTable) (p : Program) : Bool := Flat.certifiedP T p && p.wfT T

theorem checksT_eq {T : FnTable} {p : Program} (h : p.Coh T) : checksT T p = checks p := by
  simp only [checksT, checks, Flat.certifiedP_eq h, Program.wfT_eq h]

/-- `lowerAt` with each named function of the table `T` lowered once. -/
def lowerAtT (T : FnTable) (p : Program) : Except String Lowered := do
  if checksT T p = false then throw checksMsg
  let tp ← Flat.lowerTab T p
  pure ⟨tp, p.mainData⟩

theorem lowerAtT_eq {T : FnTable} {p : Program} (h : p.Coh T) : lowerAtT T p = lowerAt p := by
  unfold lowerAtT lowerAt
  rw [checksT_eq h, Flat.lowerTab_eq h]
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

/-- The x64 register classes with `c` caller-saved register locations under options `o`. The
parameters are pinned to their argument locations, a parameter live
after a call is copied at its function's entry, a function's slots read before written in which
every call passes zero are zeroed at its entry, and a function may read only argument locations
at entry. -/
def Compile.x64Cls (o : Compile.Options) (c : Nat) : RegAlloc.Alloc.Classes :=
  let cl := X64.cls (Compile.x64K o) c (if c = 0 then fun _ => [] else Compile.x64Pins o)
  { cl with
    entryCopy := true
    argWords := some (Compile.x64Args.filter (· < Compile.x64C o)) }

/-- `x` after the check `chk`, which passes `x` on when the check passes. -/
def Compile.guarded {ε α : Type} (chk : Except ε Unit) (x : Except ε α) : Except ε α :=
  chk.bind fun _ => x

theorem Compile.guarded_ok {ε α : Type} {chk : Except ε Unit} {x : Except ε α} {a : α}
    (h : Compile.guarded chk x = .ok a) : x = .ok a := by
  cases chk <;> simp_all [Compile.guarded, Except.bind]

@[simp] theorem Compile.x64Cls_k (o : Compile.Options) (c : Nat) :
    (Compile.x64Cls o c).k = Compile.x64K o := rfl

@[simp] theorem Compile.x64Cls_c (o : Compile.Options) (c : Nat) : (Compile.x64Cls o c).c = c := rfl

/-- The check of the standard convention on an allocated program `P`: every function reads at most the `x64C o` argument locations at entry. -/
def Compile.x64AbiOk (o : Compile.Options) (P : Lin.Prog) : Except String Unit :=
  RegAlloc.Live.abiCheck (Compile.x64Cls o (Compile.x64C o)) P

/-- The Lin passes of the x64 backend: allocation at `(x64K o, x64C o)`. -/
def Compile.x64Prep (o : Compile.Options) : Lin.Prog → Except String Lin.Prog :=
  Compile.prep o (Compile.x64Cls o (Compile.x64C o))

/-- The known targets, which `mpc --target` and `MP_TARGET` accept by name. -/
def targets : List Target := [x64Linux, arm64Linux]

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

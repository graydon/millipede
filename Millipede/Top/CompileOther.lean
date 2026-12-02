module

public import Millipede.Top.Compile
public import Millipede.Target.A64.Select
public import Millipede.RegAlloc.A64Reg
public import Millipede.Target.X64.Windows
public import Millipede.Target.A64.MacLib
public import Millipede.Target.RV64.Backend

@[expose] public section

/-!
# The backends of the targets other than x64 Linux

The arm64 Linux, RV64 Linux, x64 Windows and arm64 macOS targets and their backends. They are
frozen in the library `MillipedeOther` until the standard calling convention is in place on them.
-/

namespace Millipede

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


namespace Compile
/-- The selection options of arm64 Linux, which are `sel` with the standard convention when `abi`
is set. -/
def Options.selA64 (o : Options) : Sel.Flags := { o.sel with abi := o.abi }

/-- The selection options of RV64 Linux, which are `sel` with the standard convention when `abi`
is set. -/
def Options.selRV64 (o : Options) : Sel.Flags := { o.sel with abi := o.abi }

/-- The linker settings for arm64, which enter at `main`'s symbol and reserve the static stack
bound. -/
def linkConfigA64 (P : Lin.Prog) : Link.Config :=
  Link.Config.a64Linux (Sel.fnSym P.main) (P.stackBytes A64.frameModel)

/-- The arm64 linker settings for code selected with `k` preserved and `c` caller-saved register
locations: the stack bound under `A64.frameModel.words k c`. -/
def linkConfigA64W (k c : Nat) (P : Lin.Prog) : Link.Config :=
  Link.Config.a64Linux (Sel.fnSym P.main) (P.stackBytes (A64.frameModel.words k c))

/-- The RV64 linker settings for code selected with `k` preserved and `c` caller-saved register
locations: the stack bound under `RV64.Select.frameModel.words k c`. -/
def linkConfigRV64W (k c : Nat) (P : Lin.Prog) : Link.Config :=
  Link.Config.rv64Linux (Sel.fnSym P.main) (P.stackBytes (RV64.Select.frameModel.words k c))


end Compile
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


/-- The backends of the frozen targets. -/
def backendsOther (o : Compile.Options := {}) : List Backend :=
  [a64Backend o, winBackend o, macBackend o, rv64Backend o]

end Millipede

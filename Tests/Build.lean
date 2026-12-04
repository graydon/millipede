module

public import Millipede.Top.BuildOne

@[expose] public section

/-!
# Building a test program for a target

`Tests.buildFor o p t` is the file of program `p` for target `t` under options `o`, which is
`Mod.buildOne`: the program compiled as one module and linked alone. A target that the module
path does not support is refused.
-/

namespace Millipede.Tests

/-- The file of `p` for `t`, compiled as one module and linked alone. -/
def buildFor (o : Compile.Options) (p : Program) (t : Target) : Except String ByteArray :=
  Mod.buildOne o p t

/-- The x64 selection that the module compiler runs on a Lin program `P` under options `o`: the
check of the C calling convention's limits, then `X64.select` at the register locations of `o`. -/
def x64Select (o : Compile.Options) (P : Lin.Prog) : Except String (Asm.Prog X64.arch) :=
  Compile.guarded (Compile.x64AbiOk o P) (X64.select (Compile.x64K o) (Compile.x64C o) P o.sel)

/-- The x64 passes from a Flat program in table form with `M` bytes of static memory to one
assembled object with its linker settings, under options `o`: linearization, register allocation,
selection, the budget check at `X64.costModel` and the assembler. -/
def x64Obj (o : Compile.Options) (tp : Flat.Tab.Prog) (M : Nat) : Except String (Obj × Link.Config) := do
  let P ← Compile.x64Prep o (Lin.linearizeTab tp M)
  let A ← x64Select o P
  if X64.budgetAt (Compile.x64K o, Compile.x64C o) X64.costModel P o.sel = false then
    throw "the selected code needs more instructions per reactor step than X64.costModel charges"
  let obj ← Asm.assemble X64.asm A
  pure (obj, Compile.linkConfigW (Compile.x64K o) (Compile.x64C o) P)

/-- `x64Obj` linked by Millipede's linker into an image. -/
def x64Image (o : Compile.Options) (tp : Flat.Tab.Prog) (M : Nat) : Except String Image := do
  let (obj, cfg) ← x64Obj o tp M
  Link.link cfg [obj]

/-- The object of program `p` with its linker settings: `p` lowered without Core passes and taken
through `x64Obj`. -/
def x64ObjOf (o : Compile.Options) (p : Program) : Except String (Obj × Link.Config) := do
  let l ← Compile.lowerAt p
  x64Obj o l.tab l.mainData

/-- The program that `Mod.driverSplit` splits `p` into with the module assignment `modOf` and the
top module `top`, compiled module by module with `Mod.compileAll` and linked. It is the pipeline
that `#mp_emit_modules`, `mpc --module` and `mpc --link` run through files, with the checks that
each export keeps its source's stack bound and frame. -/
def splitCompile (o : Compile.Options) (modOf : String → String) (top : String)
    (extras : FnTable) (p : Program) (t : Target) : Except String ByteArray := do
  let some T := Mod.Tgt.of? t o | throw ("compile: unsupported target " ++ t.name)
  let srcs ← Mod.driverSplit o modOf top extras p t
  Mod.checkExportStack t.frameModel (extras ++ Mod.coreDefs p)
    (extras ++ Mod.coreDefs (Mod.optimized o t p (extras.map (·.name)))) (srcs.flatMap fun s => s.fns.map (·.name))
  let outs ← Mod.compileAll T o srcs
  Mod.checkExportFrame (extras ++ Mod.coreDefs p) outs
  let bs ← Mod.link T outs
  pure ⟨bs.toArray⟩

end Millipede.Tests

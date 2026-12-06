module

public import Millipede.Core.Syntax
public import Millipede.Compile.Linearize
public import Millipede.Compile.Lower
public import Millipede.Compile.Inline
public import Millipede.Compile.Check
public import Millipede.Compile.Borrow
public import Millipede.Target.Target

/-!
# The driver

`compileModule` compiles one Core module to a relocatable object for a target, running the stages
of DESIGN.md in order: the checks, the Core passes, `lower`, `linearize`, the target's branch pass
and register allocation, and the target's selection and encoding. It returns the object or
refuses the module with a message that starts with the name of the stage that refused.

`compileFlat` runs the stages from `linearize` on, which lets a test compile a Flat module written
by hand, and the build compiles the module that runs a program's reactor with it.
-/

@[expose] public section

namespace Millipede.Driver

/-- Run one stage, prefixing its refusal with the stage's name. -/
def stage {α : Type} (name : String) (result : Except String α) : Except String α :=
  match result with
  | .ok value => .ok value
  | .error message => .error s!"{name}: {message}"

/-- The checks: the rules of types, signatures, assignment and linearity, then the borrow
checker. -/
def checkModule (width : Core.Width) (module : Core.Module) : Except String Core.Module := do
  Check.module width module
  Borrow.module width module
  return module

/-- The Core passes, which are the inliner alone: each call of a function marked `inline` is
replaced by the function's body, taking the bodies of imported functions from `imported`. -/
def corePasses (imported : List Core.Fn) (module : Core.Module) : Except String Core.Module :=
  .ok (Inline.module imported module)

/-- `lower`, from Core to Flat for words of the given width. -/
def lowerModule (width : Core.Width) (module : Core.Module) : Except String Flat.Module :=
  Lower.lower width module

/-- What compiling one module gives: the module after register allocation, from which the build
computes the stack each function needs, and the relocatable object. This is data. -/
structure Compiled (toolchain : Toolchain) where
  /-- the Core module after the Core passes, which the build's cost bounds are computed from; empty
  when the module was compiled from Flat -/
  core : List Core.Fn := []
  /-- the module after the branch pass and register allocation -/
  allocated : Lin.Module (Lin.Loc toolchain.Reg)
  /-- the relocatable object -/
  object : Obj.Object

/-- Compile a Flat module: `linearize`, then the target's branch pass and register allocation,
then its selection and encoding. -/
def compileFlatParts (toolchain : Toolchain) (flatModule : Flat.Module) :
    Except String (Compiled toolchain) := do
  let linModule : Lin.Module Nat := linearize flatModule
  let allocated ← stage "allocate" (toolchain.allocate linModule)
  let object ← stage "emit" (toolchain.emit allocated)
  return { allocated, object }

/-- Compile a Core module, or refuse it with a message naming the stage that refused. The
functions of `imported` are the inline functions of the modules it imports, whose bodies their
declarations publish. -/
def compileModuleParts (toolchain : Toolchain) (imported : List Core.Fn) (module : Core.Module) :
    Except String (Compiled toolchain) := do
  let checked ← stage "check" (checkModule toolchain.width module)
  let rewritten ← stage "core passes" (corePasses imported checked)
  let flatModule ← stage "lower" (lowerModule toolchain.width rewritten)
  let compiled ← compileFlatParts toolchain flatModule
  return { compiled with core := rewritten.fns }

/-- Compile a Flat module to a relocatable object. -/
def compileFlat (toolchain : Toolchain) (flatModule : Flat.Module) : Except String Obj.Object :=
  (compileFlatParts toolchain flatModule).map Compiled.object

/-- Compile a Core module to a relocatable object, or refuse it with a message naming the stage
that refused. -/
def compileModule (toolchain : Toolchain) (imported : List Core.Fn) (module : Core.Module) :
    Except String Obj.Object :=
  (compileModuleParts toolchain imported module).map Compiled.object

end Millipede.Driver

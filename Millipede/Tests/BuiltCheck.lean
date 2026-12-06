module

public import Millipede.Link.Built
public import Millipede.Tests.E2EPrograms
meta import Millipede.Link.Built
meta import Millipede.Tests.E2EPrograms

/-!
# The build claims on compiled examples

The guards below evaluate the parts of the claims `Link.Pending.UnitBuilt.Statement`,
`Link.Pending.Typed.Statement` and `Link.Pending.Cost.Statement` that a program can decide, on
every function of `countdown`, `bumper` and `multi`, compiled one module at a time as
`Link.Separate` says. For each function, `fnBuildHolds` checks the facts `Link.FnBuild` lists
that do not depend on where the loader places the code: the backend gives the allocated code the
compile gave, selection and the assembler accept it, its data block fits its frame and is
aligned, each call is made at the signature its callee declares, each system call agrees with the
model, it calls no C, the checks pass after the inliner, the stack its code needs is the one its
declaration states, and its declaration bounds a call by a number. `reactorTyped` checks the part
of the typing claim a run decides: each call of `init` and `step` in the source reactor's run
gives back a root whose encoding has the root's size. The cost claim is checked by the runs of the
machine model in `Millipede/Tests/E2EPrograms.lean`, and its premise that the code fits the cost
model by the compile itself.

Seeding a bug in a declaration, such as a stack eight bytes larger than the code needs, makes
`fnBuildHolds` fail, as the last guard shows.
-/

namespace Millipede.Tests.BuiltCheck

open Millipede.Core Millipede.Tests.E2E

/-- A compile of `module` against the declarations of `units`, after them. -/
def compileAfter (units : List CompiledUnit) (module : Core.Module) :
    Except String Link.CompileStep := do
  let imports : List Core.Decl := CompiledUnit.exports units
  return { imports, module, unit := ← Driver.compileUnit X64.linuxToolchain imports module }

/-- The compiles of `countdown`. -/
def countdownSteps : Except String (List Link.CompileStep) := do
  return [← compileAfter [] countdownModule]

/-- The compiles of `bumper`. -/
def bumperSteps : Except String (List Link.CompileStep) := do
  return [← compileAfter [] bumperModule]

/-- The compiles of `multi`, in link order. -/
def multiSteps : Except String (List Link.CompileStep) := do
  let counter ← compileAfter [] counterModule
  let twice ← compileAfter [counter.unit] twiceModule
  let main ← compileAfter [counter.unit, twice.unit] multiModule
  return [counter, twice, main]

/-- Whether the facts of `Link.FnBuild` that do not depend on placement hold of the function
`published` of a module whose compile gave `parts`, against the declarations `decls` of the
program. -/
def fnBuildHolds (decls : List Core.Decl) (parts : Driver.UnitParts X64.linuxToolchain)
    (published : Core.Fn) : Bool :=
  match Driver.compiledFn X64.linuxToolchain parts published,
      Core.Decl.find? decls published.name with
  | .ok fn, some decl =>
    match Lower.lowerFn .w64 fn.core with
    | .error _ => false
    | .ok flatFn =>
      let placement : Backend.Placement :=
        { codeBase := 0, symbolAddr := fun _ => none,
          symbolStack := fun sym => ((Core.Decl.find? decls sym).map (·.stack)).getD 0 }
      (match Backend.runFn X64.regConv (Linearize.fn flatFn) with
        | .ok allocated =>
          reprStr allocated == reprStr (show Lin.Fn (Lin.Loc X64.Reg) from fn.allocated)
        | .error _ => false) &&
      (match X64.select fn.allocated with
        | .ok instrs => (X64.assemble instrs).toOption.isSome
        | .error _ => false) &&
      16 % flatFn.dataAlign == 0 &&
      decide (flatFn.dataBytes ≤ (X64.Frame.ofFn fn.allocated).dataBytes) &&
      (Lower.callSites fn.core.body).all (fun call =>
        (Core.Decl.find? decls call.1).map (·.sig) == some call.2) &&
      (Lower.syscallSites fn.core.body).all (fun call =>
        X64.linuxToolchain.syscallAgrees call.1 call.2) &&
      (Lower.externSites fn.core.body).isEmpty &&
      (Driver.recheckFn X64.linuxToolchain fn.core).toOption.isSome &&
      X64.stackNeed placement fn.allocated == decl.stack &&
      decl.bound.isSome && decl.sig == published.sig
  | _, _ => false

/-- Whether `fnBuildHolds` holds of every function of every compile, against the declarations of
all the program's units, after changing each declaration by `seed`. -/
def builtHolds (seed : Core.Decl → Core.Decl) (steps : Except String (List Link.CompileStep)) :
    Bool :=
  match steps with
  | .error _ => false
  | .ok steps =>
    let decls : List Core.Decl :=
      (CompiledUnit.exports (steps.map (·.unit))).map seed
    steps.all fun step =>
      match Driver.compileUnitParts X64.linuxToolchain step.imports step.module with
      | .error _ => false
      | .ok parts => step.module.fns.all (fnBuildHolds decls parts)

#guard builtHolds id countdownSteps
#guard builtHolds id bumperSteps
#guard builtHolds id multiSteps

/-- Run `init` and then `step` of a program's source reactor for at most `fuel` calls, checking
that each call gives back a unit result and a root whose encoding has the root's size, as a call
of the reactor's signature can write it. -/
def reactorTypedFrom (program : TestProgram) : Nat → String → Val → World → Bool
  | 0, _, _, _ => true
  | fuel + 1, sym, root, world =>
    match program.meaning zeroOracle sym [root] world with
    | some { result := .unit, finals := [root'], world := world' } =>
      let size : Nat := program.entry.root.size .w64
      ((program.entry.root.encode .w64 root').map (·.length)) == some size &&
        ((Link.Reactor.cutAtExit linuxExits (world'.drop world.length)).2 ||
          reactorTypedFrom program fuel program.entry.step root' world')
    | _ => false

/-- Whether each call of the source reactor's run of a program gives back a typed root. -/
def reactorTyped (program : TestProgram) : Bool :=
  match program.entry.rootStart .w64 with
  | some root => reactorTypedFrom program 10 program.entry.init root []
  | none => false

#guard reactorTyped countdown
#guard reactorTyped bumper
#guard reactorTyped multi

-- a declaration whose stack is not the one its code needs is caught
#guard !builtHolds (fun decl => { decl with stack := decl.stack + 8 }) multiSteps

end Millipede.Tests.BuiltCheck

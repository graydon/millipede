module

public import Millipede.Examples.GenericC
public import Millipede.Examples.StackC
public import Millipede.Link.Program
public import Millipede.Object.ElfLoad

/-!
# The premises of the headline for programs with generic functions

The programs `generic`, of `Examples/GenericA.lean` to `GenericC.lean`, and `stack`, of
`Examples/StackA.lean` to `StackC.lean`, call instances of generic functions. `Driver.withInstances`
compiles each instance in the unit of its generic function and places its unit after that unit
and the units of the instances it calls. The headline covers such a program through
`Link.Separate`, whose compiles of instances `Link.CompileStep.Compiles.inst` describes. `report`
checks, for each program, the premises of the headline that a computation decides: each unit of a
module is compiled against declarations of earlier units, none of them generic or all of them,
each unit of an instance is the compile of an instance the units call in an earlier unit that
defines its generic function, against declarations of earlier units, and the units link and load
with the code's stack within the stack region.

The cost of each instance is the claim `Link.InstanceCost.Statement`, which `report` checks too:
the declaration the driver computes from the instance's code must bound a call by no more than the
instance's declaration. The declarations bound the cost of an instance under the cost model, and
the claim holds of three instances of `stack` and of no instance of `generic`, which `expected`
pins. The link reads the units only in a file that is not a module, so
`scripts/test-multimodule.sh` runs `report` from such a file.
-/

@[expose] public section

namespace Millipede.Tests.Programs.GenericHeadline

open Millipede Millipede.Core

/-- Whether each unit of a module among `linked`, the units of a program in link order, is
compiled against declarations of the units before it, and declares only functions that are not
generic, calling instances without placeholders, or only generic functions. -/
def modulesSeparate (sources linked : List CompiledUnit) : Bool :=
  linked.zipIdx.all fun (current, index) =>
    !sources.any (·.interface.name == current.interface.name) ||
      let before := CompiledUnit.exports (linked.take index)
      current.imports.all (fun decl => before.any (·.name == decl.name)) &&
        ((current.interface.exports.all (·.generic.isNone) && current.instances.all (·.closed)) ||
          current.interface.exports.all (·.generic.isSome))

/-- Whether each unit among `linked` that is not among `sources` is the compile of an instance among
`requests` in an earlier unit that defines its generic function, against declarations of the units
before it, as `Link.CompileStep.Compiles.inst` says. -/
def instancesSeparate (toolchain : Toolchain) (sources linked : List CompiledUnit)
    (requests : List Instance) : Bool :=
  linked.zipIdx.all fun (current, index) =>
    sources.any (·.interface.name == current.interface.name) ||
      let before := linked.take index
      requests.any fun request =>
        request.symbol == current.interface.name && before.any fun owner =>
          owner.generics.any (·.name == request.generic) &&
            match Driver.instanceKnown toolchain owner request with
            | .error _ => false
            | .ok known =>
              known.all (fun decl => (CompiledUnit.exports before).any (·.name == decl.name)) &&
                match Driver.compileInstance toolchain known owner request with
                | .error _ => false
                | .ok compiled =>
                  compiled.object == current.object &&
                    compiled.interface.exports.map (·.name) == current.interface.exports.map (·.name)

/-- Whether the declaration the driver computes from the code of the instance `request`, compiled
in `owner`, bounds a call by no more than the instance's declaration, as
`Link.InstanceCost.Statement` claims. -/
def instanceCostHolds (toolchain : Toolchain) (owner : CompiledUnit) (request : Instance) :
    Bool := Option.isSome do
  let known ← (Driver.instanceKnown toolchain owner request).toOption
  let decl ← Decl.find? owner.interface.exports request.generic
  let generic ← owner.generics.find? (·.name == request.generic)
  let promised ← (decl.instantiate toolchain.width request.args).toOption
  let fn := Driver.instanceFn owner generic promised.name request
  let parts ← (Driver.compileUnitParts toolchain known (Driver.instanceModule fn)).toOption
  let compiled ← (Driver.compiledFn toolchain parts fn).toOption
  let own ← (Driver.declare toolchain known compiled).toOption
  if !promised.bounded || !promised.cost.terms.isEmpty ||
      own.bounded && own.cost.terms.isEmpty && own.cost.const ≤ promised.cost.const
  then some () else none

/-- The premises of the headline that a computation decides for a program of the units `sources`
in link order and the entry `entry`, each as a line: the separate compiles of its modules and its
instances, its link and load with the code's stack within the stack region, and for each instance
whether its cost claim holds. -/
def report (toolchain : Toolchain) (sources : List CompiledUnit) (entry : Link.ProgramEntry) :
    List String := Id.run do
  let some linked := (Driver.withInstances toolchain sources).toOption
    | return ["the instances do not compile"]
  let called := ((sources.flatMap (·.instances)).filter (·.closed)).eraseDups
  let some requests := (Driver.closeInstances sources
    ((sources.map (·.generics.length)).sum + 1) called called).toOption
    | return ["the instances do not close"]
  let config : Loader.LoadConfig :=
    { loadBias := 0, stackTop := 0x7fff0000, stackSize := 0x10000, background := fun _ => 0 }
  let loads := Option.isSome do
    let built ← (Link.linkUnits toolchain linked entry).toOption
    let _ ← (Elf.load .x86_64 config built.executable).toOption
    if built.codeStack ≤ config.stackSize then some () else none
  let costs := requests.map fun request =>
    let owner := sources.find? (·.generics.any (·.name == request.generic))
    s!"{request.symbol}: {owner.any (instanceCostHolds toolchain · request)}"
  return [s!"modules: {modulesSeparate sources linked}",
    s!"instances: {instancesSeparate toolchain sources linked requests}",
    s!"links and loads: {loads}", s!"instance units: {linked.length - sources.length}"] ++ costs

/-- What `report` gives for each program, by the name of its declaration: its compiles are
separate, it links and loads, and the cost claim holds of some of its instances. The link reads
the units only in a file that is not a module, so `scripts/test-multimodule.sh` compares the
reports with these from such a file. -/
def expected : List (String × List String) :=
  [("Millipede.Examples.Generic.generic",
    ["modules: true", "instances: true", "links and loads: true", "instance units: 3",
     "Millipede.Examples.Generic.fill$w$4: false", "Millipede.Examples.Generic.fill$b$16: false",
     "Millipede.Examples.Generic.total$4: false"]),
   ("Millipede.Examples.Stack.stack",
    ["modules: true", "instances: true", "links and loads: true", "instance units: 6",
     "Millipede.Examples.Stack.size$w$32: true", "Millipede.Examples.Stack.pop$w$32: false",
     "Millipede.Examples.Stack.push$w$32: false", "Millipede.Examples.Stack.tryPush$w$32: false",
     "Millipede.Examples.Stack.peek$w$32: true", "Millipede.Examples.Stack.put$w$32: true"])]

end Millipede.Tests.Programs.GenericHeadline

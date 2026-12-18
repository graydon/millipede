module

public import Millipede.Examples.Features.GenericC
public import Millipede.Examples.Features.StackC
public import Millipede.Examples.Features.CodecB
public import Millipede.Link.Program
public import Millipede.Object.ElfLoad

/-!
# The premises of the headline for programs with generic functions

The programs `generic`, of `Examples/Features/GenericA.lean` to `GenericC.lean`, `stack`, of
`Examples/Features/StackA.lean` to `StackC.lean`, and `codec`, of `Examples/Features/CodecA.lean`
and `CodecB.lean`, call instances of generic functions, which `codec` lends writers, readers and
slices. `Driver.withInstances` compiles each instance in the unit of its generic function and
places its unit after that unit and the units of the instances it calls. The headline covers
such a program through `Link.Separate`, whose compiles of instances
`Link.CompileStep.Compiles.inst` describes. `report`
checks, for each program, the premises of the headline that a computation decides: each unit of a
module is compiled against declarations of earlier units, none of them generic or all of them,
each unit of an instance is the compile of an instance the units call in an earlier unit that
defines its generic function, against declarations of earlier units, and the units link and load
with the code's stack within the stack region.

Each compile of an instance checks that the declaration `Driver.declare` computes from the
instance's code bounds a call by no more than the instance's declaration, so the cost of an
instance needs no premise. The link reads the units only in a file that is not a module, so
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

/-- The premises of the headline that a computation decides for a program of the units `sources`
in link order and the entry `entry`, each as a line: the separate compiles of its modules and its
instances, and its link and load with the code's stack within the stack region. -/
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
  return [s!"modules: {modulesSeparate sources linked}",
    s!"instances: {instancesSeparate toolchain sources linked requests}",
    s!"links and loads: {loads}", s!"instance units: {linked.length - sources.length}"]

/-- What `report` gives for each program, by the name of its declaration: its compiles are
separate, and it links and loads. The link reads the units only in a file that is not a module,
so `scripts/test-multimodule.sh` compares the reports with these from such a file. -/
def expected : List (String × List String) :=
  [("Millipede.Examples.Generic.generic",
    ["modules: true", "instances: true", "links and loads: true", "instance units: 3"]),
   ("Millipede.Examples.Stack.stack",
    ["modules: true", "instances: true", "links and loads: true", "instance units: 6"]),
   ("Millipede.Examples.Codec.codec",
    ["modules: true", "instances: true", "links and loads: true", "instance units: 5"])]

end Millipede.Tests.Programs.GenericHeadline

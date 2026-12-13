module

public import Millipede.Core.Decl
public import Millipede.Object.Obj

/-!
# Compiled units

A compiled unit is what the compile of one module gives: its relocatable object, its
interface, the declarations of its exports, and the names of the C functions it calls. It is the only thing about a module that anything
after its own compile reads. The compile of an importing module reads the interfaces of the units
it imports, and the linker reads the objects of the units of a program and the declarations of the
program's entry functions. No stage reads the Core terms of a module other than the one it
compiles, apart from the bodies that `inline` functions publish in their declarations. A unit
also lists the instances of generic functions that its module calls, and holds the bodies of its
module's own generic functions and the declarations the module was compiled against, from which
the driver compiles each instance once for a program.
-/

@[expose] public section

namespace Millipede

/-- The result of compiling one module: its object, its interface and the C functions it calls.
This is data. -/
structure CompiledUnit where
  /-- the relocatable object of the module -/
  object : Obj.Object
  /-- the declarations of the module's exports -/
  interface : Core.Interface
  /-- the C functions the module calls, which the linker must find in C objects -/
  cImports : List String := []
  /-- the instances of generic functions that the module calls, compiled once per program -/
  instances : List Core.Instance := []
  /-- the generic functions of the module, from which their instances are compiled -/
  generics : List Core.Fn := []
  /-- for each generic function of the module, the instances among `instances` its body calls,
  whose arguments may name its placeholders -/
  genericCalls : List (String × List Core.Instance) := []
  /-- the declarations the module was compiled against, which the compile of each instance of
  its generic functions is compiled against too, beside the module's own exports -/
  imports : List Core.Decl := []
  deriving Inhabited

/-- The declarations of the exports of a list of units, in order. -/
def CompiledUnit.exports (units : List CompiledUnit) : List Core.Decl :=
  units.flatMap (·.interface.exports)

end Millipede
